#!/usr/bin/env python3
"""Build the `leanzip` program from the C code that check_proofs.py generated.

    python3 SRC/BUILD/build.py --toolchain <lean toolchain dir> --out <archive>
                               [--compat-libs <dir>]      (macOS)

Run check_proofs.py first: it checks every proof and writes, for each Lean module, the C code
that is compiled here (.leanzip-build/lean/c). Nothing is downloaded and Lake is not used.

  1. compile the C code of the modules the program is made of (LeanZipCli and what it imports)
     and the four C files in SRC/LEAN/c with the toolchain's `leanc`;
  2. link `leanzip` statically against the Lean runtime;
  3. check what the program needs at run time (only libraries that ship with the system);
  4. run `leanzip --self-test` and a round trip through files;
  5. put the program, README.txt, verification.json and the license texts in dist/leanzip/
     and pack it (pack_zip.py) into --out: .tar.gz on Linux, .zip on macOS and Windows.

The archive is byte for byte the same on every run with the same inputs: no build paths
(-ffile-prefix-map), no timestamps, sorted archive entries dated SOURCE_DATE_EPOCH.

macOS: --compat-libs is a directory with static libgmp.a and libuv.a built for macOS 14 and
their license texts in licenses/ (release_macos.sh makes it); the copies in the Lean
toolchain target a newer macOS. The program is signed ad hoc.
"""
import argparse
import gzip
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pack_zip  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
LEAN_SOURCE = ROOT / 'SRC/LEAN'
BUILD = ROOT / '.leanzip-build'
GENERATED = BUILD / 'lean/c'
OBJECTS = BUILD / 'objects'
DIST = ROOT / 'dist'
TREE = DIST / 'leanzip'
SYSTEM = {'Linux': 'linux', 'Darwin': 'macos', 'Windows': 'windows'}[platform.system()]
PROGRAM = 'leanzip.exe' if SYSTEM == 'windows' else 'leanzip'

# DLLs that Windows 10 1903+ / Server 2022 itself provides (icu.dll is the system ICU that
# Lean links against). leanzip.exe may import nothing else.
WINDOWS_SYSTEM_DLLS = {'kernel32.dll', 'user32.dll', 'gdi32.dll', 'advapi32.dll', 'shell32.dll',
                       'ole32.dll', 'oleaut32.dll', 'netapi32.dll', 'userenv.dll', 'ws2_32.dll',
                       'psapi.dll', 'iphlpapi.dll', 'dbghelp.dll', 'crypt32.dll', 'bcrypt.dll',
                       'ucrtbase.dll', 'icu.dll'}


def run(*args, **options):
    args = [str(arg) for arg in args]
    print('+', ' '.join(args), flush=True)
    subprocess.run(args, check=True, cwd=ROOT, **options)


def quiet(*args):
    """Run without echoing (hundreds of compiler calls); show the output only on failure."""
    result = subprocess.run([str(arg) for arg in args], cwd=ROOT, text=True, capture_output=True)
    if result.returncode:
        raise SystemExit(' '.join(str(arg) for arg in args) + '\n' + result.stdout + result.stderr)


def pe_imports(path):
    """Names of the DLLs a PE image imports (import directory only)."""
    data = Path(path).read_bytes()
    pe = struct.unpack_from('<I', data, 0x3C)[0]
    sections = struct.unpack_from('<H', data, pe + 6)[0]
    optional = pe + 24
    size = struct.unpack_from('<H', data, pe + 20)[0]
    magic = struct.unpack_from('<H', data, optional)[0]
    directories = optional + (112 if magic == 0x20B else 96)
    rva = struct.unpack_from('<I', data, directories + 8)[0]
    table = [struct.unpack_from('<IIII', data, pe + 24 + size + 40 * i + 8) for i in range(sections)]

    def offset(address):
        for virtual_size, virtual, raw_size, raw in table:
            if virtual <= address < virtual + max(virtual_size, raw_size):
                return raw + address - virtual
        raise ValueError(f'{path}: RVA {address:#x} outside sections')
    names, entry = [], offset(rva)
    while True:
        fields = struct.unpack_from('<IIIII', data, entry)
        if not any(fields):
            return names
        start = offset(fields[3])
        names.append(data[start:data.index(b'\0', start)].decode('ascii'))
        entry += 20


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--toolchain', type=Path, required=True, help='the Lean toolchain directory (holds bin/leanc)')
    parser.add_argument('--out', type=Path, required=True, help='the archive to write (.tar.gz on Linux, .zip otherwise)')
    parser.add_argument('--compat-libs', type=Path, help='macOS: directory with libgmp.a, libuv.a and licenses/')
    parser.add_argument('--jobs', type=int, default=os.cpu_count() or 2)
    options = parser.parse_args()
    toolchain = options.toolchain.resolve()
    leanc = toolchain / 'bin' / ('leanc.exe' if SYSTEM == 'windows' else 'leanc')
    if not leanc.exists():
        parser.error(f'{leanc} not found.')
    if not os.environ.get('SOURCE_DATE_EPOCH'):
        parser.error('SOURCE_DATE_EPOCH must be set (the commit time, in seconds since 1970).')
    program_file = BUILD / 'program.json'
    if not program_file.exists():
        parser.error('Run SRC/BUILD/check_proofs.py first: it generates the C code compiled here.')
    modules = json.loads(program_file.read_text(encoding='utf-8'))['modules']
    zipcommon = Path(os.environ.get('LEANZIP_ZIPCOMMON', str(LEAN_SOURCE / '.lake/packages/zipCommon'))).resolve()

    # No path of this machine reaches the binary. leanc spells its include directory with a
    # lower-case drive letter on Windows.
    lean_dir = str(toolchain)
    prefix_map = ['-ffile-prefix-map=' + str(ROOT) + '=.', '-ffile-prefix-map=' + lean_dir + '=/lean']
    if SYSTEM == 'windows':
        prefix_map.append('-ffile-prefix-map=' + lean_dir[:1].lower() + lean_dir[1:] + '=/lean')
    compile_flags, link_flags = ['-DNDEBUG', *prefix_map], []
    if SYSTEM == 'linux':
        # As in lakefile.lean: link-time optimization lets the C primitives inline into the
        # hot loops. Everything is compiled by the toolchain's own clang, so the bitcode merges.
        compile_flags += ['-flto', '-fno-semantic-interposition']
        link_flags += ['-flto', '-fno-semantic-interposition', '-O3']
    elif SYSTEM == 'macos':
        if not options.compat_libs:
            parser.error('--compat-libs is required on macOS.')
        compat = options.compat_libs.resolve()
        for name in ('libgmp.a', 'libuv.a'):
            if not (compat / name).is_file():
                parser.error(f'--compat-libs lacks {name}.')
        os.environ['LEAN_CC'] = '/usr/bin/clang'
        os.environ['MACOSX_DEPLOYMENT_TARGET'] = '14.0'
        sdk = subprocess.check_output(['/usr/bin/xcrun', '--show-sdk-path'], text=True).strip()
        compile_flags += ['-isysroot', sdk]
        # macOS 14-compatible static GMP and libuv come first; -S: no debug map naming temporary objects
        link_flags += ['-isysroot', sdk, '-L', compat, '-L', toolchain / 'lib', '-Wl,-S']
    else:
        link_flags += ['-Wl,--no-insert-timestamp', '-Wl,--build-id=none']

    if OBJECTS.exists():
        shutil.rmtree(OBJECTS)
    OBJECTS.mkdir(parents=True)
    jobs = [(GENERATED / (name + '.c'), OBJECTS / (name + '.o'), ['-O3']) for name in modules]
    jobs += [(path, OBJECTS / ('ffi-' + path.stem + '.o'), ['-O2', '-I', toolchain / 'include'])
             for path in sorted((LEAN_SOURCE / 'c').glob('*.c'))]
    for source, _, _ in jobs:
        if not source.is_file():
            parser.error(f'{source} is missing; run SRC/BUILD/check_proofs.py again.')
    print(f'Compiling {len(jobs)} C files ({len(modules)} Lean modules) with {leanc}', flush=True)
    with ThreadPoolExecutor(max_workers=options.jobs) as pool:
        list(pool.map(lambda job: quiet(leanc, '-c', *job[2], *compile_flags, '-o', job[1], job[0]), jobs))

    if DIST.exists():
        shutil.rmtree(DIST)
    licenses = TREE / 'licenses'
    licenses.mkdir(parents=True)
    binary = TREE / PROGRAM
    objects = sorted(job[1] for job in jobs)
    # The object list goes through a response file: the command line would be too long on Windows.
    response = BUILD / 'objects.rsp'
    response.write_text('\n'.join('"' + path.as_posix() + '"' for path in objects) + '\n', encoding='utf-8')
    run(leanc, '-O2', *prefix_map, '-o', binary, '@' + response.as_posix(), *link_flags)

    if SYSTEM == 'windows':
        names = pe_imports(binary)
        print(PROGRAM, 'imports', ', '.join(names))
        foreign = [name for name in names if name.lower() not in WINDOWS_SYSTEM_DLLS
                   and not name.lower().startswith('api-ms-win-')]
        if foreign:
            parser.error(f'{PROGRAM} needs DLLs that Windows does not ship: {", ".join(foreign)}')
    elif SYSTEM == 'macos':
        linked = subprocess.check_output(['/usr/bin/otool', '-L', str(binary)], text=True).splitlines()[1:]
        print('\n'.join(linked))
        foreign = [line.strip() for line in linked if not line.strip().startswith(('/usr/lib/', '/System/Library/'))]
        if foreign:
            parser.error(f'{PROGRAM} links libraries outside macOS: {", ".join(foreign)}')
        load_commands = subprocess.check_output(['/usr/bin/otool', '-l', str(binary)], text=True)
        if 'minos 14.0' not in load_commands:
            parser.error(f'{PROGRAM} does not target macOS 14.0.')

    shutil.copyfile(ROOT / 'SRC/BUILD/README.txt', TREE / 'README.txt')
    shutil.copyfile(ROOT / 'verification.json', TREE / 'verification.json')
    shutil.copyfile(ROOT / 'LICENSE', licenses / 'lean-zip-LICENSE')
    shutil.copyfile(toolchain / 'LICENSE', licenses / 'Lean-LICENSE')
    # Lean's LICENSES covers the code linked from its toolchain: GMP, libuv, the C and C++ runtime.
    shutil.copyfile(toolchain / 'LICENSES', licenses / 'Lean-dependencies.txt')
    if (zipcommon / 'LICENSE').is_file():
        shutil.copyfile(zipcommon / 'LICENSE', licenses / 'lean-zip-common-LICENSE')
    if SYSTEM == 'macos':
        texts = sorted((compat / 'licenses').glob('*'))
        if not any(text.name.startswith('gmp-') for text in texts) or not any(text.name.startswith('libuv-') for text in texts):
            parser.error('--compat-libs lacks licenses/gmp-* and licenses/libuv-*.')
        for text in texts:
            shutil.copyfile(text, licenses / text.name)

    run(binary, '--self-test')
    run(binary, '--version')
    scratch = BUILD / 'scratch'
    if scratch.exists():
        shutil.rmtree(scratch)
    scratch.mkdir()
    sample = ROOT / 'specs.csv'
    for name in ('gzip', 'zlib', 'raw'):
        run(binary, 'compress', '--format', name, '--level', '9', sample, scratch / 'packed', stdout=subprocess.DEVNULL)
        run(binary, 'decompress', scratch / 'packed', scratch / 'unpacked', stdout=subprocess.DEVNULL)
        if (scratch / 'unpacked').read_bytes() != sample.read_bytes():
            raise SystemExit(f'{PROGRAM}: the {name} round trip through files differs')
    # The short form: `leanzip big.dat` writes big.dat.gz, `leanzip -d big.dat.gz` writes big.dat. Both keep the input and
    # replace an existing file only with -f.
    def refused(*args):
        if subprocess.run([str(arg) for arg in (binary, *args)], cwd=ROOT, capture_output=True).returncode != 1:
            raise SystemExit(f'{PROGRAM}: {args} must be refused')
    big, packed = scratch / 'big.dat', scratch / 'big.dat.gz'
    data = sample.read_bytes()
    big.write_bytes(data)
    run(binary, big, stdout=subprocess.DEVNULL)
    if big.read_bytes() != data or gzip.decompress(packed.read_bytes()) != data:
        raise SystemExit(f'{PROGRAM}: the short form did not write a correct {packed.name}')
    refused(big)
    refused(packed)
    refused('-d', packed)
    refused('-d', big)
    refused('-x', big)
    refused(scratch / 'missing')
    big.write_bytes(b'other')
    refused('-d', packed)
    if big.read_bytes() != b'other':
        raise SystemExit(f'{PROGRAM}: a refused -d changed a file')
    run(binary, '-d', '-f', packed, stdout=subprocess.DEVNULL)
    if big.read_bytes() != data or not packed.is_file():
        raise SystemExit(f'{PROGRAM}: -d -f did not give the data back')

    if SYSTEM == 'macos':
        run('/usr/bin/codesign', '--force', '--sign', '-', binary)
        run('/usr/bin/codesign', '--verify', '--strict', binary)
    pack_zip.pack(TREE, options.out)
    print('Built:', TREE)


if __name__ == '__main__':
    main()
