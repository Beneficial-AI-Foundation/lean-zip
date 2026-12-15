#!/usr/bin/env python3
"""Check every Lean module of lean-zip, its layers, specifications, proofs and axioms.

    LEANZIP_LEAN=<lean> LEANZIP_ZIPCOMMON=<dir> python3 SRC/BUILD/check_proofs.py [--jobs N]

Runs offline with the pinned `lean` only (no Lake, no network):

  1. compiles every module reachable from Zip, SPEC.ZipSpec, PROOF.ZipProofs and LeanZipCli,
     plus the modules of the dependency lean-zip-common (zipCommon) they import, into a fresh
     directory. This is where the kernel checks every proof. The same run writes the C code
     of each module, which build.py compiles into the `leanzip` program;
  2. checks the layers: Zip imports neither SPEC nor PROOF, SPEC imports no PROOF, every
     specification has exactly one proof theorem of the same name, every PRIMARY description
     equals its row in specs.csv;
  3. audits the axioms of every proof theorem. Allowed: Lean's three standard axioms. Anything
     else (`sorryAx`, the axioms `native_decide` and `bv_decide` record, a hand-written axiom)
     fails the check;
  4. writes the record `verification.json` (UTF-8, LF line endings on every platform). Release
     builds compare it byte for byte with the committed file.

LEANZIP_LEAN defaults to the elan toolchain named in SRC/LEAN/lean-toolchain; LEANZIP_ZIPCOMMON
(the unpacked lean-zip-common source at the revision in lake-manifest.json) defaults to
SRC/LEAN/.lake/packages/zipCommon, where Lake puts it.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
LEAN_SOURCE = ROOT / 'SRC/LEAN'
BUILD = ROOT / '.leanzip-build'
OUTPUT = BUILD / 'lean'            # <module>.olean and c/<module>.c for every module
CATEGORIES = ('Security', 'Privacy', 'Stability', 'Correctness')
ROOTS = ('Zip', 'SPEC.ZipSpec', 'PROOF.ZipProofs', 'LeanZipCli')
STANDARD_AXIOMS = ('propext', 'Classical.choice', 'Quot.sound')
TOOLCHAIN_FILE = (LEAN_SOURCE / 'lean-toolchain').read_text(encoding='utf-8').strip()


def default_lean():
    name = TOOLCHAIN_FILE.replace('/', '--').replace(':', '---')
    return Path.home() / '.elan/toolchains' / name / 'bin/lean'


def module_path(name, zipcommon):
    """The source file of a project or zipCommon module, or None for a toolchain module."""
    relative = Path(*name.split('.')).with_suffix('.lean')
    for root in (LEAN_SOURCE, zipcommon):
        if (root / relative).is_file():
            return root, root / relative
    return None


def discover(zipcommon):
    """{module: (source root, path, [project imports])} for everything the roots reach."""
    modules, pending = {}, list(ROOTS)
    while pending:
        name = pending.pop()
        if name in modules:
            continue
        found = module_path(name, zipcommon)
        assert found, 'Missing module ' + name
        root, path = found
        imports = re.findall(r'^(?:public\s+)?import\s+(?:all\s+)?(\S+)\s*$', path.read_text(encoding='utf-8'), re.M)
        project = [dependency for dependency in imports if module_path(dependency, zipcommon)]
        modules[name] = (root, path, project)
        pending += project
    return modules


def layer(name):
    return name.split('.')[0]


def inspect_layers(modules):
    """Layer rules and the specification/proof inventory; returns (specs, proofs)."""
    specs, proofs, descriptions = {}, {}, {}
    for name, (_, path, imports) in sorted(modules.items()):
        source = path.read_text(encoding='utf-8')
        for dependency in imports:
            if layer(name) not in ('SPEC', 'PROOF', 'LeanZipCli'):
                assert layer(dependency) not in ('SPEC', 'PROOF'), (name, 'imports', dependency)
            if layer(name) == 'SPEC':
                assert layer(dependency) != 'PROOF', (name, 'imports', dependency)
        if layer(name) == 'SPEC':
            assert not re.search(r'^(?:private\s+)?(?:theorem|axiom)\b', source, re.M), (name, 'theorem or axiom in SPEC')
            for spec in re.findall(r'^def (\w+) : Prop :=', source, re.M):
                assert spec not in specs, ('Duplicate specification', spec)
                parts = name.split('.')
                if 'SPECS_FOR_HUMANS' in parts:
                    kind, category = 'primary', parts[parts.index('SPECS_FOR_HUMANS') + 1]
                    assert category in CATEGORIES, (name, 'category folder')
                    found = re.search(r'/--PRIMARY SPEC\n((?:(?!-/).)*)-/\s*\ndef ' + spec + r'\b', source, re.S)
                    assert found, (name, spec, 'PRIMARY SPEC description')
                    descriptions[spec] = ' '.join(found.group(1).split())
                else:
                    assert 'SECONDARY_SPECS' in parts, (name, 'specification folder')
                    kind, category = 'secondary', None
                    assert re.search(r'/--SECONDARY SPEC\n(?:(?!-/).)*-/\s*\ndef ' + spec + r'\b', source, re.S), (name, spec)
                specs[spec] = {'statement': name, 'kind': kind, 'category': category}
        if layer(name) == 'PROOF':
            for theorem, stated in re.findall(r'^theorem (\w+) : ZipSpec\.(\w+) :=', source, re.M):
                assert theorem == stated and theorem not in proofs, ('Proof name', theorem)
                proofs[theorem] = name
    assert set(specs) == set(proofs), ('Specifications without a proof, or proofs without a specification',
                                       sorted(set(specs) ^ set(proofs)))
    with (ROOT / 'specs.csv').open(newline='', encoding='utf-8') as stream:
        rows = list(csv.reader(stream))
    assert rows[0] == ['Folder', 'Topic', 'Specification description', 'Lean name'], rows[0]
    category, seen = '', set()
    for row in rows[1:]:
        assert len(row) == 4, row
        if row[0]:
            category = row[0]
        if row[3]:
            spec = row[3]
            assert spec in descriptions and spec not in seen, ('Unknown or repeated name in specs.csv', spec)
            assert row[2] == descriptions[spec], ('specs.csv differs from the Lean description', spec)
            assert specs[spec]['category'] == category, ('specs.csv category', spec)
            seen.add(spec)
    assert seen == set(descriptions), ('specs.csv must list every PRIMARY specification', sorted(set(descriptions) ^ seen))
    return specs, proofs, descriptions


def compile_all(lean, modules, jobs):
    """Compile every module once its imports are done; `jobs` at a time."""
    if OUTPUT.exists():
        shutil.rmtree(OUTPUT)     # a fresh import path: no stale proof artifacts
    (OUTPUT / 'c').mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=str(OUTPUT))

    def compile_module(name):
        root, path, _ = modules[name]
        relative = Path(*name.split('.'))
        olean = OUTPUT / relative.with_suffix('.olean')
        c_file = OUTPUT / 'c' / (name + '.c')
        olean.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run([str(lean), '-R', str(root), '-o', str(olean), '-c', str(c_file), str(path)],
                                cwd=ROOT, env=env, text=True, capture_output=True, encoding='utf-8')
        if result.returncode:
            raise SystemExit(f'{name} does not check:\n{result.stdout}{result.stderr}')
        return name

    done, running = set(), {}
    waiting = dict((name, set(imports)) for name, (_, _, imports) in modules.items())
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while waiting or running:
            for name in sorted(name for name, needs in waiting.items() if needs <= done):
                del waiting[name]
                running[pool.submit(compile_module, name)] = name
            assert running, 'Cyclic imports: ' + ', '.join(sorted(waiting))
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                done.add(future.result())
                del running[future]
                if len(done) % 25 == 0 or not (waiting or running):
                    print(f'  {len(done)}/{len(modules)} modules checked', flush=True)
    return env


def audit_axioms(lean, env, proofs):
    """Fails unless every proof uses only the three standard axioms."""
    audit = BUILD / 'axioms.lean'
    audit.write_text('import PROOF.ZipProofs\n' + ''.join(f'#print axioms ZipProofs.{name}\n' for name in sorted(proofs)),
                     encoding='utf-8')
    result = subprocess.run([str(lean), str(audit)], cwd=ROOT, env=env, text=True, capture_output=True, encoding='utf-8')
    if result.returncode:
        raise SystemExit('The axiom audit does not run:\n' + result.stdout + result.stderr)
    output = result.stdout + result.stderr
    entries = re.findall(r"'ZipProofs\.(\w+)' depends on axioms: \[([^\]]*)\]", output)
    entries += [(name, '') for name in re.findall(r"'ZipProofs\.(\w+)' does not depend on any axioms", output)]
    assert len(entries) == len(proofs) and {name for name, _ in entries} == set(proofs), 'Missing axiom audit'
    for name, axioms in entries:
        # `#print axioms` marks names from private scopes with a trailing dagger
        found = {axiom.strip().rstrip('✝') for axiom in axioms.replace('\n', ' ').split(',') if axiom.strip()}
        refused = sorted(found - set(STANDARD_AXIOMS))
        assert not refused, (name, 'uses axioms besides the three standard ones', refused)


def check_trust_sentences(descriptions):
    """Each PRIMARY description must say what its proof trusts (it is what the certificate shows)."""
    for name, text in sorted(descriptions.items()):
        assert "Trust: only Lean's kernel and its three standard axioms." in text, (
            name, 'the description does not say what its proof trusts')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--jobs', type=int, default=os.cpu_count() or 2)
    options = parser.parse_args()
    lean = Path(os.environ.get('LEANZIP_LEAN', str(default_lean())))
    zipcommon = Path(os.environ.get('LEANZIP_ZIPCOMMON', str(LEAN_SOURCE / '.lake/packages/zipCommon'))).resolve()
    assert (zipcommon / 'ZipCommon/Binary.lean').is_file(), f'lean-zip-common not found at {zipcommon} (set LEANZIP_ZIPCOMMON)'
    version = subprocess.run([str(lean), '--version'], text=True, capture_output=True, check=True).stdout.strip()
    wanted = TOOLCHAIN_FILE.split(':v')[-1]
    assert f'version {wanted},' in version, f'{lean} is not Lean {wanted}: {version}'
    # The host triple is left out so that Linux, macOS and Windows write the same record.
    toolchain = re.sub(r'^(Lean \(version [^,]+), [^,]+, (commit )', r'\1, \2', version)

    modules = discover(zipcommon)
    specs, proofs, descriptions = inspect_layers(modules)
    print(f'{len(modules)} modules, {len(specs)} specifications; checking with {options.jobs} jobs', flush=True)
    env = compile_all(lean, modules, options.jobs)
    audit_axioms(lean, env, proofs)
    check_trust_sentences(descriptions)

    # What build.py needs: which modules the program is made of, and where their C code is.
    closure, pending = set(), ['LeanZipCli']
    while pending:
        name = pending.pop()
        if name not in closure:
            closure.add(name)
            pending += modules[name][2]
    (BUILD / 'program.json').write_text(json.dumps({'modules': sorted(closure)}, indent=2) + '\n', encoding='utf-8')

    def recorded_path(root, path):
        prefix = 'SRC/LEAN/' if root == LEAN_SOURCE else 'zipCommon/'
        return prefix + path.relative_to(root).as_posix()
    files = {recorded_path(root, path): path for root, path, _ in modules.values()}
    for path in sorted((LEAN_SOURCE / 'c').glob('*.c')) + [LEAN_SOURCE / 'lean-toolchain', LEAN_SOURCE / 'lakefile.lean',
                                                          LEAN_SOURCE / 'lake-manifest.json',
                                                          ROOT / 'specs.csv', ROOT / 'SRC/BUILD/check_proofs.py']:
        files[path.relative_to(ROOT).as_posix()] = path
    record = {
        'toolchain': toolchain,
        'module_count': len(modules),
        'specification_count': len(specs),
        'theorem_count': len(proofs),
        'primary_specification_count': sum(spec['kind'] == 'primary' for spec in specs.values()),
        'secondary_specification_count': sum(spec['kind'] == 'secondary' for spec in specs.values()),
        'category_counts': {category: sum(spec['category'] == category for spec in specs.values())
                            for category in CATEGORIES},
        'standard_axioms': list(STANDARD_AXIOMS),
        'layers_checked': ['Zip imports neither SPEC nor PROOF', 'SPEC imports no PROOF and states no theorem or axiom',
                           'each specification has exactly one proof theorem of the same name',
                           'each PRIMARY description equals its row in specs.csv and states what its proof trusts',
                           'every proof uses only the standard axioms'],
        'specifications': {name: {'statement': specs[name]['statement'], 'proof': proofs[name],
                                  'kind': specs[name]['kind'], 'category': specs[name]['category']}
                           for name in sorted(specs)},
        'program': {'name': 'leanzip', 'root_module': 'LeanZipCli', 'module_count': len(closure)},
        'sha256': {name: hashlib.sha256(path.read_bytes()).hexdigest() for name, path in sorted(files.items())},
    }
    with open(ROOT / 'verification.json', 'w', encoding='utf-8', newline='\n') as stream:
        stream.write(json.dumps(record, indent=2, ensure_ascii=False) + '\n')
    print(f'PASS: {len(modules)} modules, {len(specs)} specifications each with its proof; '
          'every proof uses only the standard axioms.')


if __name__ == '__main__':
    main()
