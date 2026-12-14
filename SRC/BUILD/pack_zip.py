#!/usr/bin/env python3
"""Pack a directory into an archive that is byte for byte the same on every run.

    python3 SRC/BUILD/pack_zip.py dist/leanzip out/leanzip-macos-arm64.zip
    python3 SRC/BUILD/pack_zip.py dist/leanzip out/leanzip-linux-x86_64.tar.gz

The directory is stored under its own name. Entries are sorted by name; every entry gets the
time SOURCE_DATE_EPOCH (UTC, required); modes are normalized to 755 (directories, and files
that are executable or end in .exe) or 644; owners are not recorded (0 in a tar). No extended
attributes, resource forks or extra fields are written. The format follows the file name:
.zip, or .tar.gz (no time or name in the gzip header).

Adapted from SRC/BUILD/pack_zip.py of LeanEdit (MIT license, Beneficial AI Foundation).
"""
import argparse
import gzip
import io
import os
from pathlib import Path
import stat
import sys
import tarfile
import time
import zipfile

ZIP_EPOCH_MIN = 315532800  # 1980-01-01, the earliest time a ZIP entry can hold


def entries(root):
    """(archive name, path) for root and everything below it, sorted by name."""
    found = [(root.name + '/', root)]
    for directory, subdirectories, files in os.walk(root):
        directory = Path(directory)
        for name in subdirectories + files:
            path = directory / name
            arcname = path.relative_to(root.parent).as_posix()
            if path.is_dir():
                arcname += '/'
            found.append((arcname, path))
    return sorted(found, key=lambda item: item[0].encode())


def mode_of(path):
    """755 for directories and programs, 644 for everything else (Windows has no mode bits)."""
    if path.is_dir():
        return 0o755
    executable = os.stat(path).st_mode & 0o111 if os.name != 'nt' else False
    return 0o755 if executable or path.suffix == '.exe' or path.name == 'leanzip' else 0o644


def pack_zip(root, archive, epoch):
    date_time = time.gmtime(max(epoch, ZIP_EPOCH_MIN))[:6]
    with zipfile.ZipFile(archive, 'w') as stream:
        for arcname, path in entries(root):
            info = zipfile.ZipInfo(arcname, date_time)
            info.create_system = 3  # Unix: external_attr carries the mode
            if path.is_dir():
                info.external_attr = ((stat.S_IFDIR | 0o755) << 16) | 0x10  # MS-DOS directory bit
                stream.writestr(info, b'', zipfile.ZIP_STORED)
            elif path.is_file() and not path.is_symlink():
                info.external_attr = (stat.S_IFREG | mode_of(path)) << 16
                stream.writestr(info, path.read_bytes(), zipfile.ZIP_DEFLATED, 9)
            else:
                sys.exit(f'Unsupported file type: {path}')


def pack_tar_gz(root, archive, epoch):
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode='w', format=tarfile.USTAR_FORMAT) as stream:
        for arcname, path in entries(root):
            info = tarfile.TarInfo(arcname.rstrip('/'))
            info.mtime, info.uid, info.gid, info.uname, info.gname = epoch, 0, 0, '', ''
            info.mode = mode_of(path)
            if path.is_dir():
                info.type = tarfile.DIRTYPE
                stream.addfile(info)
            elif path.is_file() and not path.is_symlink():
                data = path.read_bytes()
                info.size = len(data)
                stream.addfile(info, io.BytesIO(data))
            else:
                sys.exit(f'Unsupported file type: {path}')
    with open(archive, 'wb') as raw:
        with gzip.GzipFile(filename='', mode='wb', fileobj=raw, compresslevel=9, mtime=0) as stream:
            stream.write(buffer.getvalue())


def pack(source, archive):
    epoch = os.environ.get('SOURCE_DATE_EPOCH')
    if not epoch:
        sys.exit('SOURCE_DATE_EPOCH must be set.')
    root = Path(source).resolve()
    if not root.is_dir():
        sys.exit(f'{root} is not a directory.')
    archive = Path(archive)
    archive.parent.mkdir(parents=True, exist_ok=True)
    temporary = archive.with_name(archive.name + '.partial')
    if archive.name.endswith('.zip'):
        pack_zip(root, temporary, int(epoch))
    elif archive.name.endswith('.tar.gz'):
        pack_tar_gz(root, temporary, int(epoch))
    else:
        sys.exit(f'{archive.name}: expected a name ending in .zip or .tar.gz')
    temporary.replace(archive)
    print('Packed:', archive)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('source', type=Path)
    parser.add_argument('archive', type=Path)
    options = parser.parse_args()
    pack(options.source, options.archive)


if __name__ == '__main__':
    main()
