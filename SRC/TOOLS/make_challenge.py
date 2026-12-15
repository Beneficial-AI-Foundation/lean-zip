#!/usr/bin/env python3
"""Regenerate the VeriApps Challenge from specs.csv and the PRIMARY specification files.

    python3 SRC/TOOLS/make_challenge.py          (from anywhere; run write_specs_csv.py first)

Writes SRC/LEAN/SPEC/Challenge.lean and SRC/LEAN/SPEC/Challenge/: every PRIMARY specification as
`theorem ZipProofs.<name> : ZipSpec.<name> := sorry`, one topic file per topic of specs.csv, with
the specs.csv text as its docstring, and unchanged copies of the SPECS_FOR_HUMANS files in
Challenge/Definitions/. VeriLib's certificate checks that the proofs in PROOF prove exactly
these statements. Nothing here is written by hand, so change the specifications, not these
files. No Lake library contains them and no proof imports them."""
import csv
from pathlib import Path
import re
import shutil

ROOT = Path(__file__).resolve().parents[2]
SPEC = ROOT / 'SRC/LEAN/SPEC'
HUMANS = Path('ZipSpec/SPECS_FOR_HUMANS')
OUT = SPEC / 'Challenge'


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding='utf-8', newline='\n')


def main():
    # Which specification file defines each PRIMARY specification.
    home = {}
    for path in sorted((SPEC / HUMANS).rglob('*.lean')):
        text = path.read_text(encoding='utf-8')
        for name in re.findall(r'/--PRIMARY SPEC\n(?:(?!-/).)*-/\s*\ndef (\w+) : Prop', text, re.S):
            home[name] = path.relative_to(SPEC)

    category, topic, topics = '', '', {}
    with (ROOT / 'specs.csv').open(encoding='utf-8', newline='') as stream:
        for folder, heading, text, name in list(csv.reader(stream))[1:]:
            category, topic = folder or category, heading or topic
            if name:
                topics.setdefault((category, topic), []).append((text, name))
    claimed = sorted(name for claims in topics.values() for _, name in claims)
    assert sorted(home) == claimed, 'specs.csv is out of date'

    shutil.rmtree(OUT, ignore_errors=True)
    modules = []
    for (category, topic), claims in topics.items():
        files = {home[name] for _, name in claims}
        assert len(files) == 1, (topic, files)
        source = files.pop()
        write(OUT / 'Definitions' / source, (SPEC / source).read_text(encoding='utf-8'))
        stem = topic.replace(' ', '_')
        modules.append(f'Challenge.{category}.{stem}')
        body = ''.join(f'/-- {text} -/\ntheorem {name} : ZipSpec.{name} := sorry\n\n' for text, name in claims)
        write(OUT / category / f'{stem}.lean',
              f"import Challenge.Definitions.{'.'.join(source.with_suffix('').parts)}\n\n"
              f'namespace ZipProofs\n\n{body}end ZipProofs\n')
    write(SPEC / 'Challenge.lean', ''.join(f'import {module}\n' for module in modules))


if __name__ == '__main__':
    main()
