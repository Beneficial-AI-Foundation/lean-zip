#!/usr/bin/env python3
"""Regenerate specs.csv from the PRIMARY SPEC descriptions in SRC/LEAN/SPEC.

    python3 SRC/BUILD/write_specs_csv.py

One row per PRIMARY specification: Folder (category), Topic (the title of its file), the
description exactly as in the Lean docstring (line breaks become spaces), and the Lean name.
Categories come in the order Security, Privacy, Stability, Correctness; files and specs in the
order of the imports in SPEC/ZipSpec.lean. check_proofs.py fails if specs.csv differs.
"""
import csv
import io
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
SPEC = ROOT / 'SRC/LEAN/SPEC'
CATEGORIES = ('Security', 'Privacy', 'Stability', 'Correctness')


def main():
    rows = [['Folder', 'Topic', 'Specification description', 'Lean name']]
    imports = re.findall(r'^import (SPEC\.ZipSpec\.SPECS_FOR_HUMANS\.\S+)', (SPEC / 'ZipSpec.lean').read_text(encoding='utf-8'), re.M)
    for category in CATEGORIES:
        rows.append([category, '', '', ''])
        for module in imports:
            if module.split('.')[3] != category:
                continue
            source = (ROOT / 'SRC/LEAN' / Path(*module.split('.')).with_suffix('.lean')).read_text(encoding='utf-8')
            topic = re.search(r'^/-!\n# (.+)$', source, re.M).group(1)
            rows.append(['', topic, '', ''])
            for description, name in re.findall(r'/--PRIMARY SPEC\n(.*?)-/\s*\ndef (\w+)', source, re.S):
                rows.append(['', '', ' '.join(description.split()), name])
    text = io.StringIO()
    csv.writer(text, lineterminator='\n').writerows(rows)
    (ROOT / 'specs.csv').write_text(text.getvalue(), encoding='utf-8', newline='\n')
    print(f'specs.csv: {sum(bool(row[3]) for row in rows[1:])} specifications')


if __name__ == '__main__':
    main()
