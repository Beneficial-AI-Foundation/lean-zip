#!/usr/bin/env python3
"""Fail unless the proof of every spec in specs.csv (column D) exists and uses only the standard axioms
and the bv_decide axioms the project accepts as trusted (`<lemma>._native.bv_decide.ax_<n>`: a bit-vector
fact that Lean's bv_decide checked with compiled code and a SAT certificate, not with the kernel).
Prints how many trusted axioms each proof uses. SRC/BUILD/check_proofs.py runs the same audit for every
spec, without Lake, and writes the full list to verification.json.
    python3 SRC/packaging/check_axioms.py specs.csv <ProofNamespace> <Module> [<Module> ...]
e.g. check_axioms.py specs.csv MyAppProofs PROOF.MyAppProofs
Run from the Lake project folder (it uses `lake env lean`). A name that already contains a dot
is used as written; a short name is looked up as <ProofNamespace>.<name>, the proof theorem."""
import csv, re, subprocess, sys, tempfile

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
TRUSTED = re.compile(r'\._native\.bv_decide\.ax_[0-9_]+$')
ns, modules = sys.argv[2], sys.argv[3:]
rows = list(csv.reader(open(sys.argv[1], encoding='utf-8')))[1:]
names = [r[3].strip() for r in rows if len(r) > 3 and r[3].strip()]
if not names:
    sys.exit('no Lean names in specs.csv')
full = [n if '.' in n else f'{ns}.{n}' for n in names]
src = ''.join(f'import {m}\n' for m in modules) + ''.join(f'#print axioms {n}\n' for n in full)
with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
    f.write(src)
r = subprocess.run(['lake', 'env', 'lean', f.name], capture_output=True, text=True)
out = r.stdout + r.stderr
if r.returncode != 0:
    sys.exit('lean failed (unknown name?):\n' + out)
# Each line reads "'<name>' depends on axioms: [a, b]" or "'<name>' does not depend on any axioms".
found = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
if len(found) != len(full):
    sys.exit(f'expected {len(full)} results, got {len(found)}:\n' + out)
bad = []
for name, axioms in found:
    used = {a.strip().rstrip('\u271d') for a in axioms.replace('\n', ' ').split(',') if a.strip()}
    extra = used - ALLOWED
    refused = sorted(a for a in extra if not TRUSTED.search(a))
    if refused:
        bad.append(f'{name}: {refused}')
    print(f'{name}: {len(extra)} trusted bv_decide axioms' if extra else f'{name}: standard axioms only')
if bad:
    sys.exit('axioms that are neither standard nor bv_decide (sorryAx means a sorry):\n' + '\n'.join(bad))
print(f'axioms ok: {len(full)} specs')
