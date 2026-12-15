# Rules for changes to lean-zip

The project's own conventions (build, proofs, specifications, tests, commits) are in
`.claude/CLAUDE.md`. On top of them, the repository follows the VeriApps layout:

- Layout: SRC/LEAN is the Lake project. The code is the `Zip` library (`SRC/LEAN/Zip`, module and
  namespace names unchanged so that downstream `import Zip...` keeps working; it carries its own
  reference models and internal lemmas). SPEC (`SRC/LEAN/SPEC`, namespace `ZipSpec`) states the
  guarantees and imports only `Zip` (and Lean/Std/zipCommon); PROOF (`SRC/LEAN/PROOF`, namespace
  `ZipProofs`) proves them. `Zip` imports neither SPEC nor PROOF.
- Every guarantee is `def <name> : Prop` in SPEC with a `/--PRIMARY SPEC` or `/--SECONDARY SPEC`
  English description, and exactly one `theorem <name> : ZipSpec.<name>` in PROOF.
- PRIMARY = a root of the spec dependency graph (no other spec's proof uses it; isolated specs too):
  SRC/LEAN/SPEC/ZipSpec/SPECS_FOR_HUMANS/<Security|Privacy|Stability|Correctness>/<Group>.lean.
  SECONDARY = used by another spec's proof: SRC/LEAN/SPEC/ZipSpec/SECONDARY_SPECS/<Group>.lean.
  Regenerate the graph (SRC/TOOLS/SpecGraph.lean) after changing proofs, and reclassify.
- Each category folder has a README saying what is proved and what is not (open obligations).
- specs.csv at the repository root lists every PRIMARY spec (Folder, Topic, plain-language
  description, Lean name), ordered Security, Privacy, Stability, Correctness. The docstrings and
  specs.csv say the same thing. Regenerate it whenever specs change.
- SRC/LEAN/SPEC/Challenge.lean and SRC/LEAN/SPEC/Challenge/ restate every PRIMARY spec as
  `theorem ZipProofs.<name> : ZipSpec.<name> := sorry` for VeriLib's certificate, which checks
  that PROOF proves exactly these statements. These are the only `sorry`s allowed. The files are
  generated (SRC/TOOLS/make_challenge.py); no Lake library builds them and nothing imports them.
  Regenerate them whenever specs.csv or a SPECS_FOR_HUMANS file changes.
- Keep every other Lake project out of SRC/LEAN (the certificate refuses a second lakefile
  there); that is why the conformance package is in SRC/conformance.
- Never weaken a statement to make it provable; never describe a guarantee as proved without a
  checked proof; no sorry/admit outside SPEC/Challenge. Axioms: only propext, Classical.choice and Quot.sound. So no
  `native_decide`, no `bv_decide` (it records an axiom for a result checked by compiled code,
  which VeriLib's Challenge certificate refuses) and no hand-written `axiom`. Bit-vector facts:
  compare the bits (`UInt32.eq_of_bits` and its siblings in Zip/Native/Wide.lean) or go through
  `toNat` and `omega`. Every PRIMARY description says so in a sentence starting "Trust:" (this is
  what the certificate shows). `SRC/BUILD/check_proofs.py` fails on any other axiom.
- Each PRIMARY description ends with "RFC reference:", naming the item of RFC 1950, 1951 or
  1952 it relates to (or saying that no RFC item states it).
- veriapps-build.toml builds offline from pinned inputs only (name, version, file, sha256); no
  URLs. It builds the command-line program `leanzip` (SRC/LEAN/LeanZipCli.lean) for Linux,
  macOS (Apple silicon) and Windows with the scripts in SRC/BUILD; every platform must be
  reproducible (two runs, same bytes). The pinned hashes are repeated in
  SRC/BUILD/release_macos.sh and SRC/BUILD/release_windows.ps1: keep the three in sync.
- verification.json (repository root) is the committed record of the proof check. Every release
  build regenerates it and fails if it differs, so regenerate and commit it whenever a Lean
  file, SRC/LEAN/c, specs.csv or check_proofs.py changes.
- Binaries are published only by VeriLib from a `v*` tag (.github/workflows/verilib-release.yml).
  No GitHub Releases. The only committed build output is the Apple silicon Mac ZIP in `RELEASES/`.

Commands (from `SRC/LEAN`):

    lake build                                                     # code, specs, proofs, tests
    lake test
    python3 ../packaging/check_axioms.py ../../specs.csv ZipProofs PROOF.ZipProofs
    python3 ../BUILD/write_specs_csv.py                            # specs.csv from the docstrings
    python3 ../TOOLS/make_challenge.py                             # SPEC/Challenge from specs.csv and SPEC
    python3 ../BUILD/check_proofs.py                               # all proofs, layers, axioms -> verification.json
    SOURCE_DATE_EPOCH=$(git log -1 --format=%ct) python3 ../BUILD/build.py \
        --toolchain ~/.elan/toolchains/<toolchain> --out /tmp/leanzip-linux-x86_64.tar.gz
    lake env lean --run ../TOOLS/SpecGraph.lean json > SPEC/dependencies.json
    lake env lean --run ../TOOLS/SpecGraph.lean md   > SPEC/DEPENDENCIES.md
