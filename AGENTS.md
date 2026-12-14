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
- Never weaken a statement to make it provable; never describe a guarantee as proved without a
  checked proof; no sorry/admit; only the axioms propext, Classical.choice, Quot.sound.
- veriapps-build.toml builds offline from pinned [[source]] files only; no URLs, no downloads.

Commands (from `SRC/LEAN`):

    lake build                                                     # code, specs, proofs, tests
    lake test
    python3 ../packaging/check_axioms.py ../../specs.csv ZipProofs PROOF.ZipProofs
    lake env lean --run ../TOOLS/SpecGraph.lean json > SPEC/dependencies.json
    lake env lean --run ../TOOLS/SpecGraph.lean md   > SPEC/DEPENDENCIES.md
