# Security

**Proved here:** nothing yet. This folder has no specs.

What the existing proofs already say about untrusted input is in `../Correctness/`: whatever the
decompressor accepts, the formal model of the DEFLATE standard decodes the same way. The size
limit against decompression bombs is proved in `../Stability/` (`decompressed_size_bounded`).

## Open obligations (wanted, not proved)

- **No network or outside access.** lean-zip is a library of pure functions (no `IO` in their
  types), so it cannot open connections or files by itself. That is enforced by Lean's type system,
  not stated as a spec here; the trusted C primitives below are assumed to have no side effects.
- **Untrusted input can't make the decompressor misbehave.** Not proved as a spec. The four C
  stopgap primitives in `SRC/LEAN/c/` (`@[extern]`) are trusted to match their pure-Lean reference
  bodies; the proofs are about the reference bodies. The match is checked at run time by the
  conformance sweeps, not proved.
