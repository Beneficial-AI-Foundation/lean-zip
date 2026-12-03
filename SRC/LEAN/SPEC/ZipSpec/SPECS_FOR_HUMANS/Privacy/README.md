# Privacy

**Proved here:** nothing. This folder has no specs.

## Open obligations (wanted, not proved)

- **No data is saved or sent anywhere.** lean-zip's compress and decompress functions are pure
  (no `IO` in their types): they only return a result, they don't write files or send data. That
  follows from Lean's type system for the Lean code and is assumed for the trusted C primitives in
  `SRC/LEAN/c/`; there is no spec stating it.
