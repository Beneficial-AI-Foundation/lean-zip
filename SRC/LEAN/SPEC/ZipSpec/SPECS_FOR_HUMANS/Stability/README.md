# Stability

**Proved here:** nothing yet. This folder has no specs.

## Open obligations (wanted, not proved)

- **Bounded output (zip-bomb guard).** Every decompressor takes a `maxOutputSize` limit. There is
  no top-level theorem that a successful result is never larger than that limit, or that the
  decompressor stops with an error as soon as it would exceed it; the round-trip and decoding specs
  only use the limit as a hypothesis.
- **No crash.** Lean code can't read or write outside an array (out-of-range access either is
  ruled out by a proof or returns a default value); the four trusted C primitives in
  `SRC/LEAN/c/` are assumed to respect the same bounds. No spec states "never crashes".
- **Termination.** Lean only accepts these functions if they terminate (no `partial def` in the
  library), but there is no spec bounding the running time or the memory used.
