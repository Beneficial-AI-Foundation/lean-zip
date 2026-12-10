# Stability

## Proved here (PRIMARY specs)

| Group | Spec | In short |
|---|---|---|
| Bounded output | `decompressed_size_bounded` | a successful decompression never returns more than the size limit it was given, for every input (DEFLATE, gzip, zlib and auto-detect decompressors) |

The proof covers the code that runs: the tree-free block loop and both of its inner loops (boxed and
unboxed), stored blocks, and the gzip member loop. It needs no `bv_decide` axioms.

## Open obligations (wanted, not proved)

- **Bounded work and memory.** The size limit bounds the *returned* data. There is no spec bounding
  the running time or the peak memory. Two things the code does about memory, tested but not
  stated as specs: the gzip unpacker presizes its buffer from the trailer only when the claimed
  size is at most 64 MiB, at most 1032 times the input size (DEFLATE cannot expand more) and within
  the limit; and it decodes at most 1000 members per call.
- **No crash.** Lean code can't read or write outside an array (out-of-range access either is
  ruled out by a proof or returns a default value); the four trusted C primitives in
  `SRC/LEAN/c/` are assumed to respect the same bounds. No spec states "never crashes".
- **Termination.** Lean only accepts these functions if they terminate (no `partial def` in the
  library), but there is no spec bounding the running time.
