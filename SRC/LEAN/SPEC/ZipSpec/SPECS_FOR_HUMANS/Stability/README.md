# Stability

## Proved here (PRIMARY specs)

| Group | Spec | In short |
|---|---|---|
| Bounded output | `decompressed_size_bounded` | a successful decompression never returns more than the size limit it was given, for every input (DEFLATE, gzip, zlib and auto-detect decompressors; the buffer-based `InflateBuf.inflate` has the same bound in `inflateBuf_matches_reference`) |

The proof covers the code that runs: the tree-free block loop and both of its inner loops (boxed and
unboxed), stored blocks, and the gzip member loop.

## Open obligations (wanted, not proved)

- **Bounded work and memory.** The size limit bounds the *returned* data. There is no spec bounding
  the running time or the peak memory. Two things the code does about memory, tested but not
  stated as specs: the gzip unpacker takes its buffer size from the trailer only when the claimed
  size is at most 1032 times the input size (DEFLATE cannot expand more) and within the limit;
  up to 64 MiB it fills the buffer in advance, above that it only reserves the space.
  The number of gzip members is not limited separately: every member costs at least 18 input bytes
  and all members share the one size limit.
- **No crash.** Lean code can't read or write outside an array (out-of-range access either is
  ruled out by a proof or returns a default value); the twelve trusted C primitives in
  `SRC/LEAN/c/` are assumed to respect the same bounds. No spec states "never crashes".
- **Termination.** Lean only accepts these functions if they terminate (no `partial def` in the
  library), but there is no spec bounding the running time.
