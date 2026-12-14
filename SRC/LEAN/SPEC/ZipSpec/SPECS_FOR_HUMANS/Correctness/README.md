# Correctness

## Proved here (PRIMARY specs)

| Group | Spec | In short |
|---|---|---|
| Round trip | `zlib_roundtrip` | unpacking the library's zlib output gives back the data (with the simple single-stream unpacker written for the proof) |
| Round trip | `gzip_roundtrip` | the same for gzip (single-member unpacker written for the proof) |
| Round trip | `deflate_roundtrip` | the shipped DEFLATE decompressor undoes the DEFLATE compressor |
| Decoding | `inflate_follows_deflate_standard` | the shipped decompressor accepts exactly what a formal model of RFC 1951 decodes, with the same output (size limit permitting) |
| Fast decoders | `inflateBuf_matches_reference` | the buffer-based decompressor equals the verified reference one, errors included |
| Checksums | `crc32_correct` | table-driven CRC-32 = bit-by-bit definition; CRC-32 can be computed in pieces |
| Checksums | `adler32_correct` | Adler-32 = definition; can be computed in pieces; `adler32_combine` is right |

SECONDARY specs (used by the proofs above; see `../../SECONDARY_SPECS/` and
`SRC/LEAN/SPEC/DEPENDENCIES.md`): the zlib and gzip header/trailer facts, Huffman codes being
prefix-free, and the shipped decompressor agreeing with the reference one.

## Trusted, not proved

- **`bv_decide`.** The `Zip` library uses `bv_decide` 86 times (17 files) for bit-vector lemmas; it
  checks a SAT certificate by running compiled code and records that as an auxiliary axiom
  (`…._native.bv_decide.ax_…`). Every spec above except `adler32_correct` depends on such axioms
  (`#print axioms`), so these proofs trust Lean's compiler and the `bv_decide` checker on top of
  the kernel. The audit in `SRC/packaging/check_axioms.py` (only `propext`, `Classical.choice`,
  `Quot.sound` allowed) fails for them for this reason.
- **`@[implemented_by]` in the compressor.** The compiled code runs
  `lz77ChainLazyIterPMergedH3Native` / `lz77ChainLazyIterPMergedNoH3Native` in place of the proved
  `lz77ChainLazyIterPMergedH3` / `…NoH3` matchers; no theorem says they are equal. (The other
  `implemented_by`, `distCodeWordBytesImpl`, is proved equal: `distCodeWordBytesImpl_eq_distCodeWord`.)
- **C primitives.** The `@[extern]` functions in `SRC/LEAN/c/` are trusted to behave like their
  pure-Lean reference bodies, which is what the proofs are about.

## Open obligations (wanted, not proved)

- Round trip through the **production** zlib and gzip unpackers (`ZlibDecode.decompress`,
  `GzipDecode.decompress`, which also handle multiple members, optional header fields and preset
  dictionaries); the round-trip specs use simpler single-stream unpackers written for the proofs.
- Removing the trust in `bv_decide` (kernel-checked proofs instead of the 86 `bv_decide` calls) and in the two
  `implemented_by` matchers.
