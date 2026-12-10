# Correctness

## Proved here (PRIMARY specs)

| Group | Spec | In short |
|---|---|---|
| Round trip | `zlib_roundtrip` | the shipped zlib unpacker undoes the zlib compressor |
| Round trip | `gzip_roundtrip` | the shipped gzip unpacker (member loop, optional fields, fast path) undoes the gzip compressor |
| Round trip | `deflate_roundtrip` | the shipped DEFLATE decompressor undoes the DEFLATE compressor |
| Decoding | `inflate_follows_deflate_standard` | the shipped decompressor accepts exactly what a formal model of RFC 1951 decodes, with the same output (size limit permitting) |
| Fast decoders | `inflateBuf_matches_reference` | the buffer-based decompressor equals the verified reference one, errors included |
| Compressed output | `deflate_output_is_one_valid_stream` | the compressor's output is exactly one valid DEFLATE stream for the data, with nothing after it |
| Compressed output | `gzip_output_layout` | a gzip file is exactly header, DEFLATE stream, CRC-32 and length |
| Compressed output | `zlib_output_layout` | a zlib file is exactly a valid 2-byte header, DEFLATE stream, Adler-32 |
| Compiled code | `compiled_matchers_equal_proved_matchers` | the two `implemented_by` match finders equal the functions the proofs are about |
| Checksums | `crc32_correct` | the gzip CRC-32 is the standard one (definition and published check value); table-driven = bit-by-bit; can be computed in pieces |
| Checksums | `adler32_correct` | the zlib Adler-32 is the standard one (definition and published value); can be computed in pieces; `adler32_combine` is right |

SECONDARY specs (used by the proofs above; see `../../SECONDARY_SPECS/` and
`SRC/LEAN/SPEC/DEPENDENCIES.md`): the zlib and gzip header/trailer facts, Huffman codes being
prefix-free, and the shipped decompressor agreeing with the reference one.

## Trusted, not proved

- **`bv_decide`.** The `Zip` library uses `bv_decide` 86 times (17 files) for bit-vector lemmas; it
  checks a SAT certificate by running compiled code and records that as an auxiliary axiom
  (`…._native.bv_decide.ax_…`). Every spec above except `adler32_correct` and `compiled_matchers_equal_proved_matchers` depends on such axioms
  (`#print axioms`), so these proofs trust Lean's compiler and the `bv_decide` checker on top of
  the kernel. The audit in `SRC/packaging/check_axioms.py` (only `propext`, `Classical.choice`,
  `Quot.sound` allowed) fails for them for this reason.
- **`@[implemented_by]` in the compressor.** The compiled code runs
  `lz77ChainLazyIterPMergedH3Native` / `lz77ChainLazyIterPMergedNoH3Native` in place of
  `lz77ChainLazyIterPMergedH3` / `…NoH3`. They are now proved equal
  (`compiled_matchers_equal_proved_matchers`; the third `implemented_by`, `distCodeWordBytesImpl`, by
  `distCodeWordBytesImpl_eq_distCodeWord`). What stays trusted is the mechanism: Lean does not
  check that an `implemented_by` target equals the original, so a new one needs a new proof.
- **C primitives.** The `@[extern]` functions in `SRC/LEAN/c/` are trusted to behave like their
  pure-Lean reference bodies, which is what the proofs are about.

## What the specs do not say

- **The DEFLATE model is more permissive than zlib.** `inflate_follows_deflate_standard` ties the
  decompressor to the formal model in `Zip/Spec/Deflate.lean`, and the model accepts some streams
  zlib rejects: Huffman code sets that are incomplete (lengths summing to less than a full tree),
  and headers declaring 287–288 literal/length or 31–32 distance codes. In a 40,000-stream
  mutation run against zlib 1.3 the library accepted 38 streams zlib rejected, none the other way,
  and the outputs never differed when both accepted. RFC 1951 does not clearly forbid these; the
  choice is recorded here so that "follows the standard" is not read as "accepts exactly what zlib
  accepts".
- **Error messages.** The decoding specs constrain *whether* the shipped decompressor fails, not
  the text of the error: it and the reference decompressor can report different messages for the
  same bad input (only `inflateBuf_matches_reference` is error-for-error).
- **Compression ratio.** Nothing says the output is small; a compressor that only ever wrote stored
  blocks would satisfy every spec here.
- **Decoder input policy for gzip** (tested in `ZipTest/Containers.lean`, not specs): reserved
  header flag bits are rejected; a header CRC, when present, is verified; after at least one
  member, bytes that do not start with the gzip signature are ignored, however many; bytes that do
  must form a complete valid member; at most 1000 members are decoded.

## Open obligations (wanted, not proved)

- Removing the trust in `bv_decide` (kernel-checked proofs instead of the 86 `bv_decide` calls).
- Round trip for multi-member gzip input and for headers with optional fields (the round-trip spec
  covers what the library's own compressor writes: one member, no optional fields).
- A proof that the trusted C primitives match their Lean reference bodies.
