# Correctness

## Proved here (PRIMARY specs)

| Group | Spec | In short |
|---|---|---|
| Round trip | `zlib_roundtrip` | the shipped zlib unpacker undoes the zlib compressor, also through format auto-detection |
| Round trip | `gzip_roundtrip` | the shipped gzip unpacker undoes the gzip compressor, on the one-member files without optional fields that the compressor writes, also through format auto-detection |
| Round trip | `deflate_roundtrip` | the shipped DEFLATE decompressor undoes the DEFLATE compressor, for every size hint |
| Decoding | `inflate_follows_deflate_standard` | the shipped decompressor accepts exactly what a formal model of RFC 1951 decodes, with the same output (size limit permitting) |
| Fast decoders | `inflateBuf_matches_reference` | the buffer-based decompressor equals the reference one, errors included; the reference agrees with the formal model; its output respects the size limit |
| Format selection | `auto_format_dispatch` | `compressAuto` / `decompressAuto` are exactly the per-format functions, chosen by format or by the first two bytes |
| Compressed output | `deflate_output_is_one_valid_stream` | the compressor's output is exactly one valid DEFLATE stream for the data, with nothing after it |
| Unpacking any file | `zlib_unpack_exact` | exactly when the zlib unpacker succeeds on any input, and with what; a wrong Adler-32 is rejected |
| Unpacking any file | `gzip_unpack_exact` | exactly when the gzip unpacker decodes a member, and for a single-member file exactly when it succeeds; a wrong CRC-32 or length is rejected |
| Compressed output | `gzip_output_layout` | a gzip file is exactly header (with the XFL byte given per level), DEFLATE stream, CRC-32 and length |
| Compressed output | `zlib_output_layout` | a zlib file is exactly a valid 2-byte header, DEFLATE stream, Adler-32 |
| Compiled code | `compiled_code_equals_proved_code` | all six compiler substitutions (three `implemented_by`: two match finders and the distance-code lookup; three `csimp`: 32-bit append, packed-token read, count trailing zeros) equal the functions the proofs are about |
| Checksums | `crc32_correct` | every gzip file ends with the standard CRC-32 of the data (definition and published check value); table-driven = bit-by-bit; can be computed in pieces |
| Checksums | `adler32_correct` | every zlib file ends with the standard Adler-32 of the data (definition and two published values, one past the modulus); can be computed in pieces; `adler32_combine` is right |

SECONDARY specs (used by the proofs above; see `../../SECONDARY_SPECS/` and
`SRC/LEAN/SPEC/DEPENDENCIES.md`): the zlib and gzip header/trailer facts, Huffman codes being
prefix-free, and the shipped decompressor agreeing with the reference one.

## Trusted, not proved

- **`bv_decide`.** The `Zip` library uses `bv_decide` 78 times (17 files) for bit-vector lemmas, and its
  dependency lean-zip-common 8 times; it
  checks a SAT certificate by running compiled code and records that as an auxiliary axiom
  (`…._native.bv_decide.ax_…`). Most specs above depend on such axioms (for `auto_format_dispatch`,
  `compiled_code_equals_proved_code` and `adler32_correct` only a few, which come in through
  the definitions of the functions they mention); in the whole certificate only
  `zlib_unpack_exact` and `decompressed_size_bounded` (Stability) are free of them
  (`#print axioms`), so these proofs trust Lean's compiler and the `bv_decide` checker on top of
  the kernel. **The project accepts these axioms as trusted.** They are shown, not hidden: each
  spec's description (and so the certificate) says how many its proof relies on, and
  `verification.json` at the repository root lists every one (162 distinct axioms in all). The
  audits (`SRC/BUILD/check_proofs.py`, `SRC/packaging/check_axioms.py`) allow the three standard
  axioms and `bv_decide` axioms and fail on anything else, such as `sorryAx`, `native_decide`
  or a hand-written axiom.
- **`@[implemented_by]` and `@[csimp]`.** The compiled code runs
  `lz77ChainLazyIterPMergedH3Native` / `lz77ChainLazyIterPMergedNoH3Native` in place of
  `lz77ChainLazyIterPMergedH3` / `…NoH3`, and `distCodeWordBytesImpl` in place of `distCodeWord`. All three are proved equal
  (`compiled_code_equals_proved_code`). The two match finders run at level 7 only (and not on
  inputs that level 7 routes to its large-input matcher). What stays trusted is the mechanism: Lean does not
  check that an `implemented_by` target equals the original, so a new one needs a new proof.
  The three `@[csimp]` rewrites (`ByteArray.pushUInt32LE`, `TokenArray.get`, `UInt64.ctz`) carry
  their equality proof by construction; the same spec restates them.
- **C primitives.** The twelve `@[extern]` functions (four files in `SRC/LEAN/c/`) are trusted to behave like their
  pure-Lean reference bodies, which is what the proofs are about. The dependency lean-zip-common
  has a C file of its own (three file-handle functions); the codec does not call it and the
  release build does not compile it, but programs built with Lake link it.

## What the specs do not say

- **The DEFLATE model is more permissive than zlib.** `inflate_follows_deflate_standard` ties the
  decompressor to the formal model in `Zip/Spec/Deflate.lean`, and the model accepts some streams
  zlib rejects: Huffman code sets that are incomplete (lengths summing to less than a full tree),
  headers declaring 287–288 literal/length codes (outside the range 257–286 that RFC 1951
  section 3.2.7 gives), and headers declaring 31–32 distance codes. In a 40,000-stream
  mutation run against zlib 1.3 the library accepted 38 streams zlib rejected, none the other way,
  and the outputs never differed when both accepted. The choice is recorded here so that "follows the standard" is not read as "accepts exactly what zlib
  accepts".
- **Error messages.** The decoding specs constrain *whether* the shipped decompressor fails, not
  the text of the error: it and the reference decompressor can report different messages for the
  same bad input (only `inflateBuf_matches_reference` is error-for-error).
- **Compression ratio.** Nothing says the output is small; a compressor that only ever wrote stored
  blocks would satisfy every spec here.
- **Decoder input policy for gzip** (tested in `ZipTest/Containers.lean`, not specs): reserved
  header flag bits are rejected; a header CRC, when present, is verified; after at least one
  member, bytes that do not start with the gzip signature are ignored, however many; bytes that do
  must form a complete valid member; any number of members is decoded, all of them together
  under the one size limit. The zlib unpacker ignores bytes after the Adler-32.
- **Unpacking files from other tools.** `zlib_unpack_exact` and `gzip_unpack_exact` say exactly
  when the unpackers succeed on any input, in terms of `Inflate.inflateRaw` (the DEFLATE decoder
  started at a byte offset). Two gaps remain. No spec ties `inflateRaw` at an offset to the formal
  model (`inflate_follows_deflate_standard` is about `Inflate.inflate`, which starts at offset 0).
  And a gzip file with several members is described member by member only, not as a whole.
- **Raw DEFLATE through auto-detection.** `decompressAuto` undoes `compressAuto` for gzip and zlib
  (in the round-trip specs). For raw DEFLATE no spec says so: a raw stream has no signature, and
  the proof would need the first byte of `deflateRaw`'s output on each of its code paths.
- **Output size.** Nothing bounds the compressed size (for example by the size of a stored
  encoding).

## Open obligations (wanted, not proved)

- Removing the trust in `bv_decide` (kernel-checked proofs instead of the 78 `bv_decide` calls);
  until then the axioms are accepted as trusted and listed.
- Round trip for multi-member gzip input and for headers with optional fields (the round-trip spec
  covers what the library's own compressor writes: one member, no optional fields).
- A proof that the trusted C primitives match their Lean reference bodies.
- `Inflate.inflateRaw` at any offset tied to the formal model, and multi-member gzip files as a
  whole (the per-member and single-member cases are proved in `gzip_unpack_exact`).
- Round trip of raw DEFLATE through `decompressAuto`.
- A stricter DEFLATE model (complete Huffman codes, at most 286 literal/length codes) and a proof
  that the compressor's output satisfies it.
- A bound on the compressed size.

## RFC references

Each spec's description ends with the RFC item it relates to (RFC 1950 zlib, RFC 1951 DEFLATE,
RFC 1952 gzip); the same text is in `specs.csv`. Some specs are about the library's own behaviour
and have no RFC item that states them (`decompressed_size_bounded`, `auto_format_dispatch`,
`compiled_code_equals_proved_code`, the `adler32_combine` part of `adler32_correct`); their
descriptions say so and name the nearest item.
