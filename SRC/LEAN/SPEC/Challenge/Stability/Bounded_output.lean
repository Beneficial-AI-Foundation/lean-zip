import Challenge.Definitions.ZipSpec.SPECS_FOR_HUMANS.Stability.OutputBound

namespace ZipProofs

/-- Whatever the input, when one of the four decompressors below succeeds, its output is never larger than the size limit it was given: the DEFLATE decompressor Inflate.inflate (with any size hint), the gzip unpacker GzipDecode.decompress (counting all members together), the zlib unpacker ZlibDecode.decompress, and the format-detecting decompressAuto. The buffer-based raw decompressor InflateBuf.inflate is not in this list; its bound is part of the spec inflateBuf_matches_reference. Trust: only Lean's kernel and its three standard axioms. RFC reference: no RFC item sets an output limit. RFC 1951 section 3.3 requires a compliant decompressor to accept blocks of arbitrary size, which is why the caller needs a limit of its own; this spec is about that limit. -/
theorem decompressed_size_bounded : ZipSpec.decompressed_size_bounded := sorry

end ZipProofs
