import Challenge.Definitions.ZipSpec.SPECS_FOR_HUMANS.Correctness.RoundTrip

namespace ZipProofs

/-- For any data and any compression level, the library's zlib unpacker (ZlibDecode.decompress, the one it ships) turns the zlib file that its zlib compressor (ZlibEncode.compress) makes back into exactly the original data, provided the unpacker's size limit is at least the size of the data. The same holds when the format is chosen for the caller: decompressAuto recognises the file as zlib and returns the original data. Trust: only Lean's kernel and its three standard axioms. RFC reference: RFC 1950 section 2.2 (the zlib data format) and section 2.3 (a compliant compressor must produce correct CMF, FLG and ADLER32, and a compliant decompressor must check them). -/
theorem zlib_roundtrip : ZipSpec.zlib_roundtrip := sorry

/-- For any data and any compression level, the library's gzip unpacker (GzipDecode.decompress, the one it ships) turns the gzip file that its gzip compressor (GzipEncode.compress) makes back into exactly the original data, provided the unpacker's size limit is at least the size of the data. Such a file has a single member and no optional header fields, so this spec does not cover how the unpacker handles several members or optional fields. The same holds when the format is chosen for the caller: decompressAuto recognises the file as gzip and returns the original data. Trust: only Lean's kernel and its three standard axioms. RFC reference: RFC 1952 section 2.3 (member format) and section 2.3.1.2 (what a compliant compressor must write and a compliant decompressor must check). -/
theorem gzip_roundtrip : ZipSpec.gzip_roundtrip := sorry

/-- For any data, any compression level and any size hint, the library's DEFLATE decompressor Inflate.inflate (the production decoder, which decompressAuto uses for raw input) turns the output of its DEFLATE compressor (deflateRaw) back into exactly the original data, provided the decompressor's size limit is at least the size of the data. Trust: only Lean's kernel and its three standard axioms. RFC reference: RFC 1951 section 1.1 (the format is lossless) and section 1.4 (a compliant compressor produces conforming data, and a compliant decompressor decompresses any conforming data). -/
theorem deflate_roundtrip : ZipSpec.deflate_roundtrip := sorry

end ZipProofs
