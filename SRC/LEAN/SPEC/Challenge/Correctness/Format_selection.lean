import Challenge.Definitions.ZipSpec.SPECS_FOR_HUMANS.Correctness.FormatSelection

namespace ZipProofs

/-- compressAuto with format gzip, zlib or raw DEFLATE is exactly GzipEncode.compress, ZlibEncode.compress or deflateRaw at the same level. decompressAuto, with the same size limit, is GzipDecode.decompress on input starting with the bytes 1F 8B, ZlibDecode.decompress on other input of at least two bytes whose first byte has compression method 8 and whose first two bytes pass the zlib header check (read as one number they are divisible by 31), and Inflate.inflate on everything else. Trust: only Lean's kernel and its three standard axioms. RFC reference: RFC 1952 section 2.3.1 (ID1 = 1F and ID2 = 8B identify a gzip member) and RFC 1950 section 2.2 (compression method 8 in the CMF byte, and the FCHECK rule that CMF and FLG read as one number are a multiple of 31). Choosing a format from the first bytes is the library's own behaviour, not an RFC item. -/
theorem auto_format_dispatch : ZipSpec.auto_format_dispatch := sorry

end ZipProofs
