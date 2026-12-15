import Challenge.Definitions.ZipSpec.SPECS_FOR_HUMANS.Correctness.CompressedOutput

namespace ZipProofs

/-- For any data and any compression level, the output of the library's DEFLATE compressor (deflateRaw) is exactly one valid DEFLATE stream for that data according to the formal model of the DEFLATE standard: the model decodes it to the data, and nothing follows the final block except the unused padding bits of the last byte. Trust: only Lean's kernel and its three standard axioms. RFC reference: RFC 1951 section 1.4 (a compliant compressor must produce data that conforms to the specification) and section 3.2.3 (BFINAL marks the last block of the data set). -/
theorem deflate_output_is_one_valid_stream : ZipSpec.deflate_output_is_one_valid_stream := sorry

/-- Every gzip file the library writes consists of exactly three parts and nothing else: the ten header bytes 1F 8B 08 00 00 00 00 00 XFL FF (signature, DEFLATE method, no optional fields, no timestamp, a compression-level hint XFL that is 00 at level 0, 04 at levels 1 to 4 and 02 at level 5 and above, unknown operating system); the output of the DEFLATE compressor; and eight trailer bytes holding the CRC-32 of the original data and then its length in bytes (the remainder after dividing by 2^32), each least significant byte first. Trust: only Lean's kernel and its three standard axioms. RFC reference: RFC 1952 section 2.2 (nothing before, between or after members), section 2.3 (member layout: ID1, ID2, CM, FLG, MTIME, XFL, OS, compressed blocks, CRC32, ISIZE), section 2.3.1 (the meaning of each field) and section 2.3.1.2 (what a compliant compressor must set). -/
theorem gzip_output_layout : ZipSpec.gzip_output_layout := sorry

/-- Every zlib file the library writes consists of exactly three parts and nothing else: the two header bytes 78 FLG (DEFLATE with a 32 KiB window), where FLG makes the header pass the zlib check (the two bytes read as one number are divisible by 31) and says there is no preset dictionary; the output of the DEFLATE compressor; and four trailer bytes holding the Adler-32 of the original data, most significant byte first. Trust: only Lean's kernel and its three standard axioms. RFC reference: RFC 1950 section 2.2 (CMF, FLG with its FCHECK and FDICT bits, compressed data, then ADLER32 most significant byte first) and section 2.3 (a compliant compressor must produce correct CMF, FLG and ADLER32). -/
theorem zlib_output_layout : ZipSpec.zlib_output_layout := sorry

end ZipProofs
