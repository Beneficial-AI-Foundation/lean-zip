import Challenge.Definitions.ZipSpec.SPECS_FOR_HUMANS.Correctness.FastDecoders

namespace ZipProofs

/-- The buffer-based decompressor InflateBuf.inflate returns exactly the same result as the reference decompressor Inflate.inflateReference for every input, size limit and size hint, including the same error messages. That reference agrees with the formal model of the DEFLATE standard: whenever it succeeds, the model decodes the same input to the same output, and it succeeds with a given output exactly when the model decodes the input to that output, provided that output fits under the size limit. And whatever the input, when InflateBuf.inflate succeeds its output is never larger than the size limit it was given. Trust: only Lean's kernel and its three standard axioms. RFC reference: RFC 1951 section 3.2.3 (the decoding algorithm for a block) and section 1.4 (a compliant decompressor decompresses any conforming data), both through the reference decompressor. -/
theorem inflateBuf_matches_reference : ZipSpec.inflateBuf_matches_reference := sorry

end ZipProofs
