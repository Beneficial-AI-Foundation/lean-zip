import Challenge.Definitions.ZipSpec.SPECS_FOR_HUMANS.Correctness.CompiledCode

namespace ZipProofs

/-- Each of the six functions that the compiled library runs in place of a proved one is equal to the function the proofs are about, with the same result for every input. Three are substituted through implemented_by: the two match finders lz77ChainLazyIterPMergedH3Native and lz77ChainLazyIterPMergedNoH3Native equal lz77ChainLazyIterPMergedH3 and lz77ChainLazyIterPMergedNoH3, and the distance-code lookup distCodeWordBytesImpl equals distCodeWord. Three are substituted through csimp: ByteArray.pushUInt32LEImpl equals ByteArray.pushUInt32LE (append a 32-bit word), TokenArray.getImpl equals TokenArray.get (read a packed token) and UInt64.ctzFast equals UInt64.ctz (count trailing zero bits). A search of the library's source finds no other implemented_by or csimp substitution; that there are no others is not part of this statement, and nothing here stops one being added later. Trust: only Lean's kernel and its three standard axioms. RFC reference: RFC 1951 section 4 (compression algorithm details: finding duplicated strings with hash chains and lazy matching, which the RFC gives as advice and not as a requirement) and section 3.2.5 (the table of distance codes that distCodeWord looks up). The equality itself is about this library's code, not an RFC item. -/
theorem compiled_code_equals_proved_code : ZipSpec.compiled_code_equals_proved_code := sorry

end ZipProofs
