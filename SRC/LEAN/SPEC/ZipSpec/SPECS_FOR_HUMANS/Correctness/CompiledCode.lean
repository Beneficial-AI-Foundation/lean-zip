import Zip.Native.Deflate

/-!
# Compiled code

Where the compiler is told to run a different function from the one the proofs are about
(`@[implemented_by]`), the two functions are equal.
-/

namespace ZipSpec

/--PRIMARY SPEC
The two match-finding functions that the compiled compressor actually runs at levels 5 and above
(lz77ChainLazyIterPMergedH3Native and lz77ChainLazyIterPMergedNoH3Native, substituted by the
compiler through implemented_by) are equal to the two functions the proofs are about
(lz77ChainLazyIterPMergedH3 and lz77ChainLazyIterPMergedNoH3): same result for every input.
-/
def compiled_matchers_equal_proved_matchers : Prop :=
  @Zip.Native.Deflate.lz77ChainLazyIterPMergedH3Native
    = @Zip.Native.Deflate.lz77ChainLazyIterPMergedH3 ∧
  @Zip.Native.Deflate.lz77ChainLazyIterPMergedNoH3Native
    = @Zip.Native.Deflate.lz77ChainLazyIterPMergedNoH3

end ZipSpec
