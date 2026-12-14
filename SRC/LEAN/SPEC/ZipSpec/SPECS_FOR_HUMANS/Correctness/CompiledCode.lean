import Zip.Native.Deflate

/-!
# Compiled code

The library tells the compiler in three places to run a different function from the one the proofs
are about (`@[implemented_by]`). For each of the three, the two functions are equal. This does not
cover the twelve C primitives (`@[extern]`), which are trusted to match their Lean bodies.
-/

namespace ZipSpec

/--PRIMARY SPEC
Each of the three functions that the compiled compressor runs in place of a proved one (substituted
by the compiler through implemented_by) is equal to the function the proofs are about, with the same
result for every input: the two match finders lz77ChainLazyIterPMergedH3Native and
lz77ChainLazyIterPMergedNoH3Native equal lz77ChainLazyIterPMergedH3 and
lz77ChainLazyIterPMergedNoH3, and the distance-code lookup distCodeWordBytesImpl equals
distCodeWord. These are all the implemented_by substitutions in the library.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 1 bv_decide axiom
(bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not with
the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1951 section 4 (compression algorithm details: finding duplicated strings with
hash chains and lazy matching, which the RFC gives as advice and not as a requirement) and section
3.2.5 (the table of distance codes that distCodeWord looks up). The equality itself is about this
library's code, not an RFC item.
-/
def compiled_code_equals_proved_code : Prop :=
  @Zip.Native.Deflate.lz77ChainLazyIterPMergedH3Native
    = @Zip.Native.Deflate.lz77ChainLazyIterPMergedH3 ∧
  @Zip.Native.Deflate.lz77ChainLazyIterPMergedNoH3Native
    = @Zip.Native.Deflate.lz77ChainLazyIterPMergedNoH3 ∧
  @Zip.Native.Deflate.distCodeWordBytesImpl = @Zip.Native.Deflate.distCodeWord

end ZipSpec
