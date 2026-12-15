import Zip.Native.Deflate
import Zip.Native.TokenArray
import Zip.Native.Wide

/-!
# Compiled code

The library tells the compiler in six places to run a different function from the one the proofs
are about: three with `@[implemented_by]` and three with `@[csimp]`. For each of the six, the two
functions are equal. This does not cover the twelve C primitives (`@[extern]`), which are trusted to
match their Lean bodies.
-/

namespace ZipSpec

/--PRIMARY SPEC
Each of the six functions that the compiled library runs in place of a proved one is equal to the
function the proofs are about, with the same result for every input. Three are substituted through
implemented_by: the two match finders lz77ChainLazyIterPMergedH3Native and
lz77ChainLazyIterPMergedNoH3Native equal lz77ChainLazyIterPMergedH3 and
lz77ChainLazyIterPMergedNoH3, and the distance-code lookup distCodeWordBytesImpl equals
distCodeWord. Three are substituted through csimp: ByteArray.pushUInt32LEImpl equals
ByteArray.pushUInt32LE (append a 32-bit word), TokenArray.getImpl equals TokenArray.get (read a
packed token) and UInt64.ctzFast equals UInt64.ctz (count trailing zero bits). A search of the
library's source finds no other implemented_by or csimp substitution; that there are no others is
not part of this statement, and nothing here stops one being added later.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 5 bv_decide axioms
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
  @Zip.Native.Deflate.distCodeWordBytesImpl = @Zip.Native.Deflate.distCodeWord ∧
  @ByteArray.pushUInt32LE = @ByteArray.pushUInt32LEImpl ∧
  @TokenArray.get = @TokenArray.getImpl ∧
  UInt64.ctz = UInt64.ctzFast

end ZipSpec
