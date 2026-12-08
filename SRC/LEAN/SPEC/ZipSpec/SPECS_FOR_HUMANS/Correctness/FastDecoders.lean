import Zip.Native.Inflate
import Zip.Native.InflateBuf
import Zip.Native.InflateTreeFree

/-!
# Fast decoders

The optimised decompressors the library ships behave exactly like the simple reference decompressor
that the other proofs are about.
-/

namespace ZipSpec

/--PRIMARY SPEC
The buffer-based decompressor InflateBuf.inflate returns exactly the same result as the verified
reference decompressor for every input, size limit and size hint, including the same error messages.
-/
def inflateBuf_matches_reference : Prop :=
  ∀ (data : ByteArray) (maxOut sizeHint : Nat),
    Zip.Native.InflateBuf.inflate data maxOut sizeHint =
      Zip.Native.Inflate.inflateReference data maxOut sizeHint

end ZipSpec
