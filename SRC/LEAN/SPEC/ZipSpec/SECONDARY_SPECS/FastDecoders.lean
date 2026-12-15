import Zip.Native.Inflate
import Zip.Native.InflateBuf
import Zip.Native.InflateTreeFree

/-!
# Fast decoders (secondary)

The optimised decompressors the library ships behave exactly like the simple reference decompressor
that the other proofs are about. These are SECONDARY specs: other specs' proofs use them (see
`SRC/LEAN/SPEC/DEPENDENCIES.md`).
-/

namespace ZipSpec

/--SECONDARY SPEC
The fast DEFLATE decompressor the library ships (Inflate.inflate) succeeds on exactly the same
inputs as the simple, verified reference decompressor (Inflate.inflateReference), with the same
output. Both are called here without a size hint; error messages are not compared.
-/
def inflate_matches_reference : Prop :=
  ∀ (data : ByteArray) (maxOut : Nat) (out : ByteArray),
    Zip.Native.Inflate.inflate data maxOut = .ok out ↔
      Zip.Native.Inflate.inflateReference data maxOut = .ok out

end ZipSpec
