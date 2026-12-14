import Zip.Native.Inflate
import Zip.Native.InflateBuf
import Zip.Native.InflateTreeFree
import Zip.Spec.Deflate

/-!
# Fast decoders

The buffer-based decompressor returns exactly what the reference decompressor returns, and the
reference decompressor agrees with the formal model of the DEFLATE standard.
-/

namespace ZipSpec

/--PRIMARY SPEC
The buffer-based decompressor InflateBuf.inflate returns exactly the same result as the reference
decompressor Inflate.inflateReference for every input, size limit and size hint, including the same
error messages. That reference agrees with the formal model of the DEFLATE standard: whenever it
succeeds, the model decodes the same input to the same output, and it succeeds with a given output
exactly when the model decodes the input to that output, provided that output fits under the size
limit. And whatever the input, when InflateBuf.inflate succeeds its output is never larger than the
size limit it was given.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 2 bv_decide axioms
(bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not with
the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1951 section 3.2.3 (the decoding algorithm for a block) and section 1.4 (a
compliant decompressor decompresses any conforming data), both through the reference decompressor.
-/
def inflateBuf_matches_reference : Prop :=
  (∀ (data : ByteArray) (maxOut sizeHint : Nat),
    Zip.Native.InflateBuf.inflate data maxOut sizeHint =
      Zip.Native.Inflate.inflateReference data maxOut sizeHint) ∧
  (∀ (data : ByteArray) (maxOut sizeHint : Nat) (output : ByteArray),
    Zip.Native.Inflate.inflateReference data maxOut sizeHint = .ok output →
      Deflate.Spec.DecodesTo data output) ∧
  (∀ (data : ByteArray) (maxOut sizeHint : Nat) (output : ByteArray),
    output.size ≤ maxOut →
      (Zip.Native.Inflate.inflateReference data maxOut sizeHint = .ok output ↔
        Deflate.Spec.DecodesTo data output)) ∧
  (∀ (data : ByteArray) (maxOut sizeHint : Nat) (output : ByteArray),
    Zip.Native.InflateBuf.inflate data maxOut sizeHint = .ok output → output.size ≤ maxOut)

end ZipSpec
