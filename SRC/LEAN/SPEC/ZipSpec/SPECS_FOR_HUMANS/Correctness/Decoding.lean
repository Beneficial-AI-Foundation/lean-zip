import Zip.Native.InflateTreeFree
import Zip.Spec.Deflate

/-!
# Decoding

The library's decompressor agrees with an independent formal model of the DEFLATE standard (RFC
1951): what it accepts, and what it outputs.
-/

namespace ZipSpec

/--PRIMARY SPEC
The library's DEFLATE decompressor (Inflate.inflate) agrees with a separate formal model of the
DEFLATE standard. Whenever it succeeds, the model decodes the same input to the same output (no
conditions). It succeeds with a given output exactly when the model decodes the input to that
output, provided that output fits under its size limit; like ordinary DEFLATE decompressors, both
ignore unused data after the last block. And every input that is exactly one valid DEFLATE stream
(apart from unused padding bits in its last byte) is decompressed successfully, to the output the
model gives, provided that output fits under the size limit.
-/
def inflate_follows_deflate_standard : Prop :=
  (∀ (compressed : ByteArray) (maxOutputSize : Nat) (output : ByteArray),
    Zip.Native.Inflate.inflate compressed maxOutputSize = .ok output →
      Deflate.Spec.DecodesTo compressed output) ∧
  (∀ (compressed : ByteArray) (maxOutputSize : Nat) (output : ByteArray),
    output.size ≤ maxOutputSize →
      (Zip.Native.Inflate.inflate compressed maxOutputSize = .ok output ↔
        Deflate.Spec.DecodesTo compressed output)) ∧
  (∀ (compressed output : ByteArray) (maxOutputSize : Nat),
    Deflate.Spec.IsValidStreamFor compressed output → output.size ≤ maxOutputSize →
      Zip.Native.Inflate.inflate compressed maxOutputSize = .ok output)

end ZipSpec
