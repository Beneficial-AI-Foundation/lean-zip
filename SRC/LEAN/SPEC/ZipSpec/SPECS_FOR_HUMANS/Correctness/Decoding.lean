import Zip.Native.InflateTreeFree
import Zip.Spec.Deflate

/-!
# Decoding

The library's decompressor agrees with an independent formal model of the DEFLATE standard (RFC
1951): what it accepts, and what it outputs.
-/

namespace ZipSpec

/--PRIMARY SPEC
The library's DEFLATE decompressor (Inflate.inflate), called with any size limit and any size hint,
agrees with a separate formal model of the DEFLATE standard. Whenever it succeeds, the model decodes
the same input to the same output (no conditions). It succeeds with a given output exactly when the
model decodes the input to that output, provided that output fits under its size limit; like
ordinary DEFLATE decompressors, both ignore unused data after the last block. And every input that
is exactly one valid DEFLATE stream (apart from unused padding bits in its last byte) is
decompressed successfully, to the output the model gives, provided that output fits under the size
limit. The model is a transcription of RFC 1951 into Lean, written by hand; that it matches the RFC
is checked by reading and by tests, not by a proof. Tests against zlib show the model, and so the
decompressor, also accepts some streams that zlib rejects: incomplete Huffman codes, dynamic headers
declaring 287 or 288 literal/length codes (RFC 1951 section 3.2.7 gives the range 257 to 286), and
dynamic headers declaring 31 or 32 distance codes. This list comes from those tests and is not part
of the statement.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 2 bv_decide axioms
(bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not with
the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1951 section 3.2 (the compressed block format, sections 3.2.3 to 3.2.7), which
the formal model transcribes, and section 1.4 (a compliant decompressor must accept and decompress
any conforming data set).
-/
def inflate_follows_deflate_standard : Prop :=
  (∀ (compressed : ByteArray) (maxOutputSize sizeHint : Nat) (output : ByteArray),
    Zip.Native.Inflate.inflate compressed maxOutputSize sizeHint = .ok output →
      Deflate.Spec.DecodesTo compressed output) ∧
  (∀ (compressed : ByteArray) (maxOutputSize sizeHint : Nat) (output : ByteArray),
    output.size ≤ maxOutputSize →
      (Zip.Native.Inflate.inflate compressed maxOutputSize sizeHint = .ok output ↔
        Deflate.Spec.DecodesTo compressed output)) ∧
  (∀ (compressed output : ByteArray) (maxOutputSize sizeHint : Nat),
    Deflate.Spec.IsValidStreamFor compressed output → output.size ≤ maxOutputSize →
      Zip.Native.Inflate.inflate compressed maxOutputSize sizeHint = .ok output)

end ZipSpec
