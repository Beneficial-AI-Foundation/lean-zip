import Zip.Spec.InflateBufCorrect
import Zip.Spec.InflateTreeFreeCorrect
import Zip.Spec.InflateOutputBound
import Zip.Spec.InflateProductionCorrect
import Zip.Spec.DeflateRoundtripProduction

/-!
# Decoder guarantees for every size hint, and for `InflateBuf.inflate`

The headline decoder theorems were stated at the default `sizeHint = 0`. The hint is
inert (`inflate_sizeHint_eq`, by `rfl`), but a statement that pins it says nothing
about calls that pass one. The first section restates them for every hint.

`InflateBuf.inflate_eq` says the buffer-based decoder equals the reference decoder
`Inflate.inflateReference`. On its own that equality says nothing about what either
returns. This file states the two facts that give it content, for every size hint:
the reference decoder agrees with the DEFLATE model, and a successful
`InflateBuf.inflate` respects its size limit.
-/

namespace Zip.Native

/-! ## The production decoder, for every size hint -/

theorem Inflate.decodesTo_of_inflate_ok (compressed : ByteArray) (maxOutputSize sizeHint : Nat)
    (output : ByteArray)
    (h : Inflate.inflate compressed maxOutputSize sizeHint = .ok output) :
    Deflate.Spec.DecodesTo compressed output :=
  Inflate.decodesTo_of_inflate_eq_ok compressed maxOutputSize output
    (Inflate.inflate_sizeHint_eq compressed maxOutputSize sizeHint ▸ h)

theorem Inflate.inflate_ok_iff_decodesTo_hint (compressed : ByteArray)
    (maxOutputSize sizeHint : Nat) (output : ByteArray) (hsize : output.size ≤ maxOutputSize) :
    Inflate.inflate compressed maxOutputSize sizeHint = .ok output ↔
      Deflate.Spec.DecodesTo compressed output := by
  rw [Inflate.inflate_sizeHint_eq]
  exact Inflate.inflate_ok_iff_decodesTo compressed maxOutputSize output hsize

theorem Inflate.inflate_of_isValidStreamFor_hint (compressed output : ByteArray)
    (maxOutputSize sizeHint : Nat) (hvalid : Deflate.Spec.IsValidStreamFor compressed output)
    (hsize : output.size ≤ maxOutputSize) :
    Inflate.inflate compressed maxOutputSize sizeHint = .ok output := by
  rw [Inflate.inflate_sizeHint_eq]
  exact Inflate.inflate_of_isValidStreamFor compressed output maxOutputSize hvalid hsize

/-- DEFLATE round trip through the production decoder, for every size hint. -/
theorem Deflate.inflate_deflateRaw_hint (data : ByteArray) (level : UInt8)
    (maxOutputSize sizeHint : Nat) (hsize : data.size ≤ maxOutputSize) :
    Inflate.inflate (Deflate.deflateRaw data level) maxOutputSize sizeHint = .ok data := by
  rw [Inflate.inflate_sizeHint_eq]
  exact Deflate.inflate_deflateRaw data level maxOutputSize hsize

/-! ## The reference decoder and `InflateBuf.inflate` -/

/-- Whenever the reference decoder succeeds, the DEFLATE model decodes the same
    input to the same output. -/
theorem Inflate.inflateReference_decodesTo (data : ByteArray) (maxOut sizeHint : Nat)
    (output : ByteArray)
    (h : Inflate.inflateReference data maxOut sizeHint = .ok output) :
    Deflate.Spec.DecodesTo data output := by
  rw [Inflate.inflateReference_sizeHint_eq] at h
  exact (Deflate.Spec.decodesTo_iff data output).mpr
    (Deflate.Correctness.inflate_correct' data maxOut output h)

/-- For an output that fits under the limit, the reference decoder succeeds with
    it exactly when the DEFLATE model decodes the input to it. -/
theorem Inflate.inflateReference_ok_iff_decodesTo (data : ByteArray) (maxOut sizeHint : Nat)
    (output : ByteArray) (hs : output.size ≤ maxOut) :
    Inflate.inflateReference data maxOut sizeHint = .ok output ↔
      Deflate.Spec.DecodesTo data output := by
  constructor
  · exact Inflate.inflateReference_decodesTo data maxOut sizeHint output
  · intro hdec
    rw [Inflate.inflateReference_sizeHint_eq]
    have hlen : output.data.toList.length ≤ maxOut := by simpa using hs
    have := Zip.Native.Deflate.inflate_complete data output.data.toList maxOut hlen
      ((Deflate.Spec.decodesTo_iff data output).mp hdec)
    rw [this]

set_option maxRecDepth 8192 in
/-- A successful `InflateBuf.inflate` never returns more than its size limit. -/
theorem InflateBuf.inflate_size_le (data : ByteArray) (maxOut sizeHint : Nat)
    (output : ByteArray) (h : InflateBuf.inflate data maxOut sizeHint = .ok output) :
    output.size ≤ maxOut := by
  rw [InflateBuf.inflate_eq data maxOut sizeHint, Inflate.inflateReference_sizeHint_eq] at h
  have hp := (Inflate.inflate_ok_iff_reference data maxOut output).mpr h
  simp only [Inflate.inflate, bind, Except.bind, pure, Except.pure] at hp
  split at hp
  · contradiction
  · rename_i hr
    injection hp with hp; subst hp
    exact Inflate.inflateRaw_size_le _ _ _ _ _ hr

end Zip.Native
