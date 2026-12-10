import Zip.Spec.InflateTreeFreeCorrect
import Zip.Spec.InflateFastCorrect

/-!
# Output bound of the shipped decoder

`Inflate.inflate data maxOutputSize = .ok out → out.size ≤ maxOutputSize`: the
size limit (the decompression-bomb guard) is a theorem, not only a convention.
-/

namespace Zip.Native

open Zip.Native.HuffTree (DecodeTable LongDecode)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem InflateBuf.goTreeFree_size_le (litTable distTable : DecodeTable) (litLD distLD : LongDecode)
    (maxBits : Nat) (data : ByteArray) (maxOut : Nat)
    (pos : Nat) (bitBuf : UInt64) (cnt : Nat) (output : ByteArray)
    (r : ByteArray × Nat × UInt64 × Nat)
    (hle : output.size ≤ maxOut)
    (h : InflateBuf.goTreeFree litTable distTable litLD distLD maxBits data maxOut pos bitBuf cnt output
      = .ok r) : r.1.size ≤ maxOut := by
  revert h
  fun_induction InflateBuf.goTreeFree litTable distTable litLD distLD maxBits data maxOut pos bitBuf
    cnt output <;> intro h
  all_goals first
    | (exfalso; simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    | (rename_i ih; exact ih (by simp only [ByteArray.size_push]; omega) h)
    | (rename_i ih; exact ih hle h)
    | (injection h with h; subst h; exact hle)
    | skip
  rename_i ih
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try contradiction
  all_goals try (exfalso; simp at h; done)
  rename_i hdI _ _ _ hz hds hmax hnp
  exact ih _ _ hdI _ _ _ hz hds hnp
    (by rw [Zip.Native.copyLoop_size _ _ _ (by omega) (by omega)]; omega) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem InflateBuf.goTreeFreeU_size_le (litTable distTable : DecodeTable) (litLD distLD : LongDecode)
    (maxBits : Nat) (data : ByteArray) (maxOut : Nat)
    (pos : USize) (bitBuf : UInt64) (cnt : USize)
    (hsz : data.size < USize.size) (hlp : litTable.packed.size = 2 ^ HuffTree.fastBits)
    (output : ByteArray) (r : ByteArray × USize × UInt64 × USize)
    (hle : output.size ≤ maxOut)
    (h : InflateBuf.goTreeFreeU litTable distTable litLD distLD maxBits data maxOut pos bitBuf cnt hsz hlp output
      = .ok r) : r.1.size ≤ maxOut := by
  revert h
  fun_induction InflateBuf.goTreeFreeU litTable distTable litLD distLD maxBits data maxOut pos bitBuf
    cnt hsz hlp output <;> intro h
  all_goals first
    | (exfalso; simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    | (rename_i ih; exact ih (by simp only [ByteArray.size_push]; omega) h)
    | (rename_i ih; exact ih hle h)
    | (injection h with h; subst h; exact hle)
    | skip
  rename_i ih
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try contradiction
  all_goals try (exfalso; simp at h; done)
  rename_i hdI _ _ _ hz hds hmax hnp
  exact ih _ _ hdI _ _ _ hz hds hnp
    (by rw [Zip.Native.copyLoop_size _ _ _ (by omega) (by omega)]; omega) h

theorem Inflate.decodeStored_size_le (br : ZipCommon.BitReader) (output : ByteArray) (maxOut : Nat)
    (r : ByteArray × ZipCommon.BitReader)
    (h : Inflate.decodeStored br output maxOut = .ok r) : r.1.size ≤ maxOut := by
  simp only [Inflate.decodeStored, ZipCommon.BitReader.readBytes, bind, Except.bind, pure,
    Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try contradiction
  all_goals try (exfalso; simp at h; done)
  rename_i hrb
  repeat' split at hrb
  all_goals try contradiction
  injection hrb with hrb; injection h with h; subst h
  subst hrb
  simp only [ByteArray.size_append, ByteArray.size_extract]
  omega

theorem InflateBuf.decodeHuffmanFastBufTables_size_le (br : ZipCommon.BitReader) (output : ByteArray)
    (litTable distTable : DecodeTable) (litLD distLD : LongDecode) (maxOut : Nat)
    (hlp : litTable.packed.size = 2 ^ HuffTree.fastBits)
    (r : ByteArray × ZipCommon.BitReader) (hle : output.size ≤ maxOut)
    (h : InflateBuf.decodeHuffmanFastBufTables br output litTable distTable litLD distLD maxOut hlp
      = .ok r) : r.1.size ≤ maxOut := by
  simp only [InflateBuf.decodeHuffmanFastBufTables, bind, Except.bind] at h
  split at h
  · split at h
    · contradiction
    · rename_i y hy
      injection h with h; subst h
      simp only [Except.map] at hy
      split at hy
      · contradiction
      · rename_i z hz
        injection hy with hy; subst hy
        exact InflateBuf.goTreeFreeU_size_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ hle hz
  · split at h
    · contradiction
    · rename_i y hy
      injection h with h; subst h
      exact InflateBuf.goTreeFree_size_le _ _ _ _ _ _ _ _ _ _ _ _ hle hy

/-- One block of the production decoder never grows the output past the limit. -/
theorem Inflate.inflateLoopTreeFree_size_le (br : ZipCommon.BitReader) (output : ByteArray)
    (maxOut dataSize : Nat) (r : ByteArray × Nat) (hle : output.size ≤ maxOut)
    (h : Inflate.inflateLoopTreeFree br output maxOut dataSize = .ok r) : r.1.size ≤ maxOut := by
  induction hm : dataSize * 8 - br.bitPos using Nat.strongRecOn generalizing br output with
  | ind n ih =>
    rw [Inflate.inflateLoopTreeFree] at h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals try contradiction
    all_goals first
      | (rename_i hblk _; have hb := Inflate.decodeStored_size_le _ _ _ _ hblk
         injection h with h; subst h; exact hb)
      | (rename_i hblk _ _ _; have hb := Inflate.decodeStored_size_le _ _ _ _ hblk
         exact ih _ (by omega) _ _ hb h rfl)
      | (rename_i hblk _; have hb := InflateBuf.decodeHuffmanFastBufTables_size_le _ _ _ _ _ _ _ _ _ hle hblk
         injection h with h; subst h; exact hb)
      | (rename_i hblk _ _ _; have hb := InflateBuf.decodeHuffmanFastBufTables_size_le _ _ _ _ _ _ _ _ _ hle hblk
         exact ih _ (by omega) _ _ hb h rfl)

/-- The production raw decoder never returns more than `maxOutputSize` bytes. -/
theorem Inflate.inflateRaw_size_le (data : ByteArray) (startPos maxOutputSize sizeHint : Nat)
    (r : ByteArray × Nat)
    (h : Inflate.inflateRaw data startPos maxOutputSize sizeHint = .ok r) :
    r.1.size ≤ maxOutputSize :=
  Inflate.inflateLoopTreeFree_size_le _ _ _ _ _ (Nat.zero_le _) h

/-- **Output bound.** A successful `Inflate.inflate` never returns more than
    `maxOutputSize` bytes — for every input, well-formed or not. -/
theorem Inflate.inflate_size_le (data : ByteArray) (maxOutputSize sizeHint : Nat)
    (out : ByteArray) (h : Inflate.inflate data maxOutputSize sizeHint = .ok out) :
    out.size ≤ maxOutputSize := by
  simp only [Inflate.inflate, bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  · rename_i hr
    injection h with h; subst h
    exact Inflate.inflateRaw_size_le _ _ _ _ _ hr

end Zip.Native
