import Zip.Spec.Crc32
import Std.Tactic.BVDecide

/-!
# Native Lean CRC-32 Implementation

Pure Lean CRC-32 using a precomputed lookup table, proved equivalent
to the bit-by-bit specification.
-/

namespace Crc32.Native

/-- Precomputed CRC-32 lookup table (256 entries). -/
def table : Array UInt32 := Spec.mkTable

/-- Byte loop of `updateBytes`, from index `i` to the end. It reads the bytes in place:
    `data.data` would first build an `Array UInt8`, which takes eight bytes of memory for
    each byte of the input. -/
def updateBytesFrom (data : ByteArray) (i : Nat) (crc : UInt32) : UInt32 :=
  if h : i < data.size then
    updateBytesFrom data (i + 1) (Spec.crcByteTable table crc data[i])
  else crc
termination_by data.size - i

/-- Process a `ByteArray` using the table-driven algorithm. -/
def updateBytes (crc : UInt32) (data : ByteArray) : UInt32 :=
  updateBytesFrom data 0 crc

/-- Compute CRC-32 of a `ByteArray`.
    Matches the zlib API: `init = 0` starts a fresh checksum. -/
def crc32 (init : UInt32 := 0) (data : ByteArray) : UInt32 :=
  let raw := if init == 0 then 0xFFFFFFFF else init ^^^ 0xFFFFFFFF
  let result := updateBytes raw data
  result ^^^ 0xFFFFFFFF

/-! ## Proof infrastructure -/

theorem updateBytesFrom_eq_foldl (data : ByteArray) (i : Nat) (crc : UInt32) :
    updateBytesFrom data i crc =
      (data.data.toList.drop i).foldl (Spec.crcByteTable table) crc := by
  fun_induction updateBytesFrom data i crc with
  | case1 i crc h ih =>
    have hl : i < data.data.toList.length := by simpa using h
    rw [ih, List.drop_eq_getElem_cons hl, List.foldl_cons]
    rfl
  | case2 i crc h =>
    rw [List.drop_eq_nil_of_le (by simpa using h), List.foldl_nil]

/-- The loop is the fold over the underlying array. -/
theorem updateBytes_eq_foldl (crc : UInt32) (data : ByteArray) :
    updateBytes crc data = data.data.foldl (Spec.crcByteTable table) crc := by
  rw [updateBytes, updateBytesFrom_eq_foldl, List.drop_zero, Array.foldl_toList]

private theorem table_size : table.size = 256 := Array.size_ofFn ..

/-- `UInt32.ofNat byte.toNat` is a zero-extension from 8 to 32 bits. -/
private theorem UInt32_ofNat_UInt8_toNat (byte : UInt8) :
    UInt32.ofNat byte.toNat = ⟨byte.toBitVec.setWidth 32⟩ := by
  show UInt32.ofBitVec (BitVec.ofNat 32 byte.toBitVec.toNat) =
       UInt32.ofBitVec (byte.toBitVec.setWidth 32)
  congr 1; exact BitVec.ofNat_toNat 32 byte.toBitVec

/-- A word with a clear low bit passes through `crcBit` as a plain shift. -/
private theorem crcBit_xor_of_even {h : UInt32} (v : UInt32) (hh : h.toBitVec[0] = false) :
    Spec.crcBit (h ^^^ v) = (h >>> 1) ^^^ Spec.crcBit v := by
  have hbit : (h ^^^ v) &&& 1 = v &&& 1 :=
    UInt32.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq (by simp [Nat.forall_lt_succ_right, hh]))
  have hshift : (h ^^^ v) >>> 1 = (h >>> 1) ^^^ (v >>> 1) :=
    UInt32.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq (by simp))
  unfold Spec.crcBit
  rw [hbit, hshift]
  split
  · rw [UInt32.xor_assoc]
  · rfl

/-- 8-fold `crcBit` splits: the high 24 bits shift right and XOR separately
    from the low 8 bits that go through the polynomial reduction. -/
private theorem crcBits8_split (v : UInt32) :
    Spec.crcBit (Spec.crcBit (Spec.crcBit (Spec.crcBit
      (Spec.crcBit (Spec.crcBit (Spec.crcBit (Spec.crcBit v))))))) =
    (v >>> 8) ^^^ Spec.crcBit (Spec.crcBit (Spec.crcBit (Spec.crcBit
      (Spec.crcBit (Spec.crcBit (Spec.crcBit (Spec.crcBit (v &&& 0xFF)))))))) := by
  have hsplit : v = (v &&& 0xFFFFFF00) ^^^ (v &&& 0xFF) :=
    UInt32.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq (by simp [Nat.forall_lt_succ_right]))
  have hhigh : v >>> 8 =
      (v &&& 0xFFFFFF00) >>> 1 >>> 1 >>> 1 >>> 1 >>> 1 >>> 1 >>> 1 >>> 1 :=
    UInt32.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq (by simp [Nat.forall_lt_succ_right]))
  rw [hhigh]
  conv => lhs; rw [hsplit]
  iterate 8 rw [crcBit_xor_of_even _ (by simp)]

/-- XOR with a zero-extended byte doesn't affect bits 8–31 after right shift. -/
private theorem xor_byte_shr8 (crc : UInt32) (byte : UInt8) :
    (crc ^^^ UInt32.ofNat byte.toNat) >>> 8 = crc >>> 8 := by
  rw [UInt32_ofNat_UInt8_toNat]
  show UInt32.ofBitVec ((crc.toBitVec ^^^ byte.toBitVec.setWidth 32) >>> 8) =
       UInt32.ofBitVec (crc.toBitVec >>> 8)
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  simp

private theorem and_0xFF_toNat_lt (x : UInt32) : (x &&& 0xFF).toNat < 256 := by
  show (x.toBitVec &&& (255 : BitVec 32)).toNat < 256
  rw [BitVec.toNat_and]
  change x.toBitVec.toNat &&& 255 < 256
  exact Nat.and_lt_two_pow _ (by omega : (255 : Nat) < 2 ^ 8)

private theorem table_getElem (i : Nat) (h : i < table.size) :
    table[i] = Spec.crcBit (Spec.crcBit (Spec.crcBit (Spec.crcBit
      (Spec.crcBit (Spec.crcBit (Spec.crcBit (Spec.crcBit (UInt32.ofNat i)))))))) := by
  simp only [table, Spec.mkTable, Array.getElem_ofFn]

/-- Table-driven byte update equals bit-by-bit `Spec.crcByte`. -/
theorem crcByteTable_eq_crcByte (crc : UInt32) (byte : UInt8) :
    Spec.crcByteTable table crc byte = Spec.crcByte crc byte := by
  simp only [Spec.crcByteTable]
  have hlt : ((crc ^^^ UInt32.ofNat byte.toNat) &&& 0xFF).toNat < table.size := by
    rw [table_size]; exact and_0xFF_toNat_lt _
  rw [dite_eq_left hlt, table_getElem _ hlt, UInt32.ofNat_toNat]
  simp only [Spec.crcByte]
  rw [crcBits8_split (crc ^^^ UInt32.ofNat byte.toNat), xor_byte_shr8]

/-- `updateBytes` equals `Spec.updateList` on the underlying array data. -/
theorem updateBytes_eq_updateList (crc : UInt32) (data : ByteArray) :
    updateBytes crc data = Spec.updateList crc data.data.toList := by
  simp only [updateBytes_eq_foldl, Spec.updateList, Array.foldl_toList]
  have : Spec.crcByteTable table = Spec.crcByte :=
    funext fun _ => funext fun _ => crcByteTable_eq_crcByte ..
  rw [this]

/-- The CRC-32 of an empty input equals the supplied `init` (with the
zlib convention that `init = 0` denotes a fresh checksum that still
ends up at `0`). -/
@[simp] theorem crc32_empty (init : UInt32) :
    crc32 init ByteArray.empty = init := by
  simp only [crc32, updateBytes_eq_foldl, ByteArray.data_empty, Array.foldl_empty]
  split
  · rename_i h
    rw [beq_iff_eq.mp h, UInt32.xor_self]
  · rw [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero]

/-- Closed form for the CRC-32 of a single byte starting from the
default `init = 0` (which the `crc32` wrapper rewrites to the internal
running state `0xFFFFFFFF`). Matches `Spec.checksum_singleton` via
`updateBytes_eq_updateList`. -/
theorem crc32_singleton (b : UInt8) :
    crc32 0 (ByteArray.mk #[b]) =
      0xFF000000 ^^^ Spec.mkTable[0xFF ^^^ b.toNat]'(by
        exact Spec.xor_ff_byte_lt_mkTable_size b) := by
  have hdata : (ByteArray.mk #[b]).data.toList = [b] := rfl
  simp only [crc32]
  show _ ^^^ (0xFFFFFFFF : UInt32) = _
  rw [show ((0 : UInt32) == 0) = true from rfl, ite_eq_left rfl,
    updateBytes_eq_updateList, hdata]
  exact Spec.checksum_singleton b

/-- Closed form for the CRC-32 of a two-byte input starting from the
default `init = 0`. Matches `Spec.checksum_pair` via
`updateBytes_eq_updateList`. -/
theorem crc32_pair (b₁ b₂ : UInt8) :
    crc32 0 (ByteArray.mk #[b₁, b₂]) =
      (let s₁ : UInt32 :=
        0x00FFFFFF ^^^ Spec.mkTable[0xFF ^^^ b₁.toNat]'
          (by exact Spec.xor_ff_byte_lt_mkTable_size b₁)
       (s₁ >>> 8) ^^^
         Spec.mkTable[((s₁ ^^^ UInt32.ofNat b₂.toNat) &&& 0xFF).toNat]'(by
           rw [Spec.mkTable_size]; exact and_0xFF_toNat_lt _) ^^^ 0xFFFFFFFF) := by
  have hdata : (ByteArray.mk #[b₁, b₂]).data.toList = [b₁, b₂] := rfl
  simp only [crc32]
  show _ ^^^ (0xFFFFFFFF : UInt32) = _
  rw [show ((0 : UInt32) == 0) = true from rfl, ite_eq_left rfl,
    updateBytes_eq_updateList, hdata]
  exact Spec.checksum_pair b₁ b₂

/-- Compositionality of incremental CRC-32 computation (native level). Associativity of `crc32` over `ByteArray` append
— an incremental streaming pipeline over concatenated chunks yields
the same result as a whole-buffer computation. -/
theorem crc32_append (init : UInt32) (a b : ByteArray) :
    crc32 init (a ++ b) = crc32 (crc32 init a) b := by
  have raw_eq : ∀ x : UInt32,
      (if x == 0 then (0xFFFFFFFF : UInt32) else x ^^^ 0xFFFFFFFF) = x ^^^ 0xFFFFFFFF := by
    intro x
    split
    · rename_i h
      rw [beq_iff_eq.mp h, UInt32.zero_xor]
    · rfl
  simp only [crc32, raw_eq]
  simp only [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero,
    updateBytes_eq_updateList, ByteArray.data_append, Array.toList_append,
    Spec.updateList_append]

end Crc32.Native
