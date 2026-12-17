import Zip.Spec.GzipCorrect
import Zip.Spec.ZlibCorrect
import Zip.Spec.InflateTreeFreeCorrect
import Zip.Spec.InflateFastCorrect
import Zip.Spec.InflateOutputBound
import Zip.Spec.ChecksumStandard

/-!
# The shipped gzip / zlib decoders

`GzipCorrect` and `ZlibCorrect` prove round trips for the proof-friendly
single-member decoders `decompressSingle`, which run the reference inflate.
This file proves the same facts about the functions callers actually run —
`GzipDecode.decompress` and `ZlibDecode.decompress`, which run the production
tree-free inflate (and, for gzip, the exact-size fastloop):

* `gzip_decompress_compress`, `zlib_decompress_compress` — round trip;
* `GzipDecode.decompress_size_le`, `ZlibDecode.decompress_size_le`,
  `decompressAuto_size_le` — a successful result never exceeds `maxOutputSize`,
  for every input.
-/

namespace Zip.Native

/-- The production `inflateRaw` on `header ++ deflateRaw data level ++ trailer`,
    started just past the header, returns `data` and stops exactly at the trailer. -/
theorem inflateRaw_framed (data : ByteArray) (level : UInt8) (maxOutputSize : Nat)
    (header trailer : ByteArray) (H : Nat) (hhsz : header.size = H)
    (hsize : data.size ≤ maxOutputSize) :
    Inflate.inflateRaw (header ++ Deflate.deflateRaw data level ++ trailer) H maxOutputSize =
      .ok (data, H + (Deflate.deflateRaw data level).size) := by
  have hinfl : Inflate.inflateReference (Deflate.deflateRaw data level) maxOutputSize = .ok data :=
    Deflate.inflateReference_deflateRaw data level _ hsize
  have hspec_go := inflate_to_spec_decode _ data maxOutputSize hinfl
  have hdata_le : data.data.toList.length ≤ maxOutputSize := by
    simp only [Array.length_toList, ByteArray.size_data]; omega
  have href := inflateRaw_framing data level maxOutputSize header trailer H hhsz hdata_le hspec_go
  have hba_eq : (⟨⟨data.data.toList⟩⟩ : ByteArray) = data := by
    simp only [Array.toArray_toList]
  rw [hba_eq] at href
  exact (Inflate.inflateRaw_ok_iff_reference _ _ _ _
    (by simp only [ByteArray.size_append]; omega) _).mpr href

namespace GzipDecode

/-- The first-member decoder choice in `decompressMember` is invisible: the
    guarded exact-size fastloop always equals the push decoder `inflateRaw`. -/
theorem inflateRawSized_guarded (data : ByteArray) (start memberMax isize : Nat) (b : Bool)
    (hstart : start ≤ data.size) :
    Inflate.inflateRawSized data start memberMax isize
      (b && decide (memberMax < USize.size) && decide (data.size < USize.size))
      = Inflate.inflateRaw data start memberMax := by
  by_cases h1 : memberMax < USize.size
  · by_cases h2 : data.size < USize.size
    · exact inflateRawSized_agrees _ _ _ _ _ h2 h1 hstart
    · simp [Inflate.inflateRawSized, h2]
  · simp [Inflate.inflateRawSized, h1]

/-- `parseHeader` returns an in-bounds offset. -/
theorem parseHeader_le (data : ByteArray) (pos start : Nat)
    (h : parseHeader data pos = .ok start) : start ≤ data.size := by
  simp only [parseHeader, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try contradiction
  injection h with h; subst h; omega

/-- On `GzipEncode.compress` output the header parser accepts and stops at byte 10. -/
theorem parseHeader_compress (data : ByteArray) (level : UInt8) :
    parseHeader (GzipEncode.compress data level) 0 = .ok 10 := by
  have hsz : ¬ (0 + 10 > (GzipEncode.compress data level).size) := by
    rw [GzipEncode.compress_size]; omega
  have hsz' : ¬ (10 > (GzipEncode.compress data level).size) := by
    rw [GzipEncode.compress_size]; omega
  obtain ⟨-, -, h2, h3⟩ := GzipEncode.compress_header_bytes data level
  simp (config := { decide := true }) [parseHeader, parseHeaderFields, bind, Except.bind, pure, Except.pure,
    h2, h3, hsz']

/-- Decoding the single member `GzipEncode.compress` emits. -/
theorem decompressMember_compress (data : ByteArray) (level : UInt8) (memberMax : Nat)
    (first : Bool) (hsize : data.size ≤ memberMax) :
    decompressMember (GzipEncode.compress data level) 0 memberMax first
      = .ok (data, (GzipEncode.compress data level).size) := by
  obtain ⟨header, trailer, hhsz, _, hceq⟩ := GzipEncode.compress_eq data level
  have hraw : Inflate.inflateRaw (GzipEncode.compress data level) 10 memberMax
      = .ok (data, 10 + (Deflate.deflateRaw data level).size) := by
    rw [hceq]; exact inflateRaw_framed data level memberMax header trailer 10 hhsz hsize
  have h10 : 10 ≤ (GzipEncode.compress data level).size := by
    rw [GzipEncode.compress_size]; omega
  have hcrc : (Crc32.Native.crc32 0 data ==
    Binary.readUInt32LE (GzipEncode.compress data level)
      (10 + (Deflate.deflateRaw data level).size)) = true := by
    rw [GzipEncode.compress_crc32]; simp only [BEq.beq, decide_true]
  have hisize : (data.size.toUInt32 ==
    Binary.readUInt32LE (GzipEncode.compress data level)
      (10 + (Deflate.deflateRaw data level).size + 4)) = true := by
    rw [GzipEncode.compress_isize]; simp only [BEq.beq, Nat.toUInt32_eq, decide_true]
  have hend : 10 + (Deflate.deflateRaw data level).size + 8
      = (GzipEncode.compress data level).size := by
    rw [GzipEncode.compress_size]
  cases first <;>
    simp only [decompressMember, parseHeader_compress, bind, Except.bind, pure, Except.pure,
      inflateRawSized_guarded _ _ _ _ _ h10, hraw, hcrc, hisize,
      hend, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, Bool.false_eq_true]

/-- The member loop never returns more than `maxOutputSize` bytes. -/
theorem decompressLoop_size_le (data : ByteArray) (maxOutputSize fuel pos : Nat)
    (result : ByteArray) (first : Bool) (out : ByteArray)
    (hres : result.size ≤ maxOutputSize)
    (h : decompressLoop data maxOutputSize fuel pos result first = .ok out) :
    out.size ≤ maxOutputSize := by
  induction fuel generalizing pos result first with
  | zero =>
    simp only [decompressLoop] at h
    repeat' split at h
    all_goals try contradiction
    all_goals (injection h with h; subst h; exact hres)
  | succ n ih =>
    simp only [decompressLoop, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals try contradiction
    all_goals first
      | (injection h with h; subst h; exact hres)
      | exact ih _ _ _ (by omega) h

/-- **Output bound (gzip).** A successful `GzipDecode.decompress` never returns
    more than `maxOutputSize` bytes, for every input. -/
theorem decompress_size_le (data : ByteArray) (maxOutputSize : Nat) (out : ByteArray)
    (h : decompress data maxOutputSize = .ok out) : out.size ≤ maxOutputSize := by
  simp only [decompress] at h
  split at h
  · contradiction
  · exact decompressLoop_size_le _ _ _ _ _ _ _ (by simp) h

end GzipDecode

/-- **Gzip round trip, shipped decoder.** `GzipDecode.decompress` — the function
    callers run, with its member loop, production inflate and exact-size
    fastloop — returns the original data on `GzipEncode.compress` output. -/
theorem gzip_decompress_compress (data : ByteArray) (level : UInt8)
    (maxOutputSize : Nat) (hsize : data.size ≤ maxOutputSize) :
    GzipDecode.decompress (GzipEncode.compress data level) maxOutputSize = .ok data := by
  have hcsz : ¬ (GzipEncode.compress data level).size < 10 := by
    rw [GzipEncode.compress_size]; omega
  have hpos : ¬ (0 ≥ (GzipEncode.compress data level).size) := by
    rw [GzipEncode.compress_size]; omega
  obtain ⟨h0, h1, -, -⟩ := GzipEncode.compress_header_bytes data level
  have hmagic : GzipDecode.hasMagic (GzipEncode.compress data level) 0 = true := by
    have : 2 ≤ (GzipEncode.compress data level).size := by
      rw [GzipEncode.compress_size]; omega
    simp [GzipDecode.hasMagic, h0, h1, this]
  have hmem := GzipDecode.decompressMember_compress data level maxOutputSize true hsize
  have hsz : ¬ (ByteArray.empty ++ data).size > maxOutputSize := by
    simp only [ByteArray.size_append, ByteArray.size_empty]; omega
  obtain ⟨n, hn⟩ : ∃ n, (GzipEncode.compress data level).size = n + 1 :=
    ⟨(GzipEncode.compress data level).size - 1, by omega⟩
  rw [GzipDecode.decompress]
  simp only [hcsz, ↓reduceIte]
  rw [hn, GzipDecode.decompressLoop]
  simp only [hpos, hmagic, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
    ByteArray.size_empty, Nat.sub_zero, hmem, GzipDecode.appendMember_eq, hsz]
  rw [GzipDecode.decompressLoop.eq_def]
  simp

namespace ZlibDecode

/-- **Output bound (zlib).** A successful `ZlibDecode.decompress` never returns
    more than `maxOutputSize` bytes, for every input. -/
theorem decompress_size_le (data : ByteArray) (maxOutputSize : Nat) (out : ByteArray)
    (h : decompress data maxOutputSize = .ok out) : out.size ≤ maxOutputSize := by
  simp only [decompress, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try contradiction
  all_goals try (exfalso; simp at h; done)
  rename_i hraw _ _
  injection h with h; subst h
  exact Inflate.inflateRaw_size_le _ _ _ _ _ hraw

end ZlibDecode

/-- **Zlib round trip, shipped decoder.** `ZlibDecode.decompress` returns the
    original data on `ZlibEncode.compress` output. -/
theorem zlib_decompress_compress (data : ByteArray) (level : UInt8)
    (maxOutputSize : Nat) (hsize : data.size ≤ maxOutputSize) :
    ZlibDecode.decompress (ZlibEncode.compress data level) maxOutputSize = .ok data := by
  have hcsz6 : ¬ (ZlibEncode.compress data level).size < 6 := by
    rw [ZlibEncode.compress_size]; omega
  obtain ⟨header, trailer, hhsz, _, hceq⟩ := ZlibEncode.compress_eq data level
  have hraw : Inflate.inflateRaw (ZlibEncode.compress data level) 2 maxOutputSize =
      .ok (data, 2 + (Deflate.deflateRaw data level).size) := by
    rw [hceq]; exact inflateRaw_framed data level maxOutputSize header trailer 2 hhsz hsize
  have hendPos4 : 2 + (Deflate.deflateRaw data level).size + 4 ≤
      (ZlibEncode.compress data level).size := by
    rw [ZlibEncode.compress_size]; omega
  have hadler := ZlibEncode.compress_adler32 data level
  have hchk := ZlibEncode.compress_header_check data level
  have hcm := ZlibEncode.compress_cm data level
  have hci := ZlibEncode.compress_cinfo data level
  have hfd := ZlibEncode.compress_no_fdict data level
  have gp : ∀ (c : ByteArray) (i : Nat) (h : i < c.size), c[i]! = c[i] :=
    fun c i h => getElem!_pos c i h
  simp only [gp _ _ (show 0 < (ZlibEncode.compress data level).size by omega),
    gp _ _ (show 1 < (ZlibEncode.compress data level).size by omega),
    gp _ _ (show 2 + (Deflate.deflateRaw data level).size
      < (ZlibEncode.compress data level).size by omega),
    gp _ _ (show 2 + (Deflate.deflateRaw data level).size + 1
      < (ZlibEncode.compress data level).size by omega),
    gp _ _ (show 2 + (Deflate.deflateRaw data level).size + 2
      < (ZlibEncode.compress data level).size by omega),
    gp _ _ (show 2 + (Deflate.deflateRaw data level).size + 3
      < (ZlibEncode.compress data level).size by omega)] at hadler hchk hcm hci hfd
  simp only [ZlibDecode.decompress, hcsz6, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
    hchk, hcm, hci, hraw, hendPos4, hadler]
  simp_all


/-- **Output bound (auto-detect).** -/
theorem decompressAuto_size_le (data : ByteArray) (maxOutputSize : Nat) (out : ByteArray)
    (h : decompressAuto data maxOutputSize = .ok out) : out.size ≤ maxOutputSize := by
  simp only [decompressAuto] at h
  split at h
  · exact GzipDecode.decompress_size_le _ _ _ h
  · exact ZlibDecode.decompress_size_le _ _ _ h
  · exact Inflate.inflate_size_le _ _ _ _ h

/-! ## Exact layout of the containers the library writes -/

/-- A gzip file the library writes is exactly: the 10-byte header
    `1F 8B 08 00 00 00 00 00 XFL FF`, the DEFLATE stream, then the CRC-32 and the
    length (mod 2^32) of the data, each least significant byte first. Nothing else.
    `XFL` depends on the level only, never on the data. -/
theorem GzipEncode.compress_layout (level : UInt8) :
    ∃ xfl : UInt8, ∀ (data : ByteArray),
      GzipEncode.compress data level =
        ByteArray.mk #[0x1f, 0x8b, 8, 0, 0, 0, 0, 0, xfl, 0xFF]
          ++ Deflate.deflateRaw data level
          ++ ByteArray.mk #[
            (Crc32.Native.crc32 0 data &&& 0xFF).toUInt8,
            ((Crc32.Native.crc32 0 data >>> 8) &&& 0xFF).toUInt8,
            ((Crc32.Native.crc32 0 data >>> 16) &&& 0xFF).toUInt8,
            ((Crc32.Native.crc32 0 data >>> 24) &&& 0xFF).toUInt8,
            (data.size.toUInt32 &&& 0xFF).toUInt8,
            ((data.size.toUInt32 >>> 8) &&& 0xFF).toUInt8,
            ((data.size.toUInt32 >>> 16) &&& 0xFF).toUInt8,
            ((data.size.toUInt32 >>> 24) &&& 0xFF).toUInt8] :=
  ⟨_, fun _ => by unfold GzipEncode.compress; rfl⟩

/-- The gzip file ends with the CRC-32 of the data (least significant byte first)
    followed by exactly four more bytes. -/
theorem GzipEncode.compress_crc_trailer (data : ByteArray) (level : UInt8) :
    ∃ pre post : ByteArray, post.size = 4 ∧
      GzipEncode.compress data level = pre ++ ByteArray.mk #[
        (Crc32.Native.crc32 0 data &&& 0xFF).toUInt8,
        ((Crc32.Native.crc32 0 data >>> 8) &&& 0xFF).toUInt8,
        ((Crc32.Native.crc32 0 data >>> 16) &&& 0xFF).toUInt8,
        ((Crc32.Native.crc32 0 data >>> 24) &&& 0xFF).toUInt8] ++ post := by
  have mk8 : ∀ (a b c d e f g h : UInt8), ByteArray.mk #[a, b, c, d, e, f, g, h] =
      ByteArray.mk #[a, b, c, d] ++ ByteArray.mk #[e, f, g, h] := by
    intros; apply ByteArray.ext; rfl
  refine ⟨ByteArray.mk #[0x1f, 0x8b, 8, 0, 0, 0, 0, 0,
      (if level == 0 then 0x00 else if level ≥ 5 then 0x02 else 0x04), 0xFF]
      ++ Deflate.deflateRaw data level,
    ByteArray.mk #[(data.size.toUInt32 &&& 0xFF).toUInt8,
      ((data.size.toUInt32 >>> 8) &&& 0xFF).toUInt8,
      ((data.size.toUInt32 >>> 16) &&& 0xFF).toUInt8,
      ((data.size.toUInt32 >>> 24) &&& 0xFF).toUInt8], rfl, ?_⟩
  unfold GzipEncode.compress
  simp only [mk8, ByteArray.append_assoc]

/-- The zlib file ends with the Adler-32 of the data, most significant byte first. -/
theorem ZlibEncode.compress_adler_trailer (data : ByteArray) (level : UInt8) :
    ∃ pre : ByteArray,
      ZlibEncode.compress data level = pre ++ ByteArray.mk #[
        ((Adler32.Native.adler32 1 data >>> 24) &&& 0xFF).toUInt8,
        ((Adler32.Native.adler32 1 data >>> 16) &&& 0xFF).toUInt8,
        ((Adler32.Native.adler32 1 data >>> 8) &&& 0xFF).toUInt8,
        (Adler32.Native.adler32 1 data &&& 0xFF).toUInt8] := by
  unfold ZlibEncode.compress
  exact ⟨_, rfl⟩

/-- A zlib file the library writes is exactly: `78 FLG` with a valid header check
    and no preset dictionary, the DEFLATE stream, then the Adler-32 of the data,
    most significant byte first. Nothing else. -/
theorem ZlibEncode.compress_layout (data : ByteArray) (level : UInt8) :
    ∃ flg : UInt8,
      (0x78 * 256 + flg.toNat) % 31 = 0 ∧ flg &&& 0x20 = 0 ∧
      ZlibEncode.compress data level =
        ByteArray.mk #[0x78, flg]
          ++ Deflate.deflateRaw data level
          ++ ByteArray.mk #[
            ((Adler32.Native.adler32 1 data >>> 24) &&& 0xFF).toUInt8,
            ((Adler32.Native.adler32 1 data >>> 16) &&& 0xFF).toUInt8,
            ((Adler32.Native.adler32 1 data >>> 8) &&& 0xFF).toUInt8,
            (Adler32.Native.adler32 1 data &&& 0xFF).toUInt8] := by
  unfold ZlibEncode.compress
  refine ⟨_, ?_, ?_, rfl⟩ <;> repeat (first | decide | split)

/-- The gzip file ends with the standard CRC-32 of the data (the definition
    `Crc32.Spec.checksum`), least significant byte first, then four more bytes. -/
theorem GzipEncode.compress_checksum_trailer (data : ByteArray) (level : UInt8) :
    ∃ pre post : ByteArray, post.size = 4 ∧
      GzipEncode.compress data level = pre ++ ByteArray.mk #[
        (Crc32.Spec.checksum data.data.toList &&& 0xFF).toUInt8,
        ((Crc32.Spec.checksum data.data.toList >>> 8) &&& 0xFF).toUInt8,
        ((Crc32.Spec.checksum data.data.toList >>> 16) &&& 0xFF).toUInt8,
        ((Crc32.Spec.checksum data.data.toList >>> 24) &&& 0xFF).toUInt8] ++ post := by
  rw [← Crc32.Native.crc32_zero_eq_checksum]
  exact GzipEncode.compress_crc_trailer data level

/-- The zlib file ends with the standard Adler-32 of the data (the definition
    `Adler32.Spec.checksum`), most significant byte first. -/
theorem ZlibEncode.compress_checksum_trailer (data : ByteArray) (level : UInt8) :
    ∃ pre : ByteArray,
      ZlibEncode.compress data level = pre ++ ByteArray.mk #[
        ((Adler32.Spec.checksum data.data.toList >>> 24) &&& 0xFF).toUInt8,
        ((Adler32.Spec.checksum data.data.toList >>> 16) &&& 0xFF).toUInt8,
        ((Adler32.Spec.checksum data.data.toList >>> 8) &&& 0xFF).toUInt8,
        (Adler32.Spec.checksum data.data.toList &&& 0xFF).toUInt8] := by
  rw [← Adler32.Native.adler32_one_eq_checksum]
  exact ZlibEncode.compress_adler_trailer data level

/-! ## The format-selecting pair -/

/-- `compressAuto` is exactly the compressor of the format it is given. -/
theorem compressAuto_eq (data : ByteArray) (level : UInt8) :
    compressAuto data .gzip level = GzipEncode.compress data level ∧
    compressAuto data .zlib level = ZlibEncode.compress data level ∧
    compressAuto data .rawDeflate level = Deflate.deflateRaw data level :=
  ⟨rfl, rfl, rfl⟩

/-- `decompressAuto` is the gzip unpacker on input starting `1F 8B`, the zlib
    unpacker on other input whose first two bytes are a zlib header for method 8,
    and the raw DEFLATE decompressor on everything else. -/
theorem decompressAuto_eq (data : ByteArray) (maxOutputSize : Nat) :
    decompressAuto data maxOutputSize =
      if 2 ≤ data.size ∧ data[0]! = 0x1f ∧ data[1]! = 0x8b then
        GzipDecode.decompress data maxOutputSize
      else if 2 ≤ data.size ∧ data[0]! &&& 0x0F = 8 ∧
          (data[0]!.toNat * 256 + data[1]!.toNat) % 31 = 0 then
        ZlibDecode.decompress data maxOutputSize
      else Inflate.inflate data maxOutputSize := by
  have gp : ∀ (i : Nat) (h : i < data.size), data[i]! = data[i] :=
    fun i h => getElem!_pos data i h
  have hmod : ∀ (a b : UInt8), ((a.toUInt16 * 256 + b.toUInt16) % 31 == 0) =
      decide ((a.toNat * 256 + b.toNat) % 31 = 0) := by
    intro a b
    have ha := a.toNat_lt; have hb := b.toNat_lt
    have : (a.toUInt16 * 256 + b.toUInt16).toNat = a.toNat * 256 + b.toNat := by
      simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16]
      show (a.toNat * 256 % 65536 + b.toNat) % 65536 = _
      omega
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, ← UInt16.toNat_inj, UInt16.toNat_mod, this]
    rfl
  unfold decompressAuto detectFormat
  by_cases h2 : 2 ≤ data.size
  · simp only [ge_iff_le, h2, ↓reduceDIte, true_and, gp 0 (by omega), gp 1 (by omega), hmod]
    by_cases hg : data[0] = 0x1f ∧ data[1] = 0x8b
    · simp [hg]
    · by_cases hz : data[0] &&& 0x0F = 8 ∧ (data[0].toNat * 256 + data[1].toNat) % 31 = 0
      · simp [hg, hz]
      · simp [hg, hz]
  · simp [h2]

end Zip.Native
