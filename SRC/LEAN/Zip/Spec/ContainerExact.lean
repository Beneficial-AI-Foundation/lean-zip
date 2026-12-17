import Zip.Spec.ContainerProduction
import Zip.Spec.InflateBufCorrect
import Zip.Spec.DecoderGuarantees
import Zip.Native.TokenArray
import Zip.Native.Wide

/-!
# Exact behaviour of the shipped containers on any input

`ContainerProduction` proves what the unpackers do on files this library wrote.
This file says what they do on *any* file, and closes a few smaller gaps:

* `ZlibDecode.decompress_ok_iff` — exactly when the zlib unpacker succeeds, and
  with what (so a wrong Adler-32 is rejected);
* `GzipDecode.decompressMember_ok_iff`, `GzipDecode.decompress_single_ok_iff` —
  the same for one gzip member and for a single-member gzip file (so a wrong
  CRC-32 or length field is rejected);
* `decompressAuto_compressAuto_gzip`, `decompressAuto_compressAuto_zlib` — round
  trip through format auto-detection;
* `InflateBuf.inflate_deflateRaw` — round trip for the buffer-based decoder;
* `GzipEncode.compress_layout_xfl` — the gzip layout with the XFL byte spelled out.
-/

namespace Zip.Native

/-- **Round trip, buffer-based decoder.** `InflateBuf.inflate` returns the original
    data on `deflateRaw` output, for every level and size hint. -/
theorem InflateBuf.inflate_deflateRaw (data : ByteArray) (level : UInt8)
    (maxOut sizeHint : Nat) (hsize : data.size ≤ maxOut) :
    InflateBuf.inflate (Deflate.deflateRaw data level) maxOut sizeHint = .ok data := by
  rw [InflateBuf.inflate_eq _ _ sizeHint]
  have hdec : Deflate.Spec.DecodesTo (Deflate.deflateRaw data level) data :=
    Inflate.decodesTo_of_inflate_ok _ maxOut 0 _
      (Deflate.inflate_deflateRaw_hint data level maxOut 0 hsize)
  exact (Inflate.inflateReference_ok_iff_decodesTo _ maxOut sizeHint data hsize).mpr hdec

/-- The gzip layout with the `XFL` byte spelled out: 0 at level 0, 4 at levels
    1–4, 2 at level 5 and above. -/
theorem GzipEncode.compress_layout_xfl (data : ByteArray) (level : UInt8) :
    GzipEncode.compress data level =
      ByteArray.mk #[0x1f, 0x8b, 8, 0, 0, 0, 0, 0,
          (if level = 0 then 0x00 else if 5 ≤ level then 0x02 else 0x04), 0xFF]
        ++ Deflate.deflateRaw data level
        ++ ByteArray.mk #[
          (Crc32.Native.crc32 0 data &&& 0xFF).toUInt8,
          ((Crc32.Native.crc32 0 data >>> 8) &&& 0xFF).toUInt8,
          ((Crc32.Native.crc32 0 data >>> 16) &&& 0xFF).toUInt8,
          ((Crc32.Native.crc32 0 data >>> 24) &&& 0xFF).toUInt8,
          (data.size.toUInt32 &&& 0xFF).toUInt8,
          ((data.size.toUInt32 >>> 8) &&& 0xFF).toUInt8,
          ((data.size.toUInt32 >>> 16) &&& 0xFF).toUInt8,
          ((data.size.toUInt32 >>> 24) &&& 0xFF).toUInt8] := by
  unfold GzipEncode.compress
  by_cases h0 : level = 0
  · subst h0; rfl
  · by_cases h5 : 5 ≤ level
    · simp [h0, h5]
    · simp [h0, h5]

/-- **The zlib unpacker, exactly.** -/
theorem ZlibDecode.decompress_ok_iff (data : ByteArray) (maxOutputSize : Nat) (out : ByteArray) :
    ZlibDecode.decompress data maxOutputSize = .ok out ↔
      6 ≤ data.size ∧
      (data[0]!.toNat * 256 + data[1]!.toNat) % 31 = 0 ∧
      data[0]! &&& 0x0F = 8 ∧ data[0]! >>> 4 ≤ 7 ∧ data[1]! &&& 0x20 = 0 ∧
      ∃ endPos, Inflate.inflateRaw data 2 maxOutputSize = .ok (out, endPos) ∧
        endPos + 4 ≤ data.size ∧
        Adler32.Native.adler32 1 out =
          (data[endPos]!.toUInt32 <<< 24) ||| (data[endPos + 1]!.toUInt32 <<< 16) |||
            (data[endPos + 2]!.toUInt32 <<< 8) ||| data[endPos + 3]!.toUInt32 := by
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
  by_cases hsz : data.size < 6
  · simp [ZlibDecode.decompress, hsz]; omega
  · have h6 : 6 ≤ data.size := by omega
    simp only [ZlibDecode.decompress, hsz, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw, hmod, gp 0 (by omega), gp 1 (by omega), h6, true_and]
    by_cases hchk : (data[0].toNat * 256 + data[1].toNat) % 31 = 0
    · by_cases hcm : data[0] &&& 0x0F = 8
      · by_cases hci : data[0] >>> 4 ≤ 7
        · by_cases hfd : data[1] &&& 0x20 = 0
          · simp only [hchk, hcm, hci, hfd, true_and, decide_true]
            cases hraw : Inflate.inflateRaw data 2 maxOutputSize with
            | error e => simp
            | ok r =>
              obtain ⟨o, e⟩ := r
              simp
              have hg : e + 4 ≤ data.size → Adler32.Native.adler32 1 o =
                  (data[e]!.toUInt32 <<< 24 ||| data[e + 1]!.toUInt32 <<< 16 |||
                    data[e + 2]!.toUInt32 <<< 8 ||| data[e + 3]!.toUInt32) →
                  ∃ endPos, (o = o ∧ e = endPos) ∧ endPos + 4 ≤ data.size ∧
                    Adler32.Native.adler32 1 o =
                      (data[endPos]!.toUInt32 <<< 24 ||| data[endPos + 1]!.toUInt32 <<< 16 |||
                        data[endPos + 2]!.toUInt32 <<< 8 ||| data[endPos + 3]!.toUInt32) :=
                fun h1 h2 => ⟨e, ⟨rfl, rfl⟩, h1, h2⟩
              by_cases hT : e + 4 ≤ data.size
              · simp only [hT, ↓reduceDIte]
                rw [← gp e (by omega), ← gp (e + 1) (by omega), ← gp (e + 2) (by omega),
                  ← gp (e + 3) (by omega)]
                split
                · rename_i had
                  constructor
                  · intro h; injection h with h; subst h; exact hg hT had
                  · rintro ⟨endPos, ⟨rfl, rfl⟩, _, _⟩; rfl
                · rename_i had
                  constructor
                  · intro h; cases h
                  · rintro ⟨endPos, ⟨rfl, rfl⟩, _, had'⟩; exact absurd had' had
              · simp only [hT, ↓reduceDIte]
                constructor
                · intro h; cases h
                · rintro ⟨endPos, ⟨_, rfl⟩, hT', _⟩; exact absurd hT' hT
          · simp [hchk, hcm, hci, hfd]
        · simp [hchk, hcm, hci]
      · simp [hchk, hcm]
    · simp [hchk]

namespace GzipDecode
theorem decompressMember_ok_iff (data : ByteArray) (pos memberMax : Nat) (first : Bool)
    (out : ByteArray) (next : Nat) :
    decompressMember data pos memberMax first = .ok (out, next) ↔
      ∃ start endPos, parseHeader data pos = .ok start ∧
        Inflate.inflateRaw data start memberMax = .ok (out, endPos) ∧
        endPos + 8 ≤ data.size ∧
        Crc32.Native.crc32 0 out = Binary.readUInt32LE data endPos ∧
        out.size.toUInt32 = Binary.readUInt32LE data (endPos + 4) ∧
        next = endPos + 8 := by
  cases hph : parseHeader data pos with
  | error e => simp [decompressMember, hph, bind, Except.bind]
  | ok start =>
    have hstart := parseHeader_le data pos start hph
    have key : (do
          let (decompressed, endPos) ← Inflate.inflateRaw data start memberMax
          if endPos + 8 > data.size then throw "Gzip: truncated trailer"
          let expectedCrc := Binary.readUInt32LE data endPos
          let expectedSize := Binary.readUInt32LE data (endPos + 4)
          let actualCrc := Crc32.Native.crc32 0 decompressed
          unless actualCrc == expectedCrc do
            throw s!"Gzip: CRC32 mismatch: expected {expectedCrc}, got {actualCrc}"
          let actualSize := decompressed.size.toUInt32
          unless actualSize == expectedSize do
            throw s!"Gzip: size mismatch: expected {expectedSize}, got {actualSize}"
          return (decompressed, endPos + 8) : Except String (ByteArray × Nat)) = .ok (out, next) ↔
        ∃ endPos, Inflate.inflateRaw data start memberMax = .ok (out, endPos) ∧
          endPos + 8 ≤ data.size ∧
          Crc32.Native.crc32 0 out = Binary.readUInt32LE data endPos ∧
          out.size.toUInt32 = Binary.readUInt32LE data (endPos + 4) ∧
          next = endPos + 8 := by
      cases hraw : Inflate.inflateRaw data start memberMax with
      | error e => simp [bind, Except.bind]
      | ok r =>
        obtain ⟨o, e⟩ := r
        simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
          Except.ok.injEq, Prod.mk.injEq]
        by_cases h8 : e + 8 > data.size
        · simp only [h8, ↓reduceIte]
          constructor
          · intro h; contradiction
          · rintro ⟨endPos, ⟨_, rfl⟩, h, _⟩; omega
        · by_cases hc : Crc32.Native.crc32 0 o = Binary.readUInt32LE data e
          · by_cases hs : o.size.toUInt32 = Binary.readUInt32LE data (e + 4)
            · simp only [h8, ↓reduceIte, hc, hs, beq_self_eq_true, Except.ok.injEq, Prod.mk.injEq]
              constructor
              · rintro ⟨rfl, rfl⟩; exact ⟨e, ⟨rfl, rfl⟩, by omega, hc, hs, rfl⟩
              · rintro ⟨endPos, ⟨rfl, rfl⟩, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
            · simp only [h8, ↓reduceIte, hc, beq_self_eq_true, beq_iff_eq, hs]
              constructor
              · intro h; contradiction
              · rintro ⟨endPos, ⟨rfl, rfl⟩, _, _, hs', _⟩; exact absurd hs' hs
          · simp only [h8, ↓reduceIte, beq_iff_eq, hc]
            constructor
            · intro h; contradiction
            · rintro ⟨endPos, ⟨rfl, rfl⟩, _, hc', _⟩; exact absurd hc' hc
    have hfold : decompressMember data pos memberMax first = (do
          let (decompressed, endPos) ← Inflate.inflateRaw data start memberMax
          if endPos + 8 > data.size then throw "Gzip: truncated trailer"
          let expectedCrc := Binary.readUInt32LE data endPos
          let expectedSize := Binary.readUInt32LE data (endPos + 4)
          let actualCrc := Crc32.Native.crc32 0 decompressed
          unless actualCrc == expectedCrc do
            throw s!"Gzip: CRC32 mismatch: expected {expectedCrc}, got {actualCrc}"
          let actualSize := decompressed.size.toUInt32
          unless actualSize == expectedSize do
            throw s!"Gzip: size mismatch: expected {expectedSize}, got {actualSize}"
          return (decompressed, endPos + 8) : Except String (ByteArray × Nat)) := by
      cases first
      · simp only [decompressMember, hph, bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
      · simp only [decompressMember, hph, bind, Except.bind, ↓reduceIte,
          inflateRawSized_guarded _ _ _ _ _ hstart]
    rw [hfold, key]
    constructor
    · rintro ⟨endPos, h⟩; exact ⟨start, endPos, rfl, h⟩
    · rintro ⟨start', endPos, hs, h⟩; injection hs with hs; subst hs; exact ⟨endPos, h⟩

/-- A header that parses has its ten fixed bytes inside the input. -/
theorem parseHeader_ge (data : ByteArray) (pos start : Nat)
    (h : parseHeader data pos = .ok start) : pos + 10 ≤ data.size := by
  by_cases hlt : pos + 10 > data.size
  · simp [parseHeader, parseHeaderFields, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw, hlt] at h
  · omega

theorem decompress_single_ok_iff (data : ByteArray) (maxOutputSize : Nat) (out : ByteArray)
    (start endPos : Nat)
    (hmagic : hasMagic data 0 = true)
    (hph : parseHeader data 0 = .ok start)
    (hraw : Inflate.inflateRaw data start maxOutputSize = .ok (out, endPos))
    (hlast : data.size ≤ endPos + 8 ∨ hasMagic data (endPos + 8) = false) :
    decompress data maxOutputSize = .ok out ↔
      endPos + 8 ≤ data.size ∧
      Crc32.Native.crc32 0 out = Binary.readUInt32LE data endPos ∧
      out.size.toUInt32 = Binary.readUInt32LE data (endPos + 4) := by
  have h10 := parseHeader_ge data 0 start hph
  have hosz : out.size ≤ maxOutputSize := Inflate.inflateRaw_size_le _ _ _ _ _ hraw
  obtain ⟨n, hn⟩ : ∃ n, data.size = n + 1 := ⟨data.size - 1, by omega⟩
  have hmem := decompressMember_ok_iff data 0 maxOutputSize true
  rw [decompress]
  simp only [show ¬ data.size < 10 by omega, ↓reduceIte]
  have hloop : decompressLoop data maxOutputSize data.size 0 .empty true
      = decompressLoop data maxOutputSize (n + 1) 0 .empty true := by rw [hn]
  rw [hloop, decompressLoop]
  simp only [show ¬ (0 ≥ data.size) by omega, hmagic, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, ByteArray.size_empty, Nat.sub_zero]
  cases hm : decompressMember data 0 maxOutputSize true with
  | error e =>
    simp only []
    constructor
    · intro h; contradiction
    · rintro ⟨h8, hc, hs⟩
      have := (hmem out (endPos + 8)).mpr ⟨start, endPos, hph, hraw, h8, hc, hs, rfl⟩
      rw [hm] at this; contradiction
  | ok r =>
    obtain ⟨o, nx⟩ := r
    obtain ⟨start', endPos', hph', hraw', h8, hc, hs, rfl⟩ := (hmem o nx).mp hm
    rw [hph] at hph'; injection hph' with hph'; subst hph'
    rw [hraw] at hraw'; injection hraw' with hraw'; injection hraw' with ho he; subst ho; subst he
    have hsz : ¬ (ByteArray.empty ++ out).size > maxOutputSize := by
      simp only [ByteArray.size_append, ByteArray.size_empty]; omega
    simp only [appendMember_eq, hsz, ↓reduceIte]
    rw [decompressLoop.eq_def]
    have hres : (ByteArray.empty ++ out) = out := ByteArray.empty_append
    rcases hlast with hl | hl
    · simp [show endPos + 8 ≥ data.size by omega, hres, h8, hc, hs]
    · by_cases hge : endPos + 8 ≥ data.size
      · simp [hge, hres, h8, hc, hs]
      · simp [hge, hl, hres, h8, hc, hs]

/-- Like `decompress_single_ok_iff`, for every candidate output: on a single-member
    file the only output `decompress` can return is the DEFLATE decoder's, and only
    when the trailer matches. So a wrong CRC-32 or ISIZE makes it return an error. -/
theorem decompress_single_ok_iff' (data : ByteArray) (maxOutputSize : Nat) (out out' : ByteArray)
    (start endPos : Nat)
    (hmagic : hasMagic data 0 = true)
    (hph : parseHeader data 0 = .ok start)
    (hraw : Inflate.inflateRaw data start maxOutputSize = .ok (out, endPos))
    (hlast : data.size ≤ endPos + 8 ∨ hasMagic data (endPos + 8) = false) :
    decompress data maxOutputSize = .ok out' ↔
      out' = out ∧ endPos + 8 ≤ data.size ∧
      Crc32.Native.crc32 0 out = Binary.readUInt32LE data endPos ∧
      out.size.toUInt32 = Binary.readUInt32LE data (endPos + 4) := by
  have h10 := parseHeader_ge data 0 start hph
  have hosz : out.size ≤ maxOutputSize := Inflate.inflateRaw_size_le _ _ _ _ _ hraw
  obtain ⟨n, hn⟩ : ∃ n, data.size = n + 1 := ⟨data.size - 1, by omega⟩
  have hmem := decompressMember_ok_iff data 0 maxOutputSize true
  rw [decompress]
  simp only [show ¬ data.size < 10 by omega, ↓reduceIte]
  have hloop : decompressLoop data maxOutputSize data.size 0 .empty true
      = decompressLoop data maxOutputSize (n + 1) 0 .empty true := by rw [hn]
  rw [hloop, decompressLoop]
  simp only [show ¬ (0 ≥ data.size) by omega, hmagic, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, ByteArray.size_empty, Nat.sub_zero]
  cases hm : decompressMember data 0 maxOutputSize true with
  | error e =>
    simp only []
    constructor
    · intro h; contradiction
    · rintro ⟨-, h8, hc, hs⟩
      have := (hmem out (endPos + 8)).mpr ⟨start, endPos, hph, hraw, h8, hc, hs, rfl⟩
      rw [hm] at this; contradiction
  | ok r =>
    obtain ⟨o, nx⟩ := r
    obtain ⟨start', endPos', hph', hraw', h8, hc, hs, rfl⟩ := (hmem o nx).mp hm
    rw [hph] at hph'; injection hph' with hph'; subst hph'
    rw [hraw] at hraw'; injection hraw' with hraw'; injection hraw' with ho he; subst ho; subst he
    have hsz : ¬ (ByteArray.empty ++ out).size > maxOutputSize := by
      simp only [ByteArray.size_append, ByteArray.size_empty]; omega
    simp only [appendMember_eq, hsz, ↓reduceIte]
    rw [decompressLoop.eq_def]
    have hres : (ByteArray.empty ++ out) = out := ByteArray.empty_append
    rcases hlast with hl | hl
    · simp [show endPos + 8 ≥ data.size by omega, hres, h8, hc, hs, eq_comm]
    · by_cases hge : endPos + 8 ≥ data.size
      · simp [hge, hres, h8, hc, hs, eq_comm]
      · simp [hge, hl, hres, h8, hc, hs, eq_comm]

/-- Whatever `decompress` accepts starts with the gzip signature and has a first
    member that `decompressMember` accepts. -/
theorem decompress_ok_first_member (data : ByteArray) (maxOutputSize : Nat) (out : ByteArray)
    (h : decompress data maxOutputSize = .ok out) :
    hasMagic data 0 = true ∧
      ∃ o next, decompressMember data 0 maxOutputSize true = .ok (o, next) := by
  rw [decompress] at h
  by_cases hsz : data.size < 10
  · simp [hsz] at h
  simp only [hsz, ↓reduceIte] at h
  obtain ⟨n, hn⟩ : ∃ n, data.size = n + 1 := ⟨data.size - 1, by omega⟩
  have hloop : decompressLoop data maxOutputSize data.size 0 .empty true
      = decompressLoop data maxOutputSize (n + 1) 0 .empty true := by rw [hn]
  rw [hloop, decompressLoop] at h
  simp only [show ¬ (0 ≥ data.size) by omega, ↓reduceIte] at h
  cases hmagic : hasMagic data 0 with
  | false => simp [hmagic] at h
  | true =>
    refine ⟨rfl, ?_⟩
    simp only [hmagic, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      ByteArray.size_empty, Nat.sub_zero] at h
    cases hm : decompressMember data 0 maxOutputSize true with
    | error e => rw [hm] at h; contradiction
    | ok r => exact ⟨r.1, r.2, rfl⟩

end GzipDecode

/-- **Round trip through auto-detection, gzip.** Proved from the definitions of
    `decompressAuto` and `detectFormat` directly. -/
theorem decompressAuto_compressAuto_gzip (data : ByteArray) (level : UInt8)
    (maxOutputSize : Nat) (hsize : data.size ≤ maxOutputSize) :
    decompressAuto (compressAuto data .gzip level) maxOutputSize = .ok data := by
  show decompressAuto (GzipEncode.compress data level) maxOutputSize = .ok data
  obtain ⟨h0, h1, -, -⟩ := GzipEncode.compress_header_bytes data level
  have h2 : (GzipEncode.compress data level).size ≥ 2 := by
    rw [GzipEncode.compress_size]; omega
  rw [getElem!_pos _ 0 (by omega)] at h0
  rw [getElem!_pos _ 1 (by omega)] at h1
  have hdet : detectFormat (GzipEncode.compress data level) = .gzip := by
    simp [detectFormat, h2, h0, h1]
  simp only [decompressAuto, hdet]
  exact gzip_decompress_compress data level maxOutputSize hsize

/-- **Round trip through auto-detection, zlib.** Proved from the definitions of
    `decompressAuto` and `detectFormat` directly. -/
theorem decompressAuto_compressAuto_zlib (data : ByteArray) (level : UInt8)
    (maxOutputSize : Nat) (hsize : data.size ≤ maxOutputSize) :
    decompressAuto (compressAuto data .zlib level) maxOutputSize = .ok data := by
  show decompressAuto (ZlibEncode.compress data level) maxOutputSize = .ok data
  have h2 : (ZlibEncode.compress data level).size ≥ 2 := by
    rw [ZlibEncode.compress_size]; omega
  have hcmf := ZlibEncode.compress_cmf data level
  have hchk := ZlibEncode.compress_header_check data level
  have g0 : (ZlibEncode.compress data level)[0]! = (ZlibEncode.compress data level)[0] :=
    getElem!_pos _ 0 (by omega)
  have g1 : (ZlibEncode.compress data level)[1]! = (ZlibEncode.compress data level)[1] :=
    getElem!_pos _ 1 (by omega)
  rw [g0] at hcmf
  simp only [g0, g1, beq_iff_eq] at hchk
  have hdet : detectFormat (ZlibEncode.compress data level) = .zlib := by
    rw [hcmf] at hchk
    simp only [detectFormat, h2, ↓reduceDIte, hcmf]
    have hne : ((120 : UInt8) == 31) = false := by decide
    have hcm : ((120 : UInt8) &&& 0x0F == 8) = true := by decide
    simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcm, hchk, Bool.true_and,
      beq_self_eq_true]
  simp only [decompressAuto, hdet]
  exact zlib_decompress_compress data level maxOutputSize hsize

end Zip.Native
