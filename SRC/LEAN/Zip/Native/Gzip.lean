import Zip.Native.Inflate
import Zip.Native.InflateTreeFree
import Zip.Native.InflateFast
import Zip.Native.DeflateDynamic
import Zip.Native.Crc32
import Zip.Native.Adler32
import ZipCommon.Binary

/-!
  Pure Lean gzip (RFC 1952) and zlib (RFC 1950) compression and decompression.

  Compression wraps native DEFLATE output with gzip/zlib framing headers,
  trailers, and checksums. Decompression parses the framing, inflates the
  DEFLATE stream, and verifies checksums.
-/

namespace Zip.Native

namespace GzipDecode

/-- Absolute ceiling on the exact-size fastloop's speculative presize allocation,
    mirroring lean-archive's `Archive.nativePresizeCap`. A member whose declared decompressed
    size (gzip trailer `ISIZE`) exceeds this keeps the push decoder rather than
    pre-extending a large buffer up front. -/
def presizeCap : Nat := 64 * 1024 * 1024

/-- Scan forward from `pos` in `data` for the next zero byte (NUL).
    Returns the index of the zero byte, or `data.size` if none is found. -/
def scanToZero (data : ByteArray) (pos : Nat) : Nat :=
  if h : pos < data.size then
    if data[pos] == 0 then pos
    else scanToZero data (pos + 1)
  else pos
termination_by data.size - pos

/-- DEFLATE cannot expand by more than 1032:1 (a 258-byte match costs at least
    2 bits), so a trailer `ISIZE` above `1032 * input size` is necessarily forged.
    Used to bound the speculative presize by the size of the input actually supplied. -/
def maxExpansion : Nat := 1032

/-- Does a gzip member (magic bytes `1f 8b`) start at `pos`? -/
def hasMagic (data : ByteArray) (pos : Nat) : Bool :=
  pos + 2 ≤ data.size && data[pos]! == 0x1f && data[pos + 1]! == 0x8b

/-- Walk the member header starting at `pos` (RFC 1952 §2.3) and return the
    offset just past its last field — not yet checked against the input size
    (see `parseHeader`). -/
def parseHeaderFields (data : ByteArray) (pos : Nat) : Except String Nat := do
  if pos + 10 > data.size then throw "Gzip: truncated header"
  let cm := data[pos + 2]!
  let flg := data[pos + 3]!
  unless cm == 8 do throw "Gzip: unsupported compression method"
  unless flg &&& 0xE0 == 0 do throw "Gzip: reserved flag bits set"
  -- Skip MTIME (4), XFL (1), OS (1)
  let mut p := pos + 10
  -- FEXTRA
  if flg &&& 0x04 != 0 then
    if p + 2 > data.size then throw "Gzip: truncated FEXTRA length"
    let xlen := (Binary.readUInt16LE data p).toNat
    p := p + 2 + xlen
  -- FNAME (null-terminated)
  if flg &&& 0x08 != 0 then
    p := scanToZero data p
    p := p + 1 -- skip NUL
  -- FCOMMENT (null-terminated)
  if flg &&& 0x10 != 0 then
    p := scanToZero data p
    p := p + 1
  -- FHCRC: CRC-16 of the header bytes so far
  if flg &&& 0x02 != 0 then
    if p + 2 > data.size then throw "Gzip: header extends past end of input"
    let expected := Binary.readUInt16LE data p
    let actual := (Crc32.Native.crc32 0 (data.extract pos p)).toUInt16
    unless actual == expected do throw "Gzip: header CRC mismatch"
    p := p + 2
  return p

/-- Parse the member header starting at `pos` (RFC 1952 §2.3) and return the
    offset of the DEFLATE stream that follows it.

    Rejects a header shorter than the 10 fixed bytes, a compression method other
    than 8, any reserved `FLG` bit (bits 5–7 — §2.3.1.2: "a compliant decompressor
    must give an error indication if any reserved bit is non-zero"), optional fields
    that run past the input, and an `FHCRC` (the low 16 bits of the CRC-32 of all
    header bytes before it) that does not match. -/
def parseHeader (data : ByteArray) (pos : Nat) : Except String Nat := do
  let p ← parseHeaderFields data pos
  if p > data.size then throw "Gzip: header extends past end of input"
  return p

/-- Decode one gzip member whose header starts at `pos`: parse the header, inflate
    at most `memberMax` bytes, and verify the CRC-32 / ISIZE trailer. Returns the
    member's data and the offset just past its trailer.

    Exact-size fastloop for the single-member case (tar.gz, the dominant real
    workload). For a stream with exactly one member, the trailing 8 bytes are
    this member's trailer, so `ISIZE = readUInt32LE data (size - 4)` is the
    exact decompressed length. We attempt the verified branch-free `uset`
    fastloop (`inflateRawSized … (exact := true)`) only on the *first* member
    (`first`) — for a later member the trailing ISIZE is not this member's
    size — and only when the hint is bounded by `presizeCap`, by
    `maxExpansion * data.size` (so a forged ISIZE on a tiny input cannot force a
    large allocation), and by the member budget. The `memberMax < UInt32.size`
    conjunct keeps ISIZE (which is the size *mod 2^32*) a genuinely exact hint.
    The `USize` conjuncts are exactly the hypotheses of
    `Zip.Native.inflateRawSized_agrees`, so the choice of decoder never changes
    the decoded bytes or the returned `endPos` — unconditionally
    (`Zip.Native.GzipDecode.inflateMember_eq`). A wrong hint makes the fastloop's
    exact-size contract reject and fall back to the push `inflateRaw`. Above
    `presizeCap` a plausible ISIZE (bounded by the input size and the budget as
    above) only reserves capacity for the push decoder, which saves the copies of
    a buffer that grows by doubling. The CRC32 / ISIZE trailer checks below stay
    integrity checks, not soundness backstops. -/
def decompressMember (data : ByteArray) (pos memberMax : Nat) (first : Bool) :
    Except String (ByteArray × Nat) := do
  let start ← parseHeader data pos
  let (decompressed, endPos) ←
    if first then
      let isize := (Binary.readUInt32LE data (data.size - 4)).toNat
      let plausible := isize ≤ maxExpansion * data.size && isize ≤ memberMax
      let exact := isize ≤ presizeCap && plausible && memberMax < UInt32.size
        && memberMax < USize.size && data.size < USize.size
      Inflate.inflateRawSized data start memberMax
        (sizeHint := if plausible then isize else 0) (exact := exact)
    else
      Inflate.inflateRaw data start memberMax
  -- Parse trailer: CRC32 (4 bytes LE) + ISIZE (4 bytes LE)
  if endPos + 8 > data.size then throw "Gzip: truncated trailer"
  let expectedCrc := Binary.readUInt32LE data endPos
  let expectedSize := Binary.readUInt32LE data (endPos + 4)
  -- Verify CRC32
  let actualCrc := Crc32.Native.crc32 0 decompressed
  unless actualCrc == expectedCrc do
    throw s!"Gzip: CRC32 mismatch: expected {expectedCrc}, got {actualCrc}"
  -- Verify size (mod 2^32)
  let actualSize := decompressed.size.toUInt32
  unless actualSize == expectedSize do
    throw s!"Gzip: size mismatch: expected {expectedSize}, got {actualSize}"
  return (decompressed, endPos + 8)

/-- `result ++ member`, without copying `member` when `result` is empty (the usual file
    has one member). -/
def appendMember (result member : ByteArray) : ByteArray :=
  if result.size = 0 then member else result ++ member

@[simp] theorem appendMember_eq (result member : ByteArray) :
    appendMember result member = result ++ member := by
  unfold appendMember
  split
  · rename_i h
    rw [ByteArray.size_eq_zero_iff.mp h, ByteArray.empty_append]
  · rfl

/-- Member loop of `decompress`. `fuel` bounds the number of members still
    allowed (it exists for termination: `decompress` passes the input size, and a
    member is at least 18 bytes, so it never runs out on a real stream);
    `result` accumulates the output; `first` is true only before the first member
    has been decoded.

    The stream ends at the end of input **or** at the first position (after at
    least one member) where no gzip magic starts — trailing bytes that are not a
    gzip member are ignored, however many there are (as `gzip(1)` does). Bytes
    that do start with the magic must form a complete, valid member. -/
def decompressLoop (data : ByteArray) (maxOutputSize : Nat) (fuel pos : Nat)
    (result : ByteArray) (first : Bool) : Except String ByteArray :=
  if pos ≥ data.size then .ok result
  else if !hasMagic data pos then
    if first then .error "Gzip: invalid magic bytes" else .ok result
  else
    match fuel with
    | 0 => .error "Gzip: too many concatenated members"
    | fuel + 1 => do
      -- Cap each member to the remaining budget so the total stays within
      -- `maxOutputSize`.
      let (decompressed, pos') ←
        decompressMember data pos (maxOutputSize - result.size) first
      let result := appendMember result decompressed
      if result.size > maxOutputSize then
        throw "Gzip: total output exceeds maximum size"
      decompressLoop data maxOutputSize fuel pos' result false

/-- Decompress a gzip stream (RFC 1952). Supports any number of concatenated
    members (RFC 1952 §2.2). Returns the members' data in order.

    `maxOutputSize` (default 1 GiB) caps the *total* output across all
    concatenated members as a zip-bomb guard; a successful result never exceeds
    it (`Zip.Native.GzipDecode.decompress_size_le`). Unlike the FFI path, where
    `maxDecompressedSize := 0` means unlimited, here `0` rejects any
    non-empty output (the inner inflate guards compare
    `output.size + len > maxOutputSize`). The outer-loop guard raises an
    `Except` error containing `"Gzip: total output exceeds maximum size"`;
    the inner per-member `Inflate.inflateRaw` call also enforces the
    bound and may surface `"Inflate: output exceeds maximum size"` first.

    Decoding what `GzipEncode.compress` produced returns the original data
    (`Zip.Native.gzip_decompress_compress`). -/
def decompress (data : ByteArray) (maxOutputSize : Nat := 1024 * 1024 * 1024) :
    Except String ByteArray :=
  if data.size < 10 then .error "Gzip: input too short for gzip header"
  else decompressLoop data maxOutputSize data.size 0 .empty true

end GzipDecode

namespace GzipEncode

/-- Compress data to gzip format (RFC 1952).
    Level 0 writes stored blocks. Levels 1 (fastest) to 10 search harder for
    matches as the level rises; levels above 10 behave as 10. The block type
    (stored, fixed Huffman or dynamic Huffman) is chosen per input, not fixed by
    the level. -/
def compress (data : ByteArray) (level : UInt8 := 1) : ByteArray :=
  let deflated := Deflate.deflateRaw data level
  -- Gzip header: ID1=0x1f, ID2=0x8b, CM=8, FLG=0, MTIME=0, XFL, OS=255
  let xfl : UInt8 := if level == 0 then 0x00 else if level ≥ 5 then 0x02 else 0x04
  let header := ByteArray.mk #[0x1f, 0x8b, 8, 0, 0, 0, 0, 0, xfl, 0xFF]
  -- CRC32 of uncompressed data (4 bytes LE)
  let crc := Crc32.Native.crc32 0 data
  -- ISIZE: original size mod 2^32 (4 bytes LE)
  let isize := data.size.toUInt32
  let trailer := ByteArray.mk #[
    (crc &&& 0xFF).toUInt8, ((crc >>> 8) &&& 0xFF).toUInt8,
    ((crc >>> 16) &&& 0xFF).toUInt8, ((crc >>> 24) &&& 0xFF).toUInt8,
    (isize &&& 0xFF).toUInt8, ((isize >>> 8) &&& 0xFF).toUInt8,
    ((isize >>> 16) &&& 0xFF).toUInt8, ((isize >>> 24) &&& 0xFF).toUInt8
  ]
  header ++ deflated ++ trailer

end GzipEncode

namespace ZlibDecode

/-- Decompress a zlib stream (RFC 1950).
    Returns the decompressed data.

    The stream is the two-byte header, one DEFLATE stream and the four-byte
    Adler-32; any bytes after the Adler-32 are ignored (zlib streams, unlike
    gzip, do not concatenate).

    `maxOutputSize` (default 1 GiB) is forwarded to the inner
    `Inflate.inflateRaw`; this layer adds no separate guard. Unlike the
    FFI path, where `maxDecompressedSize := 0` means unlimited, here `0`
    rejects any non-empty output (the inflate guards compare
    `output.size + len > maxOutputSize`). Overflow raises an `Except`
    error containing `"Inflate: output exceeds maximum size"`. -/
def decompress (data : ByteArray) (maxOutputSize : Nat := 1024 * 1024 * 1024) :
    Except String ByteArray := do
  if hSz : data.size < 6 then throw "Zlib: input too short"
  else
    -- Parse header: CMF (1 byte) + FLG (1 byte)
    let cmf := data[0]
    let flg := data[1]
    -- Check header checksum
    let check := cmf.toUInt16 * 256 + flg.toUInt16
    unless check % 31 == 0 do throw "Zlib: header check failed"
    -- CM must be 8 (deflate)
    unless cmf &&& 0x0F == 8 do throw "Zlib: unsupported compression method"
    -- CINFO (window size) must be ≤ 7
    let cinfo := cmf >>> 4
    unless cinfo ≤ 7 do throw s!"Zlib: invalid window size {cinfo}"
    let mut pos : Nat := 2
    -- FDICT: preset dictionary (not supported)
    if flg &&& 0x20 != 0 then
      throw "Zlib: preset dictionaries not supported"
    -- Inflate
    let (decompressed, endPos) ← Inflate.inflateRaw data pos maxOutputSize
    pos := endPos
    -- Parse trailer: Adler32 (4 bytes big-endian)
    if hT : pos + 4 ≤ data.size then
      let b0 := data[pos].toUInt32
      let b1 := data[pos + 1].toUInt32
      let b2 := data[pos + 2].toUInt32
      let b3 := data[pos + 3].toUInt32
      let expectedAdler := (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3
      -- Verify Adler32
      let actualAdler := Adler32.Native.adler32 1 decompressed
      unless actualAdler == expectedAdler do
        throw s!"Zlib: Adler32 mismatch: expected {expectedAdler}, got {actualAdler}"
      return decompressed
    else
      throw "Zlib: truncated trailer"

end ZlibDecode

namespace ZlibEncode

/-- Compress data to zlib format (RFC 1950).
    Level 0 writes stored blocks. Levels 1 (fastest) to 10 search harder for
    matches as the level rises; levels above 10 behave as 10. The block type
    (stored, fixed Huffman or dynamic Huffman) is chosen per input, not fixed by
    the level. -/
def compress (data : ByteArray) (level : UInt8 := 1) : ByteArray :=
  let deflated := Deflate.deflateRaw data level
  -- CMF: CM=8 (deflate), CINFO=7 (32K window)
  let cmf : UInt8 := 0x78
  -- FLG: FLEVEL (bits 6-7) + FCHECK (bits 0-4) such that (CMF*256 + FLG) % 31 == 0
  -- FLEVEL: 0=fastest, 1=fast (1-4), 2=default (5-8), 3=maximum (9)
  let flevel : UInt8 := if level == 0 then 0x00
    else if level < 5 then 0x40
    else if level < 9 then 0x80
    else 0xC0
  let fcheck := (31 - ((cmf.toNat * 256 + flevel.toNat) % 31)) % 31
  let flg := flevel ||| fcheck.toUInt8
  let header := ByteArray.mk #[cmf, flg]
  -- Adler32 of uncompressed data (4 bytes big-endian)
  let adler := Adler32.Native.adler32 1 data
  let trailer := ByteArray.mk #[
    ((adler >>> 24) &&& 0xFF).toUInt8, ((adler >>> 16) &&& 0xFF).toUInt8,
    ((adler >>> 8) &&& 0xFF).toUInt8, (adler &&& 0xFF).toUInt8
  ]
  header ++ deflated ++ trailer

end ZlibEncode

/-- Format detected from the first bytes of a compressed stream. -/
inductive CompressFormat where
  | gzip
  | zlib
  | rawDeflate

/-- Detect the compression format from the first bytes.
    - Gzip: starts with 0x1f 0x8b
    - Zlib: first byte has CM=8 (low nibble), and header check passes
    - Raw deflate: fallback -/
def detectFormat (data : ByteArray) : CompressFormat :=
  if h : data.size ≥ 2 then
    if data[0] == 0x1f && data[1] == 0x8b then
      .gzip
    else
      let cmf := data[0]
      let flg := data[1]
      let check := cmf.toUInt16 * 256 + flg.toUInt16
      if cmf &&& 0x0F == 8 && check % 31 == 0 then .zlib
      else .rawDeflate
  else
    .rawDeflate

/-- Decompress data by auto-detecting the format (gzip, zlib, or raw deflate).

    `maxOutputSize` (default 1 GiB) is forwarded to whichever of
    `GzipDecode.decompress`, `ZlibDecode.decompress`, or `Inflate.inflate`
    the dispatch picks based on `detectFormat`. The surfaced error
    substring depends on the dispatch: `"Gzip: total output exceeds
    maximum size"` (gzip outer guard), or `"Inflate: output exceeds
    maximum size"` (zlib, raw deflate, or any inner inflate guard).
    Unlike the FFI path, where `maxDecompressedSize := 0` means unlimited,
    here `0` rejects any non-empty output. -/
def decompressAuto (data : ByteArray) (maxOutputSize : Nat := 1024 * 1024 * 1024) :
    Except String ByteArray :=
  match detectFormat data with
  | .gzip => GzipDecode.decompress data maxOutputSize
  | .zlib => ZlibDecode.decompress data maxOutputSize
  | .rawDeflate => Inflate.inflate data maxOutputSize

/-- Compress data with format selection.
    Default: gzip format, level 1 (the fastest compressing level; the block type is chosen
    per input). -/
def compressAuto (data : ByteArray)
    (format : CompressFormat := .gzip) (level : UInt8 := 1) :
    ByteArray :=
  match format with
  | .gzip => GzipEncode.compress data level
  | .zlib => ZlibEncode.compress data level
  | .rawDeflate => Deflate.deflateRaw data level

end Zip.Native
