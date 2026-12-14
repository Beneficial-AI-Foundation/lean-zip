import ZipTest.Helpers
import Zip.Native.Gzip

/-! Tests for the shipped gzip / zlib decoders (`GzipDecode.decompress`,
`ZlibDecode.decompress`): round trips at the edges, the member limit, the
trailing-data policy, reserved header flags, the header CRC, and the output limit. -/

open Zip.Native

namespace ZipTest.Containers

def expectOk (name : String) (r : Except String ByteArray) (expected : ByteArray) : IO Unit :=
  match r with
  | .ok out =>
    unless out == expected do
      throw (IO.userError s!"{name}: wrong output ({out.size} bytes, expected {expected.size})")
  | .error e => throw (IO.userError s!"{name}: unexpected error: {e}")

def expectError (name : String) (r : Except String ByteArray) (sub : String) : IO Unit :=
  match r with
  | .ok out => throw (IO.userError s!"{name}: expected error '{sub}', got {out.size} bytes")
  | .error e =>
    unless e.contains sub do
      throw (IO.userError s!"{name}: expected error containing '{sub}', got: {e}")

/-- Deterministic test data: compressible text with some variation. -/
def sample (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push ((i * 31 + i / 7 % 13 * 5) % 251).toUInt8
  return out

def repeatBytes (b : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for _ in [:n] do out := out ++ b
  return out

/-- A gzip member for `data` whose header carries `flg` and the given optional
    fields (placed verbatim after the 10 fixed bytes). -/
def memberWith (data : ByteArray) (flg : UInt8) (optional : ByteArray) : ByteArray :=
  let c := GzipEncode.compress data 6
  ByteArray.mk #[0x1f, 0x8b, 8, flg, 0, 0, 0, 0, 0, 0xFF] ++ optional ++ c.extract 10 c.size

def tests : IO Unit := do
  let inputs := [ByteArray.empty, ByteArray.mk #[42], sample 1000, sample 200000]
  -- Round trips through the shipped decoders, every level class
  for data in inputs do
    for level in [0, 1, 3, 5, 6, 9] do
      let name := s!"size {data.size} level {level}"
      expectOk s!"gzip {name}" (GzipDecode.decompress (GzipEncode.compress data level)) data
      expectOk s!"zlib {name}" (ZlibDecode.decompress (ZlibEncode.compress data level)) data
      expectOk s!"auto gzip {name}" (decompressAuto (GzipEncode.compress data level)) data
      expectOk s!"auto zlib {name}" (decompressAuto (ZlibEncode.compress data level)) data
  let data := sample 300
  let gz := GzipEncode.compress data 6

  -- No member cap: RFC 1952 §2.2 allows any number of concatenated members
  let one := GzipEncode.compress (ByteArray.mk #[7]) 1
  for n in [1000, 1001, 5000] do
    expectOk s!"{n} members" (GzipDecode.decompress (repeatBytes one n))
      (repeatBytes (ByteArray.mk #[7]) n)
  -- The stored-block member with payload "123456789" and its published CRC, 1001 times
  let m := ByteArray.mk #[0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 0xff,
    1, 9, 0, 0xf6, 0xff, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39,
    0x26, 0x39, 0xf4, 0xcb, 9, 0, 0, 0]
  expectOk "1001 foreign members" (GzipDecode.decompress (repeatBytes m 1001))
    (repeatBytes "123456789".toUTF8 1001)
  expectOk "two members" (GzipDecode.decompress (gz ++ gz)) (data ++ data)

  -- Trailing data that is not a gzip member is ignored, whatever its length
  for n in [1, 2, 5, 9, 10, 12, 18, 100] do
    expectOk s!"{n} trailing zero bytes" (GzipDecode.decompress (gz ++ repeatBytes (ByteArray.mk #[0]) n)) data
    expectOk s!"{n} trailing junk bytes" (GzipDecode.decompress (gz ++ repeatBytes (ByteArray.mk #[0xAB]) n)) data
  expectOk "lone 0x1f after member" (GzipDecode.decompress (gz ++ ByteArray.mk #[0x1f])) data
  -- ... but bytes that start a member must be a complete, valid one
  expectError "truncated second member" (GzipDecode.decompress (gz ++ gz.extract 0 5))
    "truncated header"
  expectError "corrupt second member" (GzipDecode.decompress (gz ++ gz.extract 0 (gz.size - 1)))
    "Gzip"
  expectError "bad magic" (GzipDecode.decompress (repeatBytes (ByteArray.mk #[0]) 20))
    "invalid magic"
  expectError "short input" (GzipDecode.decompress (gz.extract 0 9)) "too short"

  -- Reserved FLG bits must be zero (RFC 1952 §2.3.1.2)
  for flg in [0x20, 0x40, 0x80, 0xE0] do
    expectError s!"reserved flag {flg}" (GzipDecode.decompress (memberWith data flg.toUInt8 .empty))
      "reserved flag bits"

  -- Optional fields: FNAME, FCOMMENT, FEXTRA
  let name := "a.txt".toUTF8.push 0
  expectOk "FNAME" (GzipDecode.decompress (memberWith data 0x08 name)) data
  expectOk "FNAME+FCOMMENT" (GzipDecode.decompress (memberWith data 0x18 (name ++ name))) data
  expectOk "FEXTRA" (GzipDecode.decompress (memberWith data 0x04 (ByteArray.mk #[3, 0, 1, 2, 3]))) data
  expectError "unterminated FNAME"
    (GzipDecode.decompress (ByteArray.mk #[0x1f, 0x8b, 8, 0x08, 0, 0, 0, 0, 0, 0xFF, 65, 66]))
    "header extends past end"

  -- FHCRC is verified: low 16 bits of the CRC-32 of the header before it
  let hdr := ByteArray.mk #[0x1f, 0x8b, 8, 0x0A, 0, 0, 0, 0, 0, 0xFF] ++ name
  let crc := Crc32.Native.crc32 0 hdr
  let good := ByteArray.mk #[crc.toUInt8, (crc >>> 8).toUInt8]
  let bad := ByteArray.mk #[crc.toUInt8 ^^^ 1, (crc >>> 8).toUInt8]
  expectOk "FHCRC good" (GzipDecode.decompress (memberWith data 0x0A (name ++ good))) data
  expectError "FHCRC bad" (GzipDecode.decompress (memberWith data 0x0A (name ++ bad)))
    "header CRC mismatch"

  -- Trailer integrity
  let flip (b : ByteArray) (i : Nat) : ByteArray := b.set! i (b[i]! ^^^ 0x01)
  expectError "CRC corrupted" (GzipDecode.decompress (flip gz (gz.size - 8))) "CRC32 mismatch"
  expectError "ISIZE corrupted" (GzipDecode.decompress (flip gz (gz.size - 4))) "size mismatch"
  -- A forged, huge ISIZE is only a hint: it is rejected by the check, not trusted
  let forged := (((gz.set! (gz.size - 4) 0).set! (gz.size - 3) 0).set! (gz.size - 2) 0).set!
    (gz.size - 1) 4
  expectError "ISIZE forged to 64 MiB" (GzipDecode.decompress forged) "size mismatch"

  -- Output limit: enforced, and exactly-fitting output is accepted
  expectOk "limit = size" (GzipDecode.decompress gz data.size) data
  expectError "limit = size - 1" (GzipDecode.decompress gz (data.size - 1)) "exceeds maximum size"
  expectError "limit across members" (GzipDecode.decompress (gz ++ gz) (2 * data.size - 1))
    "exceeds maximum size"
  let zl := ZlibEncode.compress data 6
  expectOk "zlib limit = size" (ZlibDecode.decompress zl data.size) data
  expectError "zlib limit = size - 1" (ZlibDecode.decompress zl (data.size - 1))
    "exceeds maximum size"
  expectError "zlib Adler corrupted" (ZlibDecode.decompress (flip zl (zl.size - 1)))
    "Adler32 mismatch"
  expectError "zlib FDICT" (ZlibDecode.decompress ((zl.set! 1 0xBB))) "preset dictionaries"

  -- Format selection round trips, raw DEFLATE included
  for d in inputs do
    for level in [0, 1, 6, 9] do
      expectOk s!"auto raw size {d.size} level {level}"
        (decompressAuto (compressAuto d .rawDeflate level)) d
      expectOk s!"InflateBuf size {d.size} level {level}"
        (InflateBuf.inflate (Deflate.deflateRaw d level)) d
  expectError "InflateBuf limit" (InflateBuf.inflate (Deflate.deflateRaw data 6) (data.size - 1))
    "exceeds maximum size"
  -- Adler-32 past the modulus (300 x FF), zlib's value
  unless Adler32.Native.adler32 1 (repeatBytes (ByteArray.mk #[0xFF]) 300) == 0xB90F2AE4 do
    throw (IO.userError "adler32 wrap check value")
  -- Published checksum values
  unless Crc32.Native.crc32 0 "123456789".toUTF8 == 0xCBF43926 do
    throw (IO.userError "crc32 check value")
  unless Adler32.Native.adler32 1 "Wikipedia".toUTF8 == 0x11E60398 do
    throw (IO.userError "adler32 check value")
  IO.println "Containers: ok"

end ZipTest.Containers
