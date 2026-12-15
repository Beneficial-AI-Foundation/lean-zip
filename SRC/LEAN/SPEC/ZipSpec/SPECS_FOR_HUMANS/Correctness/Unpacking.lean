import Zip.Native.Adler32
import Zip.Native.Crc32
import Zip.Native.Gzip
import Zip.Native.InflateTreeFree

/-!
# Unpacking any file

What the zlib and gzip unpackers return on *any* input, not only on files this library wrote: when
they succeed, with what, and that a wrong checksum or length field is rejected. The DEFLATE part is
stated through `Inflate.inflateRaw`, the library's DEFLATE decoder started at a byte offset.
-/

namespace ZipSpec

/--PRIMARY SPEC
For any input and any size limit, the library's zlib unpacker (ZlibDecode.decompress) succeeds with
a given output exactly when all of the following hold: the input has at least six bytes; its first
two bytes pass the zlib header check (read as one number they are divisible by 31); the compression
method is 8; the window-size field is at most 7; no preset dictionary is requested; the library's
DEFLATE decoder, started at the third byte with the same size limit, returns that output; at least
four bytes follow the DEFLATE stream; and those four bytes, most significant first, are the
Adler-32 checksum of the output. So a file with a wrong Adler-32 is rejected, and so is every file
that breaks one of the other conditions. Bytes after the checksum are ignored.

Trust: only Lean's kernel and its three standard axioms.

RFC reference: RFC 1950 section 2.2 (data format: CMF, FLG with FCHECK and FDICT, compressed data,
ADLER32) and section 2.3 (a compliant decompressor must check CMF, FLG and ADLER32 and give an error
if one is wrong).
-/
def zlib_unpack_exact : Prop :=
  ∀ (data : ByteArray) (maxOutputSize : Nat) (out : ByteArray),
    Zip.Native.ZlibDecode.decompress data maxOutputSize = .ok out ↔
      6 ≤ data.size ∧
      (data[0]!.toNat * 256 + data[1]!.toNat) % 31 = 0 ∧
      data[0]! &&& 0x0F = 8 ∧ data[0]! >>> 4 ≤ 7 ∧ data[1]! &&& 0x20 = 0 ∧
      ∃ endPos, Zip.Native.Inflate.inflateRaw data 2 maxOutputSize = .ok (out, endPos) ∧
        endPos + 4 ≤ data.size ∧
        Adler32.Native.adler32 1 out =
          (data[endPos]!.toUInt32 <<< 24) ||| (data[endPos + 1]!.toUInt32 <<< 16) |||
            (data[endPos + 2]!.toUInt32 <<< 8) ||| data[endPos + 3]!.toUInt32

/--PRIMARY SPEC
This spec has three parts. First, for any input, the library's gzip unpacker decodes one member
(GzipDecode.decompressMember) to a given output exactly when the member's header parses, the
library's DEFLATE decoder started right after the header returns that output, at least eight bytes
follow the DEFLATE stream, the first four of them (least significant byte first) are the CRC-32 of
the output, and the next four are the length of the output (the remainder after dividing by 2^32);
the member then ends right after those eight bytes. Parsing a member's header does not look at its
two signature bytes; the whole-file unpacker checks those before each member. Second, whatever file
the unpacker GzipDecode.decompress accepts starts with the bytes 1F 8B and has a first member that
decodes in the sense of the first part, so a file whose first member has a bad header, a DEFLATE
stream that does not decode, a wrong CRC-32 or a wrong length field makes it return an error. Third,
for a gzip file with a single member (the input starts with 1F 8B, its header parses, the DEFLATE
decoder returns some output, and what follows the eight trailer bytes is the end of the input or
does not start with 1F 8B), the unpacker returns a result exactly when the eight trailer bytes are
present and hold the CRC-32 and the length of that output, and the result is then that output and
nothing else. This spec does not describe files with several members beyond the first two parts.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 59 bv_decide axioms
(bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not with
the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1952 section 2.3 (member format: header, compressed blocks, CRC32, ISIZE),
section 2.3.1 (CRC32 is the CRC-32 of the uncompressed data and ISIZE its size modulo 2^32) and
section 2.3.1.2 (what a compliant decompressor must check).
-/
def gzip_unpack_exact : Prop :=
  (∀ (data : ByteArray) (pos memberMax : Nat) (first : Bool) (out : ByteArray) (next : Nat),
    Zip.Native.GzipDecode.decompressMember data pos memberMax first = .ok (out, next) ↔
      ∃ start endPos, Zip.Native.GzipDecode.parseHeader data pos = .ok start ∧
        Zip.Native.Inflate.inflateRaw data start memberMax = .ok (out, endPos) ∧
        endPos + 8 ≤ data.size ∧
        Crc32.Native.crc32 0 out = Binary.readUInt32LE data endPos ∧
        out.size.toUInt32 = Binary.readUInt32LE data (endPos + 4) ∧
        next = endPos + 8) ∧
  (∀ (data : ByteArray) (maxOutputSize : Nat) (result : ByteArray),
    Zip.Native.GzipDecode.decompress data maxOutputSize = .ok result →
      Zip.Native.GzipDecode.hasMagic data 0 = true ∧
      ∃ out next, Zip.Native.GzipDecode.decompressMember data 0 maxOutputSize true
        = .ok (out, next)) ∧
  (∀ (data : ByteArray) (maxOutputSize : Nat) (out result : ByteArray) (start endPos : Nat),
    Zip.Native.GzipDecode.hasMagic data 0 = true →
    Zip.Native.GzipDecode.parseHeader data 0 = .ok start →
    Zip.Native.Inflate.inflateRaw data start maxOutputSize = .ok (out, endPos) →
    (data.size ≤ endPos + 8 ∨ Zip.Native.GzipDecode.hasMagic data (endPos + 8) = false) →
      (Zip.Native.GzipDecode.decompress data maxOutputSize = .ok result ↔
        result = out ∧ endPos + 8 ≤ data.size ∧
        Crc32.Native.crc32 0 out = Binary.readUInt32LE data endPos ∧
        out.size.toUInt32 = Binary.readUInt32LE data (endPos + 4)))

end ZipSpec
