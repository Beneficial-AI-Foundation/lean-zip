import Zip.Native.Adler32
import Zip.Native.Crc32
import Zip.Native.DeflateDynamic
import Zip.Native.Gzip
import Zip.Spec.Deflate

/-!
# Compressed output

What the compressors write is exactly one well-formed file of the format, with nothing added before
or after it.
-/

namespace ZipSpec

/--PRIMARY SPEC
For any data and any compression level, the output of the library's DEFLATE compressor (deflateRaw)
is exactly one valid DEFLATE stream for that data according to the formal model of the DEFLATE
standard: the model decodes it to the data, and nothing follows the final block except the unused
padding bits of the last byte.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 91 bv_decide axioms
(bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not with
the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1951 section 1.4 (a compliant compressor must produce data that conforms to the
specification) and section 3.2.3 (BFINAL marks the last block of the data set).
-/
def deflate_output_is_one_valid_stream : Prop :=
  ∀ (data : ByteArray) (level : UInt8),
    Deflate.Spec.IsValidStreamFor (Zip.Native.Deflate.deflateRaw data level) data

/--PRIMARY SPEC
Every gzip file the library writes consists of exactly three parts and nothing else: the ten header
bytes 1F 8B 08 00 00 00 00 00 XFL FF (signature, DEFLATE method, no optional fields, no timestamp, a
compression-level hint XFL that is 00 at level 0, 04 at levels 1 to 4 and 02 at level 5 and above,
unknown operating system); the output of the
DEFLATE compressor; and eight trailer bytes holding the CRC-32 of the original data and then its
length in bytes (the remainder after dividing by 2^32), each least significant byte first.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 2 bv_decide axioms
(bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not with
the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1952 section 2.2 (nothing before, between or after members), section 2.3 (member
layout: ID1, ID2, CM, FLG, MTIME, XFL, OS, compressed blocks, CRC32, ISIZE), section 2.3.1 (the
meaning of each field) and section 2.3.1.2 (what a compliant compressor must set).
-/
def gzip_output_layout : Prop :=
  ∀ (data : ByteArray) (level : UInt8),
    Zip.Native.GzipEncode.compress data level =
      ByteArray.mk #[0x1f, 0x8b, 8, 0, 0, 0, 0, 0,
          (if level = 0 then 0x00 else if 5 ≤ level then 0x02 else 0x04), 0xFF]
        ++ Zip.Native.Deflate.deflateRaw data level
        ++ ByteArray.mk #[
          (Crc32.Native.crc32 0 data &&& 0xFF).toUInt8,
          ((Crc32.Native.crc32 0 data >>> 8) &&& 0xFF).toUInt8,
          ((Crc32.Native.crc32 0 data >>> 16) &&& 0xFF).toUInt8,
          ((Crc32.Native.crc32 0 data >>> 24) &&& 0xFF).toUInt8,
          (data.size.toUInt32 &&& 0xFF).toUInt8,
          ((data.size.toUInt32 >>> 8) &&& 0xFF).toUInt8,
          ((data.size.toUInt32 >>> 16) &&& 0xFF).toUInt8,
          ((data.size.toUInt32 >>> 24) &&& 0xFF).toUInt8]

/--PRIMARY SPEC
Every zlib file the library writes consists of exactly three parts and nothing else: the two header
bytes 78 FLG (DEFLATE with a 32 KiB window), where FLG makes the header pass the zlib check (the two
bytes read as one number are divisible by 31) and says there is no preset dictionary; the output of
the DEFLATE compressor; and four trailer bytes holding the Adler-32 of the original data, most
significant byte first.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 2 bv_decide axioms
(bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not with
the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1950 section 2.2 (CMF, FLG with its FCHECK and FDICT bits, compressed data, then
ADLER32 most significant byte first) and section 2.3 (a compliant compressor must produce correct
CMF, FLG and ADLER32).
-/
def zlib_output_layout : Prop :=
  ∀ (data : ByteArray) (level : UInt8), ∃ flg : UInt8,
    (0x78 * 256 + flg.toNat) % 31 = 0 ∧ flg &&& 0x20 = 0 ∧
    Zip.Native.ZlibEncode.compress data level =
      ByteArray.mk #[0x78, flg]
        ++ Zip.Native.Deflate.deflateRaw data level
        ++ ByteArray.mk #[
          ((Adler32.Native.adler32 1 data >>> 24) &&& 0xFF).toUInt8,
          ((Adler32.Native.adler32 1 data >>> 16) &&& 0xFF).toUInt8,
          ((Adler32.Native.adler32 1 data >>> 8) &&& 0xFF).toUInt8,
          (Adler32.Native.adler32 1 data &&& 0xFF).toUInt8]

end ZipSpec
