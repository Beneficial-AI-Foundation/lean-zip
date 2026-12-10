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
-/
def deflate_output_is_one_valid_stream : Prop :=
  ∀ (data : ByteArray) (level : UInt8),
    Deflate.Spec.IsValidStreamFor (Zip.Native.Deflate.deflateRaw data level) data

/--PRIMARY SPEC
Every gzip file the library writes consists of exactly three parts and nothing else: the ten header
bytes 1F 8B 08 00 00 00 00 00 XFL FF (signature, DEFLATE method, no optional fields, no timestamp, a
compression-level hint, unknown operating system); the output of the DEFLATE compressor; and eight
trailer bytes holding the CRC-32 of the original data and then its length in bytes (the remainder
after dividing by 2^32), each least significant byte first.
-/
def gzip_output_layout : Prop :=
  ∀ (data : ByteArray) (level : UInt8), ∃ xfl : UInt8,
    Zip.Native.GzipEncode.compress data level =
      ByteArray.mk #[0x1f, 0x8b, 8, 0, 0, 0, 0, 0, xfl, 0xFF]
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
bytes 78 FLG (DEFLATE with a 32 KiB window), where FLG makes the header pass the zlib check
(the two bytes read as one number are divisible by 31) and says there is no preset dictionary; the
output of the DEFLATE compressor; and four trailer bytes holding the Adler-32 of the original data,
most significant byte first.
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
