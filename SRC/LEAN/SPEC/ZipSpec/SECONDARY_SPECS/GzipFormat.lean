import Zip.Native.Crc32
import Zip.Native.DeflateDynamic
import Zip.Native.Gzip
import ZipCommon.Binary

/-!
# Gzip format (secondary)

The bytes the gzip compressor writes around the compressed data follow the gzip format (RFC 1952).
These are SECONDARY specs: other specs' proofs use them (see `SRC/LEAN/SPEC/DEPENDENCIES.md`).
-/

namespace ZipSpec

/--SECONDARY SPEC
Every gzip file the library writes starts with the bytes 1F 8B 08 00: the gzip signature, DEFLATE as
the compression method, and no optional header fields.
-/
def gzip_header_bytes : Prop :=
  ∀ (data : ByteArray) (level : UInt8),
    (Zip.Native.GzipEncode.compress data level)[0]! = 0x1f ∧
    (Zip.Native.GzipEncode.compress data level)[1]! = 0x8b ∧
    (Zip.Native.GzipEncode.compress data level)[2]! = 8 ∧
    (Zip.Native.GzipEncode.compress data level)[3]! = 0

/--SECONDARY SPEC
The first four bytes after the compressed data in a gzip file the library writes are the CRC-32
checksum of the original data, least significant byte first.
-/
def gzip_trailer_crc32 : Prop :=
  ∀ (data : ByteArray) (level : UInt8),
    Binary.readUInt32LE (Zip.Native.GzipEncode.compress data level)
      (10 + (Zip.Native.Deflate.deflateRaw data level).size) =
    Crc32.Native.crc32 0 data

/--SECONDARY SPEC
The last four bytes of a gzip file the library writes are the length of the original data in bytes
(the remainder after dividing by 2^32), least significant byte first.
-/
def gzip_trailer_isize : Prop :=
  ∀ (data : ByteArray) (level : UInt8),
    Binary.readUInt32LE (Zip.Native.GzipEncode.compress data level)
      (10 + (Zip.Native.Deflate.deflateRaw data level).size + 4) =
    data.size.toUInt32

end ZipSpec
