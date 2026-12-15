import Zip.Native.Adler32
import Zip.Native.DeflateDynamic
import Zip.Native.Gzip

/-!
# Zlib format (secondary)

The bytes the zlib compressor writes around the compressed data follow the zlib format (RFC 1950).
These are SECONDARY specs: other specs' proofs use them (see `SRC/LEAN/SPEC/DEPENDENCIES.md`).
-/

namespace ZipSpec

/--SECONDARY SPEC
The first two bytes of every zlib file the library writes pass the zlib header check: the first byte
times 256 plus the second is a multiple of 31.
-/
def zlib_header_check : Prop :=
  ∀ (data : ByteArray) (level : UInt8),
    let c := Zip.Native.ZlibEncode.compress data level
    (c[0]!.toUInt16 * (256 : UInt16) + c[1]!.toUInt16) % (31 : UInt16) == (0 : UInt16)

/--SECONDARY SPEC
The four bytes right after the compressed data in a zlib file the library writes are the value of
the library's adler32 function on the original data, most significant byte first. That this function
is the standard Adler-32 is the spec adler32_correct.
-/
def zlib_trailer_adler32 : Prop :=
  ∀ (data : ByteArray) (level : UInt8),
    let c := Zip.Native.ZlibEncode.compress data level
    let ep := 2 + (Zip.Native.Deflate.deflateRaw data level).size
    (c[ep]!.toUInt32 <<< 24 ||| c[ep + 1]!.toUInt32 <<< 16 |||
     c[ep + 2]!.toUInt32 <<< 8 ||| c[ep + 3]!.toUInt32) =
    Adler32.Native.adler32 1 data

end ZipSpec
