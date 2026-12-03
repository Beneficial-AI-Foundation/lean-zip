import Zip.Native.DeflateDynamic
import Zip.Native.InflateTreeFree
import Zip.Spec.GzipCorrect
import Zip.Spec.ZlibCorrect

/-!
# Round trip

Compressing data and decompressing the result gives back exactly the original data, in each of the
three formats the library writes: zlib, gzip and raw DEFLATE.
-/

namespace ZipSpec

/--PRIMARY SPEC
For any data and any compression level, unpacking the zlib file that the library's zlib compressor
(ZlibEncode.compress) makes gives back exactly the original data, provided the unpacker's size limit
is at least the size of the data. The unpacker in this statement is the simple one written for the
proof (ZlibDecode.decompressSingle: one stream, no preset dictionary); it checks the header and the
Adler-32 checksum and decodes with the verified reference DEFLATE decoder.
-/
def zlib_roundtrip : Prop :=
  ∀ (data : ByteArray) (level : UInt8) (maxOutputSize : Nat), data.size ≤ maxOutputSize →
    Zip.Native.ZlibDecode.decompressSingle (Zip.Native.ZlibEncode.compress data level) maxOutputSize
      = .ok data

/--PRIMARY SPEC
For any data and any compression level, unpacking the gzip file that the library's gzip compressor
(GzipEncode.compress) makes gives back exactly the original data, provided the unpacker's size limit
is at least the size of the data. The unpacker in this statement is the simple one written for the
proof (GzipDecode.decompressSingle: one member, no optional header fields); it checks the CRC-32
checksum and the stored size and decodes with the verified reference DEFLATE decoder.
-/
def gzip_roundtrip : Prop :=
  ∀ (data : ByteArray) (level : UInt8) (maxOutputSize : Nat), data.size ≤ maxOutputSize →
    Zip.Native.GzipDecode.decompressSingle (Zip.Native.GzipEncode.compress data level) maxOutputSize
      = .ok data

/--PRIMARY SPEC
For any data and any compression level, the library's DEFLATE decompressor (Inflate.inflate, the one
it ships) turns the output of its DEFLATE compressor (deflateRaw) back into exactly the original
data, provided the decompressor's size limit is at least the size of the data.
-/
def deflate_roundtrip : Prop :=
  ∀ (data : ByteArray) (level : UInt8) (maxOutputSize : Nat), data.size ≤ maxOutputSize →
    Zip.Native.Inflate.inflate (Zip.Native.Deflate.deflateRaw data level) maxOutputSize = .ok data

end ZipSpec
