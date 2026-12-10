import Zip.Native.DeflateDynamic
import Zip.Native.InflateTreeFree
import Zip.Native.Gzip

/-!
# Round trip

Compressing data and decompressing the result gives back exactly the original data, in each of the
three formats the library writes: zlib, gzip and raw DEFLATE.
-/

namespace ZipSpec

/--PRIMARY SPEC
For any data and any compression level, the library's zlib unpacker (ZlibDecode.decompress, the one
it ships) turns the zlib file that its zlib compressor (ZlibEncode.compress) makes back into exactly
the original data, provided the unpacker's size limit is at least the size of the data.
-/
def zlib_roundtrip : Prop :=
  ∀ (data : ByteArray) (level : UInt8) (maxOutputSize : Nat), data.size ≤ maxOutputSize →
    Zip.Native.ZlibDecode.decompress (Zip.Native.ZlibEncode.compress data level) maxOutputSize
      = .ok data

/--PRIMARY SPEC
For any data and any compression level, the library's gzip unpacker (GzipDecode.decompress, the one
it ships, with its support for several members and optional header fields) turns the gzip file that
its gzip compressor (GzipEncode.compress) makes back into exactly the original data, provided the
unpacker's size limit is at least the size of the data.
-/
def gzip_roundtrip : Prop :=
  ∀ (data : ByteArray) (level : UInt8) (maxOutputSize : Nat), data.size ≤ maxOutputSize →
    Zip.Native.GzipDecode.decompress (Zip.Native.GzipEncode.compress data level) maxOutputSize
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
