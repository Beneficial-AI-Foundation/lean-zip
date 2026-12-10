import Zip.Native.Gzip
import Zip.Native.InflateTreeFree

/-!
# Bounded output

The size limit every decompressor takes (`maxOutputSize`, the guard against decompression bombs)
is a real limit: no input, however crafted, makes a decompressor return more than that.
-/

namespace ZipSpec

/--PRIMARY SPEC
Whatever the input, when one of the library's decompressors succeeds, its output is never larger
than the size limit it was given. This holds for the DEFLATE decompressor (Inflate.inflate), the
gzip unpacker (GzipDecode.decompress, counting all members together), the zlib unpacker
(ZlibDecode.decompress) and the format-detecting one (decompressAuto).
-/
def decompressed_size_bounded : Prop :=
  (∀ (input : ByteArray) (maxOutputSize sizeHint : Nat) (output : ByteArray),
    Zip.Native.Inflate.inflate input maxOutputSize sizeHint = .ok output →
      output.size ≤ maxOutputSize) ∧
  (∀ (input : ByteArray) (maxOutputSize : Nat) (output : ByteArray),
    Zip.Native.GzipDecode.decompress input maxOutputSize = .ok output →
      output.size ≤ maxOutputSize) ∧
  (∀ (input : ByteArray) (maxOutputSize : Nat) (output : ByteArray),
    Zip.Native.ZlibDecode.decompress input maxOutputSize = .ok output →
      output.size ≤ maxOutputSize) ∧
  (∀ (input : ByteArray) (maxOutputSize : Nat) (output : ByteArray),
    Zip.Native.decompressAuto input maxOutputSize = .ok output →
      output.size ≤ maxOutputSize)

end ZipSpec
