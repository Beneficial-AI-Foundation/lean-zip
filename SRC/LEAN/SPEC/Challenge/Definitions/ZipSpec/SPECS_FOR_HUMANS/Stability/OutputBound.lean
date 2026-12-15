import Zip.Native.Gzip
import Zip.Native.InflateTreeFree

/-!
# Bounded output

The size limit each of these four decompressors takes (`maxOutputSize`, the guard against
decompression bombs) is a real limit: no input, however crafted, makes one of them return more than
that. It bounds the returned data, not the memory or time used on the way.
-/

namespace ZipSpec

/--PRIMARY SPEC
Whatever the input, when one of the four decompressors below succeeds, its output is never larger
than the size limit it was given: the DEFLATE decompressor Inflate.inflate (with any size hint), the
gzip unpacker GzipDecode.decompress (counting all members together), the zlib unpacker
ZlibDecode.decompress, and the format-detecting decompressAuto. The buffer-based raw decompressor
InflateBuf.inflate is not in this list; its bound is part of the spec inflateBuf_matches_reference.

Trust: only Lean's kernel and its three standard axioms.

RFC reference: no RFC item sets an output limit. RFC 1951 section 3.3 requires a compliant
decompressor to accept blocks of arbitrary size, which is why the caller needs a limit of its own;
this spec is about that limit.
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
