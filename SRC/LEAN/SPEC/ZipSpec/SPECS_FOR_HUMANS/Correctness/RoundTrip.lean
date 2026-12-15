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
the original data, provided the unpacker's size limit is at least the size of the data. The same
holds when the format is chosen for the caller: decompressAuto recognises the file as zlib and
returns the original data.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 97 bv_decide axioms
(bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not with
the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1950 section 2.2 (the zlib data format) and section 2.3 (a compliant compressor
must produce correct CMF, FLG and ADLER32, and a compliant decompressor must check them).
-/
def zlib_roundtrip : Prop :=
  ∀ (data : ByteArray) (level : UInt8) (maxOutputSize : Nat), data.size ≤ maxOutputSize →
    Zip.Native.ZlibDecode.decompress (Zip.Native.ZlibEncode.compress data level) maxOutputSize
        = .ok data ∧
      Zip.Native.decompressAuto (Zip.Native.compressAuto data .zlib level) maxOutputSize = .ok data

/--PRIMARY SPEC
For any data and any compression level, the library's gzip unpacker (GzipDecode.decompress, the one
it ships) turns the gzip file that its gzip compressor (GzipEncode.compress) makes back into exactly
the original data, provided the unpacker's size limit is at least the size of the data. Such a file
has a single member and no optional header fields, so this spec does not cover how the unpacker
handles several members or optional fields. The same holds when the format is chosen for the caller:
decompressAuto recognises the file as gzip and returns the original data.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 154 bv_decide
axioms (bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not
with the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1952 section 2.3 (member format) and section 2.3.1.2 (what a compliant compressor
must write and a compliant decompressor must check).
-/
def gzip_roundtrip : Prop :=
  ∀ (data : ByteArray) (level : UInt8) (maxOutputSize : Nat), data.size ≤ maxOutputSize →
    Zip.Native.GzipDecode.decompress (Zip.Native.GzipEncode.compress data level) maxOutputSize
        = .ok data ∧
      Zip.Native.decompressAuto (Zip.Native.compressAuto data .gzip level) maxOutputSize = .ok data

/--PRIMARY SPEC
For any data, any compression level and any size hint, the library's DEFLATE decompressor
Inflate.inflate (the production decoder, which decompressAuto uses for raw input) turns the output
of its DEFLATE compressor (deflateRaw) back into exactly the original data, provided the
decompressor's size limit is at least the size of the data.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 96 bv_decide axioms
(bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not with
the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1951 section 1.1 (the format is lossless) and section 1.4 (a compliant compressor
produces conforming data, and a compliant decompressor decompresses any conforming data).
-/
def deflate_roundtrip : Prop :=
  ∀ (data : ByteArray) (level : UInt8) (maxOutputSize sizeHint : Nat),
    data.size ≤ maxOutputSize →
      Zip.Native.Inflate.inflate (Zip.Native.Deflate.deflateRaw data level) maxOutputSize sizeHint
      = .ok data

end ZipSpec
