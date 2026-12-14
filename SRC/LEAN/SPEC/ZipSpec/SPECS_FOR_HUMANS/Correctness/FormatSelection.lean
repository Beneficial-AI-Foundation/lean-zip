import Zip.Native.Gzip

/-!
# Format selection

The two functions that choose a format for the caller (`compressAuto`, `decompressAuto`) are exactly
the per-format functions the other specs are about, so those specs apply to them.
-/

namespace ZipSpec

/--PRIMARY SPEC
compressAuto with format gzip, zlib or raw DEFLATE is exactly GzipEncode.compress,
ZlibEncode.compress or deflateRaw at the same level. decompressAuto, with the same size limit, is
GzipDecode.decompress on input starting with the bytes 1F 8B, ZlibDecode.decompress on other input
of at least two bytes whose first byte has compression method 8 and whose first two bytes pass the
zlib header check (read as one number they are divisible by 31), and Inflate.inflate on everything
else.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 2 bv_decide axioms
(bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not with
the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1952 section 2.3.1 (ID1 = 1F and ID2 = 8B identify a gzip member) and RFC 1950
section 2.2 (compression method 8 in the CMF byte, and the FCHECK rule that CMF and FLG read as one
number are a multiple of 31). Choosing a format from the first bytes is the library's own behaviour,
not an RFC item.
-/
def auto_format_dispatch : Prop :=
  (∀ (data : ByteArray) (level : UInt8),
    Zip.Native.compressAuto data .gzip level = Zip.Native.GzipEncode.compress data level ∧
    Zip.Native.compressAuto data .zlib level = Zip.Native.ZlibEncode.compress data level ∧
    Zip.Native.compressAuto data .rawDeflate level = Zip.Native.Deflate.deflateRaw data level) ∧
  (∀ (data : ByteArray) (maxOutputSize : Nat),
    Zip.Native.decompressAuto data maxOutputSize =
      if 2 ≤ data.size ∧ data[0]! = 0x1f ∧ data[1]! = 0x8b then
        Zip.Native.GzipDecode.decompress data maxOutputSize
      else if 2 ≤ data.size ∧ data[0]! &&& 0x0F = 8 ∧
          (data[0]!.toNat * 256 + data[1]!.toNat) % 31 = 0 then
        Zip.Native.ZlibDecode.decompress data maxOutputSize
      else Zip.Native.Inflate.inflate data maxOutputSize)

end ZipSpec
