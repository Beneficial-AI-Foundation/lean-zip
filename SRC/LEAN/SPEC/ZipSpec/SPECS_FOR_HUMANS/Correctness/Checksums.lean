import Zip.Native.Adler32
import Zip.Native.Crc32
import Zip.Native.Gzip
import Zip.Spec.Adler32
import Zip.Spec.Crc32

/-!
# Checksums

The CRC-32 and Adler-32 checksums, which zlib and gzip files carry to detect damaged data, are
computed correctly.
-/

namespace ZipSpec

/--PRIMARY SPEC
The CRC-32 the library puts in gzip files is the standard CRC-32 of the data: every gzip file it
writes ends with that CRC-32, least significant byte first, followed by four more bytes (the
length). The standard CRC-32 here is the bit-by-bit definition with its initial value and final
inversion; the library's crc32 starting from 0 equals it, and the definition gives the published
check value CBF43926 (hexadecimal) for the text "123456789". The fast, table-based update computes
the same value as the bit-by-bit one for every starting value and every input. And computing a
CRC-32 in two pieces (the first part, then continuing from its result over the second part) gives
the same checksum as computing it over all the data at once.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 5 bv_decide axioms
(bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not with
the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1952 section 2.3.1 (the CRC32 field: the CRC-32 of the uncompressed data, as in
ISO 3309 and ITU-T V.42) and section 8 (sample CRC code).
-/
def crc32_correct : Prop :=
  (∀ (data : ByteArray) (level : UInt8), ∃ pre post : ByteArray, post.size = 4 ∧
    Zip.Native.GzipEncode.compress data level = pre ++ ByteArray.mk #[
      (Crc32.Spec.checksum data.data.toList &&& 0xFF).toUInt8,
      ((Crc32.Spec.checksum data.data.toList >>> 8) &&& 0xFF).toUInt8,
      ((Crc32.Spec.checksum data.data.toList >>> 16) &&& 0xFF).toUInt8,
      ((Crc32.Spec.checksum data.data.toList >>> 24) &&& 0xFF).toUInt8] ++ post) ∧
  (∀ (crc : UInt32) (data : ByteArray),
    Crc32.Native.updateBytes crc data = Crc32.Spec.updateList crc data.data.toList) ∧
  (∀ (init : UInt32) (a b : ByteArray),
    Crc32.Native.crc32 init (a ++ b) = Crc32.Native.crc32 (Crc32.Native.crc32 init a) b) ∧
  (∀ (data : ByteArray), Crc32.Native.crc32 0 data = Crc32.Spec.checksum data.data.toList) ∧
  Crc32.Spec.checksum [49, 50, 51, 52, 53, 54, 55, 56, 57] = 0xCBF43926

/--PRIMARY SPEC
The Adler-32 the library puts in zlib files is the standard Adler-32 of the data: every zlib file it
writes ends with that Adler-32, most significant byte first. The standard Adler-32 here is its
definition; the library's adler32 starting from 1 equals it, and the definition gives the published
value 11E60398 (hexadecimal) for the text "Wikipedia" and B90F2AE4 for 300 bytes of value FF (a case
where both running sums pass the modulus 65521). The library's Adler-32 is written with the
definition's own per-byte step, so the two statements that it equals the definition (for every
starting state and every input) say little more than that; the published values and the two rules
below are the parts with content. Computing it in two pieces (the
first part, then continuing from its result over the second part) gives the same checksum as
computing it over all the data at once. And combining the Adler-32 checksums of two pieces with
adler32_combine (zlib's formula, which also needs the length of the second piece) gives the Adler-32
of the two pieces joined together.

Trust: besides Lean's kernel and its three standard axioms, this proof relies on 2 bv_decide axioms
(bit-vector facts that Lean's bv_decide checked with compiled code and a SAT certificate, not with
the kernel). The project accepts them as trusted; verification.json lists each one.

RFC reference: RFC 1950 section 2.2 (the ADLER32 field and its definition, two sums modulo 65521),
section 8.2 (the Adler-32 algorithm) and section 9 (sample code). adler32_combine is zlib's function
and is not in the RFC.
-/
def adler32_correct : Prop :=
  (∀ (data : ByteArray) (level : UInt8), ∃ pre : ByteArray,
    Zip.Native.ZlibEncode.compress data level = pre ++ ByteArray.mk #[
      ((Adler32.Spec.checksum data.data.toList >>> 24) &&& 0xFF).toUInt8,
      ((Adler32.Spec.checksum data.data.toList >>> 16) &&& 0xFF).toUInt8,
      ((Adler32.Spec.checksum data.data.toList >>> 8) &&& 0xFF).toUInt8,
      (Adler32.Spec.checksum data.data.toList &&& 0xFF).toUInt8]) ∧
  (∀ (s : Adler32.Spec.State) (data : ByteArray),
    Adler32.Native.updateBytes s data = Adler32.Spec.updateList s data.data.toList) ∧
  (∀ (init : UInt32) (a b : ByteArray),
    Adler32.Native.adler32 init (a ++ b) = Adler32.Native.adler32 (Adler32.Native.adler32 init a) b) ∧
  (∀ (xs ys : ByteArray),
    Adler32.Native.adler32_combine (Adler32.Native.adler32 1 xs) (Adler32.Native.adler32 1 ys) ys.size
      = Adler32.Native.adler32 1 (xs ++ ys)) ∧
  (∀ (data : ByteArray), Adler32.Native.adler32 1 data = Adler32.Spec.checksum data.data.toList) ∧
  Adler32.Spec.checksum [87, 105, 107, 105, 112, 101, 100, 105, 97] = 0x11E60398 ∧
  Adler32.Spec.checksum (List.replicate 300 255) = 0xB90F2AE4

end ZipSpec
