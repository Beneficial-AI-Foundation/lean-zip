import Zip.Native.Adler32
import Zip.Native.Crc32
import Zip.Spec.Adler32
import Zip.Spec.Crc32

/-!
# Checksums

The CRC-32 and Adler-32 checksums, which zlib and gzip files carry to detect damaged data, are
computed correctly.
-/

namespace ZipSpec

/--PRIMARY SPEC
The CRC-32 the library puts in gzip files (crc32 starting from 0) is the standard CRC-32 of the
data, as given by the bit-by-bit definition with its initial value and final inversion; and that
definition gives the published check value CBF43926 (hexadecimal) for the text "123456789". The
fast, table-based update computes the same value as the bit-by-bit one for every starting value and
every input. And computing a CRC-32 in two pieces (the first part, then continuing from its result
over the second part) gives the same checksum as computing it over all the data at once.
-/
def crc32_correct : Prop :=
  (∀ (crc : UInt32) (data : ByteArray),
    Crc32.Native.updateBytes crc data = Crc32.Spec.updateList crc data.data.toList) ∧
  (∀ (init : UInt32) (a b : ByteArray),
    Crc32.Native.crc32 init (a ++ b) = Crc32.Native.crc32 (Crc32.Native.crc32 init a) b) ∧
  (∀ (data : ByteArray), Crc32.Native.crc32 0 data = Crc32.Spec.checksum data.data.toList) ∧
  Crc32.Spec.checksum [49, 50, 51, 52, 53, 54, 55, 56, 57] = 0xCBF43926

/--PRIMARY SPEC
The Adler-32 the library puts in zlib files (adler32 starting from 1) is the standard Adler-32 of
the data, as given by its definition; and that definition gives the published value 11E60398
(hexadecimal) for the text "Wikipedia". The library's Adler-32 processes the data exactly as the
definition does, for every starting state and every input. Computing it in two pieces (the first
part, then continuing from its result over the second part) gives the same checksum as computing it
over all the data at once. And combining the Adler-32 checksums of two pieces with adler32_combine
(zlib's formula, which also needs the length of the second piece) gives the Adler-32 of the two
pieces joined together.
-/
def adler32_correct : Prop :=
  (∀ (s : Adler32.Spec.State) (data : ByteArray),
    Adler32.Native.updateBytes s data = Adler32.Spec.updateList s data.data.toList) ∧
  (∀ (init : UInt32) (a b : ByteArray),
    Adler32.Native.adler32 init (a ++ b) = Adler32.Native.adler32 (Adler32.Native.adler32 init a) b) ∧
  (∀ (xs ys : ByteArray),
    Adler32.Native.adler32_combine (Adler32.Native.adler32 1 xs) (Adler32.Native.adler32 1 ys) ys.size
      = Adler32.Native.adler32 1 (xs ++ ys)) ∧
  (∀ (data : ByteArray), Adler32.Native.adler32 1 data = Adler32.Spec.checksum data.data.toList) ∧
  Adler32.Spec.checksum [87, 105, 107, 105, 112, 101, 100, 105, 97] = 0x11E60398

end ZipSpec
