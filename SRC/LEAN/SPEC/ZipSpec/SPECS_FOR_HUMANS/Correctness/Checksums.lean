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
The library's fast, table-based CRC-32 computes the same value as the bit-by-bit CRC-32 definition,
for every starting value and every input. And computing a CRC-32 in two pieces (the first part, then
continuing from its result over the second part) gives the same checksum as computing it over all
the data at once.
-/
def crc32_correct : Prop :=
  (∀ (crc : UInt32) (data : ByteArray),
    Crc32.Native.updateBytes crc data = Crc32.Spec.updateList crc data.data.toList) ∧
  (∀ (init : UInt32) (a b : ByteArray),
    Crc32.Native.crc32 init (a ++ b) = Crc32.Native.crc32 (Crc32.Native.crc32 init a) b)

/--PRIMARY SPEC
The library's Adler-32 processes the data exactly as the Adler-32 definition does, for every
starting state and every input. Computing it in two pieces (the first part, then continuing from its
result over the second part) gives the same checksum as computing it over all the data at once. And
combining the Adler-32 checksums of two pieces with adler32_combine (zlib's formula, which also
needs the length of the second piece) gives the Adler-32 of the two pieces joined together.
-/
def adler32_correct : Prop :=
  (∀ (s : Adler32.Spec.State) (data : ByteArray),
    Adler32.Native.updateBytes s data = Adler32.Spec.updateList s data.data.toList) ∧
  (∀ (init : UInt32) (a b : ByteArray),
    Adler32.Native.adler32 init (a ++ b) = Adler32.Native.adler32 (Adler32.Native.adler32 init a) b) ∧
  (∀ (xs ys : ByteArray),
    Adler32.Native.adler32_combine (Adler32.Native.adler32 1 xs) (Adler32.Native.adler32 1 ys) ys.size
      = Adler32.Native.adler32 1 (xs ++ ys))

end ZipSpec
