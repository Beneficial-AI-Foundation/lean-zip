import Zip.Native.Adler32
import Zip.Native.Crc32
import Zip.Spec.Adler32
import Zip.Spec.Crc32

/-!
# The checksum entry points equal the standard definitions

`Crc32.Native.updateBytes_eq_updateList` and `Adler32.Native.updateBytes_eq_updateList`
are about the raw register updates. The gzip and zlib containers call
`Crc32.Native.crc32 0` and `Adler32.Native.adler32 1`; this file pins those entry
points to the complete definitions `Crc32.Spec.checksum` / `Adler32.Spec.checksum`
(initial value and final XOR included), and pins the definitions to the published
check values, so neither side can be a different function that merely satisfies
the algebraic laws.
-/

/-- `crc32 0`, the call the gzip container makes, is the CRC-32 of the data. -/
theorem Crc32.Native.crc32_zero_eq_checksum (data : ByteArray) :
    Crc32.Native.crc32 0 data = Crc32.Spec.checksum data.data.toList := by
  simp [Crc32.Native.crc32, Crc32.Native.updateBytes_eq_updateList, Crc32.Spec.checksum]

/-- The CRC-32 definition yields the standard check value `0xCBF43926` on the ASCII
    string "123456789" (ITU-T V.42 / ISO 3309 "check" parameter). -/
theorem Crc32.Spec.checksum_check_value :
    Crc32.Spec.checksum [49, 50, 51, 52, 53, 54, 55, 56, 57] = 0xCBF43926 := by decide_cbv

/-- `adler32 1`, the call the zlib container makes, is the Adler-32 of the data. -/
theorem Adler32.Native.adler32_one_eq_checksum (data : ByteArray) :
    Adler32.Native.adler32 1 data = Adler32.Spec.checksum data.data.toList := by
  have hunpack : Adler32.Spec.unpack 1 = Adler32.Spec.init := by decide
  simp [Adler32.Native.adler32, Adler32.Native.updateBytes_eq_updateList, hunpack,
    Adler32.Spec.checksum]

/-- The Adler-32 definition yields `0x11E60398` on the ASCII string "Wikipedia"
    (the worked example in the Adler-32 literature). -/
theorem Adler32.Spec.checksum_check_value :
    Adler32.Spec.checksum [87, 105, 107, 105, 112, 101, 100, 105, 97] = 0x11E60398 := by
  decide_cbv

/-- A check value that exercises the modulus: for 300 bytes `FF` both running sums
    exceed 65521, and the definition gives zlib's `0xB90F2AE4`. ("Wikipedia" alone
    never reaches the modulus, so it cannot tell 65521 from 65536.) -/
theorem Adler32.Spec.checksum_wraps_check_value :
    Adler32.Spec.checksum (List.replicate 300 255) = 0xB90F2AE4 := by decide +kernel
