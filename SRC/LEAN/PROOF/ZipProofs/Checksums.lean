import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.Checksums
import Zip.Native.Adler32
import Zip.Native.Crc32
import Zip.Spec.ChecksumStandard
import Zip.Spec.ContainerProduction

/-!
# Proofs: Checksums

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem crc32_correct : ZipSpec.crc32_correct :=
  And.intro @Zip.Native.GzipEncode.compress_checksum_trailer
    (And.intro @Crc32.Native.updateBytes_eq_updateList
      (And.intro @Crc32.Native.crc32_append
        (And.intro @Crc32.Native.crc32_zero_eq_checksum @Crc32.Spec.checksum_check_value)))

theorem adler32_correct : ZipSpec.adler32_correct :=
  And.intro @Zip.Native.ZlibEncode.compress_checksum_trailer
    (And.intro @Adler32.Native.updateBytes_eq_updateList
      (And.intro @Adler32.Native.adler32_append
        (And.intro @Adler32.Native.adler32_combine_eq_concat
          (And.intro @Adler32.Native.adler32_one_eq_checksum
            (And.intro @Adler32.Spec.checksum_check_value
              @Adler32.Spec.checksum_wraps_check_value)))))

end ZipProofs
