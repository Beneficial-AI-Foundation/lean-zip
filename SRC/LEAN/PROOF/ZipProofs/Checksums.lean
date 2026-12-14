import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.Checksums
import Zip.Native.Adler32
import Zip.Native.Crc32

/-!
# Proofs: Checksums

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem crc32_correct : ZipSpec.crc32_correct :=
  And.intro @Crc32.Native.updateBytes_eq_updateList @Crc32.Native.crc32_append

theorem adler32_correct : ZipSpec.adler32_correct :=
  And.intro @Adler32.Native.updateBytes_eq_updateList
    (And.intro @Adler32.Native.adler32_append @Adler32.Native.adler32_combine_eq_concat)

end ZipProofs
