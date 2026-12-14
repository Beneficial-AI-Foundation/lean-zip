import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.FormatSelection
import Zip.Spec.ContainerProduction

/-!
# Proofs: Format selection

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem auto_format_dispatch : ZipSpec.auto_format_dispatch :=
  And.intro @Zip.Native.compressAuto_eq @Zip.Native.decompressAuto_eq

end ZipProofs
