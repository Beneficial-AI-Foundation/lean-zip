import SPEC.ZipSpec.SPECS_FOR_HUMANS.Stability.OutputBound
import Zip.Spec.ContainerProduction

/-!
# Proofs: Bounded output

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem decompressed_size_bounded : ZipSpec.decompressed_size_bounded :=
  And.intro @Zip.Native.Inflate.inflate_size_le
    (And.intro @Zip.Native.GzipDecode.decompress_size_le
      (And.intro @Zip.Native.ZlibDecode.decompress_size_le @Zip.Native.decompressAuto_size_le))

end ZipProofs
