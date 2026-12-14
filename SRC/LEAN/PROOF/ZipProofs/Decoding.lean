import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.Decoding
import Zip.Spec.DecoderGuarantees

/-!
# Proofs: Decoding

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem inflate_follows_deflate_standard : ZipSpec.inflate_follows_deflate_standard :=
  And.intro @Zip.Native.Inflate.decodesTo_of_inflate_ok
    (And.intro @Zip.Native.Inflate.inflate_ok_iff_decodesTo_hint
      @Zip.Native.Inflate.inflate_of_isValidStreamFor_hint)

end ZipProofs
