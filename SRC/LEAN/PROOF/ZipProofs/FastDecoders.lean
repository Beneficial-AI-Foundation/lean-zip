import SPEC.ZipSpec.SECONDARY_SPECS.FastDecoders
import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.FastDecoders
import Zip.Spec.InflateBufCorrect
import Zip.Spec.InflateTreeFreeCorrect

/-!
# Proofs: Fast decoders

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem inflate_matches_reference : ZipSpec.inflate_matches_reference :=
  @Zip.Native.Inflate.inflate_ok_iff_reference

theorem inflateBuf_matches_reference : ZipSpec.inflateBuf_matches_reference :=
  @Zip.Native.InflateBuf.inflate_eq

end ZipProofs
