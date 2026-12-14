import SPEC.ZipSpec.SECONDARY_SPECS.FastDecoders
import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.FastDecoders
import Zip.Spec.InflateBufCorrect
import Zip.Spec.InflateTreeFreeCorrect
import Zip.Spec.DecoderGuarantees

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
  And.intro @Zip.Native.InflateBuf.inflate_eq
    (And.intro @Zip.Native.Inflate.inflateReference_decodesTo
      (And.intro @Zip.Native.Inflate.inflateReference_ok_iff_decodesTo
        @Zip.Native.InflateBuf.inflate_size_le))

end ZipProofs
