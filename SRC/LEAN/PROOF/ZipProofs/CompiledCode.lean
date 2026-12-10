import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.CompiledCode
import Zip.Spec.LZ77NativeEntryCorrect

/-!
# Proofs: Compiled code

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem compiled_matchers_equal_proved_matchers :
    ZipSpec.compiled_matchers_equal_proved_matchers :=
  And.intro @Zip.Native.Deflate.lz77ChainLazyIterPMergedH3Native_eq
    @Zip.Native.Deflate.lz77ChainLazyIterPMergedNoH3Native_eq

end ZipProofs
