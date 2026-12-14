import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.CompiledCode
import Zip.Spec.LZ77NativeEntryCorrect

/-!
# Proofs: Compiled code

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem compiled_code_equals_proved_code : ZipSpec.compiled_code_equals_proved_code :=
  And.intro @Zip.Native.Deflate.lz77ChainLazyIterPMergedH3Native_eq
    (And.intro @Zip.Native.Deflate.lz77ChainLazyIterPMergedNoH3Native_eq
      @Zip.Native.Deflate.distCodeWordBytesImpl_eq)

end ZipProofs
