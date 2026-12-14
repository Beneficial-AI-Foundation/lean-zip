import SPEC.ZipSpec.SECONDARY_SPECS.ZlibFormat
import Zip.Spec.ZlibCorrect

/-!
# Proofs: Zlib format

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem zlib_header_check : ZipSpec.zlib_header_check :=
  @Zip.Native.ZlibEncode.compress_header_check

theorem zlib_trailer_adler32 : ZipSpec.zlib_trailer_adler32 :=
  @Zip.Native.ZlibEncode.compress_adler32

end ZipProofs
