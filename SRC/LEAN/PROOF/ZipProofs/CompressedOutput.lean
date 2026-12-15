import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.CompressedOutput
import Zip.Spec.ContainerExact
import Zip.Spec.ContainerProduction
import Zip.Spec.DeflateRoundtrip

/-!
# Proofs: Compressed output

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem deflate_output_is_one_valid_stream : ZipSpec.deflate_output_is_one_valid_stream :=
  @Zip.Native.Deflate.isValidStreamFor_deflateRaw

theorem gzip_output_layout : ZipSpec.gzip_output_layout :=
  @Zip.Native.GzipEncode.compress_layout_xfl

theorem zlib_output_layout : ZipSpec.zlib_output_layout :=
  @Zip.Native.ZlibEncode.compress_layout

end ZipProofs
