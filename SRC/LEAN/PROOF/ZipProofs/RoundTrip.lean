import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.RoundTrip
import Zip.Spec.DecoderGuarantees
import Zip.Spec.ContainerProduction
import Zip.Spec.ContainerExact

/-!
# Proofs: Round trip

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem zlib_roundtrip : ZipSpec.zlib_roundtrip :=
  fun data level maxOutputSize hsize =>
    ⟨Zip.Native.zlib_decompress_compress data level maxOutputSize hsize,
     Zip.Native.decompressAuto_compressAuto_zlib data level maxOutputSize hsize⟩

theorem gzip_roundtrip : ZipSpec.gzip_roundtrip :=
  fun data level maxOutputSize hsize =>
    ⟨Zip.Native.gzip_decompress_compress data level maxOutputSize hsize,
     Zip.Native.decompressAuto_compressAuto_gzip data level maxOutputSize hsize⟩

theorem deflate_roundtrip : ZipSpec.deflate_roundtrip :=
  @Zip.Native.Deflate.inflate_deflateRaw_hint

end ZipProofs
