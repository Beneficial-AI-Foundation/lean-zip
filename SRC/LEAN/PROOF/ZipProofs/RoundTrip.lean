import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.RoundTrip
import Zip.Spec.DeflateRoundtripProduction
import Zip.Spec.GzipCorrect
import Zip.Spec.ZlibCorrect

/-!
# Proofs: Round trip

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem zlib_roundtrip : ZipSpec.zlib_roundtrip :=
  @Zip.Native.zlib_decompressSingle_compress

theorem gzip_roundtrip : ZipSpec.gzip_roundtrip :=
  @Zip.Native.gzip_decompressSingle_compress

theorem deflate_roundtrip : ZipSpec.deflate_roundtrip :=
  @Zip.Native.Deflate.inflate_deflateRaw

end ZipProofs
