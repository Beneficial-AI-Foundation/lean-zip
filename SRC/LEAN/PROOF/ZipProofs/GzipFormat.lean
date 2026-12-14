import SPEC.ZipSpec.SECONDARY_SPECS.GzipFormat
import Zip.Spec.GzipCorrect

/-!
# Proofs: Gzip format

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem gzip_header_bytes : ZipSpec.gzip_header_bytes :=
  @Zip.Native.GzipEncode.compress_header_bytes

theorem gzip_trailer_crc32 : ZipSpec.gzip_trailer_crc32 :=
  @Zip.Native.GzipEncode.compress_crc32

theorem gzip_trailer_isize : ZipSpec.gzip_trailer_isize :=
  @Zip.Native.GzipEncode.compress_isize

end ZipProofs
