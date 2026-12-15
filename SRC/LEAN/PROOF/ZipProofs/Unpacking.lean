import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.Unpacking
import Zip.Spec.ContainerExact

/-!
# Proofs: Unpacking any file

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem zlib_unpack_exact : ZipSpec.zlib_unpack_exact :=
  @Zip.Native.ZlibDecode.decompress_ok_iff

theorem gzip_unpack_exact : ZipSpec.gzip_unpack_exact :=
  ⟨@Zip.Native.GzipDecode.decompressMember_ok_iff,
    @Zip.Native.GzipDecode.decompress_ok_first_member,
    fun data maxOutputSize out result start endPos =>
      Zip.Native.GzipDecode.decompress_single_ok_iff' data maxOutputSize out result start endPos⟩

end ZipProofs
