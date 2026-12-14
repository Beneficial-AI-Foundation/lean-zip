import SPEC.ZipSpec.SECONDARY_SPECS.HuffmanCodes
import Zip.Spec.HuffmanTheorems

/-!
# Proofs: Huffman codes

Each theorem proves the `ZipSpec` spec of the same name. The proofs themselves live in the
`Zip` library next to the code (the theorems named below); these are the stable, spec-typed
entry points the certificate refers to.
-/

namespace ZipProofs

theorem huffman_prefix_free : ZipSpec.huffman_prefix_free :=
  @Huffman.Spec.canonical_prefix_free

end ZipProofs
