import Zip.Spec.Huffman

/-!
# Huffman codes (secondary)

DEFLATE stores data with Huffman codes, which give frequent symbols short bit patterns. These specs
say the codes the library builds can be read back in only one way. These are SECONDARY specs: other
specs' proofs use them (see `SRC/LEAN/SPEC/DEPENDENCIES.md`).
-/

namespace ZipSpec

/--SECONDARY SPEC
For valid code lengths (none longer than the maximum, and not more short codes than fit, as the
Kraft inequality says), the standard way DEFLATE builds a Huffman code never gives one symbol a code
that is the beginning of another symbol's code, so a stream of bits can be read in only one way.
-/
def huffman_prefix_free : Prop :=
  ∀ (lengths : List Nat) (maxBits : Nat), Huffman.Spec.ValidLengths lengths maxBits →
    ∀ (s₁ s₂ : Nat) (cw₁ cw₂ : Huffman.Spec.Codeword),
    Huffman.Spec.codeFor lengths maxBits s₁ = some cw₁ →
    Huffman.Spec.codeFor lengths maxBits s₂ = some cw₂ →
    s₁ ≠ s₂ →
    ¬cw₁.IsPrefix cw₂

end ZipSpec
