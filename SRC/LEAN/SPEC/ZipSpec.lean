import SPEC.ZipSpec.SPECS_FOR_HUMANS.Stability.OutputBound
import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.RoundTrip
import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.Decoding
import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.FastDecoders
import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.FormatSelection
import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.Unpacking
import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.CompressedOutput
import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.CompiledCode
import SPEC.ZipSpec.SPECS_FOR_HUMANS.Correctness.Checksums
import SPEC.ZipSpec.SECONDARY_SPECS.FastDecoders
import SPEC.ZipSpec.SECONDARY_SPECS.GzipFormat
import SPEC.ZipSpec.SECONDARY_SPECS.HuffmanCodes
import SPEC.ZipSpec.SECONDARY_SPECS.ZlibFormat

/-!
# lean-zip: the named specifications

Every guarantee of the library as a `def <name> : Prop` in namespace `ZipSpec`.
PRIMARY specs (the ones users see) are in `ZipSpec/SPECS_FOR_HUMANS/<category>/`, SECONDARY ones (used
by other specs' proofs) in `ZipSpec/SECONDARY_SPECS/`. Each is proved by the theorem of the same name
in namespace `ZipProofs` (`SRC/LEAN/PROOF`).
-/
