import PROOF.ZipProofs.Checksums
import PROOF.ZipProofs.CompiledCode
import PROOF.ZipProofs.CompressedOutput
import PROOF.ZipProofs.Decoding
import PROOF.ZipProofs.FastDecoders
import PROOF.ZipProofs.FormatSelection
import PROOF.ZipProofs.GzipFormat
import PROOF.ZipProofs.HuffmanCodes
import PROOF.ZipProofs.OutputBound
import PROOF.ZipProofs.RoundTrip
import PROOF.ZipProofs.Unpacking
import PROOF.ZipProofs.ZlibFormat

/-!
# lean-zip: proofs of the named specifications

One theorem `ZipProofs.<name> : ZipSpec.<name>` per spec.
-/
