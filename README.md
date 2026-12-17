# lean-zip

**A formally verified DEFLATE implementation in Lean 4.**

[`lean-zip`](https://github.com/kim-em/lean-zip)
contains a DEFLATE encoder and decoder written in [Lean](https://lean-lang.org/) (plus twelve
small C primitives, see [`c/`](SRC/LEAN/c)), with a machine-checked proof that they are inverse
to each other. We've proved that compression can't corrupt your data, for every possible input:

```lean
/-- Decompressing the output of `compress` returns the original data, for every input and
    every compression level, whenever the size limit `maxOutputSize` is at least the size of
    the data (the default limit is 1 GiB; larger data needs a larger limit). -/
theorem zlib_decompress_compress (data : ByteArray) (level : UInt8)
    (maxOutputSize : Nat) (hsize : data.size ≤ maxOutputSize) :
    ZlibDecode.decompress (ZlibEncode.compress data level) maxOutputSize = .ok data
```

This theorem rests on lower level theorems about the DEFLATE algorithm,
`inflate (deflateRaw data level) maxOutputSize = .ok data` (under the same size-limit
condition), and on more than 1,100 theorems across ~32k lines of proof in
[`Zip/Spec/`](SRC/LEAN/Zip/Spec). There are no `sorry`s in them, and CI re-checks the proofs on every
change.

What the proof trusts: the Lean kernel with its three standard axioms
([`verification.json`](verification.json) is the record of that check), and the twelve C
primitives, which are assumed to behave like their Lean reference bodies. The details
are in [the Correctness README](SRC/LEAN/SPEC/ZipSpec/SPECS_FOR_HUMANS/Correctness/README.md).

Astonishingly, both the implementation, and the verification, are written
entirely by loosely supervised AIs: coding agents claimed issues, worked in
their own git worktrees, and opened pull requests that could not merge unless
the round-trip proof still went through. The full development history,
including the plans, per-session progress logs, and benchmarking apparatus the
agents worked from, is preserved at the
[`pre-split`](https://github.com/kim-em/lean-zip/tree/pre-split) tag.

## Verification enables performance

Here is the interesting part.

(The short version, including the headline `time` race where lean-zip
compresses the 212 MB Silesia tar smaller *and* faster than miniz_oxide —
4.57s vs 5.77s at level 6 — is in the blog post
["Why Lean is faster than Rust"](https://kim-em.github.io/blog/2026-7-24-why-lean-is-faster-than-rust/).)

![Silesia compression: speed vs ratio, animated through the project's git history](graphs/silesia_compress_pareto_history.svg)

*[Silesia](https://sun.aei.polsl.pl/~sdeor/index.php?page=silesia) corpus.
x = compression ratio (← smaller is better), y = throughput
(MB/s, log scale); each codec's levels are joined by its *achievable mixing
frontier* — the ratio/speed points reachable by blending two adjacent levels —
so up-and-to-the-left wins and a comparison at a matched ratio is honest (a
straight segment on this log axis would overstate the achievable speed). The
reference curves are fixed at the final dashboard; the red curve is the
Lean codec **replaying every dashboard refresh in the project's git
history**, one commit per frame, with a faint trail per level. The dashboard
is frozen as of August 2026; the full methodology, decode benchmarks,
per-file heatmaps, and harness live in
[lean-zip-benchmark](https://github.com/kim-em/lean-zip-benchmark), and a
[static version of this chart](graphs/silesia_compress_pareto.svg) is
committed here.*

Once correctness is a *theorem*, you can ambitiously and aggressively optimize.
Add lazy matching, bolt on a cost-model optimal parse, split blocks where the
symbol statistics drift, unbox the matcher's chain state into flat arrays, swap
a clean fold for a word-at-a-time comparator, and the obligation
`inflate (deflate x) = x` either still holds or the build goes red. An
optimization *cannot* quietly trade away correctness, because correctness here
isn't a test suite that samples some inputs; it's a statement about **all**
inputs that Lean checks on every build (with the trust assumptions listed above).

That makes the optimization work safe to hand to a machine. Much of lean-zip,
including essentially all of the performance work behind that graph, was
written by coding agents working autonomously, and the PR could not merge
unless the round-trip proof still went through. The proof is the ratchet.

And it works. In the graph above, we see the performance of lean-zip (the
red `native` curve). Note that the y-axis is a log scale, so a vertical gap
is a *multiplicative* speed factor. Comparing at matched compression ratios
(equal-file geomeans on Silesia), lean-zip:

- **beats every level Rust's miniz_oxide provides**: same-or-better ratio at
  higher throughput across L1–L9 (with one asterisk: beating miniz L3 takes a
  mix of lean-zip's L3 and L4 under the frontier rule above). At L6, the
  common default, lean-zip is ~30% faster at equal ratio; at miniz's L9 it is
  about 2× faster; at L1 it is directly ahead, 273.7 vs 235.2 MB/s (+16.4%),
  with 8.8% smaller output;
- **dominates JS's [`fflate`](https://github.com/101arrowz/fflate) outright**:
  at every fflate level there is a single lean-zip level that is both denser
  and 1.5–2× faster — and lean-zip *decompresses* more than 2× faster than
  fflate too;
- **dominates the zlib C reference implementation**: equal-or-better ratio at
  higher throughput at every level (on the benchmark machine; an independent run on a Linux
  VM did not reproduce this — there zlib was as fast or faster at levels 1–8, for example
  about 42 against 22 MB/s at level 6, and decompressed about 6× faster — so treat every
  figure in this list as specific to that machine and build);
- **beats the pure-OCaml [`decompress`](https://github.com/mirage/decompress)
  library** by 3–9× at any ratio it can reach, and reaches ratios OCaml's
  encoder can't;
- **splits the board with Go and Zig**: they win at the low and middle
  levels, lean-zip wins the dense end;
- is outrun across most of the range by the optimized zlib descendants
  (**zlib-ng**, and the memory-safe Rust **zlib-rs**) — but not at the deep
  end: their densest setting lands at exactly the ratio lean-zip reaches at
  L7, where lean-zip is slightly ahead of zlib-rs and ~10% ahead of zlib-ng;
- trails the hand-tuned **C + SIMD** ceiling (libdeflate) by roughly 2× at
  mid ratios, growing to ~10× at the dense end — as expected for the format;
- on the **decode** side, outruns every language-native peer (fflate by >2×,
  OCaml by 5–7×, Go and Zig by 15–30%) while trailing the C-grade decoders
  (miniz_oxide by ~1.45×, libdeflate by ~2.5×).

This codec started out far slower than everything else on the chart — the
animation above replays the climb, one dashboard refresh at a time. The gap
closed not through one clever human insight but through a long series of small,
individually-verified steps. That is the bet behind
Gwern's ["Lean software scaling laws"](https://gwern.net/lean-scaling):
formally-verifiable languages may start from a worse baseline but scale better,
because verified code is the substrate on which automated optimization can
safely compound.

The author cheerfully admits to being an amateur at performance work, which is
rather the point: she didn't have to be an expert, only to keep the proofs
green. If you know how to make DEFLATE go faster, the proofs are waiting to
catch your mistakes; contributions very welcome.

## Using it

Add to your `lakefile.lean`:

```lean
require "kim-em" / "lean-zip"
```

In this repository the Lake project is in `SRC/LEAN`, so a `require` from git names that folder
(the module names are the same as upstream):

```lean
require «lean-zip» from git "https://github.com/Beneficial-AI-Foundation/lean-zip" @ "<commit>" / "SRC/LEAN"
```

(`lakefile.toml`: `[[require]]` with `git = "…"`, `rev = "<commit>"` and `subDir = "SRC/LEAN"`.)

The codec needs no system libraries: it is Lean code plus twelve small C primitives that are
compiled with it. Its one Lean dependency, lean-zip-common, also ships a C file (three
file-handle functions); the codec does not call it, but Lake links it into programs built
with Lake.

```lean
import Zip

-- Zlib format (RFC 1950)
let compressed := Zip.Native.ZlibEncode.compress data (level := 6)
let original ← IO.ofExcept (Zip.Native.ZlibDecode.decompress compressed)

-- Gzip format (RFC 1952; tested against zlib in both directions)
let gzipped := Zip.Native.GzipEncode.compress data (level := 6)
let original ← IO.ofExcept (Zip.Native.GzipDecode.decompress gzipped)

-- Raw DEFLATE (RFC 1951, no header/trailer)
let deflated := Zip.Native.Deflate.deflateRaw data (level := 6)
let original ← IO.ofExcept (Zip.Native.Inflate.inflate deflated)
```

Level 0 emits stored (uncompressed) blocks. Levels 1 through 10 search harder for matches as
the level rises, and levels above 10 behave as 10. Level 10 additionally runs a cost-model
parse (dynamic programming over a restricted set of candidate matches) and keeps whichever
of that and the ordinary matcher's result is smaller. Nothing is proved about speed or output
size at any level: a higher level is not proved to give smaller output, and level 10 is not
proved to give the smallest. The decoders above take an output size limit (default 1 GiB) as
a zip-bomb guard (`maxOutputSize`; the buffer-based `InflateBuf.inflate` calls it `maxOut`);
there is no unlimited mode, and `0` means zero bytes. `InflateBuf.inflate` returns the same
result as the reference decoder and also undoes `deflateRaw`
(`Zip.Native.InflateBuf.inflate_deflateRaw`).

CRC-32 and Adler-32 have verified implementations too
([`Zip.Native.Crc32`](SRC/LEAN/Zip/Native/Crc32.lean),
[`Zip.Native.Adler32`](SRC/LEAN/Zip/Native/Adler32.lean)), each proved equal to its
specification.

## Downloads

`leanzip` is a small command-line program around the library
([`LeanZipCli.lean`](SRC/LEAN/LeanZipCli.lean)):

    leanzip mybigfile.dat          # writes mybigfile.dat.gz
    leanzip -d mybigfile.dat.gz    # writes mybigfile.dat

Both keep the input file, and replace an existing file only with `-f`. The long form names the
output and also writes zlib and raw DEFLATE:

    leanzip compress   [--format gzip|zlib|raw] [--level 0..10] <input> <output>
    leanzip decompress [--max-size BYTES] <input> <output>

    leanzip --self-test

It is a terminal program with no window. It reads and writes files whole, so it needs memory
in proportion to the uncompressed file, plus about 100 MiB. For files of 200 MiB and more
(measured on Linux x86-64; a small file needs little more than the 100 MiB):

| | times the uncompressed size | example |
|---|---|---|
| unpack a `.gz` with one member (the usual case) | 1.3 to 2.5 | 1.4 GiB for 1 GiB |
| unpack zlib, raw DEFLATE or a `.gz` with several members | 2.5 to 3.5 | 0.5 GiB for 200 MiB |
| compress, default level | 2 to 3.5, up to 7 for data that barely compresses | 2.7 GiB for 1 GiB |
| compress, `--level` 9 and 10 | 3.5 to 6, up to 30 for data that barely compresses | 1.7 GiB for 300 MiB |

The released downloads are built by VeriLib from a tagged commit, using the recipe in
[`veriapps-build.toml`](veriapps-build.toml), and listed on VeriApps. There are no GitHub Releases. The Apple silicon Mac build is also stored in this
repository: **[leanzip for Mac — Apple silicon](RELEASES/leanzip-macos-arm64.zip)** (checksum
and build commit in [`RELEASES/`](RELEASES/)); that copy is an older version, with the long form only.

| Platform | Release script | Output |
|---|---|---|
| Windows x86-64 | [`SRC/BUILD/release_windows.ps1`](SRC/BUILD/release_windows.ps1) | `leanzip-windows-x86_64.zip` |
| macOS 14+, Apple silicon | [`SRC/BUILD/release_macos.sh`](SRC/BUILD/release_macos.sh) | `leanzip-macos-arm64.zip` |
| Linux x86-64 | the `[build]` steps of `veriapps-build.toml` | `leanzip-linux-x86_64.tar.gz` |

Each build runs offline from pinned inputs (file name and SHA-256), checks every proof with
the pinned `lean` ([`check_proofs.py`](SRC/BUILD/check_proofs.py)) and requires the result to
equal the committed [`verification.json`](verification.json), builds `leanzip`
([`build.py`](SRC/BUILD/build.py)), runs its self-test, and packs an archive that is byte for
byte the same on every run. The
[Release build check](.github/workflows/release-build-check.yml) workflow runs all three
builds twice on GitHub's machines and compares the results; it publishes nothing.

By hand, from the repository root (inputs in a folder `deps`, see the recipe for the files):

```bash
bash SRC/BUILD/release_macos.sh deps out                       # macOS
```

```powershell
powershell -ExecutionPolicy Bypass -File SRC\BUILD\release_windows.ps1 -Deps C:\deps -Out C:\out
```

or, with Lake and without the release machinery, `cd SRC/LEAN && lake build leanzip` (the
binary is `.lake/build/bin/leanzip`).

Limits: a program you build yourself is signed ad hoc on macOS and not notarized, so the first
launch of a downloaded copy shows a system warning (`xattr -d com.apple.quarantine leanzip`).
VeriLib signs and notarizes the macOS release. The Windows program has no Windows signature,
so Windows may warn the first time. macOS is Apple silicon only, Windows
x86-64 only. There is no iOS version: Lean has no iOS target.

The proofs are about the library functions `leanzip` calls (`compressAuto`, `decompressAuto`);
the argument parsing and file handling in `leanzip` itself are not verified.

Sibling libraries:

- [lean-zlib](https://github.com/kim-em/lean-zlib) — thin FFI bindings to
  system zlib (including streaming APIs), if you want the C library instead
  of the verified codec
- [lean-archive](https://github.com/kim-em/lean-archive) — tar and ZIP
  archives, built on this library and lean-zlib
- [lean-zstd](https://github.com/kim-em/lean-zstd) — Zstandard

## How it's organized

The Lake project is in [`SRC/LEAN`](SRC/LEAN) (the VeriApps layout, see
[`AGENTS.md`](AGENTS.md)); module names are unchanged (`import Zip`, `Zip.Native.*`,
`Zip.Spec.*`).

- [`Zip/Native/`](SRC/LEAN/Zip/Native): the implementation (Lean, with the C primitives in `c/` swapped in at run time)
- [`Zip/Spec/`](SRC/LEAN/Zip/Spec): formal specifications and the correctness proofs
- [`SPEC/`](SRC/LEAN/SPEC) and [`PROOF/`](SRC/LEAN/PROOF): the library's headline guarantees as
  named specs (`ZipSpec.<name>`) with one proof each (`ZipProofs.<name>`), listed in plain
  English in [`specs.csv`](specs.csv); `SPEC/Challenge/` restates them, generated, without proofs
  (`sorry`) for VeriLib's certificate, and nothing imports it
- [`ZipTest/`](SRC/LEAN/ZipTest): unit tests for the native implementation
- [`conformance/`](SRC/conformance): a dev-only sub-package testing the native
  codec against system zlib (via lean-zlib) — translation validation plus RFC
  interop in both directions, and a deterministic fuzz harness
- [`c/`](SRC/LEAN/c): twelve small stopgap primitives in four C files (word-sized reads, in-place
  copies, the decoder's inner copy loop) that Lean core doesn't expose yet. Each has a pure-Lean reference
  body; the proofs are about the reference bodies, and the C is trusted to
  match them (cross-checked at runtime by the conformance sweeps). No
  external compression library is involved; what the proofs trust in full is listed
  under the headline theorem above
- [`references/`](references): RFCs 1950/1951/1952 and related papers

Every source file opens with a module docstring describing its purpose. Shared
utilities (Binary, Handle, BitReader) live in
[lean-zip-common](https://github.com/kim-em/lean-zip-common).

The specifications aim past the tautological. Where possible they characterize
mathematical properties independent of the implementation (`crc32 (a ++ b)`
in terms of `crc32 a` and `crc32 b`, prefix-freeness and the Kraft inequality
for the Huffman codes, invertibility for the codecs) rather than merely
asserting that two pieces of code agree. The round-trip theorem above is the
capstone: it says the encoder and decoder are genuine inverses, not that they
were transcribed from the same RFC.

## Requirements

- Lean toolchain per [`SRC/LEAN/lean-toolchain`](SRC/LEAN/lean-toolchain), via
  [elan](https://github.com/leanprover/elan). Nothing else: the library and
  its tests build without any system C library.
- The dev-only [`conformance/`](SRC/conformance) sub-package additionally needs
  system zlib and `pkg-config` (or `ZLIB_CFLAGS`/`ZLIB_LDFLAGS`); on NixOS,
  [`shell.nix`](shell.nix) provides both.

## Building and testing

```bash
cd SRC/LEAN
lake build      # library, specs, proofs + tests (kernel re-checks every proof)
lake test       # run the native test suite

lake -d ../conformance build   # native↔zlib conformance suite (needs zlib)
lake -d ../conformance test
../conformance/fuzz-inflate.sh # budgeted randomized fuzz run (default 30s)
```

## Known limitations

- The native codec is whole-buffer only; there is no streaming API. For
  bounded-memory streaming, use
  [lean-zlib](https://github.com/kim-em/lean-zlib).
- `deflateRaw` at a given level is deterministic but its exact output is not
  part of the API: optimization work freely changes the emitted bitstream.
  What stays fixed is what the specs prove (round trip, valid output, file
  layout). Interoperation with other tools is tested, not proved.
- Memory consumption during compression is higher than miniz_oxide's.
- A gzip file may have any number of members, but all of them together must fit under
  `maxOutputSize`; the unpackers ignore bytes after the end of a zlib stream and bytes after a
  gzip member that do not start another member.
- The DEFLATE decoder accepts some streams zlib rejects (incomplete Huffman codes; 287–288
  literal/length codes); see the Correctness README.
- CI runs on Linux x86-64; the Release build check workflow also builds and tests `leanzip` on
  Windows and macOS (Apple silicon).
- Decompression trails the C-grade decoders (~1.45× behind miniz_oxide); it
  leads the language-native ones.

## License

Apache 2.0.
