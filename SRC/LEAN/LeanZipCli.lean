import Zip

/-!
# `leanzip`: a small command-line program around the verified codec

    leanzip compress   [--format gzip|zlib|raw] [--level 0..10] <input> <output>
    leanzip decompress [--max-size BYTES] <input> <output>
    leanzip --self-test
    leanzip --version

`compress` calls `Zip.Native.compressAuto` and `decompress` calls `Zip.Native.decompressAuto`
(format detected from the first bytes), the two functions of the spec `auto_format_dispatch`.
Files are read and written whole: there is no streaming.
-/

open Zip.Native

namespace LeanZipCli

def usage : String :=
  "usage:\n" ++
  "  leanzip compress   [--format gzip|zlib|raw] [--level 0..10] <input> <output>\n" ++
  "  leanzip decompress [--max-size BYTES] <input> <output>\n" ++
  "  leanzip --self-test | --version | --help\n" ++
  "Defaults: gzip, level 6, size limit 1 GiB (1073741824 bytes)."

structure Options where
  format : CompressFormat := .gzip
  level : UInt8 := 6
  maxSize : Nat := 1024 * 1024 * 1024
  files : List String := []

/-- Parse the options and file names that follow the command word. -/
def parse : List String → Options → Except String Options
  | [], o => .ok o
  | "--format" :: v :: rest, o =>
    match v with
    | "gzip" => parse rest { o with format := .gzip }
    | "zlib" => parse rest { o with format := .zlib }
    | "raw" => parse rest { o with format := .rawDeflate }
    | _ => .error s!"unknown format '{v}' (expected gzip, zlib or raw)"
  | "--level" :: v :: rest, o =>
    match v.toNat? with
    | some n => if n ≤ 10 then parse rest { o with level := n.toUInt8 }
                else .error s!"level {n} is out of range (0..10)"
    | none => .error s!"'{v}' is not a level (0..10)"
  | "--max-size" :: v :: rest, o =>
    match v.toNat? with
    | some n => parse rest { o with maxSize := n }
    | none => .error s!"'{v}' is not a size in bytes"
  | arg :: rest, o =>
    if arg.startsWith "--" then .error s!"unknown or incomplete option '{arg}'"
    else parse rest { o with files := o.files ++ [arg] }

/-- Run one command; `.error` carries the message for the user. -/
def run (args : List String) : IO (Except String Unit) := do
  match args with
  | cmd :: rest =>
    if cmd != "compress" && cmd != "decompress" then
      return .error s!"unknown command '{cmd}'\n{usage}"
    match parse rest {} with
    | .error e => return .error e
    | .ok o =>
      match o.files with
      | [input, output] =>
        let data ← IO.FS.readBinFile input
        if cmd == "compress" then
          IO.FS.writeBinFile output (compressAuto data o.format o.level)
          return .ok ()
        else
          match decompressAuto data o.maxSize with
          | .ok out => IO.FS.writeBinFile output out; return .ok ()
          | .error e => return .error s!"cannot decompress '{input}': {e}"
      | _ => return .error s!"expected an input file and an output file\n{usage}"
  | [] => return .error usage

/-- The version shown by `--version` (lean-zip versions follow the Lean toolchain). -/
def version : String := "leanzip " ++ Lean.versionString

/-- Deterministic test data: `n` bytes from a small linear congruential generator, with runs
    (every fourth block of 64 bytes is constant) so that matches and literals both occur. -/
def sampleData (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x : UInt32 := 0x2545F491
  for i in [0:n] do
    x := x * 1664525 + 1013904223
    out := out.push (if (i / 64) % 4 == 0 then 0x41 else (x >>> 24).toUInt8)
  return out

/-- Checks run inside every release build: round trips for every format and several levels on
    empty, one-byte, small and 200 kB inputs; one gzip file and one zlib file written by other
    tools; the size limit; and rejection of a damaged file. Returns the failures. -/
def selfTest : Array String := Id.run do
  let mut failures : Array String := #[]
  let inputs : List (String × ByteArray) :=
    [("empty", ByteArray.empty), ("one byte", ByteArray.mk #[0x41]),
     ("text", "The quick brown fox jumps over the lazy dog. ".toUTF8),
     ("200 kB", sampleData 200000)]
  for (name, data) in inputs do
    for (fname, format) in [("gzip", CompressFormat.gzip), ("zlib", .zlib)] do
      for level in [0, 1, 6, 9, 10] do
        match decompressAuto (compressAuto data format level.toUInt8) with
        | .ok out => if out != data then
            failures := failures.push s!"round trip differs: {name}, {fname}, level {level}"
        | .error e => failures := failures.push s!"round trip failed: {name}, {fname}, level {level}: {e}"
    for level in [0, 1, 6, 9, 10] do
      match Inflate.inflate (Deflate.deflateRaw data level.toUInt8) with
      | .ok out => if out != data then
          failures := failures.push s!"round trip differs: {name}, raw, level {level}"
      | .error e => failures := failures.push s!"round trip failed: {name}, raw, level {level}: {e}"
  -- "hello\n" as written by gzip 1.x (`printf 'hello\n' | gzip -n`)
  let foreignGzip := ByteArray.mk #[0x1f, 0x8b, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03,
    0xcb, 0x48, 0xcd, 0xc9, 0xc9, 0xe7, 0x02, 0x00, 0x20, 0x30, 0x3a, 0x36, 0x06, 0x00, 0x00, 0x00]
  -- "hello\n" as written by zlib (`zlib.compress(b'hello\n')`)
  let foreignZlib := ByteArray.mk #[0x78, 0x9c, 0xcb, 0x48, 0xcd, 0xc9, 0xc9, 0xe7, 0x02, 0x00,
    0x08, 0x4b, 0x02, 0x1f]
  let hello := "hello\n".toUTF8
  if (decompressAuto foreignGzip).toOption != some hello then
    failures := failures.push "a gzip file written by gzip was not read correctly"
  if (decompressAuto foreignZlib).toOption != some hello then
    failures := failures.push "a zlib file written by zlib was not read correctly"
  if (decompressAuto foreignGzip 5).toOption.isSome then
    failures := failures.push "the size limit was not enforced"
  let damaged := foreignGzip.set! 20 0x31
  if (decompressAuto damaged).toOption.isSome then
    failures := failures.push "a gzip file with a wrong CRC-32 was accepted"
  return failures

end LeanZipCli

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println LeanZipCli.usage
    return 0
  if args == ["--version"] then
    IO.println LeanZipCli.version
    return 0
  if args == ["--self-test"] then
    let failures := LeanZipCli.selfTest
    for f in failures do IO.eprintln s!"leanzip self-test: {f}"
    if failures.isEmpty then
      IO.println "leanzip self-test: passed"
      return 0
    return 1
  try
    match ← LeanZipCli.run args with
    | .ok () => return 0
    | .error e => IO.eprintln s!"leanzip: {e}"; return 1
  catch e =>
    IO.eprintln s!"leanzip: {e}"
    return 1
