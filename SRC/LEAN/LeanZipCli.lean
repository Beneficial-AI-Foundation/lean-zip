import Zip

/-!
# `leanzip`: a small command-line program around the verified codec

    leanzip [-f] [--level 0..10] <file>...           writes <file>.gz
    leanzip -d [-f] [--max-size BYTES] <file>.gz...   writes <file>
    leanzip compress   [--format gzip|zlib|raw] [--level 0..10] <input> <output>
    leanzip decompress [--max-size BYTES] <input> <output>
    leanzip --self-test
    leanzip --version

The first two are the short form. It keeps the input file, and it replaces an existing file only
with `-f`. A file whose name is a command word is given as `./compress`.

`compress` and the short form call `Zip.Native.compressAuto`; `decompress` and `-d` call `Zip.Native.decompressAuto`
(format detected from the first bytes), the two functions of the spec `auto_format_dispatch`.
Files are read and written whole: there is no streaming.
-/

open Zip.Native

namespace LeanZipCli

def usage : String :=
  "usage:\n" ++
  "  leanzip [-f] [--level 0..10] <file>...            compress: writes <file>.gz\n" ++
  "  leanzip -d [-f] [--max-size BYTES] <file>.gz...   unpack: writes <file>\n" ++
  "  leanzip compress   [--format gzip|zlib|raw] [--level 0..10] <input> <output>\n" ++
  "  leanzip decompress [--max-size BYTES] <input> <output>\n" ++
  "  leanzip --self-test | --version | --help\n" ++
  "Defaults: gzip, level 6, size limit 1 GiB (1073741824 bytes).\n" ++
  "The first two keep the input file and replace an existing file only with -f;\n" ++
  "compress and decompress replace the output file without asking."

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

/-- The file the short form writes when it compresses. A file that already ends in `.gz` or `.tgz`
    is refused, so that packing it twice by mistake is not possible. -/
def packedName (file : String) : Except String String :=
  if file.endsWith ".gz" || file.endsWith ".tgz" then
    .error s!"'{file}' is already compressed; to unpack it: leanzip -d {file}"
  else .ok (file ++ ".gz")

/-- The file `-d` writes: the name without `.gz`, and `.tar` in place of `.tgz`. -/
def unpackedName (file : String) : Except String String :=
  let without (n : Nat) := String.ofList (file.toList.take (file.length - n))
  let base := if file.endsWith ".tgz" then without 4 else without 3
  if !(file.endsWith ".tgz" || file.endsWith ".gz") || base.isEmpty || base.endsWith "/" || base.endsWith "\\" then
    .error s!"'{file}' does not end in .gz or .tgz; name the output yourself: leanzip decompress <input> <output>"
  else .ok (if file.endsWith ".tgz" then base ++ ".tar" else base)

/-- Remove what a failed write left at `output`, but only an ordinary file: a symbolic link, a
    device such as `/dev/full` or a pipe is left alone, and so is the input file itself
    (`leanzip compress f f`), whose old content the open already discarded. `realPath` is used
    only to compare the two names. -/
def removePartial (output : String) (input : Option String := none) : IO Unit := do
  try
    if let some i := input then
      if (← IO.FS.realPath i) == (← IO.FS.realPath output) then return
    if (← System.FilePath.symlinkMetadata output).type == .file then IO.FS.removeFile output
  catch _ => pure ()

/-- Write an output file. With `force` the file is opened as `IO.FS.writeBinFile` opens it
    (`.write`: created, or emptied if it exists); without it an existing file is left alone
    (`writeNew` fails if the file appeared in the meantime). The data is flushed before the file is
    closed, so that a write error such as a full disk is reported here and not lost when the file
    is closed. After a failed write the file is removed if it is an ordinary file (see
    `removePartial`; an error while removing it is ignored), and the error names the file. -/
def writeOutput (output : String) (data : ByteArray) (force : Bool)
    (input : Option String := none) : IO Unit := do
  let h ← if force then IO.FS.Handle.mk output .write else IO.FS.Handle.mk output .writeNew
  try
    h.write data
    h.flush
  catch e =>
    removePartial output input
    throw (IO.userError s!"cannot write '{output}': {e}")

/-- The short form for one file: `file` to `file.gz`, or back with `unpack`. Prints one line. -/
def runShort (unpack force : Bool) (o : Options) (file : String) : IO (Except String Unit) := do
  match (if unpack then unpackedName file else packedName file) with
  | .error e => return .error e
  | .ok output =>
    if !force && (← System.FilePath.pathExists output) then
      return .error s!"'{output}' already exists; -f replaces it"
    let data ← IO.FS.readBinFile file
    let result := if unpack then decompressAuto data o.maxSize else .ok (compressAuto data .gzip o.level)
    match result with
    | .error e => return .error s!"cannot decompress '{file}': {e}"
    | .ok out =>
      writeOutput output out force
      IO.println s!"{file} -> {output} ({data.size} -> {out.size} bytes)"
      return .ok ()

/-- The short form for all files given. A file that fails does not stop the others. -/
def runFiles (args : List String) : IO (Except String Unit) := do
  let flags := ["-d", "-f"]
  match parse (args.filter (!flags.contains ·)) {} with
  | .error e => return .error e
  | .ok o =>
    if let some bad := o.files.find? (·.startsWith "-") then
      return .error s!"unknown option '{bad}'\n{usage}"
    if o.files.isEmpty then return .error s!"expected a file\n{usage}"
    match o.format with
    | .gzip => pure ()
    | _ => return .error "the short form writes gzip; for zlib or raw: leanzip compress --format ... <input> <output>"
    let mut failures : List String := []
    for file in o.files do
      let result ← try runShort (args.contains "-d") (args.contains "-f") o file
        catch e => pure (.error (toString e))
      if let .error e := result then failures := failures ++ [e]
    return if failures.isEmpty then .ok () else .error ("\nleanzip: ".intercalate failures)

/-- Run one command; `.error` carries the message for the user. -/
def run (args : List String) : IO (Except String Unit) := do
  match args with
  | cmd :: rest =>
    if cmd != "compress" && cmd != "decompress" then return ← runFiles args
    match parse rest {} with
    | .error e => return .error e
    | .ok o =>
      match o.files with
      | [input, output] =>
        let data ← IO.FS.readBinFile input
        if cmd == "compress" then
          writeOutput output (compressAuto data o.format o.level) (force := true) (input := some input)
          return .ok ()
        else
          match decompressAuto data o.maxSize with
          | .ok out => writeOutput output out (force := true) (input := some input); return .ok ()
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
