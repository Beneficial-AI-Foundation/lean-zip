import Zip

/-!
# `leanzip`: a small command-line program around the verified codec

    leanzip compress   [--format gzip|zlib|raw] [--level 0..10] <input> <output>
    leanzip decompress [--max-size BYTES] <input> <output>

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

end LeanZipCli

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println LeanZipCli.usage
    return 0
  try
    match ← LeanZipCli.run args with
    | .ok () => return 0
    | .error e => IO.eprintln s!"leanzip: {e}"; return 1
  catch e =>
    IO.eprintln s!"leanzip: {e}"
    return 1
