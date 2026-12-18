leanzip
=======

A command-line program that compresses and decompresses one file in the gzip (RFC 1952),
zlib (RFC 1950) or raw DEFLATE (RFC 1951) format. It is built from lean-zip, a DEFLATE
implementation written in Lean 4 whose guarantees are machine-checked.

    leanzip mybigfile.dat          writes mybigfile.dat.gz
    leanzip -d mybigfile.dat.gz    writes mybigfile.dat

Both keep the input file, and replace an existing file only with -f. If writing fails, for
example on a full disk, leanzip says so, exits with code 1 and removes the unfinished output
file; a file it was replacing is then gone. With all options:

    leanzip [-f] [--level 0..10] <file>...
    leanzip -d [-f] [--max-size BYTES] <file>.gz...
    leanzip compress   [--format gzip|zlib|raw] [--level 0..10] <input> <output>
    leanzip decompress [--max-size BYTES] <input> <output>
    leanzip --self-test
    leanzip --version

Defaults: gzip, level 6, and a limit of 1 GiB (1073741824 bytes) on the decompressed size.
To decompress more than that, give a larger --max-size. `decompress` and `-d` recognize the
format from the first bytes of the file. `compress` and `decompress` replace the output file
without asking.

Memory: files are read and written whole, so the program needs memory in proportion to the
uncompressed file, plus about 100 MiB. Measured on Linux x86-64 for files of 200 MiB and more,
as a multiple of the uncompressed size:
  unpack a .gz with one member (the usual case)          1.3 to 2.5  (1 GiB: 1.4 GiB)
  unpack zlib, raw or a .gz with several members         2.5 to 3.5  (200 MiB: 0.5 GiB)
  compress, default level                                2 to 3.5    (1 GiB: 2.7 GiB)
  compress, --level 9 and 10                             3.5 to 6    (300 MiB: 1.7 GiB)
Data that barely compresses but is not recognized as random needs more to compress: up to 7
times its size at the default level and up to 30 times at --level 9 and 10.

Output files get the current time: the original file's modification time is not kept, and the
.gz stores none. File names must be valid UTF-8. On Linux a name that is not is changed before
use (invalid bytes become U+FFFD), so the file is not found.

It is a terminal program and has no window. On Windows run it from PowerShell or the Command
Prompt; on macOS from Terminal.

On a Mac: leanzip is a Terminal program, not an app. Double-clicking it in Finder does not work:
macOS says it cannot be opened or is "not an app", even though it is signed with an Apple
Developer ID and notarized by Apple. Open Terminal and run it by its path, for example
    /Volumes/leanzip/leanzip/leanzip mybigfile.dat
from the opened disk image, or copy the folder to your home folder first
(ditto /Volumes/leanzip/leanzip ~/leanzip). The disk image has a READ ME FIRST.txt with these
steps.

First run
---------
macOS: the copy on VeriApps is signed and notarized by Apple and starts without a warning. A
copy you built yourself is not; if macOS refuses to open it, run once
    xattr -d com.apple.quarantine leanzip
Windows: the program has no Windows signature, so Windows may warn the first time. Choose "More
info", then "Run anyway", or right-click the file, Properties, Unblock.

What is proved, and what is trusted
-----------------------------------
The specifications (in plain English: specs.csv in the source repository) are about the
library functions this program calls. verification.json in this folder is the record of the
proof check made during this build: the Lean kernel checked every proof, and the proofs use
only Lean's three standard axioms. Trusted, not proved: the Lean compiler and runtime, twelve
small C primitives, and this program's own argument and file handling.

Platforms: Windows x86-64, macOS 14 or later on Apple silicon, Linux x86-64.

Source and license: https://github.com/Beneficial-AI-Foundation/lean-zip (Apache 2.0).
The licenses of the code linked into the program are in the licenses folder.
