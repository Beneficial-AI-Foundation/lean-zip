# leanzip releases for Mac

[**Download leanzip-macos-arm64.zip**](leanzip-macos-arm64.zip)

`leanzip` (Lean 4.35.0-rc3) for Apple silicon Macs (arm64), macOS 14 or later. It is a
command-line program: unzip, then run `leanzip/leanzip --help` in Terminal. The ZIP holds the
whole program; it needs only libraries that ship with macOS.

Open `leanzip-macos-arm64.zip` on GitHub and choose **Download raw file**.
`SHA256SUMS.txt` holds its SHA-256 checksum. This package was built from commit
`bfac933173a93af8ee1ddd26741d6770f322f949` by `SRC/BUILD/release_macos.sh`, twice, with
identical bytes (the "Release build check" workflow). Building that commit again with the
same toolchain and Xcode Command Line Tools should give the same file.

The program is ad-hoc signed, not Apple-notarized. A browser download is quarantined; clear it
once with `xattr -d com.apple.quarantine leanzip/leanzip`.

This `RELEASES` folder is the only place program packages are published on GitHub. When
publishing a new build, update this ZIP, its checksum and the commit above together. Do not
create GitHub Releases. Windows and Linux packages are built by VeriLib from a `v*` tag.
