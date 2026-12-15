#!/bin/bash
# leanzip release build for macOS on Apple silicon (arm64), from pinned sources.
#
#   bash SRC/BUILD/release_macos.sh <deps_dir> <out_dir>
#
# Writes <out_dir>/leanzip-macos-arm64.zip. Run from any directory; the sources are the tree
# this script is in. The build is offline and byte for byte reproducible: the same commit,
# sources, Lean toolchain and Xcode Command Line Tools give the same ZIP.
#
# Inputs, and nothing else:
#   - <deps_dir>: the [[source]] archives of veriapps-build.toml, either as
#     <deps_dir>/<name>/<file> (VeriLib layout) or <deps_dir>/<file>. Each sha256 is checked.
#   - The Lean toolchain named in SRC/LEAN/lean-toolchain: $LEAN_TOOLCHAIN, default
#     ~/.elan/toolchains/leanprover--lean4---v<version>.
#   - Xcode Command Line Tools (clang, ld, make, codesign, python3) in /usr/bin.
#   - SOURCE_DATE_EPOCH: the commit time; taken from git when unset and in a checkout.
#
# Steps: build static GMP and libuv for macOS 14, unpack lean-zip-common, check every proof
# and compare the record with the committed verification.json, build dist/leanzip with
# build.py (self-test, ad-hoc signature), pack the ZIP deterministically and check that the
# packed program is the built one and still verifies.
#
# Adapted from SRC/BUILD/release_macos.sh of LeanEdit (MIT license, Beneficial AI Foundation).
set -euo pipefail

if [ $# -ne 2 ]; then
    echo "usage: bash SRC/BUILD/release_macos.sh <deps_dir> <out_dir>" >&2
    exit 2
fi

ROOT=$(cd "$(dirname "$0")/../.." && pwd -P)
DEPS=$(cd "$1" && pwd -P)
mkdir -p "$2"
OUT=$(cd "$2" && pwd -P)
LEAN_VERSION=$(sed -e 's/.*:v//' "$ROOT/SRC/LEAN/lean-toolchain")
TOOLCHAIN=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v$LEAN_VERSION}
OUTPUT=leanzip-macos-arm64.zip

# Pinned sources: name, file, sha256 (the same entries as veriapps-build.toml).
SOURCES="
zipCommon lean-zip-common-a9ffa91f53ff542c3ce96619d7b455d676e8ebc9.tar.gz 656b54bb0ff186e98ec1e33c550744ed56508b7c5213b5177bc1fcbc42ae90c6
gmp       gmp-6.3.0.tar.xz           a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898
libuv     libuv-v1.53.0-dist.tar.gz  21425fa398be98b51181a1885df31428092d5435c4373a396351e427322e5f1b
"

fail() { echo "release_macos.sh: $*" >&2; exit 1; }
step() { echo; echo "=== $*"; }

[ "$(uname -s)" = Darwin ] || fail "macOS required"
[ "$(uname -m)" = arm64 ] || fail "Apple silicon (arm64) required"
for tool in /usr/bin/clang /usr/bin/make /usr/bin/python3 /usr/bin/codesign /usr/bin/xcrun /usr/bin/otool /usr/bin/ditto; do
    [ -x "$tool" ] || fail "missing $tool (install the Xcode Command Line Tools)"
done
[ -x "$TOOLCHAIN/bin/lean" ] || fail "Lean toolchain not found at $TOOLCHAIN (set LEAN_TOOLCHAIN)"
"$TOOLCHAIN/bin/lean" --version | grep -q "version $LEAN_VERSION," || fail "$TOOLCHAIN is not Lean $LEAN_VERSION"

if [ -z "${SOURCE_DATE_EPOCH:-}" ]; then
    SOURCE_DATE_EPOCH=$(git -C "$ROOT" log -1 --format=%ct 2>/dev/null) ||
        fail "SOURCE_DATE_EPOCH is unset and $ROOT is not a git checkout"
fi
export SOURCE_DATE_EPOCH

# A fixed environment: no locale, timezone or user settings leak into the build.
export TZ=UTC LC_ALL=C LANG=C PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1
export PATH=/usr/bin:/bin:/usr/sbin:/sbin
export MACOSX_DEPLOYMENT_TARGET=14.0
export ZERO_AR_DATE=1  # ar/libtool/ld: no timestamps in archives or debug maps
unset CFLAGS CPPFLAGS LDFLAGS CC CXX LEAN_PATH LEAN_SYSROOT
JOBS=$(sysctl -n hw.ncpu)
# The proof check runs one Lean process per job and the largest modules need several GB each:
# allow one job per 4 GB of memory, so a small machine does not start swapping.
MEM_GB=$(( $(sysctl -n hw.memsize) / 1073741824 ))
CHECK_JOBS=$(( MEM_GB / 4 ))
[ "$CHECK_JOBS" -ge 1 ] || CHECK_JOBS=1
[ "$CHECK_JOBS" -le "$JOBS" ] || CHECK_JOBS=$JOBS

WORK=$(mktemp -d "${TMPDIR:-/tmp}/leanzip-release.XXXXXX")
WORK=$(cd "$WORK" && pwd -P)
trap 'rm -rf "$WORK"' EXIT
# Paths that differ between runs never reach the binary: the build directory is mapped to a
# constant and nothing is compiled with debug information.
COMPAT=$WORK/compat
MAP="-g0 -ffile-prefix-map=$WORK=/build"
mkdir -p "$WORK/src" "$COMPAT/licenses"

step "Checking pinned sources in $DEPS"
archive_path() {
    if [ -f "$DEPS/$1/$2" ]; then echo "$DEPS/$1/$2"
    elif [ -f "$DEPS/$2" ]; then echo "$DEPS/$2"
    else fail "missing source archive $2 (expected $DEPS/$1/$2)"
    fi
}
echo "$SOURCES" | while read -r name file sha; do
    [ -n "$name" ] || continue
    path=$(archive_path "$name" "$file")
    actual=$(shasum -a 256 "$path" | cut -d' ' -f1)
    [ "$actual" = "$sha" ] || fail "sha256 mismatch for $file: $actual, expected $sha"
    echo "ok  $sha  $file"
    mkdir -p "$WORK/src/$name"
    tar -xf "$path" -C "$WORK/src/$name" --strip-components=1
done

step "GMP 6.3.0 (static)"
(cd "$WORK/src/gmp" &&
    ./configure --build=aarch64-apple-darwin --host=aarch64-apple-darwin \
        --prefix="$WORK/gmp" --enable-static --disable-shared CFLAGS="-O2 $MAP" &&
    make -j"$JOBS" && make install)
cp "$WORK/gmp/lib/libgmp.a" "$COMPAT/"
for name in COPYING COPYING.LESSERv3 COPYINGv2; do cp "$WORK/src/gmp/$name" "$COMPAT/licenses/gmp-$name"; done

step "libuv 1.53.0 (static)"
(cd "$WORK/src/libuv" &&
    ./configure --prefix="$WORK/libuv" --enable-static --disable-shared CFLAGS="-O2 $MAP" &&
    make -j"$JOBS" && make install)
cp "$WORK/libuv/lib/libuv.a" "$COMPAT/"
for name in LICENSE LICENSE-extra; do cp "$WORK/src/libuv/$name" "$COMPAT/licenses/libuv-$name"; done

cd "$ROOT"
export LEANZIP_LEAN="$TOOLCHAIN/bin/lean"
export LEANZIP_ZIPCOMMON="$WORK/src/zipCommon"

step "Proof check (must reproduce verification.json)"
cp verification.json "$WORK/recorded.json"
python3 SRC/BUILD/check_proofs.py --jobs "$CHECK_JOBS"
cmp "$WORK/recorded.json" verification.json

step "leanzip (self-test, ad-hoc signature) and $OUTPUT"
python3 SRC/BUILD/build.py --toolchain "$TOOLCHAIN" --compat-libs "$COMPAT" --jobs "$JOBS" --out "$OUT/$OUTPUT"

step "Checking $OUTPUT"
# The packed program must be exactly the built one, still validly signed.
mkdir "$WORK/unpacked"
/usr/bin/ditto -x -k "$OUT/$OUTPUT" "$WORK/unpacked"
diff -r dist/leanzip "$WORK/unpacked/leanzip"
codesign --verify --strict "$WORK/unpacked/leanzip/leanzip"
"$WORK/unpacked/leanzip/leanzip" --self-test
if xattr -r "$WORK/unpacked/leanzip" | grep -q .; then fail "extended attributes in $OUTPUT"; fi
echo
echo "Built: $OUT/$OUTPUT"
shasum -a 256 "$OUT/$OUTPUT"
