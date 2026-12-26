#!/usr/bin/env bash
# Build the RH-weak fork: Sernau's tree @ 6b1a33c with fork.patch applied, plus src/ShtukaRHWeak.
# Usage: ./setup.sh <dir>   (needs elan with toolchain v4.36.0; cache.mathlib.org reachable)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dir=${1:-abc-lean-rhweak}
git clone https://github.com/lsernau/abc-lean "$dir"
cd "$dir"
git checkout 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
git apply "$here/fork.patch"
cp -r "$here/src/ShtukaRHWeak" "$here/src/ShtukaRHWeak.lean" src/
cp "$here/CheckRHWeak.lean" .
cat >> lakefile.toml <<'TOML'

[[lean_lib]]
name = "ShtukaRHWeak"
srcDir = "src"
globs = ["ShtukaRHWeak", "ShtukaRHWeak.+"]

[[lean_lib]]
name = "CheckRHWeak"
TOML
lake exe cache get
lake build ShtukaRHWeak CheckRHWeak
