#!/usr/bin/env bash
# Build the F_q(t) files inside a fresh copy of Sernau's tree (lsernau/abc-lean @ 6b1a33c,
# Lean 4.36.0, Mathlib v4.36.0). The files only add the folder src/New/FF; nothing of Sernau's is changed.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
ws="$here/workspace"
[ -d "$ws" ] || git clone https://github.com/lsernau/abc-lean "$ws"
git -C "$ws" checkout -q 6b1a33c
mkdir -p "$ws/src/New/FF" && cp "$here"/New/FF/*.lean "$ws/src/New/FF/"
cd "$ws"
lake exe cache get
lake build New.FF.AdelicModel          # ~600 of Sernau's modules; about 10 min from the cache on 4 cores
lake env lean "$here/CheckFF.lean"     # should match check-output.txt
