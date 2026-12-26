#!/usr/bin/env bash
# Set up the layer-constant workspace: fetch Sernau's tree and Mathlib's cache into
# layer-constant/workspace, then apply sernau-layer-constant.patch to that copy only.
# The libraries in definition/ use their own, unpatched copy, so both build side by side:
#   (cd definition && lake build)                      # unpatched tree
#   (cd layer-constant/workspace && lake build)        # patched tree: LayerConstant, CheckLayerConstant
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
ws="$here/workspace"
cd "$ws"
lake exe cache get
pkg="$ws/.lake/packages/Arithmetic"
git -C "$pkg" rev-parse HEAD | grep -q '^6b1a33c' || { echo "expected Sernau @ 6b1a33c"; exit 1; }
if git -C "$pkg" diff --quiet; then
  git -C "$pkg" apply "$here/sernau-layer-constant.patch"
  echo "patched $pkg"
else
  echo "$pkg already has local changes; left as is"
fi
echo "Now: cd $ws && lake build    (~25 min on 4 cores from the Mathlib cache)"
