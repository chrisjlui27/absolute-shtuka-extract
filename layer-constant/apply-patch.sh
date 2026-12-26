#!/usr/bin/env bash
# Apply the layer-constant patch to Sernau's tree inside definition/.lake/packages/Arithmetic.
# Run once after `lake update`/`lake exe cache get` in definition/. Undo with
#   git -C definition/.lake/packages/Arithmetic checkout -- src
# While the patch is applied, only LayerConstant and CheckLayerConstant (and Sernau's own
# Theorems.Abc) are expected to build; ShtukaDefinition etc. are written for the unpatched tree.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
pkg="$here/../definition/.lake/packages/Arithmetic"
git -C "$pkg" rev-parse HEAD | grep -q '^6b1a33c' || { echo "expected Sernau @ 6b1a33c"; exit 1; }
git -C "$pkg" apply "$here/sernau-layer-constant.patch"
echo "patched. Now: cd definition && lake build CheckLayerConstant"
