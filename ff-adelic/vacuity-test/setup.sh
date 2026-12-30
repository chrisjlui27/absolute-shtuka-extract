#!/usr/bin/env bash
# Rebuild the vacuity test against gln @9924a353b (needs elan + Lean 4.34.1 toolchain).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
git clone --depth 1 https://github.com/constantterm/gln workspace/gln
cd workspace/gln
lake exe cache get
lake build Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka \
  Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationVirtualLattice
mkdir -p Vacuity && cp "$here/ShtukaVacuity.lean" Vacuity/
lake env lean Vacuity/ShtukaVacuity.lean
