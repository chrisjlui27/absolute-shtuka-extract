# crossing-point

Standalone Lean package (Mathlib only, Lean 4.34.1, Mathlib `d13f23b`), from the Dec 22 2026 thread
"Find an explicit non-tree spectral point". Memo: `research/crossing-point/crossing-point-memo.md` in the project files.

`CrossingPoint/SupportNoGo.lean`: **no support-type functional is a flat.** Any functional of the form
"sup over distributions on the support (in any choice of bases) of a relabelling-invariant function of the
law of the index vector" (Strassen's support functionals, any entropy or cut-information variant) prices
GHZ on two disjoint clusters at most at the product of the cluster prices (coupling lemma; transversal of a
nonsingular matrix). A flat prices GHZ by the half-perimeter, which breaks this on any `w × h` rectangle with
`h < w` (two short wires far apart).

Build: `lake build` (about 3,000 jobs from source). Axioms: `check-output.txt` (`lake env lean Check.lean`).
