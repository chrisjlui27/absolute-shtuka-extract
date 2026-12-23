# cat0-crossing

Flat-sided crossing wire metrics are not spectral points (Dec 23 2026, thread "Build the curved point from moment polytopes").

Every spectral point of k-tensors is realized in a complete CAT(0) space with wire prices = distances (OpenAI, Nov 24 2026, via Zhou arXiv 2611.38525 Thm 3.15). CAT(0) spaces are uniquely geodesic. This package proves the metric consequences, over Mathlib only:

- `segmentRigid_of_strictConvex`: strictly convex real normed spaces satisfy segment rigidity (points between x and z sit at the distance their positions predict). CAT(0) spaces do too (classical, not in Mathlib).
- `no_crossing_mixture`: no wire metric `a·δ_{12|34} + b·δ_{14|23}` with `a, b > 0` is realized in a segment-rigid space, so no geometric mean of two crossing flattening ranks is a spectral point (Zhou Prop. 4.22 is the case a = b).
- `between_forces_segment`: legs metrically between legs 1 and 2 are collinear; pins Alman–Li–Pratt's 4-mode point (arXiv 2604.01386 Thm 3.22) to a segment.
- `euler_quadrilateral`, `euler_inequality`: Euler's quadrilateral identity and inequality in real inner product spaces (the Berg–Nikolaev CAT(0) test, Euclidean case).
- `square_euler_iff`, `crofton_square_tight`, `pure_crossing_violates`: on symmetric square metrics `α Σ δ_i + β (δ_{12|34} + δ_{14|23})` the quadrilateral inequality holds iff `β ≤ √2 α`; the Euclidean (Crofton) unit square is exactly at equality; pure crossings fail.

Lean 4.34.1, Mathlib `d13f23b`. Build: `lake build Cat0Crossing` (2,269 jobs, Mathlib from source); axioms: `lake env lean Check.lean`, output in `check-output.txt`.
Memo: `research/curved-point-moment/curved-point-moment-memo.md` in the project files.
