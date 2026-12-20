# fold: OpenAI's synthetic square vs Alpöge's ArithmeticGaussianGeometry

A small Lake project that imports both extracts in this repository (the abc extract at the root and the
BSD extract in `../bsd`, same Lean 4.34.1 and Mathlib `d13f23b`) and checks the dictionary between them.
Plain-math account: `research/square-fold/square-fold-memo.md` in the project files.

| File | What it proves |
|---|---|
| `src/Fold/Shadow.lean` | One schema `GradesWithRebate` (weights of kernel and image + per-prime loss ≤ weight + fee). The square's `QGauge.ht_grade` and AGG's `ArakelovDegree.cut` both instantiate it (`square_gradesWithRebate`, `agg_gradesWithRebate`). Reductions carry images in both (`square_carriesImages`, `agg_carriesImages`). |
| `src/Fold/Crystalline.lean` | Mathlib only. Legs `p − [y]` in `W(R)`: `φ(p − [y]) = p − [y^p]` (`frobenius_leg`, `frobenius_iterate_leg`); along a map to a reduced ring killing `ϖ`, every leg `p − [ϖ^{1/p^j}]` maps to `p` (`map_leg_of_root`) and `(leg^m)` maps onto `(p^m)` (`map_span_leg_pow`). |
| `src/Fold/Lens.lean` | `lens_frobenius_gluing`: a square pairing is a Frobenius graph (`t = p^k s`), the two evaluations agree on the lens, the lens has length mass·comass·log p, and the lens intertwines local actions twisted by `Frob^k` on branches. |

Build: `lake build` (9,404 jobs with Mathlib; Mathlib from source ≈ 2.5 h on 4 cores, `fold` adds ≈ 10 min).
`lake update` hangs in `cache get` here (cache.mathlib.org is blocked); kill it after the clone.
Axioms: `reports/check-output.txt` (all theorems: propext, Classical.choice, Quot.sound).

Audit: the square's interface closure (`Rectangle.Pages` + `Square.Trial`, 154 modules) contains no
Gaussian, partition-filtration or entropy-variance structure; the only hit for "entropy" is a scalar unit
`Params.ent` in `Square/Station.lean`.
