# RH for curves from the eighth clause (function-field test)

Bridge statements for `rh-curves-memo.md` (also in project files, `research/rh-curves-eighth-clause/`).
The release's RH route (Castelnuovo–Severi for primes, then Bombieri's averaging over sheets),
instantiated on a curve over 𝔽_q, gives the Weil bound with the sharp constant.

**Theorems (`src/RHCurves/Basic.lean`).**

- `hodge_route_upper`: Hodge index for `D = mΓ + nΔ` (`m, n ≥ 0`) plus only `Γ·Δ ≥ N` gives
  `m n (N − q − 1) ≤ g (m² q + n²)`. No transversality.
- `upper_iff_oneSided`: that family is equivalent to `N − q − 1 ≤ 2 g √q`.
- `oneSided_not_enough`: fake Weil numbers 8, 2 at `q = 16` pass every one-sided test.
- `bombieri_lower`: `∑_σ N_σ = |G| (q + 1)` and `N_σ ≤ q + 1 + c` give `N_τ ≥ q + 1 − (|G| − 1) c`.
- `weil_hyperelliptic`: a curve and its quadratic twist give `|N − q − 1| ≤ 2 g √q`.

Axioms: `[propext, Classical.choice, Quot.sound]` (`check-output.txt`).
Build: Lean 4.36.0, Mathlib v4.36.0. Run `lake exe cache get` in `.lake/packages/mathlib`, then `lake build`.
`ffcs.py` (numerics on four genus-2 curves) and its output are alongside.
