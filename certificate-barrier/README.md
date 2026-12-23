# certificate-barrier

Standalone Lean package (Mathlib only, Lean 4.34.1, Mathlib `d13f23b`), from the Dec 23 2026 thread
"Characterise what any curved point must satisfy". Memo: `research/curved-point-constraints/curved-point-constraints-memo.md`
in the project files.

A planar spectral point prices one GHZ network exactly as the Crofton-weighted geometric mean
`M_S = ∏_B R_B ^ c_B` of flattening ranks (by Crofton's formula), and a direct sum of networks at most at it.
`CertificateBarrier/Basic.lean` proves, for an abstract preordered commutative monoid and a finite family of
monotone multiplicative points:

- `sum_gmean_le`: Hölder for weighted geometric means (direct sums of networks are worth at most `M`);
- `lower_barrier`: a certificate `a ≤ T^n * b` with `b` one network proves at most `M(T)`;
- `upper_barrier`: a certificate `T^n * b ≤ a` with `a` one network proves at least `M(T)`;
- `upper_barrier_const`: if all points equal `r` on `T` (the W state: every flattening rank is 2), no one-network
  upper certificate shows a value below `r`.

Build: `lake build` (2,080 jobs from source; only `Mathlib.Analysis.MeanInequalities` and its dependencies).
Axioms: `check-output.txt` (`lake env lean Check.lean`), standard three, no `sorry`.
