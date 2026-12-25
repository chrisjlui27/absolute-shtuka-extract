# every-prime: the every-prime slope of the addition tensor

Lean pieces for the Dec 25 thread "Test the every-prime route to the radical".
Memo: `reports/every-prime-radical-memo.md`.

Main result (plain math, memo §1): the generic-end slope σ_ℓ(k) of the valued support
functional on the addition tensor of ℤ/ℓ^k satisfies
τ_ℓ(k) ≤ σ_ℓ(k) ≤ τ_ℓ(k) + 1/(ℓ−1) + (k+1)/(2ℓ^k), with
τ_ℓ(k) = ((ℓ+1)(1+⋯+ℓ^{k−1}) − k)/(2ℓ^k) ∈ [1/2, (ℓ+1)/(2(ℓ−1))).
So across places the slope is ½ log rad N + O(log log N).

Compiled here (Mathlib v4.36.0, std axioms only): the ultrametric Hadamard bound and its
scaled form, the totient and discriminant counts for ℚ_ℓ[ℤ/ℓ^k], the closed form and
bounds for τ, and the expected-excess-valuation estimate. See `Check.lean` / `check-output.txt`.

Build: `lake exe cache get` inside `.lake/packages/mathlib`, then `lake build`.
