# fritz-derivation

Standalone Lean package (Mathlib only, Lean 4.34.1, Mathlib `d13f23b`), from the Dec 22 2026 thread
"Test Fritz duality derivatives for the radical". Memo: `research/fritz-derivation/fritz-derivation-memo.md`
in the project files.

`FritzDerivation/Basic.lean`: Fritz's monotone derivations (arXiv 2112.05949) at the residue endpoint
ε = 0 of the 2-site integral spectrum.

- `no_degenerate_hom`: with `0 ≤ 1` (any tensor-restriction semiring) there are no degenerate homomorphisms,
  so Fritz Part II adds nothing to Strassen's spectrum until a preorder is frozen.
- `deriv_pow`, `deriv_sq_of_kernel`, `deriv_pow_of_unit`, `rad_like_deriv_vanishes`: derivations are
  homogeneous; at a killing point they vanish on squares; a power-invariant (rad-like) derivation is zero.
- Smith-exponent model at ℓ: `count_one_tensor` (D₁ = #{v_ℓ = 1} is a derivation at φ₀ = rank mod ℓ),
  `sum_tensor` (v_ℓ det is a derivation at the size point), `count_one_not_monotone` /
  `count_one_not_antitone`, `count_one_mono_of_residue`.
- `pell_no_go`: 1 + 8y² = x² infinitely often with no prime dividing abc exactly once, so the endpoint
  derivation (log of the exactly-once radical) cannot bound log c.

Build: `lake build` (1,159 jobs from source). Axioms: `check-output.txt` (`lake env lean Check.lean`), standard only.
