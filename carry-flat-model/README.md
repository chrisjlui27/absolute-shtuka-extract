# carry-flat-model

Lean formalization of the carry flat model (Dec 25 2026, thread "Formalize the carry flat model in Lean").
Hand proofs: `research/pairing-flat-model/pairing-flat-model-memo.md` (PR #36). Memo for this package:
`research/carry-flat-lean/carry-flat-lean-memo.md` in the project files.

The orbit-average carry matrix, with `τ_k = b^{-k} Σ_{d<b^k} h(d/b^k)` (binary entropy in nats; the memo's bits differ by the positive factor `log 2`):

    C₀[k,l] = (n - max k l)·log b - b^{-|k-l|}·τ_{min k l},   0 ≤ k, l < n.

| Lean name | statement |
|---|---|
| `carryMatrix_posDef` | **Theorem 1.** `∀ b ≥ 3, ∀ n, (carryMatrix b n).PosDef` |
| `base_two_eigenvalues` | **Theorem 2.** `∀ n ≥ 3`, `carryMatrix 2 n` has exactly one negative eigenvalue and all others positive |
| `base_two_negative`, `base_two_pos_on_hyperplane`, `base_two_inertia` | the two halves: `e_{n-1} - ½e_{n-2}` is a negative vector (value `log 2/2 - w_{n-1}`); positive definite on an explicit hyperplane |
| `primal_dual` | `L·F(x) ≥ Σ_j (L S_j - v_j)² + (P_{n-1}(c) - c_{n-1}²)` for an explicit dual vector `c(x)`: replaces Schur + Löwner inversion |
| `P_pivot` | the memo's pivot recursion, as an induction on quadratic forms with a 2×2 step test (`StepOK`, monotone in λ) |
| `F_pos`, `F_pos_on_hyperplane` | abstract theorems A and B from a `PivotCert` |
| `inertia_of_hyperplane` | negative vector + positive hyperplane ⇒ one negative eigenvalue, rest positive (Courant–Fischer step) |
| `tau_mono`, `tau_le_half`, `tau_pos` | `τ_k ≤ τ_{k+1}` (concavity), `τ_k ≤ 1/2 = ∫h` (per-cell trapezoid ≤ integral via `z ≤ sinh z`, no integrals), `τ_k > 0` |
| `tau_2_1`, `tau_2_2`, `tau_2_3`, `tau_3_1`, `tau_4_1` | exact values in `log 2, log 3, log 5, log 7` |
| `hilbert_carry_pair_not_flat` | single carry mod 8: in any real inner product space with the forced Gram entries, `⟪𝓘Z, 𝓘Z'⟫ ≤ 3 log 3 - 4 log 2 < log 2 = I(Z;Z')` |

Certificates: `b = 3`: floor γ = 1.1, λ ≥ 2.35; `b = 4`: γ = 1.1, λ ≥ 2.8; `b ≥ 5`: γ = 2 log b − 2, λ ≥ 2 log b (cases 5, 6, 7, ≥ 8); `b = 2`: γ = 0.7, λ ≥ 1.79. Log bounds only from Mathlib's `log 2 ∈ (0.6931471803, 0.6931471808)` and `3¹² > 2¹⁹`, `3¹⁷ < 2²⁷`, `5¹⁰ > 2²³`, `5³ < 2⁷`, `7⁵ > 2¹⁴`, `7¹¹ < 2³¹`.

Lean 4.34.1, Mathlib `d13f23b` (same pin as the root package). Build: `lake build` (8,932 jobs with the Mathlib cache; `lake exe cache get` inside `.lake/packages/mathlib`). Axioms: `lake env lean Check.lean`, output in `check-output.txt` (only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`).
`scripts/flat_triangle_check.py`: direct counts behind the mod-8 hypotheses (and the odd-base contrast).
