import Mathlib

/-!
# The eighth-clause route to the Weil bound, in its function-field form (bridge statements)

Companion to `research/rh-curves-eighth-clause/rh-curves-memo.md` (project files, Dec 25 2026).
Only the arithmetic of the route is checked here; the geometry (Hodge index on `C × C`, local
intersection numbers, Frobenius on the fibres of a Galois cover) enters as hypotheses.

Notation. `q` is the size of the constant field, `g` the genus, `N` the number of rational points,
`A = N - q - 1`. On `S = C × C`: `Γ` the graph of Frobenius, `Δ` the diagonal, with
`Γ·Γ = q (2 - 2g)`, `Δ·Δ = 2 - 2g`, fibre degrees `(1, q)` and `(1, 1)`.

* `hodge_route_upper`: Hodge index for `D = m Γ + n Δ` with `m, n ≥ 0`, and only `Γ·Δ ≥ N`
  (each coincidence counts at least once, no transversality, no `dF = 0`), give the one-sided
  quadratic inequality `m n A ≤ g (m² q + n²)`.
* `upper_iff_oneSided`: that family of inequalities over `m, n ≥ 0` is equivalent to
  `A ≤ 2 g √q`: the route's upper constant is Weil's, exactly.
* `oneSided_not_enough`: the one-sided family does not imply the two-sided bound
  (fake Weil numbers `8, 2` at `q = 16`, `g = 1`).
* `bombieri_lower`, `weil_hyperelliptic`: averaging over the sheets of a Galois cover of `ℙ¹`
  (`∑_σ N_σ = |G| (q + 1)`) turns upper bounds for every twist into a lower bound; for a double
  cover of `ℙ¹` this gives `|N - q - 1| ≤ 2 g √q` with the sharp constant.
-/

namespace RHCurves

open Real

/-- Hodge index on `C × C` for `D = m Γ + n Δ` (`D·D ≤ 2 d₁ d₂`), with the local count only
bounded below (`N ≤ Γ·Δ`), gives the one-sided Weil inequality for `m, n ≥ 0`. -/
theorem hodge_route_upper {q g N GD m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hodge : m ^ 2 * (q * (2 - 2 * g)) + 2 * m * n * GD + n ^ 2 * (2 - 2 * g)
      ≤ 2 * (m + n) * (m * q + n))
    (gain : N ≤ GD) :
    m * n * (N - q - 1) ≤ g * (m ^ 2 * q + n ^ 2) := by
  have hmn : 0 ≤ m * n := mul_nonneg hm hn
  nlinarith [mul_le_mul_of_nonneg_left gain hmn]

/-- The one-sided family over `m, n ≥ 0` is exactly the sharp upper Weil bound. -/
theorem upper_iff_oneSided {q g A : ℝ} (hq : 0 < q) (hg : 0 ≤ g) :
    (∀ m n : ℝ, 0 ≤ m → 0 ≤ n → m * n * A ≤ g * (m ^ 2 * q + n ^ 2)) ↔
      A ≤ 2 * g * √q := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hsq : √q ^ 2 = q := Real.sq_sqrt hq.le
  constructor
  · intro h
    have := h 1 (√q) zero_le_one hs.le
    have h2 : √q * A ≤ √q * (2 * g * √q) := by nlinarith
    exact le_of_mul_le_mul_left h2 hs
  · intro hA m n hm hn
    have hmn : 0 ≤ m * n := mul_nonneg hm hn
    have amgm : 2 * m * n * √q ≤ m ^ 2 * q + n ^ 2 := by
      nlinarith [sq_nonneg (m * √q - n)]
    calc m * n * A ≤ m * n * (2 * g * √q) := mul_le_mul_of_nonneg_left hA hmn
      _ = g * (2 * m * n * √q) := by ring
      _ ≤ g * (m ^ 2 * q + n ^ 2) := mul_le_mul_of_nonneg_left amgm hg

/-- Upper bounds alone do not give the Weil bound: `q = 16`, `g = 1`, Weil numbers `8, 2` give
`A = -(8 + 2) = -10`, which passes every one-sided test but `|A| > 2 g √q = 8`. -/
theorem oneSided_not_enough :
    (∀ m n : ℝ, 0 ≤ m → 0 ≤ n → m * n * (-10) ≤ 1 * (m ^ 2 * 16 + n ^ 2)) ∧
      ¬ |(-10 : ℝ)| ≤ 2 * 1 * √16 := by
  have h4 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun m n hm hn => ?_, ?_⟩
  · nlinarith [mul_nonneg hm hn, sq_nonneg m, sq_nonneg n]
  · rw [h4]; norm_num

/-- Bombieri's averaging over sheets: if the twisted counts of a Galois cover of `ℙ¹` with group
`G` add up to `|G| (q + 1)` and each is at most `q + 1 + c`, then each is at least
`q + 1 - (|G| - 1) c`. -/
theorem bombieri_lower {G : Type*} [Fintype G] [DecidableEq G] (N : G → ℝ) {q c : ℝ}
    (total : ∑ σ, N σ = Fintype.card G * (q + 1)) (upper : ∀ σ, N σ ≤ q + 1 + c) (τ : G) :
    q + 1 - (Fintype.card G - 1) * c ≤ N τ := by
  have hsplit : ∑ σ, N σ = N τ + ∑ σ ∈ Finset.univ.erase τ, N σ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ τ)).symm
  have hrest : ∑ σ ∈ Finset.univ.erase τ, N σ ≤ ∑ σ ∈ Finset.univ.erase τ, (q + 1 + c) :=
    Finset.sum_le_sum fun σ _ => upper σ
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ,
    nsmul_eq_mul] at hrest
  have hcard : (1 : ℝ) ≤ Fintype.card G := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨τ⟩
  rw [Nat.cast_sub (Fintype.card_pos_iff.2 ⟨τ⟩), Nat.cast_one] at hrest
  nlinarith

/-- For a double cover of `ℙ¹` (hyperelliptic `C` and its quadratic twist `C'`, same genus), the
route's upper bound for both, with `N + N' = 2 (q + 1)`, is the two-sided Weil bound with the
sharp constant. -/
theorem weil_hyperelliptic {q g N N' : ℝ} (hq : 0 < q) (hg : 0 ≤ g)
    (total : N + N' = 2 * (q + 1))
    (route : ∀ m n : ℝ, 0 ≤ m → 0 ≤ n → m * n * (N - q - 1) ≤ g * (m ^ 2 * q + n ^ 2))
    (route' : ∀ m n : ℝ, 0 ≤ m → 0 ≤ n → m * n * (N' - q - 1) ≤ g * (m ^ 2 * q + n ^ 2)) :
    |N - q - 1| ≤ 2 * g * √q := by
  have h1 := (upper_iff_oneSided hq hg).1 route
  have h2 := (upper_iff_oneSided hq hg).1 route'
  rw [abs_le]; constructor <;> linarith

end RHCurves
