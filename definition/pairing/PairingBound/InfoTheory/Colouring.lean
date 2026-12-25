import PairingBound.InfoTheory.SecondMoment

/-!
# The second-moment colouring lemma

Colour a finite set `B` with `M` colours at random, uniformly and independently. If the weights
`Q y ≥ 0` are all at most `q`, then on average the total weight of each colour is within
`√(q ∑ Q / M)` of its share `∑ Q / M` (`expect_sum_abs_sub_le`), so the sum of the deviations is at
most `√(M q ∑ Q)`. Only the second moment is used. This is step 2 of Theorem B in the memo (the
leftover hash lemma for independent copies; Ahlswede–Csiszár's balanced colouring lemma).
-/

open Function Finset Real Discrete
open scoped BigOperators

namespace PairingBound

variable {M : ℕ} [NeZero M]

theorem expect_indicator (m : Fin M) : 𝔼 j : Fin M, (if j = m then (1 : ℝ) else 0) = 1 / (M : ℝ) := by
  rw [expect_eq_sum_div_card, sum_ite_eq', if_pos (mem_univ _), card_univ, Fintype.card_fin]

theorem expect_indicator_sub_sq (m : Fin M) :
    𝔼 j : Fin M, ((if j = m then (1 : ℝ) else 0) - 1 / (M : ℝ)) ^ 2 ≤ 1 / (M : ℝ) := by
  have hsq : ∀ j : Fin M, ((if j = m then (1 : ℝ) else 0) - 1 / (M : ℝ)) ^ 2 =
      (if j = m then (1 : ℝ) else 0) * (1 - 2 / (M : ℝ)) + (1 / (M : ℝ)) ^ 2 := by
    intro j; split_ifs <;> ring
  simp_rw [hsq]
  rw [expect_add_distrib, ← expect_mul, expect_indicator, expect_const univ_nonempty]
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have : 0 < (M : ℝ) := by linarith
  rw [show 1 / (M : ℝ) * (1 - 2 / M) + (1 / M) ^ 2 = 1 / M - 1 / M ^ 2 by field_simp; ring]
  have : 0 ≤ 1 / (M : ℝ) ^ 2 := by positivity
  linarith

variable {B : Type} [Fintype B] [DecidableEq B]

/-- **The colouring lemma, one colour.** -/
theorem expect_abs_sub_le (Q : B → ℝ) {q : ℝ} (hQ0 : ∀ y, 0 ≤ Q y) (hQq : ∀ y, Q y ≤ q)
    (m : Fin M) :
    𝔼 w : B → Fin M, |∑ y, (if w y = m then Q y else 0) - (∑ y, Q y) / M| ≤
      √(q * (∑ y, Q y) / M) := by
  let f : B → Fin M → ℝ := fun y j => Q y * ((if j = m then (1 : ℝ) else 0) - 1 / M)
  have hdev : ∀ w : B → Fin M,
      ∑ y, (if w y = m then Q y else 0) - (∑ y, Q y) / M = ∑ y, f y (w y) := by
    intro w
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [f]; split_ifs <;> ring
  simp_rw [hdev]
  have hc : ∀ y, 𝔼 j, f y j = 0 := by
    intro y
    simp only [f, ← mul_expect, expect_sub_distrib, expect_indicator, expect_const univ_nonempty,
      sub_self, mul_zero]
  refine (expect_abs_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
  rw [expect_sq_sum f hc, mul_sum, sum_div]
  refine sum_le_sum fun y _ => ?_
  have e : ∀ j, f y j ^ 2 = Q y ^ 2 * ((if j = m then (1 : ℝ) else 0) - 1 / M) ^ 2 := by
    intro j; simp only [f]; ring
  simp_rw [e]
  rw [← mul_expect]
  have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  calc Q y ^ 2 * 𝔼 j : Fin M, ((if j = m then (1 : ℝ) else 0) - 1 / M) ^ 2
    _ ≤ Q y ^ 2 * (1 / M) := mul_le_mul_of_nonneg_left (expect_indicator_sub_sq m) (sq_nonneg _)
    _ ≤ q * Q y / M := by
        rw [mul_one_div, div_le_div_iff_of_pos_right hM, sq]
        exact mul_le_mul_of_nonneg_right (hQq y) (hQ0 y)

/-- **The colouring lemma.** For weights `0 ≤ Q ≤ q` on `B`, a uniformly random colouring
`w : B → Fin M` has `𝔼 ∑ₘ |Q(w⁻¹ m) - ∑ Q / M| ≤ √(M q ∑ Q)`. -/
theorem expect_sum_abs_sub_le (Q : B → ℝ) {q : ℝ} (hQ0 : ∀ y, 0 ≤ Q y) (hQq : ∀ y, Q y ≤ q) :
    𝔼 w : B → Fin M, ∑ m, |∑ y, (if w y = m then Q y else 0) - (∑ y, Q y) / M| ≤
      √(M * q * ∑ y, Q y) := by
  rw [expect_sum_comm]
  refine (sum_le_sum fun m _ => expect_abs_sub_le Q hQ0 hQq m).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hS : 0 ≤ q * ∑ y, Q y := by
    rcases isEmpty_or_nonempty B with hB | ⟨⟨y⟩⟩
    · simp
    · exact mul_nonneg ((hQ0 y).trans (hQq y)) (sum_nonneg fun y _ => hQ0 y)
  rw [show (M : ℝ) * q * ∑ y, Q y = M ^ 2 * (q * (∑ y, Q y) / M) by field_simp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM.le]

end PairingBound
