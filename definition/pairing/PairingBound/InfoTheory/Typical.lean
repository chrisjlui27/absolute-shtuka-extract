import PairingBound.InfoTheory.SecondMoment
import PairingBound.Tensor

/-!
# Typicality of `n` independent copies

On `Γⁿ` with the uniform law put `Zⁿ = κⁿ` and `Yⁿ = κ'ⁿ`. Given `Zⁿ`, the conditional probability of
the observed value of `Yⁿ` is the product of the conditional probabilities of the coordinates
(`prob_fibre_powMap`). So its surprisal is a sum of `n` independent copies of the conditional
surprisal `s(γ) = -log P(κ' = κ'(γ) | κ = κ(γ))`, whose mean is `H(κ' | κ)`. Chebyshev's inequality
then bounds the probability that the conditional probability exceeds `exp (-n (H(κ' | κ) - δ))`
by `V / (n δ²)`, `V` the variance of `s` (`prob_typical_le`).
-/

open Function Finset Real Discrete
open scoped BigOperators

namespace PairingBound

open ModP (powMap)

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ] {α β : Type} [DecidableEq α] [DecidableEq β]
  (κ : Γ → α) (κ' : Γ → β)

/-- The conditional surprisal `s(γ) = -log P(κ' = κ'(γ) | κ = κ(γ))` on `Γ`. -/
noncomputable def condSurp (γ : Γ) : ℝ := (univ : Finset Γ).condSurprisal κ' κ γ

theorem expect_condSurp : 𝔼 γ, condSurp κ κ' γ = (univ : Finset Γ).condEntropy κ' κ := rfl

/-- Given `Zⁿ`, the law of `Yⁿ` is the product of the coordinate laws. -/
theorem prob_fibre_powMap {n : ℕ} (x : Fin n → Γ) :
    (univ.fibre (powMap κ n) x).prob (fun x' => powMap κ' n x' = powMap κ' n x) =
      ∏ i, (univ.fibre κ (x i)).prob (fun γ => κ' γ = κ' (x i)) := by
  classical
  have hF : univ.fibre (powMap κ n) x = Fintype.piFinset fun i => univ.fibre κ (x i) := by
    ext x'; simp [mem_fibre, powMap, funext_iff]
  have hG : (univ.fibre (powMap κ n) x).filter (fun x' => powMap κ' n x' = powMap κ' n x) =
      Fintype.piFinset fun i => (univ.fibre κ (x i)).filter fun γ => κ' γ = κ' (x i) := by
    ext x'; simp [mem_fibre, powMap, funext_iff, forall_and]
  simp only [prob]
  rw [hG, hF, Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib]

theorem condSurp_sum {n : ℕ} (x : Fin n → Γ) :
    -log ((univ.fibre (powMap κ n) x).prob (fun x' => powMap κ' n x' = powMap κ' n x)) =
      ∑ i, condSurp κ κ' (x i) := by
  rw [prob_fibre_powMap, Real.log_prod, ← sum_neg_distrib]
  · rfl
  · intro i _
    exact (prob_pos (E := fun γ => κ' γ = κ' (x i)) (by simp : x i ∈ univ.fibre κ (x i)) rfl).ne'

/-- **Typicality.** The probability that, given `Zⁿ`, the observed value of `Yⁿ` has conditional
probability above `exp (-n (H(κ' | κ) - δ))` is at most `V / (n δ²)`. -/
theorem prob_typical_le [Nonempty Γ] {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (univ : Finset (Fin n → Γ)).prob (fun x =>
        exp (-(n * ((univ : Finset Γ).condEntropy κ' κ - δ))) <
          (univ.fibre (powMap κ n) x).prob (fun x' => powMap κ' n x' = powMap κ' n x)) ≤
      (𝔼 γ, (condSurp κ κ' γ - (univ : Finset Γ).condEntropy κ' κ) ^ 2) / (n * δ ^ 2) := by
  set Hc := (univ : Finset Γ).condEntropy κ' κ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let f : Fin n → Γ → ℝ := fun _ γ => condSurp κ κ' γ - Hc
  have hc : ∀ i, 𝔼 γ, f i γ = 0 := fun _ => by
    simp only [f, expect_sub_distrib, expect_condSurp, expect_const univ_nonempty]
    exact sub_self _
  have cheb := prob_le_of_expect_sq (fun x : Fin n → Γ => ∑ i, f i (x i)) (mul_pos hn' hδ)
  have hvar : ∑ k : Fin n, 𝔼 a, f k a ^ 2 = n * 𝔼 γ, (condSurp κ κ' γ - Hc) ^ 2 := by
    simp [f]
  rw [expect_sq_sum f hc, hvar, show (n * δ) ^ 2 = n * (n * δ ^ 2) by ring, mul_div_mul_left _ _ hn'.ne'] at cheb
  refine (prob_mono fun x _ hx => ?_).trans cheb
  -- A large conditional probability is a small surprisal.
  have hp : 0 < (univ.fibre (powMap κ n) x).prob (fun x' => powMap κ' n x' = powMap κ' n x) :=
    prob_pos (by simp) rfl
  have hlog := Real.log_lt_log (exp_pos _) hx
  rw [Real.log_exp, ← neg_neg (log _), condSurp_sum] at hlog
  have : ∑ i, f i (x i) = ∑ i, condSurp κ κ' (x i) - n * Hc := by
    simp only [f, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [this]
  rw [abs_sub_comm, le_abs]
  left
  linarith

end PairingBound
