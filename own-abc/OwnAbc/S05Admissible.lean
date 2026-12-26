import OwnAbc.EncodingDefs

/-!
# Step 5c. The encoding polynomials are admissible

Status: **ours** (Mathlib only). Human proof §5 (the criterion's height hypotheses on the relations and factors).

The factorization relations `x_v − w_v ∏_e u_(v,e)^(e+1)` and the stage factors (a variable, `X₀ + X₁`, or `1`)
have total degree `≤ 1 + Σ_{e<r}(e+1) ≤ r² + 1` and every coefficient of absolute value `≤ 3` (a sum of at most two
variables minus one monomial with coefficient 1). Since `log 3 < 2`, the criterion's condition
`Q · h(coeff) ≤ J` holds whenever `2Q ≤ J`.
-/

open MvPolynomial

namespace OwnAbc

/-- The criterion's degree-and-height condition on an integer polynomial (release `CharZeroCondition`). -/
def CharZeroCondition {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop :=
  F.totalDegree ≤ k ∧ ∀ a, Q * intLogHeight (F.coeff a) ≤ J

/-- The release's `ArithmeticCondition_62`, verbatim up to names. -/
def EncodingPolynomialsAdmissible : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, CharZeroCondition k Q J (factorizationRelation r v)) ∧ ∀ j f, CharZeroCondition k Q J (stageFactor r j f)

lemma intLogHeight_le_two {x : ℤ} (hx : |x| ≤ 3) : intLogHeight x ≤ 2 := by
  unfold intLogHeight
  have h3 : max 1 |(x : ℝ)| ≤ 3 := max_le (by norm_num) (by exact_mod_cast hx)
  have : Real.log (max 1 |(x : ℝ)|) ≤ Real.log 3 := Real.log_le_log (by positivity) h3
  have : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]; nlinarith
  linarith

lemma height_ok {ι : Type} {Q : ℕ} {J : ℝ} (hQ : 2 * (Q : ℝ) ≤ J) (F : MvPolynomial ι ℤ)
    (hF : ∀ a, |F.coeff a| ≤ 3) : ∀ a, Q * intLogHeight (F.coeff a) ≤ J := by
  intro a
  have h1 := intLogHeight_le_two (hF a)
  have h0 : 0 ≤ intLogHeight (F.coeff a) := Real.log_nonneg (le_max_left _ _)
  have : (Q : ℝ) * intLogHeight (F.coeff a) ≤ Q * 2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q)
  linarith

lemma abs_coeff_X {ι : Type} (i : ι) (a : ι →₀ ℕ) : |(X i : MvPolynomial ι ℤ).coeff a| ≤ 1 := by
  classical
  rw [coeff_X']; split_ifs <;> simp

lemma abs_coeff_one {ι : Type} (a : ι →₀ ℕ) : |(1 : MvPolynomial ι ℤ).coeff a| ≤ 1 := by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma isMonomial_prod {ι σ : Type} (s : Finset σ) (f : σ → MvPolynomial ι ℤ)
    (hf : ∀ i ∈ s, ∃ d, f i = monomial d 1) : ∃ d, ∏ i ∈ s, f i = monomial d 1 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons i s hi ih =>
    obtain ⟨d, hd⟩ := hf i (Finset.mem_cons_self i s)
    obtain ⟨d', hd'⟩ := ih fun j hj => hf j (Finset.mem_cons_of_mem hj)
    exact ⟨d + d', by rw [Finset.prod_cons, hd, hd', monomial_mul_monomial, one_mul]⟩

lemma abcForm_coeff (r : ℕ) (v : Fin 3) (a : EncodingVar r →₀ ℕ) : |(abcForm r v).coeff a| ≤ 2 := by
  fin_cases v
  · simp only [abcForm]; exact (abs_coeff_X _ a).trans (by norm_num)
  · simp only [abcForm]; exact (abs_coeff_X _ a).trans (by norm_num)
  · simp only [abcForm, Fin.reduceFinMk, Matrix.cons_val, MvPolynomial.coeff_add]
    have h0 := abs_coeff_X (Sum.inl 0 : EncodingVar r) a
    have h1 := abs_coeff_X (Sum.inl 1 : EncodingVar r) a
    exact (abs_add_le _ _).trans (by linarith)

lemma abcForm_totalDegree (r : ℕ) (v : Fin 3) : (abcForm r v).totalDegree ≤ 1 := by
  fin_cases v
  · simp [abcForm, totalDegree_X]
  · simp [abcForm, totalDegree_X]
  · simp only [abcForm, Fin.reduceFinMk, Matrix.cons_val]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])

/-- **Step 5c.** -/
theorem encodingPolynomialsAdmissible : EncodingPolynomialsAdmissible := by
  classical
  intro r k Q J hk hQJ
  have hQJ' : 2 * (Q : ℝ) ≤ J := hQJ
  have hk1 : 1 ≤ k := by omega
  refine ⟨fun v => ⟨?_, ?_⟩, fun j f => ⟨?_, ?_⟩⟩
  · -- degree of a factorization relation
    unfold factorizationRelation
    refine (totalDegree_sub _ _).trans (max_le ((abcForm_totalDegree r v).trans hk1) ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    refine le_trans (Nat.add_le_add_left (totalDegree_finsetProd _ _) 1) ?_
    have : ∑ e : Fin r, (X (Sum.inr (Sum.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (EncodingVar r) ℤ).totalDegree
        ≤ ∑ _e : Fin r, r := by
      apply Finset.sum_le_sum; intro e _
      rw [totalDegree_X_pow]; exact e.isLt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    nlinarith
  · -- coefficients of a factorization relation
    apply height_ok hQJ'
    intro a
    unfold factorizationRelation
    obtain ⟨d', hd'⟩ := isMonomial_prod Finset.univ
      (fun e : Fin r => (X (Sum.inr (Sum.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (EncodingVar r) ℤ))
      (fun e _ => ⟨_, X_pow_eq_monomial⟩)
    rw [hd', X, monomial_mul_monomial, one_mul, coeff_sub, coeff_monomial]
    refine (abs_sub _ _).trans ?_
    have h1 := abcForm_coeff r v a
    have h2 : |(if Finsupp.single (Sum.inr (Sum.inl v)) 1 + d' = a then (1 : ℤ) else 0)| ≤ 1 := by
      split_ifs <;> simp
    linarith
  · -- degree of a stage factor
    rcases j with _ | j <;> rcases f with x | i
    · simp [stageFactor, totalDegree_X]; omega
    · simp [stageFactor]
    · simp [stageFactor]
    · simp only [stageFactor]; exact (abcForm_totalDegree r _).trans hk1
  · -- coefficients of a stage factor
    apply height_ok hQJ'
    intro a
    rcases j with _ | j <;> rcases f with x | i
    · simp only [stageFactor]; exact (abs_coeff_X _ a).trans (by norm_num)
    · simp only [stageFactor]; exact (abs_coeff_one a).trans (by norm_num)
    · simp only [stageFactor]; exact (abs_coeff_one a).trans (by norm_num)
    · simp only [stageFactor]; exact (abcForm_coeff r _ a).trans (by norm_num)

end OwnAbc
