import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep

/-!
# Step 4, size toolkit: integer log heights

Status: **ours** (Mathlib + the release *definition* `intLogHeight x = log max(1, |x|)`). Elementary facts used by the
size checks of §6 of `step4-math.md`: subadditivity, the size of a polynomial value, the number of monomials, and the
bound `log q ≤ J/(40k⁶)` for the auxiliary prime `q ≤ 2(4kJ)^10`.
-/

noncomputable section

namespace OwnAbc.Step4
open Arithmetic (intLogHeight)
open Finset MvPolynomial

theorem ih_nonneg (x : ℤ) : 0 ≤ intLogHeight x := Real.log_nonneg (le_max_left _ _)

theorem ih_eq (x : ℤ) : intLogHeight x = Real.log (max 1 |(x : ℝ)|) := rfl

theorem abs_le_exp_ih (x : ℤ) : |(x : ℝ)| ≤ Real.exp (intLogHeight x) := by
  rw [ih_eq, Real.exp_log (by positivity)]; exact le_max_right _ _

theorem ih_le_of_abs_le {x : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(x : ℝ)| ≤ B) : intLogHeight x ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB h)

theorem ih_of_pos {x : ℤ} (hx : 0 < x) : intLogHeight x = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast hx
  rw [ih_eq, abs_of_pos (by exact_mod_cast hx), max_eq_right this]

theorem ih_one : intLogHeight 1 = 0 := by simp [ih_eq]

theorem ih_mul (x y : ℤ) : intLogHeight (x * y) ≤ intLogHeight x + intLogHeight y := by
  rw [ih_eq, ih_eq, ih_eq, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) ?_)
  push_cast; rw [abs_mul]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem ih_prod {α : Type*} (s : Finset α) (f : α → ℤ) :
    intLogHeight (∏ a ∈ s, f a) ≤ ∑ a ∈ s, intLogHeight (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ih_one]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (ih_mul _ _).trans (by linarith)

/-- Adding an integer of absolute value `≤ 1` costs at most `log 2`. -/
theorem ih_add_small (x e : ℤ) (he : |e| ≤ 1) : intLogHeight (x + e) ≤ intLogHeight x + Real.log 2 := by
  rw [ih_eq, ih_eq, ← Real.log_mul (by positivity) (by norm_num)]
  have he' : |(e : ℝ)| ≤ 1 := by exact_mod_cast he
  refine Real.log_le_log (by positivity) (max_le (by nlinarith [le_max_left 1 |(x : ℝ)|]) ?_)
  push_cast
  calc |(x : ℝ) + e| ≤ |(x : ℝ)| + |(e : ℝ)| := abs_add_le _ _
    _ ≤ max 1 |(x : ℝ)| * 2 := by nlinarith [le_max_left 1 |(x : ℝ)|, le_max_right 1 |(x : ℝ)|]

/-- An integer of absolute value `≤ 3` has height `≤ 2`. -/
theorem ih_le_two {x : ℤ} (hx : |x| ≤ 3) : intLogHeight x ≤ 2 := by
  have hx' : |(x : ℝ)| ≤ 3 := by exact_mod_cast hx
  refine (ih_le_of_abs_le (by norm_num) hx').trans ?_
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  linarith

/-- A polynomial of total degree `≤ k` in `ι` has at most `(k+1)^|ι|` monomials. -/
theorem card_support_le {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℤ) {k : ℕ} (hP : P.totalDegree ≤ k) :
    P.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have hle : ∀ a ∈ P.support, ∀ i, a i < k + 1 := fun a ha i =>
    Nat.lt_succ_of_le (((Finsupp.le_degree i a).trans (le_totalDegree ha)).trans hP)
  have := Finset.card_le_card_of_injOn (fun a : ι →₀ ℕ => fun i => (⟨a i % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)))
    (s := P.support) (t := (Finset.univ : Finset (ι → Fin (k + 1)))) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun a ha b hb hab => by
      ext i
      have h := congrArg (fun f => (f i : ℕ)) hab
      simp only at h
      rwa [Nat.mod_eq_of_lt (hle a ha i), Nat.mod_eq_of_lt (hle b hb i)] at h)
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this

/-- **The size of a polynomial value.** If every coefficient has height `≤ A` and every monomial has
`∑ aᵢ h(zᵢ) ≤ W`, then `|P(z)| ≤ #monomials · e^(A + W)`. -/
theorem abs_eval_le {ι : Type*} (P : MvPolynomial ι ℤ) (z : ι → ℤ) {A W : ℝ}
    (hA : ∀ a, intLogHeight (P.coeff a) ≤ A)
    (hW : ∀ a ∈ P.support, ∑ i ∈ a.support, (a i : ℝ) * intLogHeight (z i) ≤ W) :
    |((eval z P : ℤ) : ℝ)| ≤ P.support.card * Real.exp (A + W) := by
  rw [eval_eq]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
  rw [abs_mul, Finset.abs_prod, Real.exp_add]
  refine mul_le_mul ((abs_le_exp_ih _).trans (Real.exp_le_exp.2 (hA a))) ?_ (by positivity) (by positivity)
  refine le_trans ?_ (Real.exp_le_exp.2 (hW a ha))
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)
  rw [abs_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_exp_ih _) _

/-- **The auxiliary prime is small.** If `J ≥ (10⁴ k⁸ (F+1))²` and `q ≤ 2 (4kJ)^10` then `40 k⁶ log q ≤ J` and
`F log q ≤ J`. -/
theorem log_q_bound {k F q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hJ : (((10 ^ 4 * k ^ 8 * (F + 1)) ^ 2 : ℕ) : ℝ) ≤ J)
    (hq1 : 1 ≤ q) (hq : (q : ℝ) ≤ 2 * (4 * k * J) ^ 10) :
    Real.log q * (40 * k ^ 6) ≤ J ∧ F * Real.log q ≤ J := by
  set R : ℝ := 10 ^ 4 * k ^ 8 * (F + 1) with hR
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk8 : (k : ℝ) ≤ k ^ 8 := le_self_pow₀ hk1 (by norm_num)
  have hk68 : (k : ℝ) ^ 6 ≤ k ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have hRk : 10 ^ 4 * (k : ℝ) ^ 8 ≤ R := by rw [hR]; nlinarith [pow_pos (by linarith : (0 : ℝ) < k) 8]
  have hRF : 10 ^ 4 * ((F : ℝ) + 1) ≤ R := by rw [hR]; nlinarith [one_le_pow₀ hk1 (n := 8)]
  have hJ' : R ^ 2 ≤ J := by rw [hR]; push_cast at hJ; norm_num at hJ ⊢; exact hJ
  have hR0 : 0 ≤ R := by positivity
  have hJ0 : 0 < J := lt_of_lt_of_le (by nlinarith) hJ'
  set S := Real.sqrt J with hS
  have hSR : R ≤ S := by
    have := Real.abs_le_sqrt hJ'; rwa [abs_of_nonneg hR0] at this
  have hSJ : S * S = J := Real.mul_self_sqrt hJ0.le
  have hS1 : 1 ≤ S := by nlinarith
  -- log q ≤ 21 S
  have hlogJ : Real.log J ≤ 2 * S := by
    rw [← hSJ, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < S by linarith); linarith
  have hlog4k : Real.log (4 * k) ≤ 4 * k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * k by positivity); linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hlogq : Real.log q ≤ 21 * S := by
    have h1 : Real.log q ≤ Real.log (2 * (4 * k * J) ^ 10) := Real.log_le_log hq0 hq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) hJ0.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have h3 : 1 + 40 * (k : ℝ) ≤ S := by nlinarith
    push_cast at h1
    nlinarith
  constructor
  · calc Real.log q * (40 * k ^ 6) ≤ 21 * S * (40 * k ^ 8) := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq1)
          exact mul_le_mul hlogq (by linarith) (by positivity) (by positivity)
      _ ≤ S * S := by nlinarith
      _ = J := hSJ
  · calc (F : ℝ) * Real.log q ≤ F * (21 * S) := mul_le_mul_of_nonneg_left hlogq hF0
      _ ≤ S * S := by nlinarith
      _ = J := hSJ

end OwnAbc.Step4
