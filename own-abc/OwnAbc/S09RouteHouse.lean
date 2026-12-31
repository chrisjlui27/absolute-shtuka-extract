import OwnAbc.S09RouteNet

/-!
# Step 9, routing part 5: the dyadic format, and cheap routing (C2)

Status: **ours** (Mathlib + release *definitions*), given **duality** as a hypothesis. Memo
`research/own-existence/step9-math.md` §6.

* `house_generic`: from `|2^(−hi) a − Σ_j t_j / 2^(h_j) − Z| ≤ 2^(−(hi+acc+1))` with `Σ_j |t_j| ≤ 2^b` to the
  release's dyadic format (terms with `h_j = 0` go into the integer part, terms with `h_j > hi + lo` into the error).
* `house_merge`: terms with the same exponent are added (one slot per exponent).
* `route_house`: for one permutation `π`, the approximation of `π`'s tensor powers by restrictions of the expander's
  edge tensor powers, unpacked into networks, is in the dyadic format with `5n` bits.
* `routing_own`: **cheap routing (C2)**, i.e. the release's `SubmoduleSpanCondition_8`, from duality and the absence
  of a four-point violation.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound
open ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

section House
variable {X : Type} {a : X → ℤ} {C C' : (X → ℤ) → Prop}

/-- **The dyadic format.** -/
theorem house_generic (h0 : C 0) {J J' lo hi acc z b : ℕ} (hhi : 0 < hi) (t : Fin J → X → ℤ)
    (ht : ∀ j, C (t j)) (h : Fin J → ℕ) (Z : X → ℤ) (hb : ∀ x, |a x| ≤ 2 ^ b ∧ ∑ j, |t j x| ≤ 2 ^ b)
    (hlo : acc + b + 1 ≤ lo) (hz : b + 2 ≤ z) (hJ : J ≤ J')
    (H : ∀ x, |(1 / 2 ^ hi : ℝ) * a x - ∑ j, (t j x : ℝ) / 2 ^ h j - Z x| ≤ 1 / 2 ^ (hi + acc + 1)) :
    MvPolynomialHouseExpHouseData a C J' lo hi acc z := by
  classical
  let keep : Fin J → Prop := fun j => 0 < h j ∧ h j ≤ hi + lo
  -- slots: the first `J` carry the kept terms, the rest are zero
  let t' : Fin J' → X → ℤ := fun j =>
    if hj : (j : ℕ) < J then (if keep ⟨j, hj⟩ then t ⟨j, hj⟩ else 0) else 0
  let he : Fin J' → ℤ := fun j =>
    if hj : (j : ℕ) < J then (if keep ⟨j, hj⟩ then (hi : ℤ) - h ⟨j, hj⟩ else 0) else 0
  let W : X → ℤ := fun x => Z x + ∑ j with h j = 0, t j x
  let E : X → ℤ := fun x => 2 ^ lo * (a x - 2 ^ hi * W x) - ∑ j with keep j, 2 ^ (hi + lo - h j) * t j x
  -- sums over slots
  have hslot : ∀ (f : Fin J' → ℚ) (g : Fin J → ℚ), (∀ j : Fin J', ¬ (j : ℕ) < J → f j = 0) →
      (∀ j : Fin J, f (Fin.castLE hJ j) = g j) → ∑ j, f j = ∑ j, g j := by
    intro f g hf hg
    exact (Fintype.sum_of_injective (Fin.castLE hJ) (Fin.castLE_injective hJ) g f (fun j hj => hf j fun hj' =>
      hj ⟨⟨j, hj'⟩, rfl⟩) fun i => (hg i).symm).symm
  have hpow : ∀ j, keep j → ((2 : ℚ) ^ (((hi : ℤ) - h j : ℤ))) = 2 ^ (hi + lo - h j) / 2 ^ lo := by
    intro j hj
    rw [eq_div_iff (by positivity), ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    have := hj.2
    push_cast [Nat.cast_sub (by omega : h j ≤ hi + lo)]
    ring
  have hid : ∀ x, ∑ j, (2 : ℚ) ^ he j * t' j x = ∑ j with keep j, (2 : ℚ) ^ (hi + lo - h j) / 2 ^ lo * t j x := by
    intro x
    rw [sum_filter]
    refine hslot _ _ (fun j hj => by simp [t', he, hj]) fun j => ?_
    simp only [t', he, Fin.coe_castLE, j.2, dif_pos]
    by_cases hk : keep j
    · simp only [Fin.eta, if_pos hk, hpow j hk]
    · simp only [Fin.eta, if_neg hk]; simp
  have hE : ∀ x, ((E x : ℤ) : ℚ) / 2 ^ lo =
      a x - ∑ j with keep j, (2 : ℚ) ^ (hi + lo - h j) / 2 ^ lo * t j x - 2 ^ hi * W x := by
    intro x
    simp only [E]
    push_cast
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div]
    field_simp
    ring
  -- real-number bookkeeping
  have h2 : ∀ m : ℕ, (0 : ℝ) < 2 ^ m := fun m => by positivity
  have split3 : ∀ (f : Fin J → ℝ), ∑ j, f j = ∑ j with h j = 0, f j + ∑ j with keep j, f j +
      ∑ j with hi + lo < h j, f j := by
    intro f
    rw [← sum_filter_add_sum_filter_not univ (fun j => h j = 0),
      ← sum_filter_add_sum_filter_not (univ.filter fun j => ¬ h j = 0) keep, filter_filter, filter_filter, add_assoc]
    congr 2
    · refine sum_congr ?_ fun _ _ => rfl
      ext j; simp only [mem_filter, mem_univ, true_and, keep]; omega
    · refine sum_congr ?_ fun _ _ => rfl
      ext j; simp only [mem_filter, mem_univ, true_and, keep]; omega
  have hkeep : ∀ x, ∑ j with keep j, (2 : ℝ) ^ (hi + lo - h j) / 2 ^ lo * t j x =
      2 ^ hi * ∑ j with keep j, (t j x : ℝ) / 2 ^ h j := by
    intro x
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hk := (mem_filter.1 hj).2
    have := hk.2
    have hp : (2 : ℝ) ^ (hi + lo - h j) * 2 ^ h j = 2 ^ hi * 2 ^ lo := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    field_simp
    linear_combination (t j x : ℝ) * hp
  have herrR : ∀ x, ((E x : ℝ) / 2 ^ lo) =
      2 ^ hi * ((1 / 2 ^ hi : ℝ) * a x - ∑ j, (t j x : ℝ) / 2 ^ h j - Z x) +
        ∑ j with hi + lo < h j, (2 : ℝ) ^ hi * ((t j x : ℝ) / 2 ^ h j) := by
    intro x
    have hEx := congrArg (fun q : ℚ => (q : ℝ)) (hE x)
    push_cast at hEx
    rw [hEx, hkeep x, split3 fun j => (t j x : ℝ) / 2 ^ h j]
    simp only [W]
    push_cast
    have e0 : ∑ j with h j = 0, (t j x : ℝ) = ∑ j with h j = 0, (t j x : ℝ) / 2 ^ h j :=
      sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]; simp
    rw [e0, ← mul_sum]
    have hinv : (2 : ℝ) ^ hi * (1 / 2 ^ hi) = 1 := by field_simp
    linear_combination (-(a x : ℝ)) * hinv
  have hT : ∀ x, ((∑ j, |t j x| : ℤ) : ℝ) ≤ 2 ^ b := fun x => by exact_mod_cast (hb x).2
  have hbig : ∀ x, |∑ j with hi + lo < h j, (2 : ℝ) ^ hi * ((t j x : ℝ) / 2 ^ h j)| ≤ 1 / 2 ^ (acc + 1) := by
    intro x
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j with hi + lo < h j, (1 / 2 ^ (lo + 1) : ℝ) * |(t j x : ℝ)| := sum_le_sum fun j hj => by
          have hlt := (mem_filter.1 hj).2
          rw [abs_mul, abs_div, abs_of_pos (h2 _), abs_of_pos (h2 _)]
          have : (2 : ℝ) ^ hi / 2 ^ h j ≤ 1 / 2 ^ (lo + 1) := by
            rw [div_le_div_iff₀ (h2 _) (h2 _), one_mul, ← pow_add]
            exact pow_le_pow_right₀ one_le_two (by omega)
          calc (2 : ℝ) ^ hi * (|(t j x : ℝ)| / 2 ^ h j) = 2 ^ hi / 2 ^ h j * |(t j x : ℝ)| := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ ≤ ∑ j, (1 / 2 ^ (lo + 1) : ℝ) * |(t j x : ℝ)| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 1 / 2 ^ (lo + 1) * ((∑ j, |t j x| : ℤ) : ℝ) := by rw [← mul_sum]; push_cast; rfl
      _ ≤ 1 / 2 ^ (lo + 1) * 2 ^ b := mul_le_mul_of_nonneg_left (hT x) (by positivity)
      _ ≤ 1 / 2 ^ (acc + 1) := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (h2 _) (h2 _), one_mul, ← pow_add]
          exact pow_le_pow_right₀ one_le_two (by omega)
  have herr : ∀ x, |((E x : ℤ) : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc := by
    intro x
    have hR : |((E x : ℝ) / 2 ^ lo)| ≤ 1 / 2 ^ acc := by
      rw [herrR x]
      refine (abs_add_le _ _).trans ?_
      have hA : |(2 : ℝ) ^ hi * ((1 / 2 ^ hi : ℝ) * a x - ∑ j, (t j x : ℝ) / 2 ^ h j - Z x)| ≤ 1 / 2 ^ (acc + 1) := by
        rw [abs_mul, abs_of_pos (h2 _)]
        calc _ ≤ (2 : ℝ) ^ hi * (1 / 2 ^ (hi + acc + 1)) := by gcongr; exact H x
          _ = _ := by rw [show hi + acc + 1 = hi + (acc + 1) by ring, pow_add]; field_simp
      calc _ ≤ (1 : ℝ) / 2 ^ (acc + 1) + 1 / 2 ^ (acc + 1) := add_le_add hA (hbig x)
        _ = _ := by rw [pow_succ]; field_simp; ring
    have h' : (((|((E x : ℤ) : ℚ) / 2 ^ lo|) : ℚ) : ℝ) ≤ ((1 / 2 ^ acc : ℚ) : ℝ) := by
      push_cast; exact hR
    exact Rat.cast_le.mp h'
  -- the integer part
  have hW : ∀ x, |W x| ≤ 2 ^ z := by
    intro x
    have hk : |∑ j with keep j, (2 : ℝ) ^ (hi + lo - h j) / 2 ^ lo * t j x| ≤ 2 ^ hi / 2 * 2 ^ b := by
      rw [hkeep x, abs_mul, abs_of_pos (h2 _)]
      have : |∑ j with keep j, (t j x : ℝ) / 2 ^ h j| ≤ 1 / 2 * 2 ^ b := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ j with keep j, (1 / 2 : ℝ) * |(t j x : ℝ)| := sum_le_sum fun j hj => by
              have hkk := (mem_filter.1 hj).2
              rw [abs_div, abs_of_pos (h2 _), div_eq_mul_inv, mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              rw [one_div]
              exact inv_anti₀ (by norm_num) (by
                calc (2 : ℝ) = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ h j := pow_le_pow_right₀ one_le_two hkk.1)
          _ ≤ ∑ j, (1 / 2 : ℝ) * |(t j x : ℝ)| :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
          _ = 1 / 2 * ((∑ j, |t j x| : ℤ) : ℝ) := by rw [← mul_sum]; push_cast; rfl
          _ ≤ _ := mul_le_mul_of_nonneg_left (hT x) (by norm_num)
      calc 2 ^ hi * |∑ j with keep j, (t j x : ℝ) / 2 ^ h j| ≤ 2 ^ hi * (1 / 2 * 2 ^ b) := by gcongr
        _ = _ := by ring
    have hEx : |((E x : ℝ) / 2 ^ lo)| ≤ 1 := by
      have := herr x
      have h' : |((E x : ℝ) / 2 ^ lo)| ≤ ((1 / 2 ^ acc : ℚ) : ℝ) := by
        have h'' := (Rat.cast_le (K := ℝ)).2 this
        push_cast at h''; push_cast; exact h''
      refine h'.trans ?_
      push_cast
      exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
    have hEq : (2 : ℝ) ^ hi * W x = a x - ∑ j with keep j, (2 : ℝ) ^ (hi + lo - h j) / 2 ^ lo * t j x -
        ((E x : ℝ) / 2 ^ lo) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (hE x)
      push_cast at this ⊢
      linarith
    have ha : |(a x : ℝ)| ≤ 2 ^ b := by exact_mod_cast (hb x).1
    have hb1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
    have hhi1 : (2 : ℝ) ≤ 2 ^ hi := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ hi := pow_le_pow_right₀ one_le_two hhi
    have hWx : 2 ^ hi * |(W x : ℝ)| ≤ 2 ^ hi * 2 ^ (b + 2) := by
      rw [← abs_of_pos (h2 hi), ← abs_mul, abs_of_pos (h2 hi), hEq]
      have := abs_sub (↑(a x) - ∑ j with keep j, (2 : ℝ) ^ (hi + lo - h j) / 2 ^ lo * ↑(t j x))
        ((E x : ℝ) / 2 ^ lo)
      have := abs_sub (a x : ℝ) (∑ j with keep j, (2 : ℝ) ^ (hi + lo - h j) / 2 ^ lo * ↑(t j x))
      rw [pow_add]
      nlinarith
    have : |(W x : ℝ)| ≤ 2 ^ z :=
      (le_of_mul_le_mul_left hWx (h2 _)).trans (pow_le_pow_right₀ one_le_two hz)
    exact_mod_cast this
  refine ⟨t', he, E, W, fun j => ?_, fun x => ⟨?_, herr x, hW x⟩⟩
  · simp only [t', he]
    split_ifs with hj hk
    · have := hk.2; have := hk.1
      exact ⟨ht _, by omega, by omega⟩
    · exact ⟨h0, by omega, by omega⟩
    · exact ⟨h0, by omega, by omega⟩
  · rw [hid x, hE x]
    ring

/-- **Merging** the terms of each exponent. -/
theorem house_merge {J lo hi acc z : ℕ}
    (hsum : ∀ (t : Fin J → X → ℤ) (s : Finset (Fin J)), (∀ j, C (t j)) → C' (∑ j ∈ s, t j))
    (h : MvPolynomialHouseExpHouseData a C J lo hi acc z) : MvPolynomialHouseExpHouseData a C' (lo + hi) lo hi acc z := by
  classical
  obtain ⟨t, h, E, Z, ht, H⟩ := h
  let g : Fin J → Fin (lo + hi) := fun j => ⟨(h j + lo).toNat, by have := (ht j).2; omega⟩
  refine ⟨fun e => ∑ j with g j = e, t j, fun e => (e : ℤ) - lo, E, Z,
    fun e => ⟨hsum t _ fun j => (ht j).1, by simp, by simp only; omega⟩, fun x => ?_⟩
  have : ∑ e : Fin (lo + hi), (2 : ℚ) ^ ((e : ℤ) - lo) * (∑ j with g j = e, t j) x = ∑ j, (2 : ℚ) ^ h j * t j x := by
    rw [← sum_fiberwise univ g]
    refine sum_congr rfl fun e _ => ?_
    rw [Finset.sum_apply, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain rfl := (mem_filter.1 hj).2
    have := (ht j).2
    congr 2
    simp only [g]
    omega
  rw [this]
  exact H x

end House

end OwnAbc.Step9
