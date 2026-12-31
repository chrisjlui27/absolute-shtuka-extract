import OwnAbc.S09DualSum

/-!
# Step 9, duality part 10: `F ≲ T, F' ≲ T' ⇒ F ⊕ F' ≲ T ⊕ T'`

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §9.

`per_power`: from `F ≲ T` we get, for all `n ≥ αC³` and **every** `m ≤ n`, approximations of `θ F^{⊗m}` by
`T^{⊗m}` with `e^{ηn}` terms and error `e^{-Cn}`: small `m` (`m ≤ c n`) exactly by rank-one pieces (`#X^m ≤ e^{ηn}`),
large `m` from `F ≲ T` at the larger constant `C/c`. Products (`loose_prod`) give every block of `(F ⊕ F')^{⊗n}`,
and `loose_dsum` glues them (`mem_dsum`).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem tensorPower_ne_zero {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) (m : ℕ) :
    ∃ y, tensorPower m T y ≠ 0 := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 h0
  refine ⟨fun v _ => y₀ v, ?_⟩
  simp only [tensorPower, prod_const, card_univ, Fintype.card_fin]
  exact pow_ne_zero _ hy₀

/-- **Every power at once.** -/
theorem per_power {F : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : MemExpCondition memC F T) (η : ℝ) (hη : 0 < η) :
    ∃ α : ℝ, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, α * C ^ 3 ≤ n → ∀ m ≤ n, ∀ θ : ℝ,
      Loose θ (Real.exp (-C * n)) (Real.exp (η * n)) 1 (tensorPower m F) (tensorPower m T) := by
  set NX : ℝ := ((Fintype.card (∀ v, X v) : ℕ) : ℝ)
  have hNX : 0 ≤ NX := by positivity
  set lX := Real.log (NX + 1)
  have hlX : 0 ≤ lX := Real.log_nonneg (by linarith)
  set c := η / (lX + 1 + η)
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hclX : c * lX ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨n₁, hn₁m, h1⟩ := h η hη
  obtain ⟨a1, ha1⟩ := memC_bound hn₁m
  refine ⟨|a1| / c ^ 4 + 1, fun C hC n hn m hm θ => ?_⟩
  by_cases hsmall : (m : ℝ) ≤ c * n
  · -- exact
    obtain ⟨y, hy⟩ := tensorPower_ne_zero h0 m
    refine loose_mono (loose_exact θ _ (integral_pow hT m) y hy) (Real.exp_pos _).le ?_ le_rfl
    rw [card_pi_pow]
    push_cast
    calc NX ^ m ≤ (NX + 1) ^ m := pow_le_pow_left₀ hNX (by linarith) m
      _ = Real.exp (lX * m) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      _ ≤ Real.exp (η * n) := Real.exp_le_exp.2 (by nlinarith)
  · push Not at hsmall
    have hC' : 1 ≤ C / c := by rw [le_div_iff₀ hc0]; linarith
    have hm1 : n₁ (C / c) ≤ m := by
      have h0 := ha1 (C / c) hC'
      have e : (C / c) ^ 3 = C ^ 3 / c ^ 3 := div_pow C c 3
      have hC3 : 0 ≤ C ^ 3 := by positivity
      have s1 : a1 * (C / c) ^ 3 ≤ |a1| * (C ^ 3 / c ^ 3) := by
        rw [e]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have s2 : |a1| * (C ^ 3 / c ^ 3) ≤ c * ((|a1| / c ^ 4 + 1) * C ^ 3) := by
        rw [show c * ((|a1| / c ^ 4 + 1) * C ^ 3) = |a1| * (C ^ 3 / c ^ 3) + c * C ^ 3 by
          field_simp]
        nlinarith
      have s3 : c * ((|a1| / c ^ 4 + 1) * C ^ 3) ≤ c * n := mul_le_mul_of_nonneg_left hn hc0.le
      linarith
    obtain ⟨J, hJ, hs⟩ := h1 (C / c) hC' m hm1 θ
    refine loose_mono (loose_of_sign hs) ?_ (hJ.trans ?_) le_rfl
    · refine Real.exp_le_exp.2 ?_
      have : C * n ≤ C / c * m := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; nlinarith
      linarith
    · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hη.le)


theorem loose_floor {θ acc J H : ℝ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : Loose θ acc J H S T) : Loose θ acc (⌊J⌋₊ : ℕ) H S T := by
  obtain ⟨ι, _, A, c, Z, hcard, hc, hA, happ⟩ := h
  have h0 : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans hcard
  exact ⟨ι, _, A, c, Z, by exact_mod_cast Nat.le_floor hcard, hc, hA, happ⟩

theorem abs_le_pow_sum {U : (∀ v, X v) → ℚ} (n : ℕ) (x : ∀ v, Fin n → X v) :
    |(tensorPower n U x : ℝ)| ≤ (∑ y, |(U y : ℝ)|) ^ n := by
  rw [← sum_abs_pow]
  exact single_le_sum (f := fun w => |(tensorPower n U w : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ x)

section dsum
variable {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem integral_dsum {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (hT : Integral T) (hT' : Integral T') :
    Integral (dsum T T') := by
  intro y
  unfold dsum
  split_ifs
  · exact hT _
  · exact hT' _
  · exact ⟨0, by simp⟩

set_option maxHeartbeats 1000000 in
/-- **Direct sums**: `F ≲ T, F' ≲ T' ⇒ F ⊕ F' ≲ T ⊕ T'`. -/
theorem mem_dsum [Nonempty V] {F : (∀ v, X v) → ℚ} {F' : (∀ v, X' v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (hT : Integral T) (hT' : Integral T') (h0 : T ≠ 0) (h0' : T' ≠ 0)
    (hF' : Integral F') (h : MemExpCondition memC F T) (h' : MemExpCondition memC F' T') :
    MemExpCondition memC (dsum F F') (dsum T T') := by
  refine mem_of_loose (integral_dsum hT hT') 1 le_rfl fun η hη => ?_
  obtain ⟨α₁, hα₁⟩ := per_power hT h0 h (η / 4) (by positivity)
  obtain ⟨α₂, hα₂⟩ := per_power hT' h0' h' (η / 4) (by positivity)
  set G : ℝ := ∑ x, |(F' x : ℝ)| + ∑ y, |(T y : ℝ)| + 1
  have hF'0 : 0 ≤ ∑ x, |(F' x : ℝ)| := by positivity
  have hT0 : 0 ≤ ∑ y, |(T y : ℝ)| := by positivity
  have hG1 : 1 ≤ G := by linarith
  set lG := Real.log G
  have hlG : 0 ≤ lG := Real.log_nonneg hG1
  refine ⟨(|α₁| + |α₂|) * (3 + η + lG) ^ 3 + (8 / η) ^ 2 + 2, fun C hC n hn θ => ?_⟩
  set C'' := C + 2 + η + lG
  have hC'' : 1 ≤ C'' := by linarith
  have hC3 : C'' ^ 3 ≤ (3 + η + lG) ^ 3 * C ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) 3
  have hC31 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hX : 0 ≤ (|α₁| + |α₂|) * (3 + η + lG) ^ 3 := by positivity
  have hq : 0 ≤ (8 / η) ^ 2 := by positivity
  have hn' : ((|α₁| + |α₂|) * (3 + η + lG) ^ 3 + (8 / η) ^ 2 + 2) ≤ n := by nlinarith
  have hnα : ∀ α : ℝ, |α| ≤ |α₁| + |α₂| → α * C'' ^ 3 ≤ n := by
    intro α hα
    have hp : 0 ≤ C'' ^ 3 := by positivity
    have s1 : α * C'' ^ 3 ≤ (|α₁| + |α₂|) * ((3 + η + lG) ^ 3 * C ^ 3) :=
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hα) hp).trans
        (mul_le_mul_of_nonneg_left hC3 (by positivity))
    nlinarith
  have hn1 := hnα α₁ (by linarith [abs_nonneg α₂])
  have hn2 := hnα α₂ (by linarith [abs_nonneg α₁])
  have hGn : ∀ k ≤ n, G ^ k ≤ Real.exp (lG * n) := fun k hk => by
    calc G ^ k ≤ G ^ n := pow_le_pow_right₀ hG1 hk
      _ = Real.exp (lG * n) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
  have hclass : ∀ a : Fin (n + 1), Loose θ (Real.exp (-(C + 1) * n)) (⌊Real.exp (η / 2 * n)⌋₊ : ℕ) 1
      (tensorKroneckerProduct (tensorPower a F) (tensorPower (n - a) F'))
      (tensorKroneckerProduct (tensorPower a T) (tensorPower (n - a) T')) := by
    intro a
    have ha : (a : ℕ) ≤ n := Nat.lt_succ_iff.1 a.2
    have hp := loose_prod (M₂ := (∑ x, |(F' x : ℝ)|) ^ (n - a)) (integral_pow hT a) (integral_pow hF' (n - a))
      (abs_le_pow_sum (n - a)) (by positivity) zero_le_one (Real.exp_pos _).le (Real.exp_pos _).le
      (hα₁ C'' hC'' n hn1 a ha θ) (fun c _ => hα₂ C'' hC'' n hn2 (n - a) (Nat.sub_le n a) c)
    refine loose_floor (loose_mono hp ?_ ?_ (by simp))
    · rw [one_pow, one_mul, sum_abs_pow]
      have hM : (∑ x, |(F' x : ℝ)|) ^ (n - a) ≤ Real.exp (lG * n) :=
        (pow_le_pow_left₀ hF'0 (by linarith) _).trans (hGn _ (Nat.sub_le n a))
      have hTa : (∑ y, |(T y : ℝ)|) ^ (a : ℕ) ≤ Real.exp (lG * n) :=
        (pow_le_pow_left₀ hT0 (by linarith) _).trans (hGn _ ha)
      have e1 : Real.exp (lG * n) * Real.exp (-C'' * n) ≤ Real.exp (η / 4 * n) * Real.exp (lG * n) *
          Real.exp (-C'' * n) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
      have e2 : Real.exp (η / 4 * n) * Real.exp (lG * n) * Real.exp (-C'' * n) =
          Real.exp (-(C + 1) * n) * Real.exp (-(1 + 3 * η / 4) * n) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; simp only [C'']; ring
      have e3 : 2 * Real.exp (-(1 + 3 * η / 4) * n) ≤ 1 := by
        have hn1' : (1 : ℝ) ≤ n := by linarith
        have : Real.exp (-(1 + 3 * η / 4) * n) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
        have he1 : Real.exp (-1 : ℝ) < 1 / 2 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
          have := Real.exp_one_gt_d9; norm_num; linarith
        linarith
      calc (∑ x, |(F' x : ℝ)|) ^ (n - a) * Real.exp (-C'' * n) +
            Real.exp (η / 4 * n) * ((∑ y, |(T y : ℝ)|) ^ (a : ℕ) * Real.exp (-C'' * n))
          ≤ Real.exp (lG * n) * Real.exp (-C'' * n) +
            Real.exp (η / 4 * n) * (Real.exp (lG * n) * Real.exp (-C'' * n)) := by gcongr
        _ ≤ 2 * (Real.exp (η / 4 * n) * Real.exp (lG * n) * Real.exp (-C'' * n)) := by
          have hA : 0 ≤ Real.exp (lG * n) * Real.exp (-C'' * n) := by positivity
          have hB : 1 ≤ Real.exp (η / 4 * n) := Real.one_le_exp (by positivity)
          rw [mul_assoc (Real.exp (η / 4 * n))]
          nlinarith
        _ = Real.exp (-(C + 1) * n) * (2 * Real.exp (-(1 + 3 * η / 4) * n)) := by rw [e2]; ring
        _ ≤ Real.exp (-(C + 1) * n) := mul_le_of_le_one_right (Real.exp_pos _).le e3
    · rw [← Real.exp_add]; ring_nf; exact le_rfl
  have hd := loose_dsum zero_le_one (Real.exp_pos _).le hclass
  refine loose_mono hd le_rfl ?_ (by simp)
  have hN : ((⌊Real.exp (η / 2 * n)⌋₊ : ℕ) : ℝ) ≤ Real.exp (η / 2 * n) := Nat.floor_le (Real.exp_pos _).le
  have hn2' : ((n : ℝ) * 2) ^ 1 ≤ Real.exp (η / 2 * n) :=
    pow_le_exp (k := 1) (by positivity) (by norm_num) (by linarith) (by
      have : (4 * ((1 : ℕ) : ℝ) / (η / 2)) = 8 / η := by push_cast; field_simp; ring
      rw [this]; linarith)
  push_cast
  calc ((n : ℝ) + 1) * (⌊Real.exp (η / 2 * n)⌋₊ : ℝ) ≤ (n * 2) * Real.exp (η / 2 * n) := by
        gcongr; linarith
    _ ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) := by
        gcongr; simpa using hn2'
    _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf

end dsum

end OwnAbc.Step9.Dual
