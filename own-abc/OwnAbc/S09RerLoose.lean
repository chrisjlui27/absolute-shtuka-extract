import OwnAbc.S09DualMem

/-!
# Step 9, rerouting part 11: loose approximations with growing entries

Status: **ours** (Mathlib + release *definitions*). Memo §11 ("Count, size, conversion").

`mem_of_loose'` is `mem_of_loose` (S09DualMem) with matrix entries up to `B^{(⌈C⌉+1) n}` instead of `B^n`: the
binary expansion then has `(⌈C⌉+1) n L₀` digits, still linear in `C n`, and the rounding precision grows by
`(⌈C⌉+1)|V| log B` per copy.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

variable {V : Type} {X W : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (W v)]

/-- **From loose approximations to `≲`**, with entries up to `B^{(⌈C⌉+1) n}`. -/
theorem mem_of_loose' [Nonempty V] {S : (∀ v, X v) → ℚ} {U : (∀ v, W v) → ℚ} (hU : Integral U)
    (B : ℝ) (hB : 1 ≤ B)
    (h : ∀ η : ℝ, 0 < η → ∃ a : ℝ, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, a * C ^ 3 ≤ n → ∀ θ : ℝ,
      Loose θ (Real.exp (-(C + 1) * n)) (Real.exp (η * n)) (B ^ ((⌈C⌉₊ + 1) * n)) (tensorPower n S)
        (tensorPower n U)) :
    MemExpCondition memC S U := by
  intro η hη
  obtain ⟨a, ha⟩ := h (η / 2) (half_pos hη)
  set k := Fintype.card V
  set G : ℝ := (B ^ k + 1) * (∑ y, |(U y : ℝ)| + 1) with hG
  have hBk : B ^ k ≤ G := by
    have h0 : 0 ≤ ∑ y, |(U y : ℝ)| := by positivity
    have : 1 ≤ B ^ k := one_le_pow₀ hB
    nlinarith
  have hUG : ∑ y, |(U y : ℝ)| ≤ G := by
    have h0 : 0 ≤ ∑ y, |(U y : ℝ)| := by positivity
    have : 1 ≤ B ^ k := one_le_pow₀ hB
    nlinarith
  have hG1 : 1 ≤ G := by
    have h0 : 0 ≤ ∑ y, |(U y : ℝ)| := by positivity
    have : 1 ≤ B ^ k := one_le_pow₀ hB
    nlinarith
  have hlogG : 0 ≤ Real.log G := Real.log_nonneg hG1
  set L₀ : ℕ := ⌈B⌉₊
  set D : ℝ := 2 * (2 + η + 4 * Real.log G) + 1 + 3 * L₀
  set N : ℝ := (4 * k / (η / 2)) ^ 2
  refine ⟨fun C => (|a| + D + N + 1) * C ^ 3, mem_memC _, fun C hC n hn θ => ?_⟩
  simp only at hn
  set Cc : ℕ := ⌈C⌉₊ + 1 with hCc
  have hCc : (Cc : ℝ) ≤ C + 2 := by
    have := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ C)
    simp only [Cc]; push_cast; linarith
  have hCc1 : (1 : ℝ) ≤ Cc := by
    simp only [Cc]; push_cast; have := Nat.cast_nonneg (α := ℝ) ⌈C⌉₊; linarith
  set Q : ℕ := ⌈(C + 1 + η + (C + 3) * Real.log G) * 2⌉₊
  have hC3 : C ≤ C ^ 3 := by nlinarith [sq_nonneg C, mul_le_mul hC hC zero_le_one (by linarith)]
  have hQ : (Q : ℝ) ≤ 2 * (2 + η + 4 * Real.log G) * C + 1 := by
    have := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (C + 1 + η + (C + 3) * Real.log G) * 2)
    nlinarith
  have hD0 : 0 ≤ D := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hC31 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hnN : N ≤ n := by nlinarith [abs_nonneg a]
  have hna : a * C ^ 3 ≤ n := by nlinarith [le_abs_self a, abs_nonneg a]
  have hn1 : (1 : ℝ) ≤ n := by nlinarith [abs_nonneg a]
  have hL0 : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _
  have hnM : ((Q + Cc * L₀ : ℕ) : ℝ) ≤ n := by
    push_cast
    have : (Cc : ℝ) * L₀ ≤ 3 * L₀ * C := by nlinarith
    nlinarith [abs_nonneg a]
  have hM1 : (1 : ℝ) ≤ ((Q + Cc * L₀ : ℕ) : ℝ) := by
    have : 1 ≤ L₀ := Nat.one_le_iff_ne_zero.2 (by
      intro h0; have := Nat.le_ceil B; simp only [L₀] at h0; rw [h0] at this; push_cast at this; linarith)
    have : 1 ≤ Cc * L₀ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by simp [Cc]) (by omega))
    exact_mod_cast le_add_left this
  have hloose := ha C hC n hna θ
  -- entries below 2^(Cc n L₀)
  have hBL : B ^ (Cc * n) < 2 ^ (Cc * n * L₀) := by
    have h1 : B ≤ L₀ := Nat.le_ceil B
    have h2 : (L₀ : ℝ) < 2 ^ L₀ := by exact_mod_cast Nat.lt_two_pow_self
    have hn' : Cc * n ≠ 0 := Nat.mul_ne_zero (by simp [Cc]) (by intro h0; rw [h0] at hn1; norm_num at hn1)
    calc B ^ (Cc * n) ≤ (L₀ : ℝ) ^ (Cc * n) := pow_le_pow_left₀ (by linarith) h1 _
      _ < (2 ^ L₀) ^ (Cc * n) := pow_lt_pow_left₀ h2 (by positivity) hn'
      _ = 2 ^ (Cc * n * L₀) := by rw [← pow_mul, mul_comm L₀]
  obtain ⟨J', hJ', hsign⟩ := loose_sign (integral_pow hU n) (Cc * n * L₀) (n * Q) (by positivity) hBL hloose
  refine ⟨J', hJ'.trans ?_, sign_mono hsign ?_⟩
  · have hP : ((n * Q + Cc * n * L₀ : ℕ) : ℝ) = n * ((Q + Cc * L₀ : ℕ) : ℝ) := by push_cast; ring
    rw [hP]
    calc Real.exp (η / 2 * n) * ((n : ℝ) * ((Q + Cc * L₀ : ℕ) : ℝ)) ^ k
        ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) := by
          gcongr
          exact pow_le_exp (half_pos hη) hM1 hnM hnN
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf
  · -- error
    rw [sum_abs_pow]
    have hpow : (B ^ (Cc * n)) ^ k * (∑ y, |(U y : ℝ)|) ^ n ≤ G ^ ((Cc + 1) * n) := by
      have e1 : (B ^ (Cc * n)) ^ k = ((B ^ k) ^ Cc) ^ n := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      have hB0 : (0 : ℝ) ≤ B := by linarith
      calc (B ^ (Cc * n)) ^ k * (∑ y, |(U y : ℝ)|) ^ n = ((B ^ k) ^ Cc) ^ n * (∑ y, |(U y : ℝ)|) ^ n := by
            rw [e1]
        _ ≤ (G ^ Cc) ^ n * G ^ n :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hBk Cc) n)
              (pow_le_pow_left₀ (by positivity) hUG n) (by positivity) (by positivity)
        _ = G ^ ((Cc + 1) * n) := by rw [← pow_mul, ← pow_add]; ring_nf
    have h2Q : ((2 : ℝ) ^ (n * Q))⁻¹ = Real.exp (-(Q * Real.log 2) * n) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, ← Real.exp_neg]
      congr 1; push_cast; ring
    have hGn : G ^ ((Cc + 1) * n) = Real.exp (((Cc + 1 : ℕ) : ℝ) * Real.log G * n) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
      congr 1; push_cast; ring
    have hQlog : C + 1 + η / 2 + ((Cc + 1 : ℕ) : ℝ) * Real.log G ≤ Q * Real.log 2 := by
      have h1 : (C + 1 + η + (C + 3) * Real.log G) * 2 ≤ Q := Nat.le_ceil _
      have h2 : (1 : ℝ) / 2 < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have h3 : ((Cc + 1 : ℕ) : ℝ) * Real.log G ≤ (C + 3) * Real.log G := by
        push_cast; exact mul_le_mul_of_nonneg_right (by linarith) hlogG
      have h4 : (0 : ℝ) ≤ C + 1 + η + (C + 3) * Real.log G := by positivity
      nlinarith
    have hterm : Real.exp (η / 2 * n) * ((2 : ℝ) ^ (n * Q))⁻¹ * ((B ^ (Cc * n)) ^ k * (∑ y, |(U y : ℝ)|) ^ n)
        ≤ Real.exp (-(C + 1) * n) := by
      calc _ ≤ Real.exp (η / 2 * n) * ((2 : ℝ) ^ (n * Q))⁻¹ * G ^ ((Cc + 1) * n) := by gcongr
        _ = Real.exp ((η / 2 - Q * Real.log 2 + ((Cc + 1 : ℕ) : ℝ) * Real.log G) * n) := by
          rw [h2Q, hGn, ← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(C + 1) * n) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith))
          linarith
    have h2e : 2 * Real.exp (-(C + 1) * n) ≤ Real.exp (-C * n) := by
      have : Real.exp (-(C + 1) * n) = Real.exp (-C * n) * Real.exp (-n) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      have he : Real.exp (-(n : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have he1 : Real.exp (-1 : ℝ) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        have := Real.exp_one_gt_d9; norm_num; linarith
      have hx := Real.exp_pos (-C * n)
      calc 2 * (Real.exp (-C * n) * Real.exp (-(n : ℝ))) ≤ 2 * (Real.exp (-C * n) * (1 / 2)) := by
            gcongr; linarith
        _ = Real.exp (-C * n) := by ring
    clear_value G L₀ D N Cc Q
    change Real.exp (-(C + 1) * n) + Real.exp (η / 2 * n) * ((2 : ℝ) ^ (n * Q))⁻¹ *
      ((B ^ (Cc * n)) ^ k * (∑ y, |(U y : ℝ)|) ^ n) ≤ Real.exp (-C * n)
    linarith [hterm, h2e]

end OwnAbc.Step9.Dual
