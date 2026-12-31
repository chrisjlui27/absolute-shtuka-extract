import OwnAbc.S09DualComp
import OwnAbc.S09Crossing

/-!
# Step 9, duality part 3: from loose approximations at every power to `≲`

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §9.

`mem_of_loose`: if for every `η > 0` and all `n ≥ a C³` every multiple `θ S^{⊗n}` has a loose approximation by
`U^{⊗n}` with `e^{ηn}` terms, entries at most `B^n` and error `e^{-(C+1)n}`, then `S ≲ U` for the polynomial
class. The binary expansion costs `(n M)^{|V|}` terms with `M` linear in `C`, which is below `e^{ηn/2}` once
`n ≥ M` and `n ≥ (8|V|/η)²`; rounding the weights to `n Q` bits costs `e^{-(C+1)n}`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

/-- `(n M)^k ≤ e^{ε n}` once `n ≥ M` and `n ≥ (4k/ε)²`. -/
theorem pow_le_exp {k : ℕ} {ε M : ℝ} {n : ℕ} (hε : 0 < ε) (hM : 1 ≤ M) (hnM : M ≤ n)
    (hn : (4 * k / ε) ^ 2 ≤ n) : ((n : ℝ) * M) ^ k ≤ Real.exp (ε * n) := by
  have hn1 : (1 : ℝ) ≤ n := hM.trans hnM
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : ((n : ℝ) * M) ^ k ≤ ((n : ℝ) ^ 2) ^ k := by
    gcongr
    nlinarith
  have hs : Real.log n < 2 * Real.sqrt n := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hn0)
    rw [Real.log_sqrt hn0.le] at this
    linarith
  have hsq : 4 * k / ε ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 4 * k / ε)]
    exact Real.sqrt_le_sqrt hn
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  refine h1.trans ?_
  rw [← pow_mul, ← Real.exp_log (by positivity : (0:ℝ) < (n : ℝ) ^ (2 * k)), Real.log_pow]
  refine Real.exp_le_exp.2 ?_
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have : (4 * k : ℝ) ≤ ε * Real.sqrt n := by
    have := mul_le_mul_of_nonneg_left hsq hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  push_cast
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

variable {V : Type} {X W : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (W v)]

theorem integral_pow {U : (∀ v, W v) → ℚ} (hU : Integral U) (n : ℕ) : Integral (tensorPower n U) := by
  choose t ht using hU
  exact fun z => ⟨∏ i, t fun v => z v i, by simp [tensorPower, ht]⟩

theorem sum_abs_pow (U : (∀ v, W v) → ℚ) (n : ℕ) :
    ∑ z : ∀ v, Fin n → W v, |(tensorPower n U z : ℝ)| = (∑ y, |(U y : ℝ)|) ^ n := by
  rw [Fintype.sum_pow]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  simp [tensorPower, abs_prod, Equiv.piComm]


theorem sign_mono {θ acc acc' : ℝ} {J : ℕ} {S : (∀ v, X v) → ℚ} {U : (∀ v, W v) → ℚ}
    (h : SignTypeCardCondition θ acc J S U) (ha : acc ≤ acc') : SignTypeCardCondition θ acc' J S U := by
  obtain ⟨A, e, Z, h⟩ := h
  exact ⟨A, e, Z, fun x => (h x).trans ha⟩

theorem mem_memC (a : ℝ) : (fun C : ℝ => a * C ^ 3) ∈ memC.mem := ⟨a, fun _ _ => le_rfl⟩

/-- **From loose approximations to `≲`.** -/
theorem mem_of_loose [Nonempty V] {S : (∀ v, X v) → ℚ} {U : (∀ v, W v) → ℚ} (hU : Integral U)
    (B : ℝ) (hB : 1 ≤ B)
    (h : ∀ η : ℝ, 0 < η → ∃ a : ℝ, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, a * C ^ 3 ≤ n → ∀ θ : ℝ,
      Loose θ (Real.exp (-(C + 1) * n)) (Real.exp (η * n)) (B ^ n) (tensorPower n S) (tensorPower n U)) :
    MemExpCondition memC S U := by
  intro η hη
  obtain ⟨a, ha⟩ := h (η / 2) (half_pos hη)
  set k := Fintype.card V
  set G : ℝ := B ^ k * (∑ y, |(U y : ℝ)|) + 1 with hG
  have hG1 : 1 ≤ G := by have : 0 ≤ B ^ k * (∑ y, |(U y : ℝ)|) := by positivity
                         linarith
  have hlogG : 0 ≤ Real.log G := Real.log_nonneg hG1
  set L₀ : ℕ := ⌈B⌉₊
  set D : ℝ := 2 * (2 + η + Real.log G) + 1 + L₀
  set N : ℝ := (4 * k / (η / 2)) ^ 2
  refine ⟨fun C => (|a| + D + N + 1) * C ^ 3, mem_memC _, fun C hC n hn θ => ?_⟩
  simp only at hn
  set Q : ℕ := ⌈(C + 1 + η + Real.log G) * 2⌉₊
  have hC3 : C ≤ C ^ 3 := by nlinarith [sq_nonneg C, mul_le_mul hC hC zero_le_one (by linarith)]
  have hQ : (Q : ℝ) ≤ 2 * (2 + η + Real.log G) * C + 1 := by
    have := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (C + 1 + η + Real.log G) * 2)
    nlinarith
  have hD0 : 0 ≤ D := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hC31 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hnN : N ≤ n := by nlinarith [abs_nonneg a]
  have hna : a * C ^ 3 ≤ n := by nlinarith [le_abs_self a, abs_nonneg a]
  have hn1 : (1 : ℝ) ≤ n := by nlinarith [abs_nonneg a]
  have hnM : ((Q + L₀ : ℕ) : ℝ) ≤ n := by push_cast; nlinarith [abs_nonneg a]
  have hM1 : (1 : ℝ) ≤ ((Q + L₀ : ℕ) : ℝ) := by
    have : 1 ≤ L₀ := Nat.one_le_iff_ne_zero.2 (by
      intro h0; have := Nat.le_ceil B; simp only [L₀] at h0; rw [h0] at this; push_cast at this; linarith)
    exact_mod_cast le_add_left this
  have hloose := ha C hC n hna θ
  -- entries below 2^(n L₀)
  have hBL : B ^ n < 2 ^ (n * L₀) := by
    have h1 : B ≤ L₀ := Nat.le_ceil B
    have h2 : (L₀ : ℝ) < 2 ^ L₀ := by exact_mod_cast Nat.lt_two_pow_self
    have hn' : n ≠ 0 := by intro h0; rw [h0] at hn1; norm_num at hn1
    calc B ^ n ≤ (L₀ : ℝ) ^ n := pow_le_pow_left₀ (by linarith) h1 n
      _ < (2 ^ L₀) ^ n := pow_lt_pow_left₀ h2 (by positivity) hn'
      _ = 2 ^ (n * L₀) := by rw [← pow_mul, mul_comm]
  obtain ⟨J', hJ', hsign⟩ := loose_sign (integral_pow hU n) (n * L₀) (n * Q) (by positivity) hBL hloose
  refine ⟨J', hJ'.trans ?_, sign_mono hsign ?_⟩
  · have hP : ((n * Q + n * L₀ : ℕ) : ℝ) = n * ((Q + L₀ : ℕ) : ℝ) := by push_cast; ring
    rw [hP]
    calc Real.exp (η / 2 * n) * ((n : ℝ) * ((Q + L₀ : ℕ) : ℝ)) ^ k
        ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) := by
          gcongr
          exact pow_le_exp (half_pos hη) hM1 hnM hnN
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf
  · -- error
    rw [sum_abs_pow]
    have hpow : (B ^ n) ^ k * (∑ y, |(U y : ℝ)|) ^ n ≤ G ^ n := by
      rw [← pow_mul, mul_comm n k, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) n
    have h2Q : ((2 : ℝ) ^ (n * Q))⁻¹ = Real.exp (-(Q * Real.log 2) * n) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, ← Real.exp_neg]
      congr 1; push_cast; ring
    have hGn : G ^ n = Real.exp (Real.log G * n) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    have hQlog : C + 1 + η / 2 + Real.log G ≤ Q * Real.log 2 := by
      have h1 : (C + 1 + η + Real.log G) * 2 ≤ Q := Nat.le_ceil _
      have h2 : (1 : ℝ) / 2 < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      nlinarith
    have hterm : Real.exp (η / 2 * n) * ((2 : ℝ) ^ (n * Q))⁻¹ * ((B ^ n) ^ k * (∑ y, |(U y : ℝ)|) ^ n)
        ≤ Real.exp (-(C + 1) * n) := by
      calc _ ≤ Real.exp (η / 2 * n) * ((2 : ℝ) ^ (n * Q))⁻¹ * G ^ n := by gcongr
        _ = Real.exp ((η / 2 - Q * Real.log 2 + Real.log G) * n) := by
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
      nlinarith [Real.exp_pos (-C * n)]
    linarith

section trans
variable {Y : V → Type} [∀ v, Fintype (Y v)]

theorem card_pi_pow (n : ℕ) : Fintype.card (∀ v, Fin n → Y v) = Fintype.card (∀ v, Y v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

theorem memC_bound {f : ℝ → ℝ} (hf : f ∈ memC.mem) : ∃ c : ℝ, ∀ C ≥ 1, f C ≤ c * C ^ 3 := hf

/-- **Transitivity of `≲`** for the polynomial class. -/
theorem mem_trans [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, W v) → ℚ}
    (hU : Integral U) (h : MemExpCondition memC S T) (h' : MemExpCondition memC T U) :
    MemExpCondition memC S U := by
  set KY : ℝ := ∑ v, (Fintype.card (Y v) : ℝ) + 1
  have hKY0 : 0 ≤ ∑ v, (Fintype.card (Y v) : ℝ) := by positivity
  have hKY : 1 ≤ KY := by linarith
  have hcardY : ∀ v, (Fintype.card (Y v) : ℝ) ≤ KY := fun v => by
    have := single_le_sum (f := fun v => (Fintype.card (Y v) : ℝ)) (fun _ _ => by positivity) (mem_univ v)
    linarith
  refine mem_of_loose hU KY hKY fun η hη => ?_
  obtain ⟨n₁, hn₁m, h1⟩ := h (η / 2) (half_pos hη)
  obtain ⟨n₂, hn₂m, h2⟩ := h' (η / 2) (half_pos hη)
  obtain ⟨a1, ha1⟩ := memC_bound hn₁m
  obtain ⟨a2, ha2⟩ := memC_bound hn₂m
  set NY : ℝ := ((Fintype.card (∀ v, Y v) : ℕ) : ℝ)
  set lN := Real.log (NY + 1)
  have hNY0 : (0:ℝ) ≤ NY := by positivity
  have hlN : 0 ≤ lN := Real.log_nonneg (by linarith)
  refine ⟨(|a1| + |a2|) * (3 + η + lN) ^ 3 + 1, fun C hC n hn θ => ?_⟩
  set C' := C + 2 + η + lN
  have hC' : 1 ≤ C' := by linarith
  have hC'le : C' ≤ (3 + η + lN) * C := by nlinarith
  have hC'3 : C' ^ 3 ≤ (3 + η + lN) ^ 3 * C ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hC'le 3
  have hC31 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hn1 : n₁ C' ≤ n := by
    have h0 := ha1 C' hC'
    have hp : 0 ≤ C' ^ 3 := by positivity
    have hq : 0 ≤ (3 + η + lN) ^ 3 * C ^ 3 := by positivity
    have s1 : a1 * C' ^ 3 ≤ |a1| * ((3 + η + lN) ^ 3 * C ^ 3) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hp).trans (mul_le_mul_of_nonneg_left hC'3 (abs_nonneg _))
    nlinarith [abs_nonneg a1, abs_nonneg a2]
  have hn2 : n₂ C' ≤ n := by
    have h0 := ha2 C' hC'
    have hp : 0 ≤ C' ^ 3 := by positivity
    have hq : 0 ≤ (3 + η + lN) ^ 3 * C ^ 3 := by positivity
    have s1 : a2 * C' ^ 3 ≤ |a2| * ((3 + η + lN) ^ 3 * C ^ 3) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hp).trans (mul_le_mul_of_nonneg_left hC'3 (abs_nonneg _))
    nlinarith [abs_nonneg a1, abs_nonneg a2]
  have hn0 : (1 : ℝ) ≤ n := by
    have hX : 0 ≤ (|a1| + |a2|) * (3 + η + lN) ^ 3 := by positivity
    nlinarith
  obtain ⟨J, hJ, hS⟩ := h1 C' hC' n hn1 θ
  have hT : ∀ c : ℝ, |c| ≤ 1 → Loose c (Real.exp (-C' * n)) (Real.exp (η / 2 * n)) 1
      (tensorPower n T) (tensorPower n U) := fun c _ => by
    obtain ⟨J', hJ', hc⟩ := h2 C' hC' n hn2 c
    exact loose_mono (loose_of_sign hc) le_rfl hJ' le_rfl
  have hK : ∀ v, (Fintype.card (Fin n → Y v) : ℝ) ≤ KY ^ n := fun v => by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast
    exact pow_le_pow_left₀ (by positivity) (hcardY v) n
  have ht := loose_trans zero_le_one zero_le_one (Real.exp_pos _).le (Real.exp_pos _).le hK
    (loose_mono (loose_of_sign hS) le_rfl hJ le_rfl) hT
  refine loose_mono ht ?_ ?_ (by simp)
  · rw [card_pi_pow, one_pow, one_mul]
    push_cast
    have hNn : NY ^ n ≤ Real.exp (lN * n) := by
      calc NY ^ n ≤ (NY + 1) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = Real.exp (lN * n) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
    have e1 : Real.exp (η / 2 * n) * (NY ^ n * Real.exp (-C' * n)) ≤ Real.exp (-(C + 2) * n) := by
      calc _ ≤ Real.exp (η / 2 * n) * (Real.exp (lN * n) * Real.exp (-C' * n)) := by gcongr
        _ = Real.exp (-(C + 2 + η / 2) * n) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [C']; ring
        _ ≤ Real.exp (-(C + 2) * n) := Real.exp_le_exp.2 (by nlinarith)
    have e2 : Real.exp (-C' * n) ≤ Real.exp (-(C + 2) * n) := Real.exp_le_exp.2 (by
      simp only [C']; nlinarith)
    have e3 : 2 * Real.exp (-(C + 2) * n) ≤ Real.exp (-(C + 1) * n) := by
      have : Real.exp (-(C + 2) * n) = Real.exp (-(C + 1) * n) * Real.exp (-n) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      have he : Real.exp (-(n : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have he1 : Real.exp (-1 : ℝ) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        have := Real.exp_one_gt_d9; norm_num; linarith
      nlinarith [Real.exp_pos (-(C + 1) * n)]
    linarith
  · rw [← Real.exp_add]; ring_nf; exact le_rfl
end trans

end OwnAbc.Step9.Dual
