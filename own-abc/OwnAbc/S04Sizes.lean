import OwnAbc.S04Height

/-!
# Step 4: the size checks

Status: **ours** (Mathlib only). §6 of `step4-math.md`, "Size checks". Elementary inequalities between the original
scale `J`, the extended scale `J' = 4kJ`, the log of the auxiliary prime `Λ = log q`, and the rescaling exponent `L`
(`J/c ≤ LΛ ≤ J/c + Λ`). Throughout `ε = 1/(40k⁶)`, `β = (1/c + ε)/(4k)` and `c = 4C₀`, `C₀ = (n+1)k²`.
-/

noncomputable section

namespace OwnAbc.Step4

section Sizes
variable {k : ℕ}

/-- The rescaled variables: exponent `L·x` against weight `β·x`. -/
theorem sz_scaled (hk : 1 ≤ k) {Λ J c L x : ℝ} (hx : 0 ≤ x) (hL : L * Λ ≤ J / c + Λ)
    (hΛ : Λ * (40 * k ^ 6) ≤ J) :
    (L * x) * Λ ≤ ((1 / c + 1 / (40 * k ^ 6)) / (4 * k) * x) * (4 * k * J) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hΛ' : Λ ≤ J / (40 * k ^ 6) := by rw [le_div_iff₀ (by positivity)]; exact hΛ
  have e : ((1 / c + 1 / (40 * k ^ 6)) / (4 * k) * x) * (4 * k * J) = x * (J / c + J / (40 * k ^ 6)) := by
    field_simp
  rw [e, mul_comm L x, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL.trans (by linarith)) hx

/-- A size check whose height part is already paid: `h ≤ eΛ`. -/
theorem sz_paid {F' h eΛ J' : ℝ} (hF : 0 ≤ F') (h1 : h ≤ eΛ) (hJ : 0 ≤ J') : F' * (h - eΛ) ≤ J' :=
  (mul_nonpos_of_nonneg_of_nonpos hF (by linarith)).trans hJ

/-- `X₀`: `y = w`, `e = μ`, `q^μ ≤ w < q^(μ+1)`. -/
theorem sz_X0 (hk : 1 ≤ k) {Λ J F' lw μ : ℝ} (hJ0 : 0 ≤ J) (hμ1 : μ * Λ ≤ lw) (hμ2 : lw ≤ (μ + 1) * Λ)
    (hlw : lw ≤ J / 4) (hF : F' * Λ ≤ J) :
    μ * Λ ≤ 1 / (16 * k) * (4 * k * J) ∧ F' * (lw - μ * Λ) ≤ 4 * k * J := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : 1 / (16 * (k : ℝ)) * (4 * k * J) = J / 4 := by field_simp; ring
  refine ⟨by rw [e]; linarith, ?_⟩
  have hF0 : F' * (lw - μ * Λ) ≤ F' * Λ ∨ F' < 0 := by
    rcases le_or_gt 0 F' with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_left (by linarith) h)
    · exact Or.inr h
  rcases hF0 with h | h
  · nlinarith
  · -- `F' < 0` does not occur (`F'` is a natural number); keep the statement total
    have : lw - μ * Λ ≥ 0 := by linarith
    nlinarith

/-- `X₂`: `y = q^(L+μ+1) mod w`, `e = μ + 1`. -/
theorem sz_X2 (hk : 1 ≤ k) {Λ J lw μ : ℝ} (hμ1 : μ * Λ ≤ lw) (hlw : lw ≤ J / 4)
    (hΛ : Λ * (40 * k ^ 6) ≤ J) :
    (μ + 1) * Λ ≤ (1 / 4 + 1 / (40 * k ^ 6)) / (4 * k) * (4 * k * J) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hΛ' : Λ ≤ J / (40 * k ^ 6) := by rw [le_div_iff₀ (by positivity)]; exact hΛ
  have e : (1 / 4 + 1 / (40 * (k : ℝ) ^ 6)) / (4 * k) * (4 * k * J) = J / 4 + J / (40 * k ^ 6) := by
    field_simp
  rw [e]; nlinarith

/-- `X₃`: `y = ⌊q^(L+μ+1)/w⌋`, `e = L + 1`. -/
theorem sz_X3 (hk : 1 ≤ k) {Λ J c L : ℝ} (hL : L * Λ ≤ J / c + Λ) (hΛ : Λ * (40 * k ^ 6) ≤ J) :
    (L + 1) * Λ ≤ (1 / c + 2 / (40 * k ^ 6)) / (4 * k) * (4 * k * J) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hΛ' : Λ ≤ J / (40 * k ^ 6) := by rw [le_div_iff₀ (by positivity)]; exact hΛ
  have e : (1 / c + 2 / (40 * (k : ℝ) ^ 6)) / (4 * k) * (4 * k * J) = J / c + 2 * (J / (40 * k ^ 6)) := by
    field_simp
  rw [e]; linarith

/-- `X₁`: `y = q^μ`, `e = L·D`; uses the size of the value `w = u(z)`. -/
theorem sz_X1 (hk : 1 ≤ k) {Λ J c L D F' B lw μ ls : ℝ} (hD : 0 ≤ D)
    (hLlow : J / c ≤ L * Λ) (hμ1 : μ * Λ ≤ lw) (hlw : lw ≤ ls + J / B + D * (J / c))
    (hB : 0 < B) (hFB : F' ≤ B) (hF0 : 0 ≤ F') (hJ0 : 0 ≤ J) (hls : F' * ls ≤ J) :
    F' * (μ * Λ - L * D * Λ) ≤ 4 * k * J := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : μ * Λ - L * D * Λ ≤ ls + J / B := by
    have : D * (J / c) ≤ L * D * Λ := by
      have := mul_le_mul_of_nonneg_left hLlow hD; linarith
    linarith
  have h2 : F' * (J / B) ≤ J := by
    rw [mul_div_assoc']; rw [div_le_iff₀ hB]; exact mul_le_mul_of_nonneg_right hFB hJ0 |>.trans (by linarith)
  calc F' * (μ * Λ - L * D * Λ) ≤ F' * (ls + J / B) := mul_le_mul_of_nonneg_left h1 hF0
    _ = F' * ls + F' * (J / B) := by ring
    _ ≤ 4 * k * J := by nlinarith

/-- **The stage budget survives.** With `γ'_j = β m_j`, `m_j < cγ_j + nk + 1`. -/
theorem sz_gamma {n : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) {γ m S : ℝ} (hγ0 : 0 ≤ γ) (hγk : γ ≤ k ^ 2 / 4)
    (hm : m ≤ 4 * ((n + 1) * k ^ 2) * γ + n * k + 1) (hS : γ + 1 / k ≤ S) :
    (1 / (4 * ((n + 1 : ℝ) * k ^ 2)) + 1 / (40 * k ^ 6)) / (4 * k) * m + 1 / (1000 * k ^ 8 : ℕ) ≤ S / (4 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set c : ℝ := 4 * ((n + 1) * k ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have hm0 : m ≤ c * γ + n * k + 1 := hm
  -- the three error terms, each a fraction of `1/(4k²)`
  have e1 : (n * k + 1) / c ≤ 1 / (4 * k) := by
    rw [div_le_div_iff₀ hc0 (by positivity), hc]; nlinarith
  have hcγ : c * γ ≤ 2 * k ^ 5 := by
    have : c * γ ≤ 4 * ((n + 1) * k ^ 2) * (k ^ 2 / 4) := mul_le_mul_of_nonneg_left hγk hc0.le
    have h5 : ((n : ℝ) + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
      have : (n : ℝ) + 1 ≤ 2 * k := by linarith
      calc ((n : ℝ) + 1) * k ^ 4 ≤ 2 * k * k ^ 4 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 * k ^ 5 := by ring
    nlinarith
  have hk2 : (k : ℝ) ^ 2 ≤ k ^ 5 := pow_le_pow_right₀ hk1 (by norm_num)
  have hk1' : (1 : ℝ) ≤ k ^ 5 := one_le_pow₀ hk1
  have hnk2 : (n : ℝ) * k ≤ k ^ 2 := by nlinarith
  have e2 : (c * γ + n * k + 1) / (40 * k ^ 6) ≤ 1 / (10 * k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : c * γ + n * k + 1 ≤ 4 * k ^ 5 := by linarith
    nlinarith [pow_pos hk0 6]
  have e3 : (1 : ℝ) / (1000 * k ^ 8 : ℕ) ≤ 1 / (250 * k ^ 2) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (k : ℝ) ^ 2 ≤ k ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  -- assemble: β m ≤ (cγ + nk + 1)(1/c + ε)/(4k)
  have hβm : (1 / c + 1 / (40 * k ^ 6)) / (4 * k) * m ≤
      (γ + (n * k + 1) / c + (c * γ + n * k + 1) / (40 * k ^ 6)) / (4 * k) := by
    have hβ0 : 0 ≤ (1 / c + 1 / (40 * k ^ 6)) / (4 * k) := by positivity
    refine (mul_le_mul_of_nonneg_left hm0 hβ0).trans (le_of_eq ?_)
    field_simp
    ring
  have hfin : (γ + (n * k + 1) / c + (c * γ + n * k + 1) / (40 * k ^ 6)) / (4 * k) + 1 / (250 * k ^ 2) ≤
      S / (4 * k) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : γ + (n * k + 1) / c + (c * γ + n * k + 1) / (40 * k ^ 6) ≤ γ + 1 / (4 * k) + 1 / (10 * k) := by
      linarith
    have h5 : 1 / (4 * (k : ℝ)) + 1 / (10 * k) + 4 * k / (250 * k ^ 2) ≤ 1 / k := by
      rw [show 4 * (k : ℝ) / (250 * k ^ 2) = 4 / (250 * k) by field_simp]
      rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hk0 3]
    have h6 : γ + 1 / k ≤ S := hS
    have : (γ + (n * k + 1) / c + (c * γ + n * k + 1) / (40 * k ^ 6)) + 4 * k / (250 * k ^ 2) ≤ S := by
      linarith
    have e : ((γ + (n * k + 1) / c + (c * γ + n * k + 1) / (40 * k ^ 6)) * (250 * k ^ 2) + 4 * k * 1) * (4 * k) =
        ((γ + (n * k + 1) / c + (c * γ + n * k + 1) / (40 * k ^ 6)) + 4 * k / (250 * k ^ 2)) *
          (4 * k * (250 * k ^ 2)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  linarith

/-- `τ' ≤ 1/4` for the rescaled variables: `β·C₀ ≤ 1/4` and `β·C₀·k ≤ 1/4`. -/
theorem sz_tau {n : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) :
    (1 / (4 * ((n + 1 : ℝ) * k ^ 2)) + 1 / (40 * k ^ 6)) / (4 * k) * ((n + 1 : ℝ) * k ^ 2 * k) ≤ 1 / 4 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : (1 / (4 * ((n + 1 : ℝ) * k ^ 2)) + 1 / (40 * k ^ 6)) / (4 * k) * ((n + 1 : ℝ) * k ^ 2 * k) =
      1 / 16 + (n + 1) / (160 * k ^ 4) := by
    field_simp; ring
  rw [e]
  have : ((n : ℝ) + 1) / (160 * k ^ 4) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (k : ℝ) ≤ k ^ 4 := le_self_pow₀ hk1 (by norm_num)
    nlinarith
  linarith

end Sizes

end OwnAbc.Step4
