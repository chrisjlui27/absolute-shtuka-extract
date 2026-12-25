import Mathlib

/-!
# The average carry entropies `τ_k`

`τ b k = b^{-k} Σ_{d < b^k} h(d / b^k)` with `h` the binary entropy in **nats** (Mathlib's
`Real.binEntropy`). The memo works in bits; every quantity there is this one divided by `log 2`,
and positivity / inertia of `C₀` is unchanged by that positive scalar.

Three facts drive the proof (memo §1, step 4):
* `tau_zero`: `τ 0 = 0`.
* `tau_mono`: `τ_k ≤ τ_{k+1}` (nested trapezoid sums of a concave function increase).
* `tau_le_half`: `τ_k ≤ 1/2 = ∫₀¹ h` (trapezoid rule under-estimates a concave integrand).
  We avoid integrals: per cell, `(s-t)(φ s + φ t)/2 ≤ Φ s - Φ t` for `φ = negMulLog` and
  `Φ x = x²/4 - x² log x / 2`, which reduces to `2 log q ≤ q - 1/q` (`q ≥ 1`), i.e. `z ≤ sinh z`.
-/

open Finset Real

namespace CarryFlatModel

/-- Average carry entropy (nats) at level `k`, base `b`. -/
noncomputable def tau (b k : ℕ) : ℝ :=
  (∑ d ∈ range (b ^ k), binEntropy ((d : ℝ) / (b : ℝ) ^ k)) / (b : ℝ) ^ k

lemma tau_zero (b : ℕ) : tau b 0 = 0 := by simp [tau]

lemma binEntropy_nonneg' {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binEntropy p :=
  binEntropy_nonneg h0 h1

lemma tau_nonneg (b k : ℕ) (hb : 1 ≤ b) : 0 ≤ tau b k := by
  unfold tau
  have hN : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  apply div_nonneg _ hN.le
  apply Finset.sum_nonneg
  intro d hd
  have hd' : (d : ℝ) < (b : ℝ) ^ k := by exact_mod_cast (mem_range.1 hd)
  apply binEntropy_nonneg (by positivity)
  rw [div_le_one hN]; exact hd'.le

/-! ### Monotonicity -/

/-- Shift invariance of the endpoint-free sum: `Σ_{d<N} h((d+1)/N) = Σ_{d<N} h(d/N)`. -/
lemma sum_shift (N : ℕ) (hN : 0 < N) :
    ∑ d ∈ range N, binEntropy (((d : ℝ) + 1) / N) = ∑ d ∈ range N, binEntropy ((d : ℝ) / N) := by
  have h1 := Finset.sum_range_succ' (fun d : ℕ => binEntropy ((d : ℝ) / N)) N
  have h2 := Finset.sum_range_succ (fun d : ℕ => binEntropy ((d : ℝ) / N)) N
  have hNr : (N : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, binEntropy_zero, add_zero,
    div_self hNr, binEntropy_one] at h1 h2
  rw [← h1, h2]

lemma cell_lower (b : ℕ) (hb : 1 ≤ b) (N d : ℕ) (hd : d < N) :
    ((b : ℝ) + 1) / 2 * binEntropy ((d : ℝ) / N) + ((b : ℝ) - 1) / 2 * binEntropy (((d : ℝ) + 1) / N)
      ≤ ∑ j ∈ range b, binEntropy (((d : ℝ) * b + j) / ((b : ℝ) * N)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hconc := (strictConcave_binEntropy).concaveOn
  set p : ℝ := (d : ℝ) / N
  set q : ℝ := ((d : ℝ) + 1) / N
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNpos]; exact_mod_cast hd.le
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNpos]; exact_mod_cast hd
  have hterm : ∀ j ∈ range b,
      (1 - (j : ℝ) / b) * binEntropy p + ((j : ℝ) / b) * binEntropy q
        ≤ binEntropy (((d : ℝ) * b + j) / ((b : ℝ) * N)) := by
    intro j hj
    have hjb : (j : ℝ) < b := by exact_mod_cast (mem_range.1 hj)
    have ht0 : 0 ≤ (j : ℝ) / b := by positivity
    have ht1 : 1 - (j : ℝ) / b ≥ 0 := by
      have : (j : ℝ) / b < 1 := by rw [div_lt_one hbpos]; exact hjb
      linarith
    have := hconc.2 hp hq ht1 ht0 (by ring)
    simp only [smul_eq_mul] at this
    convert this using 2
    simp only [p, q]
    field_simp
    ring
  calc ((b : ℝ) + 1) / 2 * binEntropy p + ((b : ℝ) - 1) / 2 * binEntropy q
      = ∑ j ∈ range b, ((1 - (j : ℝ) / b) * binEntropy p + ((j : ℝ) / b) * binEntropy q) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
          ← Finset.sum_div]
        have hsum : (∑ j ∈ range b, (j : ℝ)) = (b : ℝ) * ((b : ℝ) - 1) / 2 := by
          have := Finset.sum_range_id_mul_two b
          have h' : ((∑ i ∈ range b, i : ℕ) : ℝ) * 2 = (b : ℝ) * ((b : ℝ) - 1) := by
            rw [← Nat.cast_ofNat, ← Nat.cast_mul, this, Nat.cast_mul, Nat.cast_sub hb]; simp
          push_cast at h'
          linarith
        rw [hsum]
        simp
        field_simp
        ring
    _ ≤ _ := Finset.sum_le_sum hterm

lemma tau_mono (b : ℕ) (hb : 1 ≤ b) (k : ℕ) : tau b k ≤ tau b (k + 1) := by
  unfold tau
  set N := b ^ k with hN
  have hNpos : 0 < N := by positivity
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hpow : (b : ℝ) ^ (k + 1) = (b : ℝ) * N := by rw [pow_succ, hN]; push_cast; ring
  have hpowk : (b : ℝ) ^ k = N := by rw [hN]; push_cast; ring
  rw [hpow, hpowk, show b ^ (k + 1) = N * b by rw [pow_succ]]
  -- split the fine sum into cells
  have hsplit : ∀ M : ℕ, ∑ e ∈ range (M * b), binEntropy ((e : ℝ) / ((b : ℝ) * N))
      = ∑ d ∈ range M, ∑ j ∈ range b, binEntropy (((d : ℝ) * b + j) / ((b : ℝ) * N)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring_nf
  rw [hsplit N]
  have hcells : ∑ d ∈ range N, (((b : ℝ) + 1) / 2 * binEntropy ((d : ℝ) / N)
      + ((b : ℝ) - 1) / 2 * binEntropy (((d : ℝ) + 1) / N))
      ≤ ∑ d ∈ range N, ∑ j ∈ range b, binEntropy (((d : ℝ) * b + j) / ((b : ℝ) * N)) :=
    Finset.sum_le_sum fun d hd => cell_lower b hb N d (mem_range.1 hd)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_shift N hNpos] at hcells
  rw [div_le_div_iff₀ hNr (by positivity)]
  nlinarith [hcells]

lemma tau_mono' (b : ℕ) (hb : 1 ≤ b) {j k : ℕ} (hjk : j ≤ k) : tau b j ≤ tau b k := by
  induction k with
  | zero => have : j = 0 := by omega
            subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact (ih (by omega)).trans (tau_mono b hb k)
    · have : j = k + 1 := by omega
      subst this; exact le_rfl

/-! ### The bound `τ_k ≤ 1/2` -/

/-- `2 log q ≤ q - 1/q` for `q ≥ 1` (it is `z ≤ sinh z` at `z = log q`). -/
lemma two_log_le (q : ℝ) (hq : 1 ≤ q) : 2 * Real.log q ≤ q - q⁻¹ := by
  have hq0 : 0 < q := by linarith
  set z := Real.log q
  have hz : 0 ≤ z := Real.log_nonneg hq
  have h := (Real.self_le_sinh_iff).2 hz
  rw [Real.sinh_eq] at h
  have e1 : Real.exp z = q := Real.exp_log hq0
  have e2 : Real.exp (-z) = q⁻¹ := by rw [Real.exp_neg, e1]
  rw [e1, e2] at h
  linarith

/-- Antiderivative of `negMulLog`. -/
noncomputable def Phi (x : ℝ) : ℝ := x ^ 2 / 4 - x ^ 2 * Real.log x / 2

/-- Trapezoid ≤ integral on one cell, for `negMulLog`. -/
lemma cell_trap (s t : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) :
    (s - t) * (negMulLog s + negMulLog t) / 2 ≤ Phi s - Phi t := by
  rcases eq_or_lt_of_le ht with h0 | htpos
  · subst h0
    simp only [negMulLog, Phi]
    simp
    nlinarith [sq_nonneg s]
  · have hspos : 0 < s := lt_of_lt_of_le htpos hts
    set q := s / t with hqdef
    have hq : 1 ≤ q := by rw [hqdef, le_div_iff₀ htpos]; linarith
    have hs : s = q * t := by rw [hqdef]; field_simp
    have hlog : Real.log s = Real.log q + Real.log t := by
      rw [hs, Real.log_mul (by positivity) htpos.ne']
    have key := two_log_le q hq
    have hq0 : 0 < q := by linarith
    have key' : 2 * q * Real.log q ≤ q ^ 2 - 1 := by
      have := mul_le_mul_of_nonneg_left key hq0.le
      have e : q * (q - q⁻¹) = q ^ 2 - 1 := by field_simp
      nlinarith [this, e]
    simp only [negMulLog, Phi]
    rw [hlog, hs]
    have ht2 : 0 ≤ t ^ 2 / 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left key' ht2]

lemma tau_le_half (b k : ℕ) (hb : 1 ≤ b) : tau b k ≤ 1 / 2 := by
  unfold tau
  set N := b ^ k with hN
  have hNpos : 0 < N := by positivity
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hpowk : (b : ℝ) ^ k = N := by rw [hN]; push_cast; ring
  rw [hpowk]
  -- split h = φ(p) + φ(1-p) and reflect the second sum
  have hsplit : ∑ d ∈ range N, binEntropy ((d : ℝ) / N)
      = ∑ d ∈ range N, (negMulLog ((d : ℝ) / N) + negMulLog (((d : ℝ) + 1) / N)) := by
    rw [Finset.sum_add_distrib]
    simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_range_reflect (fun d : ℕ => negMulLog (((d : ℝ) + 1) / N)) N]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := mem_range.1 hd
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    field_simp
    push_cast
    ring
  rw [hsplit, div_le_iff₀ hNr]
  -- per-cell trapezoid bound and telescoping
  have hcell : ∀ d ∈ range N, (negMulLog ((d : ℝ) / N) + negMulLog (((d : ℝ) + 1) / N))
      ≤ 2 * (N : ℝ) * (Phi (((d : ℝ) + 1) / N) - Phi ((d : ℝ) / N)) := by
    intro d _
    have h := cell_trap (((d : ℝ) + 1) / N) ((d : ℝ) / N) (by positivity)
      (by apply div_le_div_of_nonneg_right _ hNr.le; linarith)
    have e : ((d : ℝ) + 1) / N - (d : ℝ) / N = 1 / N := by field_simp; ring
    rw [e] at h
    have : (negMulLog (((d : ℝ) + 1) / N) + negMulLog ((d : ℝ) / N))
        ≤ 2 * (N : ℝ) * (Phi (((d : ℝ) + 1) / N) - Phi ((d : ℝ) / N)) := by
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * N)
      have e2 : 2 * (N : ℝ) * (1 / N * (negMulLog (((d : ℝ) + 1) / N) + negMulLog ((d : ℝ) / N)) / 2)
          = negMulLog (((d : ℝ) + 1) / N) + negMulLog ((d : ℝ) / N) := by field_simp
      linarith
    linarith
  have htel : ∑ d ∈ range N, (Phi (((d : ℝ) + 1) / N) - Phi ((d : ℝ) / N)) = 1 / 4 := by
    have := Finset.sum_range_sub (fun d : ℕ => Phi ((d : ℝ) / N)) N
    simp only [Nat.cast_add, Nat.cast_one] at this
    rw [this, div_self hNr.ne']
    simp [Phi]
  calc ∑ d ∈ range N, (negMulLog ((d : ℝ) / N) + negMulLog (((d : ℝ) + 1) / N))
      ≤ ∑ d ∈ range N, 2 * (N : ℝ) * (Phi (((d : ℝ) + 1) / N) - Phi ((d : ℝ) / N)) :=
        Finset.sum_le_sum hcell
    _ = 1 / 2 * N := by rw [← Finset.mul_sum, htel]; ring

/-! ### Positivity -/

lemma tau_pos (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) : 0 < tau b k := by
  unfold tau
  set N := b ^ k with hN
  have hN2 : 2 ≤ N := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpowk : (b : ℝ) ^ k = N := by rw [hN]; push_cast; ring
  rw [hpowk]
  apply div_pos _ hNr
  have hterm : 0 < binEntropy ((1 : ℕ) / (N : ℝ)) := by
    apply binEntropy_pos
    · simp; omega
    · rw [div_lt_one hNr]; exact_mod_cast (show 1 < N by omega)
  calc (0 : ℝ) < binEntropy ((1 : ℕ) / (N : ℝ)) := hterm
    _ ≤ ∑ d ∈ range N, binEntropy ((d : ℝ) / N) := by
      apply Finset.single_le_sum (f := fun d : ℕ => binEntropy ((d : ℝ) / N))
      · intro d hd
        have hd' : (d : ℝ) < N := by exact_mod_cast (mem_range.1 hd)
        apply binEntropy_nonneg (by positivity)
        rw [div_le_one hNr]; exact hd'.le
      · simp; omega

end CarryFlatModel
