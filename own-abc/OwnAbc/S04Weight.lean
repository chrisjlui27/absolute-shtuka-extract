import OwnAbc.S04Transfer

/-!
# Step 4: the weight cost of `Φ`

Status: **ours** (Mathlib + release *definitions*). §4.6 of `step4-math.md`: digit `j` of `Φ(x_l)` has weight at most
`(d_l + n − 1)` in units `p^(j+1)/p^n`, because the finite inverse is a polynomial of degree `< n` in the tail, whose
digits have the weight of `t`. So a polynomial of weight `≤ γ` for the original weights `ω_l = w(emb l) + (n−1)w(t)`
maps to weight `≤ γ` for the extended weights `w`.
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor OwnAbc.Encoding
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] [CharP K p]
variable {ι ι' : Type} (n : ℕ) (emb : ι → ι') (tv : ι') (d : ι → ℕ)

/-- The filtration of extended polynomials by the weights `w`. -/
abbrev FilW (w : ι' → ℝ) := polyFil (elimInr (fun _ : ι' => n)) K (wW p (fun _ : ι' => n) w)

theorem tail_digitsIn (w : ι' → ℝ) :
    DigitsIn p (FilW (p := p) K n w) (w tv * ((p : ℝ) / (p : ℝ) ^ n)) (tail (p := p) K n tv) := by
  intro j
  simp only [tail, WittVector.coeff_mk]
  split_ifs with h
  · refine (FilW (p := p) K n w).mono (le_of_eq ?_) (X_mem_polyF (R := K) (wW p (fun _ : ι' => n) w) _)
    simp only [wW, natDegreeBound]; rw [pow_succ]; ring
  · exact zero_mem _

theorem invPow_digitsIn {B : Type} [CommRing B] [CharP B p] (Φ : Filtration B) {c : ℝ} (hc : 0 ≤ c)
    {T : WittVector p B} (hT : DigitsIn p Φ c T) (e : ℕ) :
    DigitsIn p Φ ((n - 1 : ℕ) * c) (invPow T n e) := by
  rw [invPow, Polynomial.aeval_eq_sum_range]
  refine sum_digitsIn Φ _ _ (by positivity) fun m _ => ?_
  rw [zsmul_eq_mul]
  by_cases hm : m < n
  · have h := mul_mem' Φ (le_refl (0 : ℝ)) (by positivity) (intCast_digitsIn Φ ((invPoly n e).coeff m))
      (pow_mem' Φ hc hT m)
    refine mono' Φ ?_ h
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_sub_one_of_lt hm) hc
  · rw [coeff_invPoly_eq_zero (not_lt.1 hm), Int.cast_zero, zero_mul]
    exact zero_mem' Φ _

theorem point_digitsIn (w : ι' → ℝ) (hw : ∀ v, 0 ≤ w v) (l : ι) :
    DigitsIn p (FilW (p := p) K n w) ((w (emb l) + (n - 1 : ℕ) * w tv) * ((p : ℝ) / (p : ℝ) ^ n))
      (aevalIdentity p (fun _ : ι' => n) K (emb l) * invPow (tail (p := p) K n tv) n (d l)) := by
  have hc : 0 ≤ w tv * ((p : ℝ) / (p : ℝ) ^ n) := mul_nonneg (hw tv) (by positivity)
  have h := mul_mem' (FilW (p := p) K n w) (mul_nonneg (hw (emb l)) (by positivity)) (by positivity)
    (aevalIdentity_digitsIn p (fun _ : ι' => n) K w (emb l))
    (invPow_digitsIn n (FilW (p := p) K n w) hc (tail_digitsIn K n tv w) (d l))
  refine mono' _ (le_of_eq ?_) h; ring

/-- **The weight cost of `Φ`.** -/
theorem Φ_mem (w : ι' → ℝ) (hw : ∀ v, 0 ≤ w v) {γ : ℝ} {P : idealMvPowerSeries K (fun _ : ι => n)}
    (hP : P ∈ polyF (wW p (fun _ : ι => n) (fun l => w (emb l) + (n - 1 : ℕ) * w tv)) γ) :
    Φ (p := p) K n emb tv d P ∈ polyF (wW p (fun _ : ι' => n) w) γ := by
  have := ev_mem K (FilW (p := p) K n w) (fun c => C_mem_polyF _ c)
    (fun l => w (emb l) + (n - 1 : ℕ) * w tv) 1 zero_le_one _
    (fun l => by rw [one_mul]; exact point_digitsIn K n emb tv d w hw l) hP
  rwa [one_mul] at this

end OwnAbc.Step4
