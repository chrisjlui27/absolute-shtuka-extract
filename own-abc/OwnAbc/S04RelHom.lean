import OwnAbc.S04Transfer
import OwnAbc.S04WittHom

/-!
# Step 4: digits of a weighted-homogeneous relation are homogeneous

Status: **ours** (Mathlib + release *definitions*). If `ρ` is weighted homogeneous of weight `D` for the weights `w`,
then digit `j` of `ρ` evaluated at the identity Witt point is homogeneous of weight `D · p^j` for the digit weights
`w(l) · p^i`. Proof: Teichmüller scaling `x_l ↦ [c]^(w l) x_l` multiplies `ρ(x)` by `[c]^D`, hence digit `j` by
`c^(D p^j)`; then `weight_eq_of_scale`.
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial WittVector Finset OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [hp : Fact p.Prime]

/-- A weighted-homogeneous polynomial scales by `[c]^D` under `x_l ↦ [c]^(w l) x_l`. -/
theorem aeval_teich_scale {ι' S : Type*} [CommRing S] (w : ι' → ℕ) (D : ℕ) (ρ : MvPolynomial ι' ℤ)
    (hρ : ∀ a ∈ ρ.support, Finsupp.weight w a = D) (c : S) (x : ι' → WittVector p S) :
    aeval (fun l => teichmuller p c ^ w l * x l) ρ = teichmuller p c ^ D * aeval x ρ := by
  conv_lhs => rw [ρ.as_sum]
  conv_rhs => rw [ρ.as_sum]
  rw [map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [aeval_monomial, aeval_monomial, ← hρ a ha]
  simp only [Finsupp.prod, mul_pow, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum, Finsupp.weight_apply,
    Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _)]
  ring

theorem map_aeval_int {S S' : Type*} [CommRing S] [CommRing S'] {ι' : Type*} (g : S →+* S')
    (x : ι' → WittVector p S) (ρ : MvPolynomial ι' ℤ) :
    WittVector.map g (aeval x ρ) = aeval (fun l => WittVector.map g (x l)) ρ :=
  comp_aeval_apply (f := x) (WittVector.map g).toIntAlgHom ρ

variable (K : Type) [Field K] {ι' : Type} (n : ℕ)

/-- **Digits of a homogeneous relation at the identity point are homogeneous.** -/
theorem relDigit_weight (w : ι' → ℕ) (D : ℕ) (ρ : MvPolynomial ι' ℤ)
    (hρ : ∀ a ∈ ρ.support, Finsupp.weight w a = D) (j : ℕ)
    {m : elimInr (fun _ : ι' => n) →₀ ℕ}
    (hm : m ∈ ((aeval (aevalIdentity p (fun _ : ι' => n) K) ρ).coeff j).support) :
    Finsupp.weight (dw (p := p) n w) m = D * p ^ j := by
  refine weight_eq_of_scale (R := K) (dw (p := p) n w) _ (D * p ^ j) ?_ hm
  set ψ : idealMvPowerSeries K (fun _ : ι' => n) →+* MvPolynomial (Option (elimInr (fun _ : ι' => n))) K :=
    ((aeval fun v => (X (some v) : MvPolynomial (Option (elimInr (fun _ : ι' => n))) K) *
      X none ^ dw (p := p) n w v :
      idealMvPowerSeries K (fun _ : ι' => n) →ₐ[K] MvPolynomial (Option (elimInr (fun _ : ι' => n))) K) :
      idealMvPowerSeries K (fun _ : ι' => n) →+* MvPolynomial (Option (elimInr (fun _ : ι' => n))) K)
  set c : MvPolynomial (Option (elimInr (fun _ : ι' => n))) K := X none
  set IdS : ι' → WittVector p (MvPolynomial (Option (elimInr (fun _ : ι' => n))) K) :=
    fun l => WittVector.map (rename some : idealMvPowerSeries K (fun _ : ι' => n) →ₐ[K]
      MvPolynomial (Option (elimInr (fun _ : ι' => n))) K).toRingHom
      (aevalIdentity p (fun _ : ι' => n) K l)
  have hmap : ∀ l, WittVector.map ψ (aevalIdentity p (fun _ : ι' => n) K l) = teichmuller p c ^ w l * IdS l := by
    intro l
    refine WittVector.ext fun i => ?_
    rw [WittVector.map_coeff, ← map_pow, coeff_teichmuller_mul, WittVector.map_coeff, aevalIdentity_coeff]
    split_ifs with h
    · rw [show ψ (X (⟨(l, i), h⟩ : elimInr (fun _ : ι' => n))) =
          X (some ⟨(l, i), h⟩) * X none ^ dw (p := p) n w ⟨(l, i), h⟩ from aeval_X (R := K) _ _,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [rename_X]
      simp only [dw, c, ← pow_mul]
      ring
    · simp
  show ψ _ = _
  rw [← WittVector.map_coeff, map_aeval_int, funext hmap, aeval_teich_scale w D ρ hρ, ← map_pow,
    coeff_teichmuller_mul, ← pow_mul]
  congr 1
  simp only [IdS, ← map_aeval_int, WittVector.map_coeff]
  rfl

end OwnAbc.Step4
