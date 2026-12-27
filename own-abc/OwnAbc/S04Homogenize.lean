import Mathlib

/-!
# Step 4: weighted homogenization of the relations

Status: **ours** (Mathlib only). `homogenize emb tv d D ρ = Σ_a ρ_a · x̃^a · t^(D − wt_d a)`, the release's
`aevalIdentity_19` in our words. It is weighted homogeneous of weight `D` (weights `d` on `x̃`, `1` on `t`), and
`ρ(x · u^(−d)) = u^(−D) · ρ̃(x, u)` for a unit `u`.
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial Finset

variable {ι ι' : Type*} (emb : ι → ι') (tv : ι') (d : ι → ℕ) (D : ℕ)

/-- Weighted homogenization at weight `D`, homogenizing variable `tv`. -/
def homogenize (ρ : MvPolynomial ι ℤ) : MvPolynomial ι' ℤ :=
  ∑ a ∈ ρ.support, monomial (Finsupp.mapDomain emb a + Finsupp.single tv (D - Finsupp.weight d a)) (ρ.coeff a)

theorem aeval_homogenize {R : Type*} [CommRing R] (ρ : MvPolynomial ι ℤ) (y : ι' → R) :
    aeval y (homogenize emb tv d D ρ) =
      ∑ a ∈ ρ.support, (ρ.coeff a : R) * (a.prod fun l e => y (emb l) ^ e) * y tv ^ (D - Finsupp.weight d a) := by
  classical
  rw [homogenize, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), algebraMap_int_eq, eq_intCast, mul_assoc]

/-- `ρ(x · u^(−d)) = u^(−D) · ρ̃(x, u)`. -/
theorem aeval_scale_unit {R : Type*} [CommRing R] (ρ : MvPolynomial ι ℤ)
    (hD : ∀ a ∈ ρ.support, Finsupp.weight d a ≤ D) (y : ι' → R) (u : Rˣ) (hu : y tv = u) :
    aeval (fun l => y (emb l) * ((u⁻¹ : Rˣ) : R) ^ d l) ρ =
      ((u⁻¹ : Rˣ) : R) ^ D * aeval y (homogenize emb tv d D ρ) := by
  classical
  rw [aeval_homogenize, mul_sum]
  conv_lhs => rw [ρ.as_sum, map_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast, hu]
  have hw := hD a ha
  have key : (a.prod fun l e => (y (emb l) * ((u⁻¹ : Rˣ) : R) ^ d l) ^ e) =
      (a.prod fun l e => y (emb l) ^ e) * ((u⁻¹ : Rˣ) : R) ^ Finsupp.weight d a := by
    simp only [Finsupp.prod, mul_pow, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum,
      Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm (d _)]
  rw [key]
  have e : ((u⁻¹ : Rˣ) : R) ^ D * (u : R) ^ (D - Finsupp.weight d a) = ((u⁻¹ : Rˣ) : R) ^ Finsupp.weight d a := by
    rw [← Nat.sub_add_cancel hw, pow_add, Nat.add_sub_cancel, mul_comm, ← mul_assoc, ← mul_pow,
      Units.mul_inv, one_pow, one_mul]
  calc (ρ.coeff a : R) * ((a.prod fun l e => y (emb l) ^ e) * ((u⁻¹ : Rˣ) : R) ^ Finsupp.weight d a)
      = (ρ.coeff a : R) * ((a.prod fun l e => y (emb l) ^ e) *
          (((u⁻¹ : Rˣ) : R) ^ D * (u : R) ^ (D - Finsupp.weight d a))) := by rw [e]
    _ = _ := by ring

/-- The homogenization is weighted homogeneous of weight `D`. -/
theorem weight_homogenize (w : ι' → ℕ) (hwe : ∀ l, w (emb l) = d l) (hwt : w tv = 1) (ρ : MvPolynomial ι ℤ)
    (hD : ∀ a ∈ ρ.support, Finsupp.weight d a ≤ D) :
    ∀ b ∈ (homogenize emb tv d D ρ).support, Finsupp.weight w b = D := by
  classical
  intro b hb
  obtain ⟨a, ha, hb'⟩ := mem_biUnion.1 (support_sum hb)
  have hb'' := support_monomial_subset hb'
  rw [mem_singleton] at hb''
  subst hb''
  rw [map_add, show Finsupp.weight w (Finsupp.single tv (D - Finsupp.weight d a)) = D - Finsupp.weight d a by
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), hwt, smul_eq_mul, mul_one]]
  have : Finsupp.weight w (Finsupp.mapDomain emb a) = Finsupp.weight d a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun b => zero_smul ℕ (w b))
      (fun b m₁ m₂ => add_smul m₁ m₂ (w b))]
    simp only [hwe]
  rw [this]
  exact Nat.add_sub_cancel' (hD a ha)

end OwnAbc.Step4
