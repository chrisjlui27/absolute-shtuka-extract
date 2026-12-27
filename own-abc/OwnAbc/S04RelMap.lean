import OwnAbc.S04RelHom
import OwnAbc.S04Homogenize

/-!
# Step 4: `Φ` on the relation digits

Status: **ours** (Mathlib + release *definitions*). §4.3 of `step4-math.md`: digit `j < n` of `Φ(ρ(identity))` is
digit `j` of `t^(−D) · σ₁(ρ̃(identity'))`, where `ρ̃` is the homogenization, `σ₁` sets the first digit of `t` to `1`,
and `t^(−D)` is the finite inverse. Proof in the truncated Witt ring, where `1 + tail` is a unit.
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial WittVector Finset OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [hp : Fact p.Prime]

section Unit
variable {S : Type*} [CommRing S] [CharP S p] {T : WittVector p S} (hT : T.coeff 0 = 0) (n : ℕ)

/-- `1 + T` is a unit in Witt length `n`. -/
def unitT : (TruncatedWittVector p n S)ˣ :=
  Units.mkOfMulEqOne (truncate n (1 + T)) (truncate n (invPow T n 1)) (by
    rw [← map_mul, ← pow_one (1 + T)]; exact truncate_invPow hT n 1)

theorem truncate_invPow_eq (e : ℕ) :
    truncate n (invPow T n e) = (((unitT hT n)⁻¹ : (TruncatedWittVector p n S)ˣ) : TruncatedWittVector p n S) ^ e := by
  have h := truncate_invPow hT n e
  rw [map_mul, map_pow] at h
  have hu : (unitT hT n : TruncatedWittVector p n S) = truncate n (1 + T) := rfl
  calc truncate n (invPow T n e)
      = (((unitT hT n)⁻¹ : (TruncatedWittVector p n S)ˣ) : TruncatedWittVector p n S) ^ e *
          ((truncate n (1 + T)) ^ e * truncate n (invPow T n e)) := by
        rw [← mul_assoc, ← mul_pow, ← hu, Units.inv_mul, one_pow, one_mul]
    _ = _ := by rw [h, mul_one]

end Unit

theorem truncate_aeval_int {S : Type*} [CommRing S] {ι : Type*} (n : ℕ) (x : ι → WittVector p S)
    (ρ : MvPolynomial ι ℤ) :
    truncate n (aeval x ρ) = aeval (fun l => truncate n (x l)) ρ :=
  comp_aeval_apply (f := x) (truncate (p := p) (R := S) n).toIntAlgHom ρ

section Rel
open Classical
variable (K : Type) [Field K] [CharP K p] {ι ι' : Type} (n : ℕ) (hn : 0 < n) (emb : ι → ι') (tv : ι')
  (d : ι → ℕ) (D : ℕ)

/-- Set the first digit of `t` to `1`. -/
def σ1 : idealMvPowerSeries K (fun _ : ι' => n) →ₐ[K] idealMvPowerSeries K (fun _ : ι' => n) :=
  aeval fun v => if v = (⟨(tv, 0), hn⟩ : elimInr (fun _ : ι' => n)) then 1 else X v

theorem σ1_X_of_ne {v : elimInr (fun _ : ι' => n)} (h : v ≠ ⟨(tv, 0), hn⟩) : σ1 K n hn tv (X v) = X v := by
  rw [σ1, aeval_X, if_neg h]

theorem truncate_σ1_tv :
    truncate n (WittVector.map (σ1 K n hn tv : _ →+* _) (aevalIdentity p (fun _ : ι' => n) K tv)) =
      truncate n (1 + tail (p := p) K n tv) := by
  refine truncate_eq p n fun j hj => ?_
  rw [WittVector.map_coeff, aevalIdentity_coeff, dif_pos hj, WittVector.coeff_add_of_disjoint]
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [WittVector.one_coeff_zero, tail, WittVector.coeff_mk, dif_neg (fun h => lt_irrefl 0 h.1), add_zero]
      show σ1 K n hn tv (X ⟨(tv, 0), hj⟩) = 1
      rw [σ1]; erw [aeval_X]; exact if_pos rfl
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0, zero_add, tail, WittVector.coeff_mk,
        dif_pos ⟨hj0, hj⟩]
      exact σ1_X_of_ne K n hn tv (fun h => by
        have := congrArg (fun x : elimInr (fun _ : ι' => n) => x.1.2) h
        simp only at this; omega)
  · intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · right; simp [tail]
    · left; exact WittVector.one_coeff_eq_of_pos _ _ _ hi0

theorem map_σ1_of_ne {v : ι'} (hv : v ≠ tv) :
    WittVector.map (σ1 K n hn tv : _ →+* _) (aevalIdentity p (fun _ : ι' => n) K v) =
      aevalIdentity p (fun _ : ι' => n) K v := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, aevalIdentity_coeff]
  split_ifs with h
  · exact σ1_X_of_ne K n hn tv (fun h' => hv (congrArg (fun x : elimInr (fun _ : ι' => n) => x.1.1) h'))
  · exact map_zero _

theorem tail_coeff_zero : (tail (p := p) K n tv).coeff 0 = 0 := by
  simp [tail]

theorem truncate_map_Φ (l : ι) :
    truncate n (WittVector.map (Φ (p := p) K n emb tv d : _ →+* _) (aevalIdentity p (fun _ : ι => n) K l)) =
      truncate n (aevalIdentity p (fun _ : ι' => n) K (emb l) * invPow (tail (p := p) K n tv) n (d l)) := by
  refine truncate_eq p n fun j hj => ?_
  rw [WittVector.map_coeff, aevalIdentity_coeff, dif_pos hj]
  rw [RingHom.coe_coe, Φ, ev_def]
  erw [aeval_X]

/-- **`Φ` on the relation digits** (§4.3). -/
theorem Φ_rel (ρ : MvPolynomial ι ℤ) (hD : ∀ a ∈ ρ.support, Finsupp.weight d a ≤ D) (hemb : ∀ l, emb l ≠ tv)
    {j : ℕ} (hj : j < n) :
    Φ (p := p) K n emb tv d ((aeval (aevalIdentity p (fun _ : ι => n) K) ρ).coeff j) =
      (invPow (tail (p := p) K n tv) n D * WittVector.map (σ1 K n hn tv : _ →+* _)
        (aeval (aevalIdentity p (fun _ : ι' => n) K) (homogenize emb tv d D ρ))).coeff j := by
  have hT := tail_coeff_zero (p := p) K n tv
  rw [show Φ (p := p) K n emb tv d ((aeval (aevalIdentity p (fun _ : ι => n) K) ρ).coeff j) =
      (WittVector.map (Φ (p := p) K n emb tv d : _ →+* _) (aeval (aevalIdentity p (fun _ : ι => n) K) ρ)).coeff j
      from (WittVector.map_coeff _ _ _).symm]
  refine coeff_eq_of_truncate p ?_ hj
  rw [map_aeval_int, truncate_aeval_int, map_mul, truncate_invPow_eq hT n D, map_aeval_int, truncate_aeval_int]
  simp only [truncate_map_Φ, map_mul, truncate_invPow_eq hT n]
  set y : ι' → TruncatedWittVector p n (idealMvPowerSeries K (fun _ : ι' => n)) :=
    fun v => truncate n (WittVector.map (σ1 K n hn tv : _ →+* _) (aevalIdentity p (fun _ : ι' => n) K v)) with hy
  have hye : ∀ l, truncate n (aevalIdentity p (fun _ : ι' => n) K (emb l)) = y (emb l) := fun l => by
    simp only [hy, map_σ1_of_ne K n hn tv (hemb l)]
  have hyt : y tv = ((unitT hT n : (TruncatedWittVector p n _)ˣ) : TruncatedWittVector p n _) :=
    truncate_σ1_tv K n hn tv
  simp only [hye]
  exact aeval_scale_unit emb tv d D ρ hD y (unitT hT n) hyt

end Rel


end OwnAbc.Step4
