import OwnAbc.S04IdealPhi

/-!
# Step 4: the factor rule under `H_E ∘ Φ`

Status: **ours** (Mathlib + release *definitions*). §4.4 of `step4-math.md`. `grpOver` reads only first digits, so
`grpOver(u) = (digit 0 of u(identity))^(p^(n−1))` in characteristic `p`. Under `Φ` this becomes `σ₁` of the same
expression for the homogenization `ũ`, which is homogeneous. The gadget relation `ũ − X₀X₁` then splits
`grpOver(ũ)^g = grpOver(X₀)^g · grpOver(X₁)^g + R · Q` with `R` the `p^(n−1)`-th power of the gadget relation's first
digit.
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial WittVector Finset OwnAbc.WittTaylor OwnAbc.WittWeight OwnAbc.Encoding
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [hp : Fact p.Prime]

/-- Frobenius commutes with evaluating an integer polynomial. -/
theorem frob_aeval {R : Type*} [CommRing R] [CharP R p] {σ : Type*} (f : σ → R) (P : MvPolynomial σ ℤ) (m : ℕ) :
    (aeval f P) ^ (p ^ m) = aeval (fun l => f l ^ p ^ m) P := by
  have h : ((iterateFrobenius R p m).comp (aeval f : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom) =
      (aeval (fun l => f l ^ p ^ m) : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom :=
    ringHom_ext (fun r => by simp) (fun i => by simp [iterateFrobenius_def])
  have := congrArg (fun g : MvPolynomial σ ℤ →+* R => g P) h
  rw [← iterateFrobenius_def]; exact this

theorem coeff_zero_aeval {S : Type*} [CommRing S] {σ : Type*} (x : σ → WittVector p S) (P : MvPolynomial σ ℤ) :
    (aeval x P).coeff 0 = aeval (fun l => (x l).coeff 0) P := by
  exact comp_aeval_apply (f := x) (WittVector.constantCoeff (p := p) (R := S)).toIntAlgHom P

section
variable (K : Type) [Field K] [CharP K p] {ι' : Type} [Fintype ι'] [DecidableEq ι'] (n : ℕ)

/-- `grpOver` unfolded (by `rfl`, so that no release equation lemma is used). -/
theorem grpOver_def : grpOver p (fun _ : ι' => n) K =
    aeval fun l => (aevalIdentity p (fun _ : ι' => n) K l).coeff 0 ^ p ^ ((fun _ : ι' => n) l - 1) := rfl

/-- **`grpOver` of an integer polynomial is a Frobenius power of a first digit.** -/
theorem grpOver_int (P : MvPolynomial ι' ℤ) :
    grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) P) =
      ((aeval (aevalIdentity p (fun _ : ι' => n) K) P).coeff 0) ^ (p ^ (n - 1)) := by
  rw [grpOver_def, ← algebraMap_int_eq, aeval_map_algebraMap, coeff_zero_aeval, frob_aeval]; rfl

end

theorem invPow_coeff_zero {S : Type*} [CommRing S] [CharP S p] {T : WittVector p S} (hT : T.coeff 0 = 0)
    {n : ℕ} (hn : 0 < n) (e : ℕ) : (invPow T n e).coeff 0 = 1 := by
  have h := coeff_invPow (p := p) hT n e hn
  have h1 : ((1 + T) ^ e * invPow T n e).coeff 0 = ((1 + T).coeff 0) ^ e * (invPow T n e).coeff 0 := by
    rw [← WittVector.constantCoeff_apply, map_mul, map_pow]; rfl
  rw [h1, WittVector.add_coeff_zero, hT, WittVector.one_coeff_zero, add_zero, one_pow, one_mul] at h
  exact h

section
variable (K : Type) [Field K] [CharP K p] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  (n : ℕ) (hn : 0 < n) (emb : ι → ι') (tv : ι') (d : ι → ℕ)

/-- **`Φ` on a factor rule.** -/
theorem Φ_grpOver (u : MvPolynomial ι ℤ) (Du : ℕ) (hD : ∀ a ∈ u.support, Finsupp.weight d a ≤ Du)
    (hemb : ∀ l, emb l ≠ tv) :
    Φ (p := p) K n emb tv d (grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) u)) =
      σ1 K n hn tv (grpOver p (fun _ : ι' => n) K
        (MvPolynomial.map (Int.castRingHom K) (homogenize emb tv d Du u))) := by
  rw [grpOver_int, grpOver_int, map_pow, map_pow, Φ_rel K n hn emb tv d Du u hD hemb hn,
    WittVector.mul_coeff_zero, invPow_coeff_zero (tail_coeff_zero K n tv) hn, one_mul, WittVector.map_coeff]
  rfl

theorem grpOver_hom (w' : ι' → ℕ) (hwe : ∀ l, w' (emb l) = d l) (hwt : w' tv = 1) (u : MvPolynomial ι ℤ) (Du : ℕ)
    (hD : ∀ a ∈ u.support, Finsupp.weight d a ≤ Du) :
    IsWeightedHomogeneous (dw (p := p) n w')
      (grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (homogenize emb tv d Du u)))
      (Du * p ^ (n - 1)) := by
  rw [grpOver_int]
  have h : IsWeightedHomogeneous (dw (p := p) n w')
      ((aeval (aevalIdentity p (fun _ : ι' => n) K) (homogenize emb tv d Du u)).coeff 0) (Du * p ^ 0) :=
    fun m hm => relDigit_weight K n w' Du _ (weight_homogenize emb tv d Du w' hwe hwt u hD) 0
      (mem_support_iff.2 hm)
  convert h.pow (p ^ (n - 1)) using 1
  rw [smul_eq_mul, pow_zero, mul_one, mul_comm]

/-- **The factor rule under `H_E ∘ Φ`**, as an identity. -/
theorem H_factor (w' : ι' → ℕ) (hwe : ∀ l, w' (emb l) = d l) (hwt : w' tv = 1) (u : MvPolynomial ι ℤ) (Du : ℕ)
    (hD : ∀ a ∈ u.support, Finsupp.weight d a ≤ Du) (hemb : ∀ l, emb l ≠ tv) (x0 x1 : ι') (g : ℕ) {E : ℕ}
    (hWE : g * (Du * p ^ (n - 1)) ≤ E) (Y : idealMvPowerSeries K (fun _ : ι' => n))
    (hY : ∀ a ∈ Y.support, Finsupp.weight (dw (p := p) n w') a ≤ E - g * (Du * p ^ (n - 1))) :
    let gr := fun P : MvPolynomial ι' ℤ => grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) P)
    let A := gr (X x0) * gr (X x1)
    let R := gr (homogenize emb tv d Du u - X x0 * X x1)
    H (dw (p := p) n w') (t0 n hn tv) E
        (Φ (p := p) K n emb tv d (grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) u)) ^ g * Y) =
      gr (X x0) ^ g * (gr (X x1) ^ g * H (dw (p := p) n w') (t0 n hn tv) (E - g * (Du * p ^ (n - 1))) Y) +
        R * ((∑ i ∈ range g, (R + A) ^ i * A ^ (g - 1 - i)) *
          H (dw (p := p) n w') (t0 n hn tv) (E - g * (Du * p ^ (n - 1))) Y) := by
  intro gr A R
  rw [Φ_grpOver K n hn emb tv d u Du hD hemb, ← map_pow, σ1_eq_one]
  have hG := (grpOver_hom K n emb tv d w' hwe hwt u Du hD).pow g
  rw [smul_eq_mul] at hG
  rw [H_one_mul _ _ (by simp [dw, hwt, t0]) hWE _ Y (fun a ha => hG (mem_support_iff.1 ha)) hY]
  have hsplit : gr (homogenize emb tv d Du u) = R + A := by
    simp only [gr, R, A, ← map_mul, ← map_add]; congr 2; ring
  rw [show grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (homogenize emb tv d Du u)) =
    gr (homogenize emb tv d Du u) from rfl, hsplit, ← geom_sum₂_mul_add R A g]
  simp only [A]; ring

end

end OwnAbc.Step4
