import OwnAbc.S04IdealH

/-!
# Step 4: the relation part of the null space under `H_E ∘ Φ`

Status: **ours** (Mathlib + release *definitions*). §4.3 of `step4-math.md`, assembled: for `x` in the original
relation submodule and a cofactor `Z` of bounded weight, `H_E(Φ(x) · Z)` lies in (homogenized relation monomials) ·
(re-homogenized cofactors).
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial WittVector Finset OwnAbc.WittTaylor OwnAbc.WittWeight OwnAbc.Encoding
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic (submoduleInProof_15)

variable {p : ℕ} [hp : Fact p.Prime]

section
variable (K : Type) [Field K] [CharP K p] {ι ι' κ : Type} (n : ℕ) (hn : 0 < n) (emb : ι → ι') (tv : ι')
  (d : ι → ℕ) (D : κ → ℕ) (ρ : κ → MvPolynomial ι ℤ) (w' : ι' → ℕ) (ω1 : ι' → ℝ)

/-- The original relations at the identity point. -/
def rOrig : κ → WittVector p (idealMvPowerSeries K (fun _ : ι => n)) :=
  fun i => aeval (aevalIdentity p (fun _ : ι => n) K) (ρ i)

/-- The homogenized relations at the identity point. -/
def rHom : κ → WittVector p (idealMvPowerSeries K (fun _ : ι' => n)) :=
  fun i => aeval (aevalIdentity p (fun _ : ι' => n) K) (homogenize emb tv d (D i) (ρ i))

/-- The two weights used for the generators. -/
abbrev wEc : elimInr (fun _ : ι' => n) → ℝ := wW p (fun _ : ι' => n) (fun l => (w' l : ℝ))

theorem Φ_digit_mem (hwt : w' tv = 1) (hω1 : ∀ l, 0 ≤ ω1 l) (hω1t : ω1 tv = 1)
    (hD : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight d a ≤ D i) (hemb : ∀ l, emb l ≠ tv) (i : κ) {j : ℕ}
    (hj : j < n) :
    Φ (p := p) K n emb tv d ((rOrig (p := p) K n ρ i).coeff j) ∈
      Gd (p := p) K n (rHom (p := p) K n emb tv d D ρ) (σ1 K n hn tv) (wEc (p := p) n w')
        (wW p (fun _ : ι' => n) ω1) ((n - 1 : ℕ) : ℝ) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  rw [rOrig, Φ_rel K n hn emb tv d (D i) (ρ i) (hD i) hemb hj]
  have hT := fun (w : ι' → ℝ) (hw : w tv = 1) (hw0 : 0 ≤ w tv) =>
    mono' (FilW (p := p) K n w) (le_of_eq (by rw [hw, one_mul]))
      (invPow_digitsIn n (FilW (p := p) K n w) (mul_nonneg hw0 (by positivity))
        (tail_digitsIn K n tv w) (D i))
  exact Gd_mulDigit K n _ _ _ _ _ _ (hT _ (by simp [hwt]) (by positivity)) (hT ω1 hω1t (hω1 tv)) i hj

theorem Φ_monomial_mem (hwt : w' tv = 1) (hω1 : ∀ l, 0 ≤ ω1 l) (hω1t : ω1 tv = 1)
    (hD : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight d a ≤ D i) (hemb : ∀ l, emb l ≠ tv)
    (m : elimInr (fun _ : κ => n) →₀ ℕ) (c : K) :
    Φ (p := p) K n emb tv d (ev K (fun _ : κ => n) (rOrig (p := p) K n ρ) (monomial m c)) ∈
      Gd (p := p) K n (rHom (p := p) K n emb tv d D ρ) (σ1 K n hn tv) (wEc (p := p) n w')
        (wW p (fun _ : ι' => n) ω1) ((n - 1 : ℕ) : ℝ) (relWt (p := p) n m) := by
  rw [ev_def, aeval_monomial, map_mul, AlgHom.commutes, ← Algebra.smul_def, Finsupp.prod, map_prod]
  refine Submodule.smul_mem _ c ?_
  have h := Gd_prod K n (rHom (p := p) K n emb tv d D ρ) (σ1 K n hn tv) (wEc (p := p) n w')
    (wW p (fun _ : ι' => n) ω1) ((n - 1 : ℕ) : ℝ) m.support
    (fun v : elimInr (fun _ : κ => n) =>
      Φ (p := p) K n emb tv d ((rOrig (p := p) K n ρ v.1.1).coeff v.1.2 ^ m v))
    (fun v => (m v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n))
    (fun v _ => by
      rw [map_pow]
      exact Gd_pow K n _ _ _ _ _ (Φ_digit_mem K n hn emb tv d D ρ w' ω1 hwt hω1 hω1t hD hemb v.1.1 v.2) _)
  convert h using 2
  rw [relWt, wt, Finsupp.sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [wW, natDegreeBound_eq]
  rw [pow_succ]; ring

theorem rHom_hom (hwe : ∀ l, w' (emb l) = d l) (hwt : w' tv = 1)
    (hD : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight d a ≤ D i) (i : κ) (j : ℕ) :
    IsWeightedHomogeneous (dw (p := p) n w') ((rHom (p := p) K n emb tv d D ρ i).coeff j) (D i * p ^ j) :=
  fun m hm => relDigit_weight K n w' (D i) _ (weight_homogenize emb tv d (D i) w' hwe hwt (ρ i) (hD i)) j
    (mem_support_iff.2 hm)

/-- **The relation part under `H_E ∘ Φ`.** -/
theorem H_ideal (k Dmax : ℕ) (hwe : ∀ l, w' (emb l) = d l) (hwt : w' tv = 1) (hω1 : ∀ l, 0 ≤ ω1 l)
    (hω1t : ω1 tv = 1) (hD : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight d a ≤ D i) (hDmax : ∀ i, D i ≤ Dmax)
    (hemb : ∀ l, emb l ≠ tv) {b b1 : ℝ} {E : ℕ} (S' Wt : Submodule K (idealMvPowerSeries K (fun _ : ι' => n)))
    (hS : ∀ w : ℝ, 1 ≤ w → w ≤ k → ∀ G ∈ RM (p := p) K n (rHom (p := p) K n emb tv d D ρ) w, G ∈ S')
    (hWt : ∀ N ≤ E, ∀ X, X ∈ polyF (wEc (p := p) n w') (N * ((p : ℝ) / (p : ℝ) ^ n)) →
      X ∈ polyF (wW p (fun _ : ι' => n) ω1) ((n - 1 : ℕ) * (k : ℝ) + b1) →
      H (dw (p := p) n w') (t0 n hn tv) N X ∈ Wt)
    (hb : 0 ≤ b) (hbound : (n - 1 : ℕ) * (k : ℝ) + b + Dmax * k ≤ E * ((p : ℝ) / (p : ℝ) ^ n))
    {x : idealMvPowerSeries K (fun _ : ι => n)}
    (hx : x ∈ submoduleInProof_15 p K n k (rOrig (p := p) K n ρ))
    {Z : idealMvPowerSeries K (fun _ : ι' => n)}
    (hZ : Z ∈ polyF (wEc (p := p) n w') b) (hZ1 : Z ∈ polyF (wW p (fun _ : ι' => n) ω1) b1) :
    H (dw (p := p) n w') (t0 n hn tv) E (Φ (p := p) K n emb tv d x * Z) ∈ S' * Wt := by
  obtain ⟨C, ⟨hC1, hC2⟩, rfl⟩ := hx
  have hC : ∀ m ∈ C.support, 1 ≤ relWt (p := p) n m ∧ relWt (p := p) n m ≤ k := fun m hm =>
    ⟨by have := (mem_restrictSupport_iff (R := K)).1 hC1 (Finset.mem_coe.2 hm)
        rw [Set.mem_setOf_eq, asIdealEqP_eq] at this; exact this,
     by have := (mem_restrictSupport_iff (R := K)).1 hC2 (Finset.mem_coe.2 hm)
        rw [Set.mem_setOf_eq, asIdealEqP_eq] at this; exact this⟩
  show H _ _ E (Φ (p := p) K n emb tv d (ev K (fun _ : κ => n) (rOrig (p := p) K n ρ) C) * Z) ∈ S' * Wt
  rw [C.as_sum, map_sum, map_sum, sum_mul, H_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  obtain ⟨h1, h2⟩ := hC m hm
  have hpos : (0 : ℝ) < (p : ℝ) / (p : ℝ) ^ n := by have := hp.out.pos; positivity
  have ha : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hDm : (0 : ℝ) ≤ Dmax := Nat.cast_nonneg _
  refine H_Gd K n hn tv w' (rHom (p := p) K n emb tv d D ρ) D Dmax hwt (rHom_hom K n emb tv d D ρ w' hwe hwt hD)
    hDmax (wW p (fun _ : ι' => n) ω1) S' Wt (hS _ h1 h2) (fun N hN X hX hX1 => hWt N hN X hX ?_) ?_ ?_
    (Φ_monomial_mem K n hn emb tv d D ρ w' ω1 hwt hω1 hω1t hD hemb m _) hZ hZ1
  · exact (polyFil _ K _).mono (by nlinarith) hX1
  · nlinarith
  · nlinarith

end

end OwnAbc.Step4
