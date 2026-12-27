import OwnAbc.S04Ideal

/-!
# Step 4: re-homogenizing the substituted relation part

Status: **ours** (Mathlib + release *definitions*). §4.3 of `step4-math.md`, item 3. For a generator `Y · σ₁(G)`
with `G` a monomial in homogenized relation digits (homogeneous of weight `W`), `H_E(Y σ₁(G) Z) = G · H_{E−W}(Y Z)`.
So `H_E` of (relation part) · Z lands in (extended relation part) · (re-homogenized cofactors).
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial WittVector Finset OwnAbc.WittTaylor OwnAbc.WittWeight OwnAbc.Encoding
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [hp : Fact p.Prime]

theorem monomial_mem_polyF {σ R : Type*} [CommRing R] (w : σ → ℝ) (s : σ →₀ ℕ) (c : R) :
    monomial s c ∈ polyF w (wt w s) := by
  classical
  refine (mem_polyF _ _ _).2 fun s' hs' => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hs')]

theorem H_smul {σ K : Type*} [Field K] (wt : σ → ℕ) (v₀ : σ) (N : ℕ) (c : K) (F : MvPolynomial σ K) :
    H wt v₀ N (c • F) = c • H wt v₀ N F := by
  classical
  rw [H_eq_sum_of_subset wt v₀ N (c • F) (S := F.support) (support_smul), H, smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [coeff_smul, smul_monomial]

section Ext
variable (K : Type) [Field K] {ι' : Type} (n : ℕ) (hn : 0 < n) (tv : ι') (w' : ι' → ℕ)

/-- The homogenizing variable: digit `0` of `t`. -/
def t0 : elimInr (fun _ : ι' => n) := ⟨(tv, 0), hn⟩

theorem wt_wW_cast (a : elimInr (fun _ : ι' => n) →₀ ℕ) :
    wt (wW p (fun _ : ι' => n) (fun l => (w' l : ℝ))) a =
      (Finsupp.weight (dw (p := p) n w') a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [wt, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [wW, natDegreeBound_eq, dw, smul_eq_mul]
  push_cast; ring

theorem dw_le_of_mem {N : ℕ} {X : idealMvPowerSeries K (fun _ : ι' => n)}
    (hX : X ∈ polyF (wW p (fun _ : ι' => n) (fun l => (w' l : ℝ))) (N * ((p : ℝ) / (p : ℝ) ^ n))) :
    ∀ a ∈ X.support, Finsupp.weight (dw (p := p) n w') a ≤ N := by
  intro a ha
  have h := (mem_polyF _ _ _).1 hX a ha
  rw [wt_wW_cast] at h
  have hpos : (0 : ℝ) < (p : ℝ) / (p : ℝ) ^ n := by
    have := hp.out.pos; positivity
  exact_mod_cast le_of_mul_le_mul_right h hpos

/-- **Weight bound after re-homogenization.** -/
theorem H_mem (ω : ι' → ℝ) (hω : ∀ l, 0 ≤ ω l) {β : ℝ} (N : ℕ) {X : idealMvPowerSeries K (fun _ : ι' => n)}
    (hX : X ∈ polyF (wW p (fun _ : ι' => n) ω) β) :
    H (dw (p := p) n w') (⟨(tv, 0), hn⟩ : elimInr (fun _ : ι' => n)) N X ∈
      polyF (wW p (fun _ : ι' => n) ω) (β + N * (ω tv * ((p : ℝ) / (p : ℝ) ^ n))) := by
  refine AddSubgroup.sum_mem _ fun a ha => ?_
  refine (polyFil _ K _).mono ?_ (monomial_mem_polyF _ _ _)
  rw [wt_add]; erw [wt_single]
  have h1 := (mem_polyF _ _ _).1 hX a ha
  have h2 : wW p (fun _ : ι' => n) ω (⟨(tv, 0), hn⟩ : elimInr (fun _ : ι' => n)) =
      ω tv * ((p : ℝ) / (p : ℝ) ^ n) := by
    simp only [wW]; congr 1; erw [natDegreeBound_eq]; simp
  erw [h2]
  have h3 : ((N - Finsupp.weight (dw (p := p) n w') a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h4 : 0 ≤ ω tv * ((p : ℝ) / (p : ℝ) ^ n) := mul_nonneg (hω tv) (by positivity)
  nlinarith

section Gen
open Classical

theorem σ1_eq_one [DecidableEq (elimInr (fun _ : ι' => n))] : σ1 K n hn tv = one (K := K) (t0 n hn tv) :=
  congrArg aeval (_root_.funext fun v => by split_ifs <;> first | rfl | (exfalso; tauto))

variable {κ : Type} (rt : κ → WittVector p (idealMvPowerSeries K (fun _ : ι' => n))) (Dk : κ → ℕ) (Dmax : ℕ)

/-- Every relation monomial is homogeneous, of weight at most `Dmax` times its relation weight. -/
theorem RM_hom (hrt : ∀ i j, IsWeightedHomogeneous (dw (p := p) n w') ((rt i).coeff j) (Dk i * p ^ j))
    (hD : ∀ i, Dk i ≤ Dmax) {w : ℝ} {G : idealMvPowerSeries K (fun _ : ι' => n)}
    (hG : G ∈ RM (p := p) K n rt w) :
    ∃ W : ℕ, IsWeightedHomogeneous (dw (p := p) n w') G W ∧ (W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) ≤ Dmax * w := by
  obtain ⟨M, c, hM, rfl⟩ := hG
  refine ⟨∑ v ∈ M.support, M v * (Dk v.1.1 * p ^ v.1.2), ?_, ?_⟩
  · rw [ev_def, aeval_monomial, Finsupp.prod, algebraMap_eq]
    refine IsWeightedHomogeneous.C_mul ?_ _
    refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
    have := (hrt v.1.1 v.1.2).pow (M v)
    rwa [smul_eq_mul] at this
  · push_cast
    rw [sum_mul, ← hM, relWt, wt, Finsupp.sum, mul_sum]
    refine sum_le_sum fun v _ => ?_
    simp only [wW, natDegreeBound_eq]
    have h1 : (Dk v.1.1 : ℝ) ≤ Dmax := by exact_mod_cast hD _
    have h2 : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n * (p : ℝ) ^ v.1.2 := by positivity
    nlinarith [mul_nonneg (Nat.cast_nonneg (M v) : (0 : ℝ) ≤ M v) h2]

/-- **`H_E` of (relation-part generator span) · `Z`** lies in (relation monomials) · (re-homogenized cofactors). -/
theorem H_Gd (hwt : w' tv = 1)
    (hrt : ∀ i j, IsWeightedHomogeneous (dw (p := p) n w') ((rt i).coeff j) (Dk i * p ^ j))
    (hD : ∀ i, Dk i ≤ Dmax) (wE1 : elimInr (fun _ : ι' => n) → ℝ) {w a b b1 : ℝ} {E : ℕ}
    (S' Wt : Submodule K (idealMvPowerSeries K (fun _ : ι' => n)))
    (hS : ∀ G ∈ RM (p := p) K n rt w, G ∈ S')
    (hWt : ∀ N ≤ E, ∀ X, X ∈ polyF (wW p (fun _ : ι' => n) (fun l => (w' l : ℝ))) (N * ((p : ℝ) / (p : ℝ) ^ n)) →
      X ∈ polyF wE1 (a * w + b1) → H (dw (p := p) n w') (t0 n hn tv) N X ∈ Wt)
    (h0 : 0 ≤ a * w + b) (hbound : a * w + b + Dmax * w ≤ E * ((p : ℝ) / (p : ℝ) ^ n))
    {F : idealMvPowerSeries K (fun _ : ι' => n)}
    (hF : F ∈ Gd (p := p) K n rt (σ1 K n hn tv) (wW p (fun _ : ι' => n) (fun l => (w' l : ℝ))) wE1 a w)
    {Z : idealMvPowerSeries K (fun _ : ι' => n)}
    (hZ : Z ∈ polyF (wW p (fun _ : ι' => n) (fun l => (w' l : ℝ))) b) (hZ1 : Z ∈ polyF wE1 b1) :
    H (dw (p := p) n w') (t0 n hn tv) E (F * Z) ∈ S' * Wt := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, G, hY, hY1, hG, rfl⟩ := hx
    obtain ⟨W, hW, hWle⟩ := RM_hom K n w' rt Dk Dmax hrt hD hG
    have hpos : (0 : ℝ) < (p : ℝ) / (p : ℝ) ^ n := by have := hp.out.pos; positivity
    have hWE : W ≤ E := by
      have : (W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) ≤ E * ((p : ℝ) / (p : ℝ) ^ n) := by linarith
      exact_mod_cast le_of_mul_le_mul_right this hpos
    have hYZ : Y * Z ∈ polyF (wW p (fun _ : ι' => n) (fun l => (w' l : ℝ)))
        (((E - W : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
      refine (polyFil _ K _).mono ?_ ((polyFil _ K _).mul_mem hY hZ)
      rw [Nat.cast_sub hWE]; nlinarith
    have hYZ1 : Y * Z ∈ polyF wE1 (a * w + b1) := (polyFil _ K _).mul_mem hY1 hZ1
    rw [show Y * (σ1 K n hn tv) G * Z = one (K := K) (t0 n hn tv) G * (Y * Z) by
      rw [σ1_eq_one]; ring]
    rw [H_one_mul _ _ (by simp [dw, hwt, t0]) hWE G (Y * Z)
      (fun a ha => hW (mem_support_iff.1 ha)) (dw_le_of_mem K n w' hYZ)]
    exact Submodule.mul_mem_mul (hS G hG) (hWt _ (Nat.sub_le _ _) _ hYZ hYZ1)
  | zero => rw [zero_mul, H_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul, H_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc, H_smul]; exact Submodule.smul_mem _ c hx

end Gen
end Ext

end OwnAbc.Step4
