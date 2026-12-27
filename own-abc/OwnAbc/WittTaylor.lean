import OwnAbc.WittWeight
import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport

/-!
# Witt coordinates: weights, truncation, Taylor expansion

Status: **ours** (Mathlib + the release's *definitions* of Witt coordinates). The release writes a polynomial in
Witt coordinates as an element of `K[x_{l,i} : i < dep l]` (`idealMvPowerSeries`), gives the digit `x_{l,i}` the
weight `ω_l · p^(i+1) / p^(dep l)` (`asIdealEqP`), and expands along Witt addition: `D_I P` is the coefficient of
`y^I` in `P(x + y)` (`isRelPrimeBind`, `D`).

Here:
* `submoduleDep` is our weight filtration `polyF` (`mem_submoduleDep_iff`);
* the identity Witt point has digits at levels `c · p^i` with `c = ω_l · p / p^(dep l)` (`aevalIdentity_digitsIn`);
* digits below `n` of a ring expression only see digits below `n` (`truncate`);
* **Taylor**: `P(x + y) = Σ_I (D_I P)(x) · y^I` for Witt points `x, y` (`ev_add_eq_sum`);
* **weights of Taylor coefficients**: `D_I P` has weight `≤ γ − wt I` when `P` has weight `≤ γ` (`D_mem`).
-/

noncomputable section

namespace OwnAbc.WittTaylor
open MvPolynomial OwnAbc.WittWeight
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable (p : ℕ) [hp : Fact p.Prime] {ι : Type} (dep : ι → ℕ)

/-- The weight of the digit variable `x_{l,i}`. -/
def wW (ω : ι → ℝ) : elimInr dep → ℝ := fun v => ω v.1.1 * natDegreeBound p v

theorem asIdealEqP_eq (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) : asIdealEqP p ω a = wt (wW p dep ω) a := by
  unfold asIdealEqP wt wW
  rw [Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v _ => by rw [nsmul_eq_mul]

theorem mem_submoduleDep_iff (K : Type) [CommRing K] (ω : ι → ℝ) (γ : ℝ) (P : idealMvPowerSeries K dep) :
    P ∈ submoduleDep p dep K ω γ ↔ P ∈ polyF (wW p dep ω) γ := by
  rw [mem_polyF]
  simp only [submoduleDep, mem_restrictSupport_iff, Set.subset_def, Finset.mem_coe, Set.mem_setOf_eq,
    asIdealEqP_eq]

theorem natDegreeBound_eq (v : elimInr dep) :
    natDegreeBound p v = (p : ℝ) / (p : ℝ) ^ dep v.1.1 * (p : ℝ) ^ v.1.2 := by
  unfold natDegreeBound; rw [pow_succ]; ring

theorem natDegreeBound_nonneg (v : elimInr dep) : 0 ≤ natDegreeBound p v := by
  unfold natDegreeBound; positivity

/-- The digits of the identity Witt point (stated by `rfl`, so that no release equation lemma is used). -/
theorem aevalIdentity_coeff (K : Type) [CommRing K] (l : ι) (j : ℕ) :
    (aevalIdentity p dep K l).coeff j =
      (if h : j < dep l then X (⟨(l, j), h⟩ : elimInr dep) else 0 : idealMvPowerSeries K dep) := by
  rfl

/-- `ev` unfolded (stated by `rfl`, so that no release equation lemma is used). -/
theorem ev_def (K : Type) [CommRing K] {S : Type} [CommRing S] [Algebra K S] (z : Pt p ι S) :
    ev K dep z = aeval fun v : elimInr dep => (z v.1.1).coeff v.1.2 := rfl

/-- `submoduleDep_3` unfolded (by `rfl`). -/
theorem submoduleDep_3_def (K : Type) [CommRing K] (ω : ι → ℝ) (γ : ℝ) :
    submoduleDep_3 p dep K ω γ = restrictSupport K {a | γ ≤ asIdealEqP p ω a} := rfl

/-- The digits of the identity Witt point. -/
theorem aevalIdentity_digitsIn (K : Type) [CommRing K] (ω : ι → ℝ) (l : ι) :
    DigitsIn p (polyFil (elimInr dep) K (wW p dep ω)) (ω l * ((p : ℝ) / (p : ℝ) ^ dep l))
      (aevalIdentity p dep K l) := by
  intro i
  rw [aevalIdentity_coeff]
  split_ifs with h
  · refine (polyFil _ K _).mono (le_of_eq ?_) (X_mem_polyF (R := K) (wW p dep ω) ⟨(l, i), h⟩)
    simp only [wW, natDegreeBound]; rw [pow_succ]; ring
  · exact zero_mem _

/-! ## Truncation -/

theorem truncate_eq {R : Type*} [CommRing R] (n : ℕ) {x x' : WittVector p R}
    (h : ∀ j < n, x.coeff j = x'.coeff j) : WittVector.truncate n x = WittVector.truncate n x' :=
  TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.2

theorem coeff_eq_of_truncate {R : Type*} [CommRing R] {n : ℕ} {x x' : WittVector p R}
    (h : WittVector.truncate n x = WittVector.truncate n x') {i : ℕ} (hi : i < n) : x.coeff i = x'.coeff i := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨i, hi⟩ t) h
  simpa [WittVector.coeff_truncate] using this

/-- The truncation of a Witt vector to its first `n` digits, as a Witt vector. -/
def trunc {R : Type*} [CommRing R] (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => if i < n then x.coeff i else 0

theorem truncate_trunc {R : Type*} [CommRing R] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (trunc p n x) = WittVector.truncate n x :=
  truncate_eq p n fun j hj => by simp [trunc, hj]

/-! ## The Taylor filtration -/

section Taylor
variable {σ A : Type*} [CommRing A] (w : σ → ℝ)

/-- On `A[y]` with `A` a polynomial ring: the coefficient of `y^I` has weight `≤ γ − wt I`. -/
def taylorF {τ : Type*} (wA : τ → ℝ) (γ : ℝ) : AddSubgroup (MvPolynomial σ (MvPolynomial τ A)) where
  carrier := {Q | ∀ I, Q.coeff I ∈ polyF (R := A) wA (γ - wt w I)}
  zero_mem' := fun I => by simp
  add_mem' := fun ha hb I => by simpa using add_mem (ha I) (hb I)
  neg_mem' := fun ha I => by simpa using neg_mem (ha I)

theorem mem_taylorF {τ : Type*} (wA : τ → ℝ) (γ : ℝ) (Q : MvPolynomial σ (MvPolynomial τ A)) :
    Q ∈ taylorF (A := A) w wA γ ↔ ∀ I, Q.coeff I ∈ polyF (R := A) wA (γ - wt w I) := Iff.rfl

def taylorFil {τ : Type*} (wA : τ → ℝ) : Filtration (MvPolynomial σ (MvPolynomial τ A)) where
  F := taylorF w wA
  mono h Q hQ I := (polyFil _ A wA).mono (by linarith) (hQ I)
  mul_mem {a b Q R} hQ hR I := by
    classical
    rw [mem_taylorF] at hQ hR
    rw [coeff_mul]
    refine (polyFil _ A wA).sum_mem _ _ _ fun x hx => ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have := (polyFil _ A wA).mul_mem (hQ x.1) (hR x.2)
    refine (polyFil _ A wA).mono (le_of_eq ?_) this
    rw [← hx', wt_add]; ring
  one_mem I := by
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h; rw [wt_zero, sub_zero]; exact (polyFil _ A wA).one_mem
    · exact zero_mem _

theorem C_mem_taylorF {τ : Type*} (wA : τ → ℝ) {γ : ℝ} {q : MvPolynomial τ A} (hq : q ∈ polyF wA γ) :
    (C q : MvPolynomial σ (MvPolynomial τ A)) ∈ taylorF w wA γ := fun I => by
  classical
  rw [coeff_C]; split_ifs with h
  · subst h; rwa [wt_zero, sub_zero]
  · exact zero_mem _

theorem X_mem_taylorF {τ : Type*} (wA : τ → ℝ) (v : σ) :
    (X v : MvPolynomial σ (MvPolynomial τ A)) ∈ taylorF w wA (w v) := fun I => by
  classical
  rw [coeff_X']; split_ifs with h
  · subst h
    have h0 : w v - wt w (Finsupp.single v 1) = 0 := by rw [wt_single]; simp
    rw [h0]; exact (polyFil _ A wA).one_mem
  · exact zero_mem _

end Taylor

section Expansion
variable (K : Type) [Field K]

theorem D_apply (I : ProjectiveVarietiesCondition dep) (P : idealMvPowerSeries K dep) :
    D p K I P = (isRelPrimeBind p dep K P).coeff I := rfl

/-- **Weights of Taylor coefficients.** -/
theorem D_mem (ω : ι → ℝ) (hω : ∀ l, 0 ≤ ω l) (γ : ℝ) (P : idealMvPowerSeries K dep)
    (hP : P ∈ polyF (wW p dep ω) γ) (I : ProjectiveVarietiesCondition dep) :
    D p K I P ∈ polyF (wW p dep ω) (γ - wt (wW p dep ω) I) := by
  rw [D_apply]
  set T := taylorFil (A := K) (wW p dep ω) (wW p dep ω)
  have hdig : ∀ l, DigitsIn p T (ω l * ((p : ℝ) / (p : ℝ) ^ dep l))
      (Pt.map (C : idealMvPowerSeries K dep →+* _) (aevalIdentity p dep K) l +
        aevalIdentity p dep (idealMvPowerSeries K dep) l) := by
    intro l
    have hc : 0 ≤ ω l * ((p : ℝ) / (p : ℝ) ^ dep l) := mul_nonneg (hω l) (by positivity)
    refine add_mem' T hc (fun i => ?_) (fun i => ?_)
    · simp only [Pt.map, WittVector.map_coeff]
      exact C_mem_taylorF _ _ (aevalIdentity_digitsIn p dep K ω l i)
    · rw [aevalIdentity_coeff]
      split_ifs with h
      · refine T.mono (le_of_eq ?_) (X_mem_taylorF (A := K) (wW p dep ω) (wW p dep ω) ⟨(l, i), h⟩)
        simp only [wW, natDegreeBound]; rw [pow_succ]; ring
      · exact zero_mem _
  have hC : ∀ k : K, algebraMap K (MvPolynomial (elimInr dep) (idealMvPowerSeries K dep)) k ∈ T.F 0 := by
    intro k
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    exact C_mem_taylorF _ _ (C_mem_polyF (σ := elimInr dep) (wW p dep ω) k)
  have := aeval_mem T hC (wW p dep ω) γ 1 zero_le_one P hP _ fun v => by
    rw [one_mul]
    have := hdig v.1.1 v.1.2
    refine T.mono (le_of_eq ?_) this
    simp only [wW, natDegreeBound]; rw [pow_succ]; ring
  rw [one_mul] at this
  exact this I

variable {S : Type} [CommRing S] [Algebra K S]

/-- **Taylor expansion along Witt addition.** -/
theorem ev_add_eq_sum (x y : Pt p ι S) (P : idealMvPowerSeries K dep) :
    ev K dep (x + y) P = ∑ I ∈ (isRelPrimeBind p dep K P).support,
      ev K dep x (D p K I P) * ev K dep y (monomial I 1) := by
  classical
  set Ψ : MvPolynomial (elimInr dep) (idealMvPowerSeries K dep) →+* S :=
    eval₂Hom (ev K dep x : idealMvPowerSeries K dep →+* S) (fun v => (y v.1.1).coeff v.1.2) with hΨ
  have key : Ψ.comp (isRelPrimeBind p dep K : idealMvPowerSeries K dep →+* _) =
      (ev K dep (x + y) : idealMvPowerSeries K dep →+* S) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      erw [MvPolynomial.algebraMap_apply]
      rw [hΨ, eval₂Hom_C]
      exact (ev K dep x).commutes k
    · intro v
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
      simp only [isRelPrimeBind, ev, aeval_X]
      rw [← WittVector.map_coeff, Pi.add_apply, Pi.add_apply, map_add]
      have h1 : WittVector.map Ψ (Pt.map (C : idealMvPowerSeries K dep →+* _) (aevalIdentity p dep K) v.1.1) =
          trunc p (dep v.1.1) (x v.1.1) := by
        ext i
        simp only [Pt.map, WittVector.map_coeff, trunc, WittVector.coeff_mk, aevalIdentity_coeff]
        split_ifs with h
        · rw [hΨ, eval₂Hom_C]; simp only [ev]; exact aeval_X _ _
        · simp
      have h2 : WittVector.map Ψ (aevalIdentity p dep (idealMvPowerSeries K dep) v.1.1) =
          trunc p (dep v.1.1) (y v.1.1) := by
        ext i
        simp only [WittVector.map_coeff, trunc, WittVector.coeff_mk, aevalIdentity_coeff]
        split_ifs with h
        · rw [hΨ, coe_eval₂Hom]; exact eval₂_X _ _ _
        · simp
      rw [h1, h2]
      refine coeff_eq_of_truncate p (n := dep v.1.1) ?_ v.2
      rw [map_add, map_add, truncate_trunc, truncate_trunc]
  have := congrArg (fun f => f P) key
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom] at this
  rw [← this]
  conv_lhs => rw [(isRelPrimeBind p dep K P).as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hΨ, eval₂Hom_monomial, D_apply]
  simp [ev, aeval_monomial]

end Expansion

end OwnAbc.WittTaylor
