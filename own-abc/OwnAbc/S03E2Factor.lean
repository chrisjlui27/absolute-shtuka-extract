import OwnAbc.S03E2Basic

/-!
# Step 3, E2: an irreducible factor whose low derivatives lie in `q` (`PrimeIdealCondition_2`)

Status: **ours** (Mathlib + release *definitions*), given the extreme-weight lemma (`extreme`, ours).
`step3-math.md`, §3 (E2), step 3.

Reduce the Taylor expansion mod the prime `q`: `T(F) = F(x + y) mod q ∈ (A/q)[y]`, a ring map into a domain, whose
`y^I` coefficient is `D_I F mod q`. Call `x` *low* if some `I` in the support of `T(x)` and some monomial `a` of `x`
have `wt I ≤ wt a / p`. Units are low (`I = a = 0`). If every irreducible factor of `R` is low, so is every nonzero
divisor of `R`, by induction on the factorisation: for `x = f · y` take the lowest `I` of `T(f) T(y) = T(x)` and the
highest monomial of `f y`, whose weights are at most, resp. at least, the sums (extreme weights add). So `R` is low,
which contradicts `D_I R ∈ q` for `wt I ≤ θ` and `wt R ≤ p θ`. Hence some irreducible factor is not low, which is the
claim. (The release's `OutPrime.lean` was read while writing this; it is the same induction.)
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing

section Factor
variable {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] {r n : ℕ}

local notation "Rr" => idealMvPowerSeries K (depInProof r n)

/-- The Taylor expansion mod `q`. -/
def taylorMod (q : Ideal Rr) : Rr →+* MvPolynomial (elimInr (depInProof r n)) (Rr ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (isRelPrimeBind p (depInProof r n) K).toRingHom

theorem mem_support_taylorMod (q : Ideal Rr) (F : Rr) (I : ProjectiveVarietiesCondition (depInProof r n)) :
    I ∈ (taylorMod (p := p) K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

/-- `x` is low: some `I` with `D_I x ∉ q` has weight at most that of a monomial of `x`, divided by `p`. -/
def Low (q : Ideal Rr) (x : Rr) : Prop :=
  ∃ I ∈ (taylorMod (p := p) K q x).support, ∃ a ∈ x.support, asIdealEqP p 1 I ≤ asIdealEqP p 1 a / p

theorem low_of_isUnit (q : Ideal Rr) (hq : q.IsPrime) {x : Rr} (hx : IsUnit x) : Low (p := p) K q x := by
  obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
  have hCq : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
  have hirb : isRelPrimeBind p (depInProof r n) K (C c) = C (C c) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  refine ⟨0, (mem_support_taylorMod K q _ 0).2 ?_, 0, ?_, ?_⟩
  · rw [D_apply, hirb, coeff_zero_C]; exact hCq
  · rw [mem_support_iff, coeff_zero_C]; exact hc.ne_zero
  · rw [asIdealEqP_eq, wt_zero, zero_div]

theorem low_mul (q : Ideal Rr) (hq : q.IsPrime) {f x : Rr} (hf : Low (p := p) K q f) (hx : Low (p := p) K q x) :
    Low (p := p) K q (f * x) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  haveI : q.IsPrime := hq
  obtain ⟨I₁, hI₁, a₁, ha₁, h₁⟩ := hf
  obtain ⟨I₂, hI₂, a₂, ha₂, h₂⟩ := hx
  set w := wW p (depInProof r n) 1
  have hw : ∀ a, asIdealEqP p 1 a = Finsupp.weight w a := fun a => by rw [asIdealEqP_eq, weight_eq_wt]
  obtain ⟨c, hc, hcle⟩ := (extreme _ _ w _ _ I₁ hI₁ I₂ hI₂).1
  obtain ⟨c', hc', hc'ge⟩ := (extreme _ _ w _ _ a₁ ha₁ a₂ ha₂).2
  refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
  rw [hw] at h₁ h₂ ⊢
  rw [hw] at h₁ h₂ ⊢
  have h : (Finsupp.weight w a₁ + Finsupp.weight w a₂) / (p : ℝ) ≤ Finsupp.weight w c' / p := by gcongr
  rw [add_div] at h
  linarith

end Factor

/-- **An irreducible factor whose derivatives of weight `≤ wt / p` lie in `q`.** -/
theorem lowFactor : ArithmeticCondition_96 := by
  intro _ p _ K _ r n q R θ hq hR hRw hRq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  by_contra hcon
  push Not at hcon
  have key : ∀ x : idealMvPowerSeries K (depInProof r n), x ≠ 0 → x ∣ R → Low (p := p) K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _; exact low_of_isUnit K q hq hx
    · intro a f ha hf ih _ hdiv
      have hfa : Low (p := p) K q f := by
        obtain ⟨a₁, ha₁, hbad⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans hdiv)
        unfold ArithmeticCondition_40 at hbad
        push Not at hbad
        obtain ⟨I₁, hle₁, hI₁⟩ := hbad
        exact ⟨I₁, (mem_support_taylorMod K q f I₁).2 hI₁, a₁, ha₁, hle₁⟩
      exact low_mul K q hq hfa (ih ha ((dvd_mul_left a f).trans hdiv))
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : asIdealEqP p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 hRw) ha
  have hθ : asIdealEqP p 1 I ≤ θ := by
    calc asIdealEqP p 1 I ≤ asIdealEqP p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (mem_support_taylorMod K q R I).1 hI (hRq I hθ)



end OwnAbc.Step3
