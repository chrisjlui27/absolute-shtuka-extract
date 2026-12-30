import Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka
import Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationVirtualLattice

/-!
# Vacuity test for gln's `ShtukaOf` in the parameter `s`

Question: does `ShtukaOf` force the box family `Z : ℝ → W.Boxes …` to depend on the
parameter `s`, or does a constant family pass?

1. `shtukaOf_const_iff`: for a constant family `Z = fun _ => Z₀`, `ShtukaOf` is exactly
   `ConstShtukaOf`, which has no `scale` field (it holds automatically) and whose `frobenius`
   field is Frobenius-stability of the single lattice `Z₀` at loss `0`. So the definition does
   not by itself force any dependence on `s`.
2. `shtuka_eq_of_homogeneous`: gln's own `Z(s) = s⁻¹ • hn (s • C)` is constant in `s` as soon as
   the place system's `hn` is positively homogeneous.
3. `le_pair_rescaled`: without homogeneity, the axiom `le_pair_harderNarasimhan` gives, at
   scale `s`, a defect of at most `height z / s`.
4. `le_pair_of_homogeneous`: if `hn` is homogeneous along `C`, that defect is `≤ 0` for every
   `z` of finite height, so the height term drops out. So `s` is the scale at which the height
   term enters.
-/

open scoped FiniteCoverTheory.Flags
open MeasureTheory Filter

noncomputable section
namespace ShtukaVacuity
open ShtukaTheory ShtukaTheory.Statement Weights.Statement

section Const
variable (W : HeightedPlaceSystem) {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K] {V : Type}
  [AddCommGroup V] [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
  (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V)

/-- `ShtukaOf` for a constant box family, with `scale` dropped and `frobenius` read off. -/
structure ConstShtukaOf (θ : ℝ) (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z₀ : W.Boxes ℤ_[ℓ] (Spanned ρ)) (I : Index)
    (s : I → ℝ) : Prop where
  low : W.LowLattice (fun _ => Z₀) s
  value (ω F) (Δ : I → ℝ) : FrobAt W ρ ω F → (W.fibre I ω Δ).IsLattice (fun _ => Z₀)
  frobenius (ω F) (j : I → ℕ) : FrobAt W ρ ω F →
    let conj g := LinearMap.mulLeftRight ℤ_[ℓ] (matrixOf ρ g, matrixOf ρ g⁻¹)
    (W.fibre I ω s).Bdd (fun _ => Z₀) (fun _ => Z₀) (fun i => conj (F i ^ j i)) 0 ∧
    (W.fibre I ω s).Bdd (fun _ => Z₀) (fun _ => Z₀) (fun i => conj (F i ^ j i)⁻¹) 0
  short : AtPrimes W ρ I fun a ω F => (W.fibre I ω s).Vec (fun _ => Z₀) (fun i => matrixOf ρ (F i)) (θ * a)
  unique (Y : I → W.Boxes ℤ_[ℓ] (Spanned ρ)) : W.LowLattice Y s →
    AtPrimes W ρ I (fun a ω F => (W.fibre I ω s).Vec Y (fun i => matrixOf ρ (F i)) (θ * a)) →
    ∀ n t : I → ℕ, I.Modulus n → t ≤ n → (W.generic I).Same (fun i => Z₀ (n i) (t i)) fun i => Y i (n i) (t i)
  algebra : AtPrimes W ρ I fun _ ω _ => let φ := W.fibre I ω s
    φ.Vec (fun _ => Z₀) 1 0 ∧ (∀ x y a b, φ.Vec (fun _ => Z₀) x a → φ.Vec (fun _ => Z₀) y b →
      φ.Vec (fun _ => Z₀) (x * y) (a + b)) ∧
    ∀ x a, φ.Vec (fun _ => Z₀) x a ↔ φ.Bdd (fun _ => Z₀) (fun _ => W.β ℤ_[ℓ]) (fun i => tr ∘ₗ .mulRight ℤ_[ℓ] (x i)) a

theorem same_refl {I : Index} {Ω : I → Type} (y : ∀ i, W.Flag (Ω i)) : (W.generic I).Same y y :=
  fun ε hε => .of_forall fun _ => .of_forall fun _ => by
    simp only [dist_self]; exact mul_nonneg hε.le (Real.sqrt_nonneg _)

/-- The `s`-direction of `ShtukaOf` is idle for constant families: `ShtukaOf` of a constant
family is exactly `ConstShtukaOf`. -/
theorem shtukaOf_const_iff (θ : ℝ) (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z₀ : W.Boxes ℤ_[ℓ] (Spanned ρ))
    (I : Index) (s : I → ℝ) :
    ShtukaOf W ρ θ tr (fun _ => Z₀) I s ↔ ConstShtukaOf W ρ θ tr Z₀ I s :=
  ⟨fun h => ⟨h.low, h.value, h.frobenius, h.short, h.unique, h.algebra⟩,
   fun h => ⟨h.low, fun _ n t _ _ _ => same_refl W _, h.value, h.frobenius, h.short, h.unique, h.algebra⟩⟩

end Const

section Construction
variable (W : HeightedPlaceSystem) {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]

/-- Positive homogeneity of the place system's Harder–Narasimhan map. -/
def Homogeneous : Prop :=
  ∀ {Ω : Type} (c : ℝ), 0 < c → ∀ C : AlgebraicPrime → W.Flag Ω, W.hn (fun v => c • C v) = c • W.hn C

theorem raw_nonneg (V : GalRep R O) (A : Set GalQ) (x : ℝ) (v : AlgebraicPrime) : 0 ≤ V.raw A x v := by
  unfold GalRep.raw; split_ifs
  · exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- gln's `Z(s)` is independent of `s` whenever `hn` is homogeneous. -/
theorem shtuka_eq_of_homogeneous (hom : Homogeneous W) (V : GalRep R O) {s : ℝ} (hs : 0 < s) :
    V.shtuka W s = V.shtuka W 1 := by
  have key : ∀ {Ω : Type} (a : AlgebraicPrime → ℝ), (∀ v, 0 ≤ a v) → ∀ (D : AlgebraicPrime → W.Flag Ω)
      (c : ℝ), 0 < c → c⁻¹ • W.hn (fun v => (c * a v) • D v) = W.hn (fun v => a v • D v) := by
    intro Ω a ha D c hc
    have e : (fun v => (c * a v) • D v) = fun v => c • a v • D v :=
      funext fun v => (GaussianFoundations.Flag.smul_smul _ hc.le (ha v)).symm
    rw [e, hom c hc, GaussianFoundations.Flag.smul_smul _ (inv_nonneg.2 hc.le) hc.le,
      inv_mul_cancel₀ hc.ne', GaussianFoundations.Flag.one_smul]
  funext n t
  simp only [GalRep.shtuka, GalRep.tensor, GalRep.spread]
  congr 1
  have ha : ∀ v, 0 ≤ V.raw V.frame (GalRep.win n) v / ∫ u, V.raw V.frame (GalRep.win n) u :=
    fun v => div_nonneg (raw_nonneg V _ _ v) (integral_nonneg (raw_nonneg V _ _))
  rw [key _ ha _ s hs, key _ ha _ 1 one_pos]

theorem simple_smul {Ω : Type} {C : AlgebraicPrime → W.Flag Ω} (h : AlgebraicPrime.Simple C) (c : ℝ) :
    AlgebraicPrime.Simple fun v => c • C v := by
  obtain ⟨⟨H, hH⟩, ⟨S, hS⟩⟩ := h
  exact ⟨⟨H, fun g hg v => by simp only [hH g hg v]⟩, ⟨S, fun v hv => by simp [hS v hv]⟩⟩

/-- The height defect of the `s`-rescaled HN map is at most `height z / s`. -/
theorem le_pair_rescaled {Ω : Type} [Finite Ω] [Nonempty Ω] {C : AlgebraicPrime → W.Flag Ω}
    (hC : AlgebraicPrime.Simple C) (z : W.Flag Ω) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (s * ((∫ v, GaussianFoundations.Flag.pair (C v) z) -
      GaussianFoundations.Flag.pair (s⁻¹ • W.hn fun v => s • C v) z)) ≤ W.height z := by
  have h := W.le_pair_harderNarasimhan z (simple_smul W hC s)
  convert h using 2
  simp only [GaussianFoundations.Flag.pair_smul_left _ _ hs.le,
    GaussianFoundations.Flag.pair_smul_left _ _ (inv_nonneg.2 hs.le), integral_const_mul]
  field_simp

/-- If `hn` is homogeneous along `C`, the height term drops out: the HN flag dominates the
average in pairing with every flag of finite height. -/
theorem le_pair_of_homogeneous {Ω : Type} [Finite Ω] [Nonempty Ω] {C : AlgebraicPrime → W.Flag Ω}
    (hC : AlgebraicPrime.Simple C) (hom : ∀ c : ℝ, 0 < c → W.hn (fun v => c • C v) = c • W.hn C)
    (z : W.Flag Ω) (hz : W.height z ≠ ⊤) :
    (∫ v, GaussianFoundations.Flag.pair (C v) z) ≤ GaussianFoundations.Flag.pair (W.hn C) z := by
  by_contra hlt
  push Not at hlt
  set D := (∫ v, GaussianFoundations.Flag.pair (C v) z) - GaussianFoundations.Flag.pair (W.hn C) z
  have hD : 0 < D := sub_pos.2 hlt
  have hfin : W.height z = ENNReal.ofReal (W.height z).toReal := (ENNReal.ofReal_toReal hz).symm
  set h := (W.height z).toReal
  have hs : 0 < (h + 1) / D := div_pos (by positivity) hD
  have b := le_pair_rescaled W hC z hs
  rw [hom _ hs, GaussianFoundations.Flag.smul_smul _ (inv_nonneg.2 hs.le) hs.le,
    inv_mul_cancel₀ hs.ne', GaussianFoundations.Flag.one_smul, hfin,
    ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)] at b
  have : (h + 1) / D * D = h + 1 := div_mul_cancel₀ _ hD.ne'
  linarith

end Construction
end ShtukaVacuity

#print axioms ShtukaVacuity.shtukaOf_const_iff
#print axioms ShtukaVacuity.shtuka_eq_of_homogeneous
#print axioms ShtukaVacuity.le_pair_rescaled
#print axioms ShtukaVacuity.le_pair_of_homogeneous
