/-
The merged (Laurent polynomial) form of the cheapest lift, at any number of legs, in the release's
temperature range.

`LiftInfimumMerged.sInf_mergedCostSet_eq` proves the Laurent form of `sInfLog` under the hypothesis
that the Gauss weight `ψ(s) = exp (F s / G)` is subadditive (`GaussSubadditive`). PR 38 showed the
hypothesis can fail (flattening log-rank, `T = I₂`, `G = 1/2`), PR 39 showed it holds at two legs when
`G ≥ Vleft`, and left three or more legs open. This file closes it, for every number of legs and every
`TensorValuation`, not only flats:

* `gaussSubadditive_of_g_le`: if `0 < G` and `F.g y ≤ G`, the Gauss weight is subadditive. The proof
  is the release's own `TensorValuation.expBound_68` (tensor-power trick: expand `(S + T)^{⊗n}` into
  `2ⁿ` products, sum each binomial class with `add` in a balanced tree, then sum the classes; the
  binomial theorem turns the `n·g·log 2` bookkeeping into `(e^{a/g} + e^{b/g})ⁿ`).
* `g_le_of_gaussSubadditive` (**sharpness**): conversely, if the Gauss weight is subadditive on
  qubit tensors at `y` (`V` nonempty), then `F.g y ≤ G`. Witness: the equality tensor is the sum of
  the two constant product tensors, which cost `1` each, while it costs `2^{g/G}`.
* `gaussSubadditive_iff`: the two together. The threshold is exactly `G = F.g y`.
* `Flat.gaussSubadditive_iff_vleft_le`: for a flat, `F.g y = Vleft y` (`vleftIdentity`), so the
  subadditive range is exactly the release's range `Vleft y ≤ G`.
* `sInf_mergedCostSet_eq_of_g_le`, `Flat.sInf_mergedCostSet_eq_of_vleft_le`: the Laurent form of
  `sInfLog` holds unconditionally on that range, at any number of legs.
-/
import AbsoluteShtuka.LiftInfimumMerged
import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import P.Framework.TensorValuations.LabelSpaceGeometry.VleftIdentity

noncomputable section

namespace AbsoluteShtuka.LiftInfimum

open ArithmeticProofFramework ArithmeticProofFramework.FlatRealization Finset

variable {V P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

/-- **Subadditivity in range.** For every tensor valuation, every labelling and every number of
legs: if `0 < G` and `F.g y ≤ G`, the Gauss weight `exp (F / G)` is subadditive. -/
theorem gaussSubadditive_of_g_le (F : TensorValuation P) {G : ℝ} (hG0 : 0 < G) (y : V → P)
    (hG : F.g y ≤ G) : GaussSubadditive X F G y := by
  intro s s'
  by_cases hs : s = 0
  · subst hs; simp [gaussWeight]
  by_cases hs' : s' = 0
  · subst hs'; simp [gaussWeight]
  by_cases h : s + s' = 0
  · simp only [gaussWeight, h, hs, hs', ite_true, ite_false]; positivity
  simp only [gaussWeight, h, hs, hs', ite_false]
  exact F.expBound_68 s s' y hG hG0 hs hs'

/-- The constant product tensor on qubits: `1` at the point where every leg reads `b`. -/
def constQubit (V : Type) [Fintype V] (b : Bool) : (V → Bool) → ℚ := fun z => if ∀ v, z v = b then 1 else 0

omit [DecidableEq V] in
theorem constQubit_ne_zero (b : Bool) : constQubit V b ≠ 0 := fun h => by
  simpa [constQubit] using congrFun h fun _ => b

/-- A constant product tensor has valuation `0`. -/
theorem val_constQubit (F : TensorValuation P) (y : V → P) (b : Bool) :
    F.val (labelledTensor (constQubit V b) y) = 0 := by
  refine le_antisymm ?_ (F.valueNonneg_3 _)
  have res : IsRationalTensorRestriction (constQubit V b) (equalityTensor (A := Unit) (univ : Finset V)) :=
    ⟨fun _ x _ => if x = b then 1 else 0, fun x => by
      simp [applyTensorMaps, constQubit, equalityTensor, Finset.prod_boole]⟩
  refine (F.finrankBound res y).trans (le_of_eq ?_)
  rw [F.mvPolynomialIdentity]
  simp

omit [DecidableEq V] in
/-- With at least one leg, the equality tensor on qubits is the sum of the two constant tensors. -/
theorem equalityTensor_eq_constQubit_add [Nonempty V] :
    equalityTensor (A := Bool) (univ : Finset V) = constQubit V false + constQubit V true := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  funext z
  simp only [equalityTensor, constQubit, Pi.add_apply, mem_univ, true_implies]
  by_cases hf : ∀ v, z v = false
  · have ht : ¬ ∀ v, z v = true := fun h => by simpa [hf v₀] using h v₀
    simp only [hf, implies_true, ite_true]; norm_num
  by_cases ht : ∀ v, z v = true
  · simp only [ht, implies_true, ite_true]; norm_num
  have he : ¬ ∀ u v, z u = z v := fun hall => by
    cases hz : z v₀
    · exact hf fun v => (hall v v₀).trans hz
    · exact ht fun v => (hall v v₀).trans hz
  simp only [he, hf, ht, ite_false]; norm_num

/-- **Sharpness.** If the Gauss weight is subadditive on qubit tensors at `y` (with at least one
leg), then `F.g y ≤ G`: the equality tensor costs `2^{g/G}` and splits into two tensors of cost `1`. -/
theorem g_le_of_gaussSubadditive [Nonempty V] (F : TensorValuation P) {G : ℝ} (hG0 : 0 < G)
    (y : V → P) (sub : GaussSubadditive (fun _ : V => Bool) F G y) : F.g y ≤ G := by
  have key := sub (constQubit V false) (constQubit V true)
  rw [← equalityTensor_eq_constQubit_add] at key
  have hE : equalityTensor (A := Bool) (univ : Finset V) ≠ 0 := by
    rw [equalityTensor_eq_constQubit_add]
    intro h
    have := congrFun h fun _ => false
    simp [constQubit] at this
  simp only [gaussWeight, hE, constQubit_ne_zero false, constQubit_ne_zero true, ite_false,
    val_constQubit, zero_div, Real.exp_zero] at key
  have hval : F.val (labelledTensor (equalityTensor (A := Bool) (univ : Finset V)) y) =
      F.g y * Real.log 2 := by
    rw [F.mvPolynomialIdentity]; simp
  rw [hval, show (1 : ℝ) + 1 = Real.exp (Real.log 2) by rw [Real.exp_log two_pos]; norm_num,
    Real.exp_le_exp, div_le_iff₀ hG0] at key
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

/-- **The exact range.** On qubit tensors, with at least one leg and `0 < G`, the Gauss weight is
subadditive iff `F.g y ≤ G`. -/
theorem gaussSubadditive_iff [Nonempty V] (F : TensorValuation P) {G : ℝ} (hG0 : 0 < G) (y : V → P) :
    GaussSubadditive (fun _ : V => Bool) F G y ↔ F.g y ≤ G :=
  ⟨g_le_of_gaussSubadditive F hG0 y, gaussSubadditive_of_g_le F hG0 y⟩

/-- **The Laurent form in range.** For `0 < G`, `F.g y ≤ G` and `T ≠ 0`, the infimum over Laurent
polynomial lifts (distinct degrees) equals the release's `sInfLog`, at any number of legs. -/
theorem sInf_mergedCostSet_eq_of_g_le [Nonempty V] {ℓ : ℕ} [Fact ℓ.Prime] (F : TensorValuation P)
    {G : ℝ} (hG0 : 0 < G) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P) (hG : F.g y ≤ G) :
    sInf (mergedCostSet F ℓ G T y) = sInfLog F ℓ G T y :=
  sInf_mergedCostSet_eq F hG0.le hT y (gaussSubadditive_of_g_le F hG0 y hG)

namespace Flat

/-- For a flat the range is the release's own: `Vleft y ≤ G` (`vleftIdentity : F.g = Vleft`). -/
theorem gaussSubadditive_of_vleft_le [Nonempty V] (F : ArithmeticProofFramework.Flat) {G : ℝ}
    (hG0 : 0 < G) (y : V → EuclideanPlane) (hG : ArithmeticProofFramework.Flat.Vleft y ≤ G) :
    GaussSubadditive X F.toTensorValuation G y :=
  gaussSubadditive_of_g_le _ hG0 y (by rw [F.vleftIdentity y]; exact hG)

/-- For a flat, subadditivity on qubit tensors holds exactly on the release's range `Vleft y ≤ G`. -/
theorem gaussSubadditive_iff_vleft_le [Nonempty V] (F : ArithmeticProofFramework.Flat) {G : ℝ}
    (hG0 : 0 < G) (y : V → EuclideanPlane) :
    GaussSubadditive (fun _ : V => Bool) F.toTensorValuation G y ↔
      ArithmeticProofFramework.Flat.Vleft y ≤ G := by
  rw [gaussSubadditive_iff _ hG0, F.vleftIdentity y]

/-- **The Laurent form on the release's range**, for flats, at any number of legs. -/
theorem sInf_mergedCostSet_eq_of_vleft_le [Nonempty V] {ℓ : ℕ} [Fact ℓ.Prime]
    (F : ArithmeticProofFramework.Flat) {G : ℝ} (hG0 : 0 < G) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0)
    (y : V → EuclideanPlane) (hG : ArithmeticProofFramework.Flat.Vleft y ≤ G) :
    sInf (mergedCostSet F.toTensorValuation ℓ G T y) = sInfLog F.toTensorValuation ℓ G T y :=
  sInf_mergedCostSet_eq F.toTensorValuation hG0.le hT y (gaussSubadditive_of_vleft_le F hG0 y hG)

end Flat

end AbsoluteShtuka.LiftInfimum

