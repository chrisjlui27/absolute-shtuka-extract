/-
Clause "read at each prime by the cheapest lift along `t = ℓ`" of the Definition: the merged
(Laurent polynomial) form of the lift infimum.

`LiftInfimum.sInfLog_eq_sInf_lift` writes the release's `sInfLog` as an infimum of Gauss costs over
*monomial* lifts `∑ⱼ sⱼ t^(mⱼ)`, where two monomials may have the same degree. The zl-grading memo
states it over Laurent polynomials `∑ₘ sₘ tᵐ`, one coefficient per degree. A Laurent polynomial is
a monomial lift whose degrees are distinct (`Function.Injective L.deg`), so the merged infimum is at
least `sInfLog`. This file finds the hypothesis under which the two agree.

* `MonomialLift.exists_merged_le`: if `ψ(s) = exp (F s / G)` for `s ≠ 0`, `ψ 0 = 0`, is subadditive
  (`GaussSubadditive X F G y`), every monomial lift can be merged, degree by degree, into a Laurent
  polynomial lift of no larger cost (coefficients that cancel are dropped).
* `sInf_mergedCostSet_eq` (**merged form, with its hypothesis**): for `T ≠ 0`, `G ≥ 0` and a
  subadditive `ψ`, the infimum over Laurent polynomial lifts equals `sInfLog F ℓ G T y`.

The hypothesis is needed. The release's `TensorValuation.add` gives only
`F(s + s') ≤ max (F s) (F s') + F(equality tensor)`, so `ψ(s + s') ≤ 2^(g/G) max (ψ s, ψ s')`
(`g = F(equality tensor) / log 2`), which is not subadditivity when one term is small. A
counterexample to the unconditional claim (paper, `research/lean-anchor-gaps/` memo §3): the log
rank of one flattening is a `TensorValuation`; for the 2 × 2 identity, `ℓ` any prime and `G = 1/2`,
the cheapest monomial lift `e₁₁ + e₂₂` costs `2`, while every Laurent polynomial lift costs at least
`2^(1/G) = 4`. For log-rank valuations `ψ = rank^(1/G)` is subadditive exactly when `G ≥ 1`.
-/
import AbsoluteShtuka.LiftInfimum

noncomputable section

namespace AbsoluteShtuka.LiftInfimum

open ArithmeticProofFramework ArithmeticProofFramework.FlatRealization Finset

variable {V P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

/-- The Gauss weight `ψ(s) = exp (F s / G)` of a nonzero coefficient tensor, and `ψ 0 = 0`. -/
def gaussWeight (F : TensorValuation P) (G : ℝ) (y : V → P) (s : (∀ v, X v) → ℚ) : ℝ :=
  if s = 0 then 0 else Real.exp (F.val (labelledTensor s y) / G)

variable (X) in
/-- The hypothesis of the merged form: the Gauss weight is subadditive. -/
def GaussSubadditive (F : TensorValuation P) (G : ℝ) (y : V → P) : Prop :=
  ∀ s s' : (∀ v, X v) → ℚ, gaussWeight F G y (s + s') ≤ gaussWeight F G y s + gaussWeight F G y s'

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- The costs `G log (cost L)` of the Laurent polynomial lifts of `T`: monomial lifts whose degrees
are distinct. -/
def mergedCostSet (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) :
    Set ℝ :=
  {r | ∃ L : MonomialLift ℓ T, Function.Injective L.deg ∧ r = G * Real.log (L.cost F G y)}

/-- **Merging.** If the Gauss weight is subadditive, every monomial lift of `T` can be merged,
degree by degree, into a lift with distinct degrees and no larger cost. -/
theorem MonomialLift.exists_merged_le {F : TensorValuation P} {G : ℝ} {y : V → P}
    (sub : GaussSubadditive X F G y) {T : (∀ v, X v) → ℚ} (L : MonomialLift ℓ T) :
    ∃ L' : MonomialLift ℓ T, Function.Injective L'.deg ∧ L'.cost F G y ≤ L.cost F G y := by
  classical
  -- The coefficient of `t ^ m` after merging, and the degrees where it does not vanish.
  let S (m : ℤ) : (∀ v, X v) → ℚ := ∑ j ∈ univ.filter (L.deg · = m), L.coeff j
  let D := (univ.image L.deg).filter (S · ≠ 0)
  let e : Fin D.card ≃ D := D.equivFin.symm
  have mem (k : Fin D.card) : S (e k).1 ≠ 0 := (mem_filter.1 (e k).2).2
  let L' : MonomialLift ℓ T :=
    { J := D.card
      coeff := fun k => S (e k).1
      deg := fun k => (e k).1
      ne_zero := mem
      integral := fun k x => by
        simp only [S, Finset.sum_apply]
        exact padicNorm.sum_le' (fun j _ => L.integral j x) zero_le_one
      eval := by
        have fibres : ∑ j, ((ℓ : ℚ) ^ L.deg j) • L.coeff j =
            ∑ m ∈ univ.image L.deg, ((ℓ : ℚ) ^ m) • S m := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := L.deg) (t := univ.image L.deg)
            (fun j _ => mem_image_of_mem _ (mem_univ j))]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]
        rw [L.eval, fibres, ← Finset.sum_filter_of_ne (p := (S · ≠ 0))
          (fun m _ h hm => h (by rw [hm, smul_zero]))]
        rw [← Finset.sum_coe_sort D]
        exact (Equiv.sum_comp e (fun m : D => ((ℓ : ℚ) ^ m.1) • S m.1)).symm }
  refine ⟨L', fun k k' h => e.injective (Subtype.ext h), ?_⟩
  -- Cost: subadditivity on each fibre, then the dropped degrees only lower the sum.
  have weight (j) : Real.exp (F.val (labelledTensor (L.coeff j) y) / G) =
      gaussWeight F G y (L.coeff j) := by simp [gaussWeight, L.ne_zero j]
  have fibre (m : ℤ) (hm : S m ≠ 0) : Real.exp (F.val (labelledTensor (S m) y) / G) ≤
      ∑ j ∈ univ.filter (L.deg · = m), Real.exp (F.val (labelledTensor (L.coeff j) y) / G) := by
    have sum := Finset.le_sum_of_subadditive (gaussWeight F G y) (by simp [gaussWeight]) sub
      (univ.filter (L.deg · = m)) L.coeff
    have head : gaussWeight F G y (S m) = Real.exp (F.val (labelledTensor (S m) y) / G) := by
      simp [gaussWeight, hm]
    rw [show (∑ j ∈ univ.filter (L.deg · = m), L.coeff j) = S m from rfl, head] at sum
    refine sum.trans (le_of_eq (Finset.sum_congr rfl fun j _ => (weight j).symm))
  calc L'.cost F G y
    _ = ∑ m ∈ D, Real.exp (-(m : ℝ) / G) * Real.exp (F.val (labelledTensor (S m) y) / G) := by
      rw [← Finset.sum_coe_sort D]
      exact Equiv.sum_comp e (fun m : D => Real.exp (-(m.1 : ℝ) / G) *
        Real.exp (F.val (labelledTensor (S m.1) y) / G))
    _ ≤ ∑ m ∈ D, Real.exp (-(m : ℝ) / G) *
        ∑ j ∈ univ.filter (L.deg · = m), Real.exp (F.val (labelledTensor (L.coeff j) y) / G) :=
      Finset.sum_le_sum fun m hm =>
        mul_le_mul_of_nonneg_left (fibre m (mem_filter.1 hm).2) (Real.exp_pos _).le
    _ ≤ ∑ m ∈ univ.image L.deg, Real.exp (-(m : ℝ) / G) *
        ∑ j ∈ univ.filter (L.deg · = m), Real.exp (F.val (labelledTensor (L.coeff j) y) / G) :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
        mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    _ = L.cost F G y := by
      simp only [MonomialLift.cost, Finset.mul_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := L.deg) (t := univ.image L.deg)
        (fun j _ => mem_image_of_mem _ (mem_univ j))]
      exact Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]

/-- Two sets of reals, one inside the other, with every element of the larger one above some
element of the smaller, have the same infimum. -/
theorem sInf_eq_of_subset_of_forall_exists_le {A B : Set ℝ} (sub : A ⊆ B)
    (below : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) : sInf A = sInf B := by
  by_cases bdd : BddBelow B
  · rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · rw [Set.subset_empty_iff.1 sub]
    obtain ⟨a, ha, -⟩ := below b hb
    refine le_antisymm ?_ (csInf_le_csInf bdd ⟨a, ha⟩ sub)
    refine le_csInf ⟨b, hb⟩ fun b' hb' => ?_
    obtain ⟨a', ha', le⟩ := below b' hb'
    exact (csInf_le (bdd.mono sub) ha').trans le
  · have bddA : ¬ BddBelow A := fun ⟨c, hc⟩ => bdd ⟨c, fun b hb => by
      obtain ⟨a, ha, le⟩ := below b hb
      exact (hc ha).trans le⟩
    rw [Real.sInf_of_not_bddBelow bdd, Real.sInf_of_not_bddBelow bddA]

variable [Nonempty V]

/-- **The merged (Laurent polynomial) form of `sInfLog`, under its hypothesis.** If the Gauss
weight is subadditive, `G ≥ 0` and `T ≠ 0`, the infimum of `G log (cost)` over the lifts of `T`
with distinct degrees is the release's `sInfLog F ℓ G T y`. -/
theorem sInf_mergedCostSet_eq (F : TensorValuation P) {G : ℝ} (hG : 0 ≤ G) {T : (∀ v, X v) → ℚ}
    (hT : T ≠ 0) (y : V → P) (sub : GaussSubadditive X F G y) :
    sInf (mergedCostSet F ℓ G T y) = sInfLog F ℓ G T y := by
  rw [sInfLog_eq_sInf_lift]
  refine sInf_eq_of_subset_of_forall_exists_le (fun r ⟨L, _, hr⟩ => ⟨L, hr⟩) ?_
  rintro _ ⟨L, rfl⟩
  obtain ⟨L', inj, le⟩ := L.exists_merged_le sub
  exact ⟨_, ⟨L', inj, rfl⟩, mul_le_mul_of_nonneg_left
    (Real.log_le_log (L'.cost_pos hT F G y) le) hG⟩

/-- Without the hypothesis one inequality remains: `sInfLog` is at most every merged cost. -/
theorem sInfLog_le_of_mem_mergedCostSet (F : TensorValuation P) {G : ℝ} {T : (∀ v, X v) → ℚ}
    (y : V → P) (bdd : BddBelow (costSet F ℓ G T y)) {r : ℝ} (hr : r ∈ mergedCostSet F ℓ G T y) :
    sInfLog F ℓ G T y ≤ r := by
  rw [sInfLog_eq_sInf_lift]
  obtain ⟨L, -, rfl⟩ := hr
  exact csInf_le bdd ⟨L, rfl⟩

end AbsoluteShtuka.LiftInfimum
