import OwnAbc.S07G1.LeafOwn

/-!
# Gaussian groundwork G7b: the law of a coordinate block (from scratch)

`cyl`: under the product measure, the restriction to a finite block is uniform on the block's cube:
`P(ω|_J ∈ S) = #S / #cube`. Proof: the restriction pushes the product measure to the finite product measure
(Mathlib `infinitePi_map_restrict`); its singletons all have the same mass `∏ 1/size`, and they sum to `1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace OwnAbc.S07G1.CylOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry MeasureTheory

/-- The cube of a block. -/
abbrev Cube (J : Finset MixedAlphabetIndex) : Type := (n : J) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))

/-- The restriction to a block. -/
def res (J : Finset MixedAlphabetIndex) (ω : MixedSampleSpace) : Cube J := fun n => ω n

theorem res_measurable (J : Finset MixedAlphabetIndex) : Measurable (res J) :=
  measurable_pi_iff.2 fun n => measurable_pi_apply _

/-- The finite product of uniform measures on a block. -/
def nu (J : Finset MixedAlphabetIndex) : Measure (Cube J) :=
  Measure.pi fun n : J => (PMF.uniformOfFintype (Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex)))).toMeasure

theorem map_res (J : Finset MixedAlphabetIndex) : productUniformMeasure.map (res J) = nu J :=
  Measure.infinitePi_map_restrict (fun m : MixedAlphabetIndex => (PMF.uniformOfFintype (Fin (CoordinateAlphabet.size m))).toMeasure)

instance (J : Finset MixedAlphabetIndex) : IsProbabilityMeasure (nu J) := by
  unfold nu; infer_instance

theorem nu_single (J : Finset MixedAlphabetIndex) (b b' : Cube J) : (nu J).real {b} = (nu J).real {b'} := by
  have key : ∀ b : Cube J, nu J {b} = ∏ n : J, (Fintype.card (Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) : ENNReal)⁻¹ :=
    fun b => by
      rw [nu, ← Set.univ_pi_singleton, Measure.pi_pi]
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), PMF.uniformOfFintype_apply]
  rw [measureReal_def, measureReal_def, key, key]

/-- **The law of a block** (ours): `P(ω|_J ∈ S) = #S / #cube`. -/
theorem cyl (J : Finset MixedAlphabetIndex) (S : Finset (Cube J)) :
    productUniformMeasure.real {ω | res J ω ∈ S} = S.card / Fintype.card (Cube J) := by
  classical
  have e : productUniformMeasure.real {ω | res J ω ∈ S} = (nu J).real (S : Set (Cube J)) := by
    rw [← map_res, map_measureReal_apply (res_measurable J) (MeasurableSet.of_discrete)]
    rfl
  obtain ⟨b₀⟩ : Nonempty (Cube J) := ⟨fun _ => 0⟩
  have tot : ((Finset.univ : Finset (Cube J)).card : ℝ) * (nu J).real {b₀} = 1 := by
    have h1 : ∑ b : Cube J, (nu J).real {b} = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    rw [Finset.sum_congr rfl fun b _ => nu_single J b b₀, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hS : (nu J).real (S : Set (Cube J)) = S.card * (nu J).real {b₀} := by
    rw [← sum_measureReal_singleton, Finset.sum_congr rfl fun b _ => nu_single J b b₀, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card (Cube J) : ℝ) * (nu J).real {b₀} = 1 := by rw [← Finset.card_univ]; exact tot
  have pos : (Fintype.card (Cube J) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [e, hS, eq_div_iff pos, mul_assoc, mul_comm ((nu J).real {b₀}), hcard, mul_one]

/-- A block of any positive size away from `I`. -/
theorem freshBlock (I : Finset MixedAlphabetIndex) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset MixedAlphabetIndex, Disjoint I J ∧ Fintype.card (Cube J) = q := by
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with rfl | hq2
  · refine ⟨∅, Finset.disjoint_empty_right I, ?_⟩
    rw [Fintype.card_pi]
    rfl
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image fun n : MixedAlphabetIndex => (show ℕ × ℕ from n).2)
  let m : MixedAlphabetIndex := show ℕ × ℕ from (q - 2, l)
  refine ⟨{m}, Finset.disjoint_singleton_right.2 fun h => hl (Finset.mem_image_of_mem _ h), ?_⟩
  rw [Fintype.card_pi, Finset.prod_coe_sort {m} fun n => Fintype.card (Fin (CoordinateAlphabet.size n)),
    Finset.prod_singleton, Fintype.card_fin]
  show q - 2 + 2 = q
  omega

/-- **Fresh uniform coordinates away from a block** (ours; release `finsuppIdentity`). -/
theorem freshUniform_own : OwnAbc.S07G1.SplitOwn.FreshUniform := by
  intro Γ _ _ I
  obtain ⟨J, hd, card⟩ := freshBlock I (Fintype.card_pos (α := Γ))
  let e := Fintype.equivOfCardEq card
  refine ⟨fun ω => e (res J ω), J, hd, ⟨⟨J, fun x y h => congrArg e (funext fun n => h n.1 (Finset.mem_coe.2 n.2))⟩,
    fun c => ?_⟩, ?_⟩
  · have : {ω | e (res J ω) = c} = {ω | res J ω ∈ ({e.symm c} : Finset (Cube J))} :=
      Set.ext fun ω => by simp [Equiv.apply_eq_iff_eq_symm_apply]
    show productUniformMeasure.real {ω | e (res J ω) = c} = 1 / Fintype.card Γ
    rw [this, cyl, Finset.card_singleton, card, Nat.cast_one]
  · refine Setoid.ext fun a b => ?_
    show e (res J a) = e (res J b) ↔ (fun n : J => a n) = (fun n : J => b n)
    exact e.injective.eq_iff

end OwnAbc.S07G1.CylOwn

section Audit
open OwnAbc.S07G1.CylOwn
#g1_direct cyl freshUniform_own
#g1_proof cyl freshUniform_own
end Audit
