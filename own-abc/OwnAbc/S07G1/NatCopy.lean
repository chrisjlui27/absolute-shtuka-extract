import OwnAbc.S07G1.WeylCopy

/-!
# Gaussian groundwork G12: centred step indicators (copied from release `NatAbs`, owned)

Leaf `NatAbs` of the orthogonality chain: the calculus of `ν(U) = 1_U − rank U` (release `natAbsInProof_14`):
renamings move it to `ν(gU)`, it stays fixed off a block when the vector it comes from does, independent `U, V` give
`⟨ν U, ν V⟩ = 0`, and `stepSub (ν U) S = rank (S ⊓ U^ι) − rank S · rank U` (via the shift formula
`natAbsIdentity_19C`, which uses the rank calculus of `SubCopy`). The definition `natAbsInProof_14` stays the
release's (statement vocabulary), unfolded only through our `rfl` lemma `naD`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace OwnAbc.S07G1.NatCopy
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction FiniteMassSubmoduleSystem
open SubmoduleSystem SubmoduleSystem.Sub OwnAbc.S07G1.SubCopy

section Shift
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{0} R} {ι : Type} [Fintype ι]

/-- `stepSub` of a shifted step indicator (ours; release `natAbsIdentity_19`, same proof over our rank calculus). -/
theorem natAbsIdentity_19C (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    stepSub ((L2Filtration.ofLatticeElement U).shift c) S = rank (M := M) (S ⊓ U.pow ι) + c * rank S := by
  cases isEmpty_or_nonempty ι
  · simp [ssD, stepSubEqZeroC, sIdentity_2 S ⊥, FiniteMassSubmoduleSystem.rank_bot]
  · have : (Fintype.card ι : ℝ) ≠ 0 := by simp
    have e : subInProof_49C ι ((L2Filtration.ofLatticeElement U).shift c) =
        (L2Filtration.ofLatticeElement (subInProof_147C ι U)).shift c := by
      rw [← L2Filtration.stepIdentityApplyIteEq _ (cardMulDivCancelLeftEqC ι) (subEqTop_18C ι)]; rfl
    have e' : val (subCard_2C S ⊓ subInProof_147C ι U) = rank (M := M) (S ⊓ U.pow ι) / Fintype.card ι :=
      subCardEqCardC (M := M) (S ⊓ U.pow ι)
    rw [cardIdentity_72C, e, L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentity_29,
      L2Filtration.matrixIdentityEq, e', subCardEqCardC]
    field_simp
end Shift

section W
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

theorem naD (U : W.M.Sub Unit) : natAbsInProof_14 U = (L2Filtration.ofLatticeElement U).shift (-rank U) := rfl

theorem na24 (g : mixedRenamingGroup) (U : W.M.Sub Unit) :
    g • natAbsInProof_14 U = natAbsInProof_14 ((W.act.hom g).app Unit U) := by
  rw [naD, naD, W.rank_act, W.arithmeticActionLeftMulMatrix, W.natAbsIdentity_3]
  exact congrArg (L2Filtration.shift · _)
    (L2Filtration.stepIdentityApplyIteEq _ (W.rank_act g Unit) ((W.act.hom g).app Unit).map_top' U)

theorem na691 (U : W.M.Sub Unit) (y : W.M.F) :
    conePairing (natAbsInProof_14 U) y = conePairing (L2Filtration.ofLatticeElement U) y - rank U * y.firstMoment := by
  rw [naD, L2Filtration.matrixIdentity_33]; ring

theorem na119 {U V : W.M.Sub Unit} (h : rank (U ⊓ V) = rank U * rank V) :
    conePairing (natAbsInProof_14 U) (natAbsInProof_14 V) = 0 := by
  have m : totalRank (W.M.Sub Unit) = 1 := W.mass
  rw [na691, naD, L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentity_29, L2Filtration.natAbsEqAdd,
    L2Filtration.matrixIdentityEq, L2Filtration.matrixIdentityEq, m]
  simp only [subCardEq, h]
  ring

end W

/-- **(NatAbs)** (ours; release `natAbs_imp` items). -/
theorem natAbs_own : OwnAbc.S07G1.Orth.NatAbs := fun {_ _ W} =>
  ⟨na24, fun h a g J hg hd => by rw [na24, ← W.stepEqAct, ← W.arithmeticActionLeftMulMatrix, h g J hg hd],
    fun h => na119 h, fun U S => by rw [naD, natAbsIdentity_19C]; ring, na691, fun x S => matrixIdentity_250 x S,
    fun U => SubmoduleSystem.Sub.nIdentity U⟩

end OwnAbc.S07G1.NatCopy

section Audit
open OwnAbc.S07G1.NatCopy
#g1_direct natAbs_own
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; natAbs_own OwnAbc.S07G1.Orth.natAbs_imp
end Audit
