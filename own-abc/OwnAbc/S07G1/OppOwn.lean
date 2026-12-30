import OwnAbc.S07G1.SplitOwn

/-!
# Gaussian groundwork G6b: the box-sum opposite pair, rebuilt

The opposite pair of the truncated entropy sum (release `matrixSpanRange`, IsGoodRule.lean), re-derived with every
release lemma it cites as an explicit leaf. Two kinds of leaves:
* `OL`: the release lemmas the argument cites, their types copied verbatim (`type_of%`); almost all are CAT(0) box
  algebra and partition-path bookkeeping (opposite pairs, `⊞₂`, cancellation against pairs, closures);
* `SL`: the leaves of `SplitOwn` (fresh coordinates, homogeneity, block splitting, fixed vectors), whose layers are ours.
The Gaussian inputs stay `OppFacts`/`OrthFacts` (ours since G3). The argument:
1. represent the uniform residue `E` as a renamed coordinate block (`indRange_of`);
2. for each digit `i < j`, split the block into the low digits and the rest (`zModSplit_of`); the low digits' entropy
   filtration and the rest's form an opposite pair which every digit-fixed vector cancels against
   (`digitPair`);
3. box-sum these pairs over the digits (`boxPairs`): the box sum is again an opposite pair, polar to invariants, and
   cancels everything each summand cancels;
4. the digit filtrations are fixed by the digit's stabiliser, so they cancel (`oppositeFrom_of`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace OwnAbc.S07G1.OppOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
open ArithmeticProofFramework.ResidueGeometry.G1Copy ArithmeticProofFramework.ResidueGeometry.G3Copy
open OwnAbc.S07G1.SplitOwn

/-- (OL) release lemmas the construction cites, types verbatim. -/
class OL : Prop where
  pEqZ2 : type_of% @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.polynomialIdentityEqZMod_2
  powEqZMod : type_of% @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.powEqZMod
  evalIffSmul6 : type_of% @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.evalIffSmul_6
  zMod17 : type_of% @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.zMod_17
  indepZMod : type_of% @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.indepZMod
  zMod134 : type_of% @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.zMod_134
  zModId40 : type_of% @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.zModIdentity_40
  zMod46 : type_of% @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.zMod_46
  smat3 : type_of% @ArithmeticProofFramework.ResidueGeometry.submoduleMatrix_3
  locComp : type_of% @ArithmeticProofFramework.ResidueGeometry.Loc.comp
  sbSpan : type_of% @ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData.spanInProof
  sbZero : type_of% @ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData.zero
  sbBox : type_of% @ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData.box
  eqvU : type_of% @ArithmeticProofFramework.ResidueGeometry.Eqv.aevalEqU
  indepMono : type_of% @ArithmeticProofFramework.ResidueGeometry.Indep.mono
  leAnti : type_of% @ArithmeticProofFramework.ResidueGeometry.leAntisymmSetoidBoundEq
  fixOn : type_of% @ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer.on
  fixMono : type_of% @ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer.mono
  polG : type_of% @ArithmeticProofFramework.ResidueGeometry.IsPolarToInvariants.g
  indStep : type_of% @ArithmeticProofFramework.ResidueGeometry.indStep
  setoid13 : type_of% @ArithmeticProofFramework.ResidueGeometry.setoidInProof_13
  isoSmul : type_of% @ArithmeticProofFramework.ResidueGeometry.isometrySmulLipschitzWithEq
  ssId2 : type_of% @ArithmeticProofFramework.ResidueGeometry.submoduleSizeIdentity_2
  unionId2 : type_of% @ArithmeticProofFramework.ResidueGeometry.unionIdentity_2
  unionId7 : type_of% @ArithmeticProofFramework.ResidueGeometry.unionIdentity_7
  vbId3 : type_of% @ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.valuationBoundIdentity_3
  distLe2 : type_of% @ArithmeticProofFramework.ResidueGeometry.distLeRange_2
  moveSubset : type_of% @ArithmeticProofFramework.ResidueGeometry.moveSubset
  monoSUL : type_of% @ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.subringInProof_3.monoSubsetUnionLeft
  isTop : type_of% @ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.Is.top
  subBack : type_of% @ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.subIdentityBackEq
  sEqStep : type_of% @ArithmeticProofFramework.L2Filtration.IsOpposite.sEqStep.{0}
  iBox : type_of% @ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData.box.{0}
  iSymm : type_of% @ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData.symm.{0}
  iMatBound : type_of% @ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData.matrixBound.{0}
  iStep : type_of% @ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData.stepCondition.{0}
  iEquiv0 : type_of% @ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData.equivEqZero.{0}
  evalIff2 : type_of% @ArithmeticProofFramework.RadialMetricAction.evalIff_2.{0}
  boxEqTop : type_of% @ArithmeticProofFramework.RadialMetricAction.boxEqTop.{0}
  matEq0_2 : type_of% @ArithmeticProofFramework.RadialMetricAction.matrixEqZero_2.{0}
  matHn : type_of% @ArithmeticProofFramework.RadialMetricAction.matrixIdentityHnEq.{0}
  boxMid : type_of% @ArithmeticProofFramework.RadialMetricAction.boxMidIdentityEq.{0}
  matId : type_of% @ArithmeticProofFramework.RadialMetricAction.matrixIdentity.{0}
  val12 : type_of% @ArithmeticProofFramework.RadialMetricAction.valueEqZero_12.{0}
  matId2 : type_of% @ArithmeticProofFramework.RadialMetricAction.matrixIdentity_2.{0}
  isClosed6 : type_of% @ArithmeticProofFramework.RadialMetricAction.isClosedInProof_6.{0}
  isClosedProj : type_of% @ArithmeticProofFramework.RadialMetricAction.isClosedProjIdentity.{0}
  pMove6 : type_of% @ArithmeticProofFramework.PartitionPath.moveIdentity_6
  pFinMove : type_of% @ArithmeticProofFramework.PartitionPath.IsFinitelySupportedFiltration.move
  pZeroLe : type_of% @ArithmeticProofFramework.PartitionPath.zeroLeOneMove
  pSub2 : type_of% @ArithmeticProofFramework.PartitionPath.submoduleCondition_2
  pAeval6 : type_of% @ArithmeticProofFramework.PartitionPath.aevalIff_6
  pAevalX : type_of% @ArithmeticProofFramework.PartitionPath.aevalIffEqX
  pAddComm : type_of% @ArithmeticProofFramework.PartitionPath.add_comm'
  fSubClos : type_of% @ArithmeticProofFramework.FiniteMassSubmoduleSystem.subIffClosureSubset.{0}
  fImpMono : type_of% @ArithmeticProofFramework.FiniteMassSubmoduleSystem.impMonoSubset.{0}
  fSMem3 : type_of% @ArithmeticProofFramework.FiniteMassSubmoduleSystem.sMembership_3.{0}
  fProj3 : type_of% @ArithmeticProofFramework.FiniteMassSubmoduleSystem.projInProof_3.{0}
  denseNe : type_of% @ArithmeticProofFramework.GaussianGeometry.IsDense.exists_ne_zero_ne_one
  projMem : type_of% @ArithmeticProofFramework.IsCompleteCAT0.projMembership.{0}
  dist14 : type_of% @ArithmeticProofFramework.IsCompleteCAT0.distBound_14.{0}
  matEq0 : type_of% @ArithmeticProofFramework.RadialMetricAction.matrixEqZero.{0}
  isoI : type_of% @ArithmeticProofFramework.GaussianGeometry.instIsIsometricSMulSubtypePermSampleSpaceMixedAlphabetIndexMemSubgroupRenamingGroupFM
  smulC : type_of% @ArithmeticProofFramework.ResidueGeometry.instSMulCommClassSubtypePermSampleSpaceMixedAlphabetIndexMemSubgroupMixedRenamingGroupNNRealFM

/-- Renamings act by isometries (taken from `OL`, so that it is a leaf). -/
instance (priority := high) isoInst [OL] {K : Type} [Field K] (A : GaussianGeometry K) :
    IsIsometricSMul (renamingGroup MixedAlphabetIndex) A.M.F := OL.isoI A
/-- Renamings commute with scalars (taken from `OL`). -/
instance (priority := high) smulInst [OL] {K : Type} [Field K] (A : GaussianGeometry K) :
    SMulCommClass mixedRenamingGroup NNReal A.M.F := OL.smulC A

/-- (SL) the leaves of `SplitOwn`. -/
class SL : Prop where
  fu : FreshUniform
  hg : Homog
  hi : HomogIs
  di : DisjIndep
  id : IsDep
  lp : LocPair
  dl : DisjLocSet
  ml : MoveLocSet
  uk : UnionKer
  pu : PairUniform
  du : DigitsUnif
  de : DigitExt
  fi : FixInt
  ic : IntCongr
  fc : FixCongr
  im : IntMono
  te : TopEq
  fo : FixOn
  oc : OnCoord
  on : OnNeg

section Main
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [OppFacts W] [OL] [SL] {I J : Finset MixedAlphabetIndex}

/-! ## Coordinate pairs of disjoint blocks -/

theorem sz25 {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (hd : Disjoint I J) :
    IdealIndRenameBindData (entropyFiltration W (submoduleSize J)) (negCoordinateFiltration W J) (W.F x) :=
  (congrArg₂ (· + ·) (OppFacts.dp h (SL.oc J) hd) (OppFacts.dp h (SL.on J) hd)).trans (add_zero 0)

theorem unionId (hd : Disjoint I J) :
    negCoordinateFiltration W I = entropyFiltration W (submoduleSize J) ⊞₂ negCoordinateFiltration W (I ∪ J) := by
  rw [OL.unionId2 hd, OL.boxMid (entropyFiltration W (submoduleSize J))]
  exact (OL.iEquiv0 ((OL.boxMid _ _).trans (OppFacts.op J)) (OL.iSymm (sz25 (SL.on I) hd))).symm

theorem topEqSS (hd : Disjoint I J) :
    entropyFiltration W (submoduleSize I) = entropyFiltration W (submoduleSize (I ∪ J)) ⊞₂ negCoordinateFiltration W J := by
  rw [OL.ssId2 hd]
  exact (OL.iEquiv0 (OppFacts.op J) (sz25 (SL.oc I) hd)).symm

theorem addId13 (I J : Finset MixedAlphabetIndex) :
    (PartitionPath.F (coordinatePartition I)).add (PartitionPath.F (coordinatePartition J)) =
      PartitionPath.F (coordinatePartition (I ∪ J)) := by
  funext t
  simp only [PartitionPath.add, PartitionPath.F, show coordinatePartition (I ∪ J) = _ from SL.uk I J]
  split_ifs <;> simp

theorem scId4 (I J : Finset MixedAlphabetIndex) :
    (PartitionPath.negativeStep ⊤ I).add (PartitionPath.negativeStep ⊤ J) = PartitionPath.negativeStep ⊤ (I ∪ J) := by
  funext t
  simp only [PartitionPath.add, PartitionPath.negativeStep, OL.unionId7, top_inf_eq]
  split_ifs with h₀ h₁ h₁
  exacts [bot_sup_eq _, rfl, absurd (h₁.trans (by norm_num)) h₀, top_inf_eq _]

theorem sz10 {S : W.M.Sub Unit}
    (h : S ∈ W.M.genClosure (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) Unit) :
    L2Filtration.PairingsCancelAt (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) S := by
  refine OL.fSubClos (OppFacts.op (W := W) I) (OppFacts.fm (W := W) I) ?_ h
  rintro _ ⟨x, a, -, on, rfl⟩
  have := OppFacts.vb (W := W) on (OL.pAeval6 (I := ∅)) (Finset.disjoint_empty_right I) a
  rwa [OL.pAevalX] at this

theorem sz5 {S : W.M.Sub Unit} (h : StepIntegrableCondition_2 W I S) :
    L2Filtration.PairingsCancelAt (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) S := by
  refine OL.fSubClos (OppFacts.op (W := W) I) (OppFacts.fm (W := W) I) ?_ h
  rintro _ ⟨J, hd, x, a, -, on, rfl⟩
  have := OppFacts.vb (W := W) OL.pAeval6 on hd a
  rwa [OL.pAddComm, OL.pAevalX] at this

/-- **A vector fixed off `I` cancels against `I`'s coordinate pair** (density step; release
`RenamingDisjointCondition.comapBound`). -/
theorem comapBound [W.IsDense] {y : W.M.F} (h : RenamingDisjointCondition I y) :
    L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) y := by
  obtain ⟨α, h₀, h₁⟩ := OL.denseNe (W := W)
  refine (OL.sEqStep (OppFacts.op I) y).2 ((OL.isClosed6 _ _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨J, z, near, -, uniform⟩ := OL.distLe2 y (half_pos hε)
  obtain ⟨D, hd, hJ⟩ : ∃ D, Disjoint I D ∧ J ⊆ I ∪ D := ⟨J \ I, Finset.disjoint_sdiff, by grind⟩
  have op := OppFacts.op (W := W) (I ∪ D)
  have cc := OL.isClosedProj op
  have hz : IdealIndRenameBindData (entropyFiltration W (submoduleSize (I ∪ D))) (negCoordinateFiltration W (I ∪ D)) z :=
    (OL.sEqStep op z).1 fun t => sz10 (OL.fImpMono (OL.moveSubset hJ) (OL.fSMem3 (uniform t)))
  have top : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize D)) (negCoordinateFiltration W D)
      (entropyFiltration W (submoduleSize (I ∪ D))) := by
    have := OppFacts.vb (W := W) (SL.oc D) (SL.oc I) hd.symm
    rwa [addId13, Finset.union_comm] at this
  have neg : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize D)) (negCoordinateFiltration W D)
      (negCoordinateFiltration W (I ∪ D)) := by
    have := OppFacts.vb (W := W) (SL.on D) (SL.on I) hd.symm
    rwa [scId4, Finset.union_comm] at this
  have cz := OL.fProj3 h₀ h₁ (OppFacts.op D) (OppFacts.fm D) op top neg
    fun t => sz5 (SL.fi h hd.symm t)
  rw [OL.sEqStep (OppFacts.op D)] at top neg cz
  refine ⟨proj _ y, ?_, ((OL.dist14 cc y hz).trans near).trans_lt (half_lt_self hε)⟩
  rw [Set.mem_ofPred_eq, topEqSS hd, unionId hd, OL.boxMid (entropyFiltration W (submoduleSize D))]
  exact (OL.matHn ((OL.boxMid _ _).trans (OppFacts.op D)) op (OL.iSymm top) (OL.iSymm neg)).2 _ (OL.iSymm cz)
    (OL.projMem cc y)

/-! ## Represented blocks (release MoveMulUnionComm.lean) -/

theorem topOpp (B : FamElimInrDepNilData) : L2Filtration.IsOpposite (B.top W) (B.existsCharZeroIsAlgClosed W) := by
  rw [SL.te B]
  exact OL.setoid13 B.g (OppFacts.op B.I)

theorem topSplit {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.existsCharZeroIsAlgClosed W = B₁.existsCharZeroIsAlgClosed W ⊞₂ B₂.existsCharZeroIsAlgClosed W ∧
      B₁.existsCharZeroIsAlgClosed W = B₂.top W ⊞₂ B.existsCharZeroIsAlgClosed W := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  have top : ∀ {B : FamElimInrDepNilData} {I}, B.existsArithmeticAbelianHeights = (FamElimInrDepNilData.mk g I).existsArithmeticAbelianHeights →
      B.top W = g • entropyFiltration W (submoduleSize I) := fun {B I} e => by
    show W.F (PartitionPath.F B.existsArithmeticAbelianHeights) = _
    rw [e]
    exact SL.te (FamElimInrDepNilData.mk g I)
  have neg : ∀ {B : FamElimInrDepNilData} {I}, B.evalEqFderiv = (FamElimInrDepNilData.mk g I).evalEqFderiv →
      B.existsCharZeroIsAlgClosed W = g • negCoordinateFiltration W I := fun e => OL.subBack e
  rw [top v, top v₁, top v₂, neg c, neg c₁, neg c₂, ← OL.isoSmul, ← OL.isoSmul, ← OL.isoSmul, ← OL.ssId2 hd,
    ← unionId hd, ← OL.unionId2 hd]
  exact ⟨rfl, rfl, rfl⟩

theorem cancelMoved {B : FamElimInrDepNilData} {y : W.M.F}
    (h : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize B.I)) (negCoordinateFiltration W B.I) (B.g⁻¹ • y)) :
    L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y := by
  have := OL.indStep B.g h
  rwa [smul_inv_smul, ← SL.te] at this

theorem cancelInt {B : FamElimInrDepNilData} {y : W.M.F} (h : B.subalgebraMvPolynomial W y) :
    L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y :=
  cancelMoved fun t => sz5 (h t)

theorem cancelFix [W.IsDense] {B : FamElimInrDepNilData} {y : W.M.F} (h : B.subringInProof_3 y) :
    L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y :=
  cancelMoved (comapBound h)

theorem topPolar (B : FamElimInrDepNilData) :
    IsPolarToInvariants (B.top W) ∧ IsPolarToInvariants (B.existsCharZeroIsAlgClosed W) := by
  refine ⟨OppFacts.polF ?_, OL.polG (OppFacts.polF ⟨B.I, SL.on B.I⟩) B.g⟩
  show (PartitionPath.F (SamplePartition.move B.g.1 (coordinatePartition B.I))).IsFinitelySupportedFiltration
  rw [← OL.pMove6]
  exact OL.pFinMove ⟨B.I, SL.oc B.I⟩ B.g.2

/-! ## Cancellation against invariants and box sums of opposite pairs (release MatrixCondition.lean, Matrix.lean) -/
section Orth
variable [OrthFacts W]
theorem cancelInv {a a' q : W.M.F} (h : L2Filtration.IsOpposite a a') (ha : IsPolarToInvariants a ∧ SubmoduleMatrixSubmoduleSize_2 a)
    (ha' : IsPolarToInvariants a' ∧ SubmoduleMatrixSubmoduleSize_2 a') (hp : IsRenamingInvariant q) :
    L2Filtration.PairingsCancelOnSteps a a' q ∧ conePairing a q = 0 ∧ conePairing a' q = 0 := by
  have e := OrthFacts.oi ha.1 ha.2 hp
  have e' := OrthFacts.oi ha'.1 ha'.2 hp
  exact ⟨(OL.sEqStep h q).2 (by rw [OL.matId q, OL.matId q, e, e', add_zero]), e, e'⟩
theorem pairLin {a a' x q : W.M.F} (h : L2Filtration.IsOpposite a a') (hx : IdealIndRenameBindData a a' x)
    (hp : IdealIndRenameBindData a a' q) (c : ℝ≥0) :
    conePairing (x ⊞₂ c • a) q = conePairing x q + c * conePairing a q := by
  rw [OL.matId, OL.iMatBound (OL.val12 h c) (OL.iStep hx c) (OL.iStep hp c), OL.matId2, OL.matId q, OL.matId q]
theorem polarShift {a a' x : W.M.F} (h : L2Filtration.IsOpposite a a') (ha : IsPolarToInvariants a ∧ SubmoduleMatrixSubmoduleSize_2 a)
    (ha' : IsPolarToInvariants a' ∧ SubmoduleMatrixSubmoduleSize_2 a') (hx : IsPolarToInvariants x)
    (hk : L2Filtration.PairingsCancelOnSteps a a' x) (c : ℝ≥0) : IsPolarToInvariants (x ⊞₂ c • a) ∧ IsPolarToInvariants (x ⊞₂ c • a') := by
  have h' : L2Filtration.IsOpposite a' a := (OL.boxMid a' a).trans h
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩ <;> obtain ⟨k, e, e'⟩ := cancelInv h ha ha' hq
  · rw [pairLin h ((OL.sEqStep h x).1 hk) ((OL.sEqStep h q).1 k), e, mul_zero, add_zero]
    exact hx q hq
  · rw [pairLin h' (OL.iSymm ((OL.sEqStep h x).1 hk)) (OL.iSymm ((OL.sEqStep h q).1 k)), e', mul_zero, add_zero]
    exact hx q hq

/-- **Box sums of mutually cancelling opposite pairs** (release `spanMatrixCondition`). -/
theorem boxPairs {σ : Type} (s : Finset σ) {n n' : σ → W.M.F} (opp : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, IdealIndRenameBindData (n i) (n' i) (n l) ∧ IdealIndRenameBindData (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, IsPolarToInvariants (n i) ∧ SubmoduleMatrixSubmoduleSize_2 (n i)) (hn' : ∀ i ∈ s, IsPolarToInvariants (n' i) ∧ SubmoduleMatrixSubmoduleSize_2 (n' i)) :
    boxSum s n ⊞₂ boxSum s n' = 0 ∧ IsPolarToInvariants (boxSum s n) ∧ IsPolarToInvariants (boxSum s n') ∧
      ∀ z, (∀ i ∈ s, IdealIndRenameBindData (n i) (n' i) z) → IdealIndRenameBindData (boxSum s n) (boxSum s n') z := by
  simp only [← Finset.mem_toList] at opp comm hn hn' ⊢
  unfold boxSum
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s.toList) →
      (∀ i ∈ s.toList, IdealIndRenameBindData (n i) (n' i) ((l.map n).foldr (· ⊞₂ ·) 0) ∧
        IdealIndRenameBindData (n i) (n' i) ((l.map n').foldr (· ⊞₂ ·) 0)) ∧
      (l.map n).foldr (· ⊞₂ ·) 0 ⊞₂ (l.map n').foldr (· ⊞₂ ·) 0 = 0 ∧ IsPolarToInvariants ((l.map n).foldr (· ⊞₂ ·) 0) ∧
      IsPolarToInvariants ((l.map n').foldr (· ⊞₂ ·) 0) ∧ ∀ z, (∀ i ∈ s.toList, IdealIndRenameBindData (n i) (n' i) z) →
        IdealIndRenameBindData ((l.map n).foldr (· ⊞₂ ·) 0) ((l.map n').foldr (· ⊞₂ ·) 0) z from (this _ fun _ hi => hi).2
  intro l hl
  induction l with
  | nil =>
    refine ⟨fun _ _ => ⟨OL.evalIff2 _ _, OL.evalIff2 _ _⟩, OL.boxEqTop _, fun q _ => (OL.matEq0_2 q).le,
      fun q _ => (OL.matEq0_2 q).le, fun z _ => ?_⟩
    show conePairing z 0 + conePairing z 0 = 0
    rw [OL.matEq0, add_zero]
  | cons a l ih =>
    obtain ⟨cl, sum0, pol, pol', both0⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    have ha := hl a List.mem_cons_self
    obtain ⟨sum, both⟩ := OL.matHn (opp a ha) sum0 (cl a ha).1 (cl a ha).2
    have shift : ∀ {x : W.M.F}, IsPolarToInvariants x → IdealIndRenameBindData (n a) (n' a) x →
        IsPolarToInvariants (x ⊞₂ n a) ∧ IsPolarToInvariants (x ⊞₂ n' a) := fun hx k => by
      have := polarShift (opp a ha) (hn a ha) (hn' a ha) hx ((OL.sEqStep (opp a ha) _).2 k) 1
      rwa [one_smul, one_smul] at this
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons]
    refine ⟨fun i hi => ⟨OL.iBox (opp i hi) (comm i hi a ha).1 (cl i hi).1,
      OL.iBox (opp i hi) (comm i hi a ha).2 (cl i hi).2⟩, ?_⟩
    rw [OL.boxMid (n a), OL.boxMid (n' a)]
    exact ⟨sum, (shift pol (cl a ha).1).1, (shift pol' (cl a ha).2).2, fun z hz => both z (hz a ha) (both0 z hz)⟩
end Orth

/-! ## Digit blocks (release VarInsertSubsetIff.lean) -/
section Digits
variable {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} {s : Finset ℕ}
theorem entInsert (hE : IsUniformLocal E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    entropyFiltration W (zMod_30 p (insert a s) E) = entropyFiltration W (digitAt p a ∘ E) ⊞₂ entropyFiltration W (zMod_30 p s E) := by
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  have ind := OL.indepMono (OL.indepZMod hE (s := {a}) (by simpa using ha') hs' (by simpa))
    (OL.zMod134 (i := a) (by simp)) fun _ _ e => e
  rw [← OppFacts.indep ind]
  refine OL.leAnti (OL.zModId40.2 fun _ _ e i hi => ?_) (OL.zMod46 fun _ _ e =>
    Prod.ext (e a (by simp)) (funext fun i => e i (by simp)))
  rcases Finset.mem_insert.1 hi with rfl | hi
  exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨i, hi⟩]
theorem entEmpty : entropyFiltration W (zMod_30 p ∅ E) = 0 := by
  rw [← OppFacts.zero (W := W)]
  exact OL.leAnti (OL.zModId40.2 (by simp)) fun _ _ _ => rfl
theorem entMem (hE : IsUniformLocal E) {𝒦 : Set W.M.F} (h : SmulBoxSpanDisjointUnionRightData 𝒦)
    (hd : ∀ i < j, entropyFiltration W (digitAt p i ∘ E) ∈ 𝒦) (hs : s ⊆ Finset.range j) : entropyFiltration W (zMod_30 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact entEmpty (W := W) (E := E) ▸ OL.sbZero h
  | insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
    rw [entInsert hE ha hs]
    exact OL.sbBox h _ (hd a (by simpa using ha')) _ (ih hs')

variable [W.IsDense]
/-- **The digit pair**: low digits against the rest of the block (release `matrixConditionSubmoduleMatrix_4`). -/
theorem digitPair (hE : IsUniformLocal E) {B : FamElimInrDepNilData} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = entropyFiltration W (zMod_30 p s E)) (hn' : n' = entropyFiltration W (zMod_30 p (Finset.range j \ s) E) ⊞₂ B.existsCharZeroIsAlgClosed W) :
    n ⊞₂ n' = 0 ∧ (IsPolarToInvariants n ∧ SubmoduleMatrixSubmoduleSize_2 n) ∧ (IsPolarToInvariants n' ∧ SubmoduleMatrixSubmoduleSize_2 n') ∧
      (∀ i < j, ∀ y, IsFixedByStabilizer (digitAt p i ∘ E) y → IdealIndRenameBindData n n' y) ∧
      IdealIndRenameBindData n n' (B.existsCharZeroIsAlgClosed W) ∧ ∀ y, B.subalgebraMvPolynomial W y → IdealIndRenameBindData n n' y := by
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := zModSplit_of SL.fu SL.hi SL.di SL.id SL.uk SL.pu SL.du SL.de hE hB hs
  obtain ⟨-, neg, hNeg⟩ := topSplit (W := W) split
  rw [← OL.isTop h₁] at hn
  rw [← OL.isTop h₂, ← hNeg] at hn'
  subst hn hn'
  have fixB : ∀ y : W.M.F, B₁.subringInProof_3 y → IdealIndRenameBindData (B₁.top W) (B₁.existsCharZeroIsAlgClosed W) y :=
    fun y hy => (OL.sEqStep (topOpp B₁) y).1 (cancelFix hy)
  have intB : ∀ y : W.M.F, B₁.subalgebraMvPolynomial W y → IdealIndRenameBindData (B₁.top W) (B₁.existsCharZeroIsAlgClosed W) y :=
    fun y hy => (OL.sEqStep (topOpp B₁) y).1 (cancelInt hy)
  have st₁ := subringTop_of SL.te SL.fo SL.oc SL.on (W := W) B₁
  have st₂ := subringTop_of SL.te SL.fo SL.oc SL.on (W := W) B₂
  refine ⟨topOpp B₁, ⟨(topPolar B₁).1, OL.monoSUL st₁.1⟩, ⟨(topPolar B₁).2, OL.monoSUL st₁.2⟩,
    fun i hi y hy => ?_, ?_, fun y hy => intB y (halfInt_of SL.ic SL.im split hy)⟩
  · by_cases h : i ∈ s
    · exact fixB y (OL.fixOn (OL.fixMono hy (OL.zMod134 h)) h₁.ge)
    · exact intB y (crossInt_of SL.fi SL.ic SL.fc split (OL.fixOn (OL.fixMono hy (OL.zMod134 (by simp [h, hi]))) h₂.ge))
  · rw [neg]
    exact OL.iBox (topOpp B₁) (fixB _ st₁.2) (intB _ (crossInt_of SL.fi SL.ic SL.fc split st₂.2))
end Digits

/-! ## The opposite pair of the truncated entropy sum (release IsGoodRule.lean) -/
section Rule
variable [W.IsDense] [OrthFacts W] {D : PrimeDigitModel W}
theorem digitFix {j i : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : IsBoundedWeight p γ) : IsFixedByStabilizer (digitAt p i ∘ E) (D.weightedFiltration γ (digitAt p i ∘ E)) :=
  OL.eqvU (D.eqv γ hγ) (OL.zMod17 hE hi)

/-- **The truncated entropy sum has an opposite partner, against which every digit filtration cancels step by step**
(release `matrixSpanRange`). -/
theorem truncOpp {j : ℕ} {B : FamElimInrDepNilData} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) (hB : B.Is E) :
    L2Filtration.IsOpposite (truncEntropySum W j E) (spanRange_15 W j B E) ∧
      ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (γ i)) →
        L2Filtration.PairingsCancelOnSteps (truncEntropySum W j E) (spanRange_15 W j B E) (digitFiltration D j γ E) := by
  have dp := fun i (hi : i ∈ Finset.range j) => digitPair (W := W) hE hB (Finset.range_subset_range.2 (Finset.mem_range.1 hi).le)
    (OL.pEqZ2 (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.existsCharZeroIsAlgClosed W) (OL.powEqZMod (Finset.mem_range.1 hi).le))
  obtain ⟨opp, -, -, cancel⟩ := boxPairs (Finset.range j) (fun i hi => (dp i hi).1)
    (fun i hi k hk => by
      obtain ⟨o, -, -, digit, neg, -⟩ := dp i hi
      have mem := fun s => entMem hE (s := s) (OL.evalIffSmul6 o) fun a ha => digit a ha _ (OL.smat3 (OL.locComp hE.1 _))
      rw [OL.pEqZ2 (Finset.mem_range.1 hk).le, OL.powEqZMod (Finset.mem_range.1 hk).le]
      exact ⟨mem _ (Finset.range_subset_range.2 (Finset.mem_range.1 hk).le), OL.iBox o (mem _ Finset.sdiff_subset) neg⟩)
    (fun i hi => (dp i hi).2.1) fun i hi => (dp i hi).2.2.1
  have o : L2Filtration.IsOpposite (truncEntropySum W j E) (spanRange_15 W j B E) := opp
  refine ⟨o, fun γ hγ => (OL.sEqStep o _).2 (cancel _ fun i hi => ?_)⟩
  exact OL.sbSpan (OL.evalIffSmul6 (dp i hi).1) fun a ha => (dp i hi).2.2.2.1 a (Finset.mem_range.1 ha) _
    (digitFix hE (Finset.mem_range.1 ha) (hγ a))
end Rule

end Main

/-- **(OppositeFrom), ours down to the `OL`/`SL` leaves.** -/
theorem oppositeFrom_of (ol : OL) (sl : SL) : OwnAbc.S07G1.Opp.OppositeFrom := by
  intro p _ W _ o f D j E hE
  haveI := ol
  haveI := sl
  obtain ⟨B, hB⟩ := indRange_of sl.fu sl.hg sl.di sl.id sl.lp sl.dl sl.ml hE
  exact ⟨_, (truncOpp (D := D) hE hB).1, (truncOpp (D := D) hE hB).2⟩

/-! ## Leaves discharged by the release (measurement only) -/
theorem ol_imp : OL where
  pEqZ2 := @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.polynomialIdentityEqZMod_2
  powEqZMod := @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.powEqZMod
  evalIffSmul6 := @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.evalIffSmul_6
  zMod17 := @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.zMod_17
  indepZMod := @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.indepZMod
  zMod134 := @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.zMod_134
  zModId40 := @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.zModIdentity_40
  zMod46 := @ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.zMod_46
  smat3 := @ArithmeticProofFramework.ResidueGeometry.submoduleMatrix_3
  locComp := @ArithmeticProofFramework.ResidueGeometry.Loc.comp
  sbSpan := @ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData.spanInProof
  sbZero := @ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData.zero
  sbBox := @ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData.box
  eqvU := @ArithmeticProofFramework.ResidueGeometry.Eqv.aevalEqU
  indepMono := @ArithmeticProofFramework.ResidueGeometry.Indep.mono
  leAnti := @ArithmeticProofFramework.ResidueGeometry.leAntisymmSetoidBoundEq
  fixOn := @ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer.on
  fixMono := @ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer.mono
  polG := @ArithmeticProofFramework.ResidueGeometry.IsPolarToInvariants.g
  indStep := @ArithmeticProofFramework.ResidueGeometry.indStep
  setoid13 := @ArithmeticProofFramework.ResidueGeometry.setoidInProof_13
  isoSmul := @ArithmeticProofFramework.ResidueGeometry.isometrySmulLipschitzWithEq
  ssId2 := @ArithmeticProofFramework.ResidueGeometry.submoduleSizeIdentity_2
  unionId2 := @ArithmeticProofFramework.ResidueGeometry.unionIdentity_2
  unionId7 := @ArithmeticProofFramework.ResidueGeometry.unionIdentity_7
  vbId3 := @ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.valuationBoundIdentity_3
  distLe2 := @ArithmeticProofFramework.ResidueGeometry.distLeRange_2
  moveSubset := @ArithmeticProofFramework.ResidueGeometry.moveSubset
  monoSUL := @ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.subringInProof_3.monoSubsetUnionLeft
  isTop := @ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.Is.top
  subBack := @ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.subIdentityBackEq
  sEqStep := @ArithmeticProofFramework.L2Filtration.IsOpposite.sEqStep
  iBox := @ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData.box
  iSymm := @ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData.symm
  iMatBound := @ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData.matrixBound
  iStep := @ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData.stepCondition
  iEquiv0 := @ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData.equivEqZero
  evalIff2 := @ArithmeticProofFramework.RadialMetricAction.evalIff_2
  boxEqTop := @ArithmeticProofFramework.RadialMetricAction.boxEqTop
  matEq0_2 := @ArithmeticProofFramework.RadialMetricAction.matrixEqZero_2
  matHn := @ArithmeticProofFramework.RadialMetricAction.matrixIdentityHnEq
  boxMid := @ArithmeticProofFramework.RadialMetricAction.boxMidIdentityEq
  matId := @ArithmeticProofFramework.RadialMetricAction.matrixIdentity
  val12 := @ArithmeticProofFramework.RadialMetricAction.valueEqZero_12
  matId2 := @ArithmeticProofFramework.RadialMetricAction.matrixIdentity_2
  isClosed6 := @ArithmeticProofFramework.RadialMetricAction.isClosedInProof_6
  isClosedProj := @ArithmeticProofFramework.RadialMetricAction.isClosedProjIdentity
  pMove6 := @ArithmeticProofFramework.PartitionPath.moveIdentity_6
  pFinMove := @ArithmeticProofFramework.PartitionPath.IsFinitelySupportedFiltration.move
  pZeroLe := @ArithmeticProofFramework.PartitionPath.zeroLeOneMove
  pSub2 := @ArithmeticProofFramework.PartitionPath.submoduleCondition_2
  pAeval6 := @ArithmeticProofFramework.PartitionPath.aevalIff_6
  pAevalX := @ArithmeticProofFramework.PartitionPath.aevalIffEqX
  pAddComm := @ArithmeticProofFramework.PartitionPath.add_comm'
  fSubClos := @ArithmeticProofFramework.FiniteMassSubmoduleSystem.subIffClosureSubset
  fImpMono := @ArithmeticProofFramework.FiniteMassSubmoduleSystem.impMonoSubset
  fSMem3 := @ArithmeticProofFramework.FiniteMassSubmoduleSystem.sMembership_3
  fProj3 := @ArithmeticProofFramework.FiniteMassSubmoduleSystem.projInProof_3
  denseNe := @ArithmeticProofFramework.GaussianGeometry.IsDense.exists_ne_zero_ne_one
  projMem := @ArithmeticProofFramework.IsCompleteCAT0.projMembership
  dist14 := @ArithmeticProofFramework.IsCompleteCAT0.distBound_14
  isoI := @ArithmeticProofFramework.GaussianGeometry.instIsIsometricSMulSubtypePermSampleSpaceMixedAlphabetIndexMemSubgroupRenamingGroupFM
  smulC := @ArithmeticProofFramework.ResidueGeometry.instSMulCommClassSubtypePermSampleSpaceMixedAlphabetIndexMemSubgroupMixedRenamingGroupNNRealFM
  matEq0 := @ArithmeticProofFramework.RadialMetricAction.matrixEqZero
theorem sl_imp : SL where
  fu := freshUniform_imp
  hg := homog_imp
  hi := homogIs_imp
  di := disjIndep_imp
  id := isDep_imp
  lp := locPair_imp
  dl := disjLocSet_imp
  ml := moveLocSet_imp
  uk := unionKer_imp
  pu := pairUniform_imp
  du := digitsUnif_imp
  de := digitExt_imp
  fi := fixInt_imp
  ic := intCongr_imp
  fc := fixCongr_imp
  im := intMono_imp
  te := topEq_imp
  fo := fixOn_imp
  oc := onCoord_imp
  on := onNeg_imp
theorem oppositeFrom_g6 : OwnAbc.S07G1.Opp.OppositeFrom := oppositeFrom_of ol_imp sl_imp

end OwnAbc.S07G1.OppOwn

section Audit
open OwnAbc.S07G1.OppOwn
#g1_direct oppositeFrom_of
#g1_proof oppositeFrom_of
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; ol_imp sl_imp oppositeFrom_g6 OwnAbc.S07G1.Opp.oppositeFrom_imp
end Audit
