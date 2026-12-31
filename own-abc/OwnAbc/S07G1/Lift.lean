import OwnAbc.S07G1.Weight
import OwnAbc.S07G1.FiltOwn

/-!
# Gaussian groundwork G2a: the last Gaussian leaf, (CancelSteps), from the chain law at lifts (ours)

Release `RenamingDisjointCondition.comapBound`: a vector `y` fixed off `I` has cancelling pairings, step by step,
against the coordinate filtration of `I` and its opposite. Its Gaussian inputs are three:
* `GaussianGeometry.matrixIdentity_249`: on a common chain the pairing is the entropy-profile pairing — ours here as
  `pairing_chain` (chain law at `(x, x')` with `p = √P`, `q = R/√P`, `r = √(Q − q²)`; Cauchy–Schwarz for profiles is
  a leaf);
* `GaussianGeometry.valuationBound_40`: `F (x + x')` cancels against the pair when `x` is on `I` and `x'` off it —
  ours as `cancel_lift` (lift `x` to both ends of `I`'s chain, `pairing_chain`, `pairing_disjoint`,
  `opposite_coord`);
* `normIdentity`: the coordinate filtration is centred — ours via `centred_radius`.
The rest of `comapBound` (density of step-generated subspaces, projection onto the cancelling cone) uses no Gaussian
fact; it is the leaf (CancelFrom), which takes the three inputs as hypotheses.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.S07G1.Lift
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Gauss OwnAbc.S07G1.Orth OwnAbc.S07G1.Weight
open scoped NNReal

/-- (ProfCS) **Cauchy–Schwarz for entropy profiles** (release `PartitionPath.valuationBoundBound_3`). -/
def ProfCS : Prop :=
  ∀ {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn I →
    x'.IsFiltrationOn I → PartitionPath.entropyProfilePairing I x x' ^ 2 ≤
      PartitionPath.entropyProfilePairing I x x * PartitionPath.entropyProfilePairing I x' x'

/-- (LiftPath) **A path on `I` sits on common chains with both ends of `I`'s coordinate chain, with opposite profile
pairings** (release `IsFiltrationOn.liftValuationBound`, `valuationEqZero`, `valuationBoundIdentity_4`, `_18`). -/
def LiftPath : Prop :=
  ∀ {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn I →
    PartitionPath.OnCommonChain I x (PartitionPath.F (coordinatePartition I)) ∧
    PartitionPath.OnCommonChain I x (PartitionPath.negativeStep ⊤ I) ∧
    PartitionPath.entropyProfilePairing I x (PartitionPath.F (coordinatePartition I)) +
      PartitionPath.entropyProfilePairing I x (PartitionPath.negativeStep ⊤ I) = 0

/-- (BoxCancel) **Cancelling against an opposite pair is closed under `⊞`, and then holds step by step** (release
`IdealIndRenameBindData.box`, `IsOpposite.sEqStep`). -/
def BoxCancel : Prop :=
  ∀ {L : Type} [CompleteRankLattice L] {a a' x x' : L2Filtration L}, L2Filtration.IsOpposite a a' → IdealIndRenameBindData a a' x →
    IdealIndRenameBindData a a' x' → L2Filtration.PairingsCancelOnSteps a a' (x ⊞₂ x')

/-- (CoordOn) **The coordinate filtration of `I` is a path on `I`** (release `PartitionPath.zeroLeOneMove`). -/
def CoordOn : Prop := ∀ I : Finset MixedAlphabetIndex, (PartitionPath.F (coordinatePartition I)).IsFiltrationOn I

/-- (CancelFrom) **Density step of `comapBound`, its Gaussian inputs as hypotheses** (release `submoduleSize_10`,
`submoduleSize_5`, `topEqSubmoduleSize`, `unionIdentity`, `RenamingDisjointCondition.comapBound`). -/
def CancelFrom : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense],
    (∀ {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn I →
      x'.IsFiltrationOn I' → Disjoint I I' →
      L2Filtration.PairingsCancelOnSteps (W.F (PartitionPath.F (coordinatePartition I)))
        (W.F (PartitionPath.negativeStep ⊤ I)) (W.F (x.add x'))) →
    (∀ I : Finset MixedAlphabetIndex, (W.F (PartitionPath.F (coordinatePartition I))).firstMoment = 0) →
    (∀ {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn I →
      x'.IsFiltrationOn I' → Disjoint I I' → conePairing (W.F x) (W.F x') = 0) →
    (∀ I : Finset MixedAlphabetIndex,
      L2Filtration.IsOpposite (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I)) →
    ∀ {I : Finset MixedAlphabetIndex} {y : W.M.F}, RenamingDisjointCondition I y →
      L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) y

/-! ## Ours -/

/-- **On a common chain the pairing is the profile pairing** (ours; release `GaussianGeometry.matrixIdentity_249`). -/
theorem pairing_chain (JE : JointExt) (PI : PairInt) (CS : ProfCS) {K : Type} [Field K] (W : GaussianGeometry K)
    {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (h : PartitionPath.OnCommonChain I x x') :
    conePairing (W.F x) (W.F x') = PartitionPath.entropyProfilePairing I x x' := by
  set P := PartitionPath.entropyProfilePairing I x x
  set Q := PartitionPath.entropyProfilePairing I x' x'
  set R := PartitionPath.entropyProfilePairing I x x'
  have hP : 0 ≤ P := profile_self_nonneg I
  have hQ : 0 ≤ Q := profile_self_nonneg I
  have cs : R ^ 2 ≤ P * Q := CS h.1 h.2.1
  rcases hP.eq_or_lt with hP0 | hP0
  · have hR : R = 0 := by
      have : R ^ 2 ≤ 0 := by rw [← hP0, zero_mul] at cs; exact cs
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm this (sq_nonneg R))
    have law := W.chain I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h 0 (√Q) 0 (by show (0:ℝ) ^ 2 = P; rw [← hP0]; ring)
      (by show 0 * √Q = R; rw [hR]; ring) (by show √Q ^ 2 + 0 ^ 2 = Q; rw [Real.sq_sqrt hQ]; ring)
    rw [pairing_of_tail JE PI law, hR, zero_mul]
  · have sP : √P ^ 2 = P := Real.sq_sqrt hP
    have pos : 0 < √P := Real.sqrt_pos.2 hP0
    have q2 : (R / √P) ^ 2 ≤ Q := by
      rw [div_pow, sP, div_le_iff₀ hP0]
      linarith
    have law := W.chain I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h (√P) (R / √P) (√(Q - (R / √P) ^ 2)) sP
      (by show √P * (R / √P) = R; field_simp)
      (by show (R / √P) ^ 2 + √(Q - (R / √P) ^ 2) ^ 2 = Q; rw [Real.sq_sqrt (by linarith)]; ring)
    rw [pairing_of_tail JE PI law]
    show √P * (R / √P) = R
    field_simp

/-- **`F (x + x')` cancels against the coordinate pair of `I`** (ours; release `GaussianGeometry.valuationBound_40`). -/
theorem cancel_lift (L : Leaves) (CS : ProfCS) (LP : LiftPath) (BC : BoxCancel) (CO : CoordOn) (NS : NegStep)
    (LZ : LiftZero) {p : ℕ} [Fact p.Prime] (W : ResidueGaussianGeometry p) {I I' : Finset MixedAlphabetIndex}
    {x x' : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') :
    L2Filtration.PairingsCancelOnSteps (W.F (PartitionPath.F (coordinatePartition I)))
      (W.F (PartitionPath.negativeStep ⊤ I)) (W.F (x.add x')) := by
  obtain ⟨c₁, c₂, sum⟩ := LP h
  have par : IdealIndRenameBindData (W.F (PartitionPath.F (coordinatePartition I)))
      (W.F (PartitionPath.negativeStep ⊤ I)) (W.F x) := by
    show conePairing (W.F x) _ + conePairing (W.F x) _ = 0
    rw [pairing_chain L.je L.pi CS W c₁, pairing_chain L.je L.pi CS W c₂, sum]
  have par' : IdealIndRenameBindData (W.F (PartitionPath.F (coordinatePartition I)))
      (W.F (PartitionPath.negativeStep ⊤ I)) (W.F x') := by
    show conePairing (W.F x') _ + conePairing (W.F x') _ = 0
    rw [pairing_disjoint L.je L.ri L.bn L.ao L.pa W h' (CO I) hd.symm,
      pairing_disjoint L.je L.ri L.bn L.ao L.pa W h' (NS I) hd.symm, add_zero]
  rw [W.add I I' x x' h h' hd]
  exact BC (opposite_coord NS LZ W I) par par'

/-- **(CancelSteps), ours down to non-Gaussian leaves** (release `RenamingDisjointCondition.comapBound`). -/
theorem cancelSteps_of (L : Leaves) (CS : ProfCS) (LP : LiftPath) (BC : BoxCancel) (CO : CoordOn) (NS : NegStep)
    (LZ : LiftZero) (CF : CancelFrom) : CancelSteps := by
  intro p _ W _ I y h
  exact CF (fun h h' hd => cancel_lift L CS LP BC CO NS LZ W h h' hd)
    (fun I => (centred_radius L.je L.ri W (CO I)).1)
    (fun h h' hd => pairing_disjoint L.je L.ri L.bn L.ao L.pa W h h' hd) (opposite_coord NS LZ W) h

/-! ## Leaves discharged by the release (measurement only) -/
section Imp
open PartitionPath FiniteMassSubmoduleSystem IsCompleteCAT0

theorem profCS_imp : ProfCS := fun h h' => valuationBoundBound_3 h h'

theorem liftPath_imp : LiftPath := by
  intro I x h
  have chain := (h.liftValuationBound le_rfl le_rfl).2
  rw [h.valuationEqZero] at chain
  refine ⟨chain.1, chain.2, ?_⟩
  rw [valuationBoundIdentity_4 I x (.negativeStep ⊤ I), valuationBoundIdentity_18 h, valuationBoundIdentity_4 I x]
  ring

theorem boxCancel_imp : BoxCancel := fun h p p' => (h.sEqStep _).2 (p.box h p')

theorem coordOn_imp : CoordOn := fun _ => OwnAbc.S07G1.FiltOwn.F_on le_rfl

section Copy
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {I J : Finset MixedAlphabetIndex}

theorem addId13 (I J : Finset MixedAlphabetIndex) :
    (PartitionPath.F (coordinatePartition I)).add (PartitionPath.F (coordinatePartition J)) =
      PartitionPath.F (coordinatePartition (I ∪ J)) := by
  funext t
  simp only [PartitionPath.add, PartitionPath.F, valuationBoundIdentity_3]
  split_ifs <;> simp

theorem scId4 (I J : Finset MixedAlphabetIndex) :
    (PartitionPath.negativeStep ⊤ I).add (PartitionPath.negativeStep ⊤ J) = PartitionPath.negativeStep ⊤ (I ∪ J) := by
  funext t
  simp only [PartitionPath.add, PartitionPath.negativeStep, unionIdentity_7, top_inf_eq]
  split_ifs with h₀ h₁ h₁
  exacts [bot_sup_eq _, rfl, absurd (h₁.trans (by norm_num)) h₀, top_inf_eq _]

variable (DP : ∀ {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn I →
      x'.IsFiltrationOn I' → Disjoint I I' → conePairing (W.F x) (W.F x') = 0)
  (VB : ∀ {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn I →
      x'.IsFiltrationOn I' → Disjoint I I' →
      L2Filtration.PairingsCancelOnSteps (W.F (PartitionPath.F (coordinatePartition I)))
        (W.F (PartitionPath.negativeStep ⊤ I)) (W.F (x.add x')))
  (FM : ∀ I : Finset MixedAlphabetIndex, (W.F (PartitionPath.F (coordinatePartition I))).firstMoment = 0)
  (OP : ∀ I : Finset MixedAlphabetIndex,
    L2Filtration.IsOpposite (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I))

include DP in
theorem sz25 {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (hd : Disjoint I J) :
    IdealIndRenameBindData (entropyFiltration W (submoduleSize J)) (negCoordinateFiltration W J) (W.F x) :=
  (congrArg₂ (· + ·) (DP h (coordOn_imp J) hd) (DP h (OwnAbc.S07G1.FiltOwn.neg_on le_top) hd)).trans (add_zero 0)

include DP OP in
theorem unionId (hd : Disjoint I J) :
    negCoordinateFiltration W I = entropyFiltration W (submoduleSize J) ⊞₂ negCoordinateFiltration W (I ∪ J) := by
  rw [unionIdentity_2 hd, boxMidIdentityEq (entropyFiltration W (submoduleSize J))]
  exact (IdealIndRenameBindData.equivEqZero ((boxMidIdentityEq _ _).trans (OP J))
    (sz25 DP (OwnAbc.S07G1.FiltOwn.neg_on le_top) hd).symm).symm

include DP OP in
theorem topEqSS (hd : Disjoint I J) :
    entropyFiltration W (submoduleSize I) = entropyFiltration W (submoduleSize (I ∪ J)) ⊞₂ negCoordinateFiltration W J := by
  rw [submoduleSizeIdentity_2 hd]
  exact (IdealIndRenameBindData.equivEqZero (OP J) (sz25 DP (coordOn_imp I) hd)).symm

include VB FM OP in
theorem sz10 {S : W.M.Sub Unit}
    (h : S ∈ W.M.genClosure (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) Unit) :
    L2Filtration.PairingsCancelAt (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) S := by
  refine FiniteMassSubmoduleSystem.subIffClosureSubset (OP I) (FM I) ?_ h
  rintro _ ⟨x, a, -, on, rfl⟩
  have := VB on (OwnAbc.S07G1.FiltOwn.zero_on (I := ∅)) (Finset.disjoint_empty_right I) a
  rwa [PartitionPath.aevalIffEqX] at this

include VB FM OP in
theorem sz5 {S : W.M.Sub Unit} (h : StepIntegrableCondition_2 W I S) :
    L2Filtration.PairingsCancelAt (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) S := by
  refine FiniteMassSubmoduleSystem.subIffClosureSubset (OP I) (FM I) ?_ h
  rintro _ ⟨J, hd, x, a, -, on, rfl⟩
  have := VB OwnAbc.S07G1.FiltOwn.zero_on on hd a
  rwa [PartitionPath.add_comm', PartitionPath.aevalIffEqX] at this

include DP VB FM OP in
theorem comapBound_copy [W.IsDense] {y : W.M.F} (h : RenamingDisjointCondition I y) :
    L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) y := by
  obtain ⟨α, h₀, h₁⟩ := GaussianGeometry.IsDense.exists_ne_zero_ne_one (W := W)
  refine ((OP I).sEqStep y).2 ((isClosedInProof_6 _ _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨J, z, isOpenMemTarget, -, uniform⟩ := distLeRange_2 y (half_pos hε)
  obtain ⟨D, hd, hJImpl⟩ : ∃ D, Disjoint I D ∧ J ⊆ I ∪ D := ⟨J \ I, Finset.disjoint_sdiff, by grind⟩
  have topInProof := OP (I ∪ D)
  have cc := isClosedProjIdentity topInProof
  have hz : IdealIndRenameBindData (entropyFiltration W (submoduleSize (I ∪ D))) (negCoordinateFiltration W (I ∪ D)) z :=
    (topInProof.sEqStep z).1 fun t => sz10 VB FM OP (FiniteMassSubmoduleSystem.impMonoSubset (moveSubset hJImpl)
      (FiniteMassSubmoduleSystem.sMembership_3 (uniform t)))
  have top : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize D)) (negCoordinateFiltration W D)
      (entropyFiltration W (submoduleSize (I ∪ D))) := by
    have := VB (coordOn_imp D) (coordOn_imp I) hd.symm
    rwa [addId13, Finset.union_comm] at this
  have neg : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize D)) (negCoordinateFiltration W D)
      (negCoordinateFiltration W (I ∪ D)) := by
    have := VB (OwnAbc.S07G1.FiltOwn.neg_on le_top) (OwnAbc.S07G1.FiltOwn.neg_on le_top) hd.symm
    rwa [scId4, Finset.union_comm] at this
  have cz := FiniteMassSubmoduleSystem.projInProof_3 h₀ h₁ (OP D) (FM D) topInProof top neg
    fun t => sz5 VB FM OP (h.existsMvPolynomialAeval hd.symm t)
  rw [(OP D).sEqStep] at top neg cz
  refine ⟨proj _ y, ?_, ((distBound_14 cc y hz).trans isOpenMemTarget).trans_lt (half_lt_self hε)⟩
  rw [Set.mem_ofPred_eq, topEqSS DP OP hd, unionId DP OP hd, boxMidIdentityEq (entropyFiltration W (submoduleSize D))]
  exact (matrixIdentityHnEq ((boxMidIdentityEq _ _).trans (OP D)) topInProof (IdealIndRenameBindData.symm top)
    (IdealIndRenameBindData.symm neg)).2 _ (IdealIndRenameBindData.symm cz) (projMembership cc y)
end Copy

theorem cancelFrom_imp : CancelFrom := fun VB FM DP OP _ _ h => comapBound_copy DP VB FM OP h

end Imp

end OwnAbc.S07G1.Lift

section Audit
open OwnAbc.S07G1.Lift
#g1_direct pairing_chain cancel_lift cancelSteps_of
#g1_proof pairing_chain cancel_lift cancelSteps_of
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; profCS_imp liftPath_imp boxCancel_imp coordOn_imp
  cancelFrom_imp OwnAbc.S07G1.Weight.cancelSteps_imp
#g1_table ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom ; profCS_imp liftPath_imp boxCancel_imp
  coordOn_imp cancelFrom_imp
end Audit
