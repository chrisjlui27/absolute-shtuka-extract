import OwnAbc.S07G1.FlatCopy
import OwnAbc.S07G1.FiltOwn

/-!
# Copy of the release opposite-pair construction (`matrixSpanRange`, IsGoodRule.lean) with its Gaussian inputs taken
from instances (measurement only: the copy is release text). The inputs are the seven facts of `OppFacts` (pairing of
disjoint paths, cancellation at lifts, centred coordinate chain, coordinate opposite pair, polarity of path filtrations,
entropy of constants, entropy of independent pairs) and the orthogonality fact `OrthFacts.oi`; all eight are ours.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.G3Copy
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry G1Copy
open RadialMetricAction IsCompleteCAT0 IndepIsDenseTheory

/-- The Gaussian facts the opposite-pair construction reads (besides orthogonality). -/
class OppFacts {p : ℕ} [Fact p.Prime] (W : ResidueGaussianGeometry p) : Prop where
  dp : ∀ {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn I →
      x'.IsFiltrationOn I' → Disjoint I I' → conePairing (W.F x) (W.F x') = 0
  vb : ∀ {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn I →
      x'.IsFiltrationOn I' → Disjoint I I' →
      L2Filtration.PairingsCancelOnSteps (W.F (PartitionPath.F (coordinatePartition I)))
        (W.F (PartitionPath.negativeStep ⊤ I)) (W.F (x.add x'))
  fm : ∀ I : Finset MixedAlphabetIndex, (W.F (PartitionPath.F (coordinatePartition I))).firstMoment = 0
  op : ∀ I : Finset MixedAlphabetIndex,
    L2Filtration.IsOpposite (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I)
  polF : ∀ {x : PartitionPath MixedAlphabetIndex}, x.IsFinitelySupportedFiltration → IsPolarToInvariants (W.F x)
  zero : entropyFiltration W (fun _ : MixedSampleSpace => ()) = 0
  indep : ∀ {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}, Indep Z Z' →
    entropyFiltration W (pairVariables Z Z') = entropyFiltration W Z ⊞₂ entropyFiltration W Z'

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [OppFacts W] {Γ : Type}

/-! ### `FamElimInrDepNilData` (MoveMulUnionComm.lean, MatrixCondition.lean) -/
theorem topInProofC (B : FamElimInrDepNilData) : L2Filtration.IsOpposite (B.top W) (B.existsCharZeroIsAlgClosed W) := by
  rw [FamElimInrDepNilData.topEqSubmoduleSize]
  exact setoidInProof_13 B.g (OppFacts.op B.I)

theorem topIdentityC {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.existsCharZeroIsAlgClosed W = B₁.existsCharZeroIsAlgClosed W ⊞₂ B₂.existsCharZeroIsAlgClosed W ∧
      B₁.existsCharZeroIsAlgClosed W = B₂.top W ⊞₂ B.existsCharZeroIsAlgClosed W := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  have top : ∀ {B : FamElimInrDepNilData} {I}, B.existsArithmeticAbelianHeights = (FamElimInrDepNilData.mk g I).existsArithmeticAbelianHeights →
      B.top W = g • entropyFiltration W (submoduleSize I) := fun {B I} e => by
    rw [← FamElimInrDepNilData.topEqSubmoduleSize ⟨g, I⟩, FamElimInrDepNilData.top, FamElimInrDepNilData.top, e]
  have neg : ∀ {B : FamElimInrDepNilData} {I}, B.evalEqFderiv = (FamElimInrDepNilData.mk g I).evalEqFderiv →
      B.existsCharZeroIsAlgClosed W = g • negCoordinateFiltration W I := FamElimInrDepNilData.subIdentityBackEq
  rw [top v, top v₁, top v₂, neg c, neg c₁, neg c₂, ← isometrySmulLipschitzWithEq, ← isometrySmulLipschitzWithEq,
    ← isometrySmulLipschitzWithEq, ← submoduleSizeIdentity_2 hd,
    ← OwnAbc.S07G1.Lift.unionId OppFacts.dp OppFacts.op hd, ← unionIdentity_2 hd]
  exact ⟨rfl, rfl, rfl⟩

theorem topInProof54C {B : FamElimInrDepNilData} {y : W.M.F}
    (h : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize B.I)) (negCoordinateFiltration W B.I) (B.g⁻¹ • y)) :
    L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y := by
  have := indStep B.g h
  rwa [smul_inv_smul, ← FamElimInrDepNilData.topEqSubmoduleSize] at this

theorem lamInProof4C {B : FamElimInrDepNilData} {y : W.M.F} (h : B.subalgebraMvPolynomial W y) :
    L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y :=
  topInProof54C fun t => OwnAbc.S07G1.Lift.sz5 OppFacts.vb OppFacts.fm OppFacts.op (h t)

theorem topInProof3C [W.IsDense] {B : FamElimInrDepNilData} {y : W.M.F} (h : B.subringInProof_3 y) :
    L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y :=
  topInProof54C (OwnAbc.S07G1.Lift.comapBound_copy OppFacts.dp OppFacts.vb OppFacts.fm OppFacts.op h)

theorem topInProof2C (B : FamElimInrDepNilData) :
    IsPolarToInvariants (B.top W) ∧ IsPolarToInvariants (B.existsCharZeroIsAlgClosed W) := by
  refine ⟨OppFacts.polF ?_, (OppFacts.polF ⟨B.I, OwnAbc.S07G1.FiltOwn.neg_on le_top⟩).g B.g⟩
  rw [FamElimInrDepNilData.existsArithmeticAbelianHeights, ← OwnAbc.S07G1.FiltOwn.move_F]
  exact OwnAbc.S07G1.FiltOwn.finMove_gen ⟨B.I, OwnAbc.S07G1.FiltOwn.F_on le_rfl⟩ B.g.2

/-! ### Cancellation against invariants (MatrixCondition.lean) -/
section Orth
variable [OrthFacts W]
theorem matrixIdentity97C {a a' q : W.M.F} (h : L2Filtration.IsOpposite a a') (ha : IsPolarToInvariants a ∧ SubmoduleMatrixSubmoduleSize_2 a)
    (ha' : IsPolarToInvariants a' ∧ SubmoduleMatrixSubmoduleSize_2 a') (hp : IsRenamingInvariant q) :
    L2Filtration.PairingsCancelOnSteps a a' q ∧ conePairing a q = 0 ∧ conePairing a' q = 0 := by
  have e := OrthFacts.oi ha.1 ha.2 hp
  have e' := OrthFacts.oi ha'.1 ha'.2 hp
  exact ⟨(h.sEqStep q).2 (by rw [matrixIdentity q, matrixIdentity q, e, e', add_zero]), e, e'⟩
theorem evalIffSmul2C {a a' x : W.M.F} (h : L2Filtration.IsOpposite a a') (hx : L2Filtration.PairingsCancelOnSteps a a' x) : IdealIndRenameBindData a a' x :=
  (h.sEqStep x).1 hx
theorem matrixIdentity1050C {a a' x q : W.M.F} (h : L2Filtration.IsOpposite a a') (hx : IdealIndRenameBindData a a' x) (hp : IdealIndRenameBindData a a' q) (c : ℝ≥0) :
    conePairing (x ⊞₂ c • a) q = conePairing x q + c * conePairing a q := by
  rw [matrixIdentity, IdealIndRenameBindData.matrixBound (valueEqZero_12 h c) (hx.stepCondition c) (hp.stepCondition c), matrixIdentity_2, matrixIdentity q, matrixIdentity q]
theorem matrixCondition5C {a a' x : W.M.F} (h : L2Filtration.IsOpposite a a') (ha : IsPolarToInvariants a ∧ SubmoduleMatrixSubmoduleSize_2 a)
    (ha' : IsPolarToInvariants a' ∧ SubmoduleMatrixSubmoduleSize_2 a') (hx : IsPolarToInvariants x)
    (hk : L2Filtration.PairingsCancelOnSteps a a' x) (c : ℝ≥0) : IsPolarToInvariants (x ⊞₂ c • a) ∧ IsPolarToInvariants (x ⊞₂ c • a') := by
  have h' : L2Filtration.IsOpposite a' a := (boxMidIdentityEq a' a).trans h
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩ <;> obtain ⟨k, e, e'⟩ := matrixIdentity97C h ha ha' hq
  · rw [matrixIdentity1050C h (evalIffSmul2C h hk) (evalIffSmul2C h k), e, mul_zero, add_zero]
    exact hx q hq
  · rw [matrixIdentity1050C h' (evalIffSmul2C h hk).symm (evalIffSmul2C h k).symm, e', mul_zero, add_zero]
    exact hx q hq

/-! ### Box sums of opposite pairs (Matrix.lean) -/
theorem spanMatrixConditionC {σ : Type} (s : Finset σ) {n n' : σ → W.M.F} (topInProof : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, IdealIndRenameBindData (n i) (n' i) (n l) ∧ IdealIndRenameBindData (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, IsPolarToInvariants (n i) ∧ SubmoduleMatrixSubmoduleSize_2 (n i)) (hn' : ∀ i ∈ s, IsPolarToInvariants (n' i) ∧ SubmoduleMatrixSubmoduleSize_2 (n' i)) :
    boxSum s n ⊞₂ boxSum s n' = 0 ∧ IsPolarToInvariants (boxSum s n) ∧ IsPolarToInvariants (boxSum s n') ∧
      ∀ z, (∀ i ∈ s, IdealIndRenameBindData (n i) (n' i) z) → IdealIndRenameBindData (boxSum s n) (boxSum s n') z := by
  simp only [← Finset.mem_toList] at topInProof comm hn hn' ⊢
  unfold boxSum
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s.toList) →
      (∀ i ∈ s.toList, IdealIndRenameBindData (n i) (n' i) ((l.map n).foldr (· ⊞₂ ·) 0) ∧
        IdealIndRenameBindData (n i) (n' i) ((l.map n').foldr (· ⊞₂ ·) 0)) ∧
      (l.map n).foldr (· ⊞₂ ·) 0 ⊞₂ (l.map n').foldr (· ⊞₂ ·) 0 = 0 ∧ IsPolarToInvariants ((l.map n).foldr (· ⊞₂ ·) 0) ∧
      IsPolarToInvariants ((l.map n').foldr (· ⊞₂ ·) 0) ∧ ∀ z, (∀ i ∈ s.toList, IdealIndRenameBindData (n i) (n' i) z) →
        IdealIndRenameBindData ((l.map n).foldr (· ⊞₂ ·) 0) ((l.map n').foldr (· ⊞₂ ·) 0) z from (this _ fun _ hi => hi).2
  intro l hl
  induction l with
  | nil => exact ⟨fun _ _ => ⟨evalIff_2 _ _, evalIff_2 _ _⟩, boxEqTop _, fun q _ => (matrixEqZero_2 q).le,
      fun q _ => (matrixEqZero_2 q).le, fun z _ => by simp [IdealIndRenameBindData]⟩
  | cons a l ih =>
    obtain ⟨comapBoundZeroLeOneLe, valueEqZero_32, topInProof_2, matrixCondition_13, comapBound⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    have ha := hl a List.mem_cons_self
    obtain ⟨sum, both⟩ := matrixIdentityHnEq (topInProof a ha) valueEqZero_32 (comapBoundZeroLeOneLe a ha).1 (comapBoundZeroLeOneLe a ha).2
    have shift := fun {x : W.M.F} (hx : IsPolarToInvariants x) (k : IdealIndRenameBindData (n a) (n' a) x) =>
      matrixCondition5C (topInProof a ha) (hn a ha) (hn' a ha) hx ((L2Filtration.IsOpposite.sEqStep (topInProof a ha) x).2 k) 1
    simp only [one_smul] at shift
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨fun i hi => ⟨IdealIndRenameBindData.box (topInProof i hi) (comm i hi a ha).1 (comapBoundZeroLeOneLe i hi).1,
      IdealIndRenameBindData.box (topInProof i hi) (comm i hi a ha).2 (comapBoundZeroLeOneLe i hi).2⟩, ?_⟩
    rw [boxMidIdentityEq (n a), boxMidIdentityEq (n' a)]
    exact ⟨sum, (shift topInProof_2 (comapBoundZeroLeOneLe a ha).1).1, (shift matrixCondition_13 (comapBoundZeroLeOneLe a ha).2).2, fun z hz => both z (hz a ha) (comapBound z hz)⟩
end Orth

/-! ### Digit blocks (VarInsertSubsetIff.lean) -/
section Digits
variable {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} {s : Finset ℕ}
theorem zModIdentity75C (hE : IsUniformLocal E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    entropyFiltration W (zMod_30 p (insert a s) E) = entropyFiltration W (digitAt p a ∘ E) ⊞₂ entropyFiltration W (zMod_30 p s E) := by
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  have ind := (indepZMod hE (s := {a}) (by simpa using ha') hs' (by simpa)).mono (zMod_134 (i := a) (by simp))
    fun _ _ e => e
  rw [← OppFacts.indep ind]
  refine leAntisymmSetoidBoundEq (zModIdentity_40.2 fun _ _ e i hi => ?_) (zMod_46 fun _ _ e =>
    Prod.ext (e a (by simp)) (funext fun i => e i (by simp)))
  rcases Finset.mem_insert.1 hi with rfl | hi
  exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨i, hi⟩]
theorem zModEqZero4C : entropyFiltration W (zMod_30 p ∅ E) = 0 := by
  rw [← OppFacts.zero (W := W)]
  exact leAntisymmSetoidBoundEq (zModIdentity_40.2 (by simp)) fun _ _ _ => rfl
theorem zModMembership3C (hE : IsUniformLocal E) {𝒦 : Set W.M.F} (h : SmulBoxSpanDisjointUnionRightData 𝒦)
    (hd : ∀ i < j, entropyFiltration W (digitAt p i ∘ E) ∈ 𝒦) (hs : s ⊆ Finset.range j) : entropyFiltration W (zMod_30 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact zModEqZero4C (W := W) (E := E) ▸ h.zero
  | insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
    rw [zModIdentity75C hE ha hs]
    exact h.box _ (hd a (by simpa using ha')) _ (ih hs')

variable [W.IsDense]
theorem matrixConditionSubmoduleMatrix4C (hE : IsUniformLocal E) {B : FamElimInrDepNilData} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = entropyFiltration W (zMod_30 p s E)) (hn' : n' = entropyFiltration W (zMod_30 p (Finset.range j \ s) E) ⊞₂ B.existsCharZeroIsAlgClosed W) :
    n ⊞₂ n' = 0 ∧ (IsPolarToInvariants n ∧ SubmoduleMatrixSubmoduleSize_2 n) ∧ (IsPolarToInvariants n' ∧ SubmoduleMatrixSubmoduleSize_2 n') ∧
      (∀ i < j, ∀ y, IsFixedByStabilizer (digitAt p i ∘ E) y → IdealIndRenameBindData n n' y) ∧
      IdealIndRenameBindData n n' (B.existsCharZeroIsAlgClosed W) ∧ ∀ y, B.subalgebraMvPolynomial W y → IdealIndRenameBindData n n' y := by
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := existsZModRange hE hB hs
  obtain ⟨-, neg, hNegTopIdentity⟩ := topIdentityC (W := W) split
  rw [← h₁.top] at hn
  rw [← h₂.top, ← hNegTopIdentity] at hn'
  subst hn hn'
  have hBoxIdentity : ∀ y : W.M.F, B₁.subringInProof_3 y → IdealIndRenameBindData (B₁.top W) (B₁.existsCharZeroIsAlgClosed W) y := fun y hy =>
    ((topInProofC B₁).sEqStep y).1 (topInProof3C hy)
  have hTopIdentity_4 : ∀ y : W.M.F, B₁.subalgebraMvPolynomial W y → IdealIndRenameBindData (B₁.top W) (B₁.existsCharZeroIsAlgClosed W) y := fun y hy =>
    ((topInProofC B₁).sEqStep y).1 (lamInProof4C hy)
  refine ⟨topInProofC B₁, ⟨(topInProof2C B₁).1, B₁.subringTop.1.monoSubsetUnionLeft⟩, ⟨(topInProof2C B₁).2, B₁.subringTop.2.monoSubsetUnionLeft⟩,
    fun i hi y hy => ?_, ?_, fun y hy => hTopIdentity_4 y (split.existsMvPolynomialAeval hy)⟩
  · by_cases h : i ∈ s
    · exact hBoxIdentity y ((hy.mono (zMod_134 h)).on h₁.ge)
    · exact hTopIdentity_4 y (split.subringIffSubmoduleMatrix ((hy.mono (zMod_134 (by simp [h, hi]))).on h₂.ge))
  · rw [neg]
    exact IdealIndRenameBindData.box (topInProofC B₁) (hBoxIdentity _ B₁.subringTop.2)
      (hTopIdentity_4 _ (split.subringIffSubmoduleMatrix B₂.subringTop.2))
end Digits

/-! ### The opposite pair of the truncated entropy sum (IsGoodRule.lean) -/
section Rule
variable [W.IsDense] [OrthFacts W] {D : PrimeDigitModel W}
theorem rangeIdentity30C {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_subset_range.2 (Finset.mem_range.1 h).le
theorem submoduleMatrixGtIndicatorIdentityC {j i : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : IsBoundedWeight p γ) : IsFixedByStabilizer (digitAt p i ∘ E) (D.weightedFiltration γ (digitAt p i ∘ E)) :=
  (D.eqv γ hγ).aevalEqU (zMod_17 hE hi)

theorem matrixSpanRangeC {j : ℕ} {B : FamElimInrDepNilData} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) (hB : B.Is E) :
    L2Filtration.IsOpposite (truncEntropySum W j E) (spanRange_15 W j B E) ∧
      ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (γ i)) →
        L2Filtration.PairingsCancelOnSteps (truncEntropySum W j E) (spanRange_15 W j B E) (digitFiltration D j γ E) := by
  have grImpl := fun i (hi : i ∈ Finset.range j) => matrixConditionSubmoduleMatrix4C (W := W) hE hB (rangeIdentity30C hi)
    (polynomialIdentityEqZMod_2 (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.existsCharZeroIsAlgClosed W) (powEqZMod (Finset.mem_range.1 hi).le))
  obtain ⟨topInProof, -, -, comapBound⟩ := spanMatrixConditionC (Finset.range j) (fun i hi => (grImpl i hi).1)
    (fun i hi k hk => by
      obtain ⟨topInProof, -, -, digit, neg, -⟩ := grImpl i hi
      have mem := fun s => zModMembership3C hE (s := s) (evalIffSmul_6 topInProof) fun a ha => digit a ha _ (submoduleMatrix_3 (hE.1.comp _))
      rw [polynomialIdentityEqZMod_2 (Finset.mem_range.1 hk).le, powEqZMod (Finset.mem_range.1 hk).le]
      exact ⟨mem _ (rangeIdentity30C hk), IdealIndRenameBindData.box topInProof (mem _ Finset.sdiff_subset) neg⟩)
    (fun i hi => (grImpl i hi).2.1) fun i hi => (grImpl i hi).2.2.1
  have valueEqZero_32 : L2Filtration.IsOpposite (truncEntropySum W j E) (spanRange_15 W j B E) := topInProof
  refine ⟨topInProof, fun γ hγ => (valueEqZero_32.sEqStep _).2 (comapBound _ fun i hi => ?_)⟩
  exact (evalIffSmul_6 (grImpl i hi).1).spanInProof fun a ha => (grImpl i hi).2.2.2.1 a (Finset.mem_range.1 ha) _
    (submoduleMatrixGtIndicatorIdentityC hE (Finset.mem_range.1 ha) (hγ a))
end Rule

/-! ### Additivity of the entropy pairing on fixed filtrations (MoveMulUnionComm.lean) -/
section Add
variable [W.IsDense]
theorem matrixIdentity74C (PT : OwnAbc.S07G1.Orth.Partner) (UR : OwnAbc.S07G1.Orth.UniRange) [Fintype Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) {x y : W.M.F}
    (hx : IsFixedByStabilizer E x) (hy : IsFixedByStabilizer E y) :
    conePairing (entropyFiltration W E) (x ⊞₂ y) = conePairing (entropyFiltration W E) x + conePairing (entropyFiltration W E) y := by
  obtain ⟨E', -, ind⟩ := PT Unit hE.1
  obtain ⟨B, hB, -⟩ := UR hE ind.symm
  rw [← hB.top]
  exact IdealIndRenameBindData.matrixIdentity_15 (topInProofC B) (((topInProofC B).sEqStep x).1 (topInProof3C (hx.on hB.ge)))
    (((topInProofC B).sEqStep y).1 (topInProof3C (hy.on hB.ge)))
end Add
end ArithmeticProofFramework.ResidueGeometry.G3Copy
