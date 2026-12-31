import OwnAbc.S07G1.SubOwn
import OwnAbc.S07G1.FiltOwn

/-!
# Gaussian groundwork G6a: renaming representations and digit splitting, the layers ours

The box-sum opposite pair rests on four release constructions: every uniform local variable is a renamed coordinate
block (`existsIndRangeIdentity`, `IsUniformLocal.rangeIdentity`), a uniform variable has a uniform independent partner
(`isRatLeSqrt`), a uniform pair splits a block into two disjoint sub-blocks (`FamElimInrDepNilData.fEqCoeff`), and the
digits of a uniform residue mod `p^j` split that way (`existsZModRange`). All four are bookkeeping around two facts:
* **fresh coordinates** (`FreshUniform`, release `finsuppIdentity`): away from any finite block there is a block
  carrying a uniform variable with any finite range;
* **homogeneity** (`Homog`/`HomogIs`, release `residualByPowEqDecayLog`/`locEqMove_2`): two local variables with the
  same law are related by a renaming of coordinates.
Plus: variables on disjoint blocks are independent (`DisjIndep`). Their layers are ours here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.S07G1.SplitOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory

/-- (FreshUniform) fresh uniform coordinates away from a block (release `finsuppIdentity`). -/
def FreshUniform : Prop :=
  ∀ (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset MixedAlphabetIndex), ∃ (E : MixedSampleSpace → Γ)
    (J : Finset MixedAlphabetIndex), Disjoint I J ∧ IsUniformLocal E ∧ (FamElimInrDepNilData.cardLeMul J).Is E
/-- (Homog) homogeneity: same joint law ⇒ related by a renaming (release `residualByPowEqDecayLog`). -/
def Homog : Prop :=
  ∀ {Γ Δ : Type} {Z Y : MixedSampleSpace → Γ} {Z' Y' : MixedSampleSpace → Δ}, Loc (pairVariables Z Z') →
    Loc (pairVariables Y Y') → SameLaw (pairVariables Z Z') (pairVariables Y Y') →
    ∃ g : mixedRenamingGroup, moveVar g Z = Y ∧ moveVar g Z' = Y'
/-- (HomogIs) homogeneity for represented uniform variables, keeping the complement (release `locEqMove_2`). -/
def HomogIs : Prop :=
  ∀ {Γ : Type} [Fintype Γ] {B B' : FamElimInrDepNilData} {X Y : MixedSampleSpace → Γ}, B.Is X → B'.Is Y →
    IsUniformLocal X → IsUniformLocal Y → ∃ g : mixedRenamingGroup, moveVar g Y = X ∧ (B'.move g).evalEqFderiv = B.evalEqFderiv
/-- (DisjIndep) variables on disjoint blocks are independent (release `indepInProof`). -/
def DisjIndep : Prop :=
  ∀ {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {I I' : Finset MixedAlphabetIndex},
    DependsOn Z (I : Set MixedAlphabetIndex) → DependsOn Z' (I' : Set MixedAlphabetIndex) → Disjoint I I' → Indep Z Z'
/-- (IsDep) a coordinate-block variable depends on its block (release `dependsOnInProof_2`). -/
def IsDep : Prop :=
  ∀ {Γ : Type} {J : Finset MixedAlphabetIndex} {E : MixedSampleSpace → Γ}, (FamElimInrDepNilData.cardLeMul J).Is E →
    DependsOn E (J : Set MixedAlphabetIndex)
/-- (LocPair) a pair of local variables is local (release `Loc.evalEqZero`). -/
def LocPair : Prop :=
  ∀ {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}, Loc Z → Loc Z' → Loc (pairVariables Z Z')
/-- (DisjLocSet) a variable on a block disjoint from `I` is fixed off `I` (release `elimConditionDisjointRight`). -/
def DisjLocSet : Prop :=
  ∀ {Γ : Type} {I J : Finset MixedAlphabetIndex}, Disjoint I J → ∀ {Z : MixedSampleSpace → Γ},
    DependsOn Z (J : Set MixedAlphabetIndex) → (FamElimInrDepNilData.cardLeMul I).LocSetoidCondition Z
/-- (MoveLocSet) renaming transports the complement condition (release `moveLoc_3`). -/
def MoveLocSet : Prop :=
  ∀ {Γ : Type} {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ}, B.LocSetoidCondition Z → ∀ g : mixedRenamingGroup,
    (B.move g).LocSetoidCondition (moveVar g Z)
/-- (UnionKer) the coordinate partition of a union is the meet (release `valuationBoundIdentity_3`). -/
def UnionKer : Prop :=
  ∀ I J : Finset MixedAlphabetIndex, coordinatePartition (I ∪ J) = coordinatePartition I ⊓ coordinatePartition J
/-- (PairUniform) a pair is uniform iff both are and they are independent (release `indepIff`). -/
def PairUniform : Prop :=
  ∀ {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ},
    IsUniformLocal (pairVariables E E') ↔ IsUniformLocal E ∧ IsUniformLocal E' ∧ Indep E E'
/-- (DigitsUnif) the digit groups `s` and `range j \ s` of a uniform residue form a uniform pair (release `zModRange`). -/
def DigitsUnif : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} {s : Finset ℕ}, IsUniformLocal E →
    s ⊆ Finset.range j → IsUniformLocal (pairVariables (zMod_30 p s E) (zMod_30 p (Finset.range j \ s) E))
/-- (DigitExt) a residue mod `p^j` is determined by its `j` digits (release `xEqY_10`). -/
def DigitExt : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {j : ℕ} {x y : ZMod (p ^ j)}, (∀ i < j, digitAt p i x = digitAt p i y) → x = y

/-! ## Fixed vectors of a block (release MoveMulUnionComm.lean) -/

/-- (FixInt) a vector fixed by renamings off `I` is step-integrable off any block disjoint from `I`
(release `RenamingDisjointCondition.existsMvPolynomialAeval`). -/
def FixInt : Prop :=
  ∀ {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {I I' : Finset MixedAlphabetIndex} {y : W.M.F},
    RenamingDisjointCondition I y → Disjoint I' I → StepIntegrableCondition W I' y
/-- (IntCongr) integrability relative to a represented block depends only on its partitions
(release `iffSubringTopSubring`). -/
def IntCongr : Prop :=
  ∀ {K : Type} [Field K] {W : GaussianGeometry K} {B B' : FamElimInrDepNilData},
    B.existsArithmeticAbelianHeights = B'.existsArithmeticAbelianHeights → B.evalEqFderiv = B'.evalEqFderiv →
    ∀ y : W.M.F, B.subalgebraMvPolynomial W y ↔ B'.subalgebraMvPolynomial W y
/-- (FixCongr) so does fixedness (release `FamElimInrDepNilData.subringIff_2`). -/
def FixCongr : Prop :=
  ∀ {K : Type} [Field K] {W : GaussianGeometry K} {B B' : FamElimInrDepNilData},
    B.existsArithmeticAbelianHeights = B'.existsArithmeticAbelianHeights → B.evalEqFderiv = B'.evalEqFderiv →
    ∀ y : W.M.F, B.subringInProof_3 y ↔ B'.subringInProof_3 y
/-- (IntMono) integrability passes to sub-blocks (release `StepIntegrableCondition.mono`). -/
def IntMono : Prop :=
  ∀ {K : Type} [Field K] {W : GaussianGeometry K} {I J : Finset MixedAlphabetIndex} {y : W.M.F},
    StepIntegrableCondition W I y → J ⊆ I → StepIntegrableCondition W J y
/-- (TopEq) the top filtration of a represented block is the renamed coordinate entropy filtration
(release `FamElimInrDepNilData.topEqSubmoduleSize`). -/
def TopEq : Prop :=
  ∀ {K : Type} [Field K] {W : GaussianGeometry K} (B : FamElimInrDepNilData),
    B.top W = B.g • entropyFiltration W (submoduleSize B.I)
/-- (FixOn) a path filtration on `I` is fixed by renamings off `I` (release `moveIdentity_4`). -/
def FixOn : Prop :=
  ∀ {K : Type} [Field K] {W : GaussianGeometry K} {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex},
    x.IsFiltrationOn I → RenamingDisjointCondition I (W.F x)
/-- (OnCoord) the coordinate path of `I` lives on `I` (release `zeroLeOneMove`). -/
def OnCoord : Prop := ∀ I : Finset MixedAlphabetIndex, (PartitionPath.F (coordinatePartition I)).IsFiltrationOn I
/-- (OnNeg) the negative coordinate path of `I` lives on `I` (release `submoduleCondition_2`). -/
def OnNeg : Prop := ∀ I : Finset MixedAlphabetIndex, (PartitionPath.negativeStep ⊤ I).IsFiltrationOn I

/-! ## Ours -/

theorem sameLaw_uniform {Γ : Type} [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E)
    (h' : IsUniformLocal E') : SameLaw E E' := fun c => (h.2 c).trans (h'.2 c).symm

theorem sameLaw_pair {Γ Δ : Type} {Z Y : MixedSampleSpace → Γ} {Z' Y' : MixedSampleSpace → Δ} (h : Indep Z Z')
    (h' : Indep Y Y') (l : SameLaw Z Y) (l' : SameLaw Z' Y') : SameLaw (pairVariables Z Z') (pairVariables Y Y') :=
  fun ⟨c, z⟩ => by
    show eventProbability (fun ω => (Z ω, Z' ω) = (c, z)) = eventProbability (fun ω => (Y ω, Y' ω) = (c, z))
    simp only [Prod.mk.injEq]
    rw [h.2.2, h'.2.2, l, l']

theorem moveIs {Γ : Type} {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.Is Z) (g : mixedRenamingGroup) :
    (B.move g).Is (moveVar g Z) :=
  congrArg (SamplePartition.move g.1) h

/-- **Uniform independent partner** (ours; release `isRatLeSqrt`). -/
theorem partner_of (FU : FreshUniform) (DI : DisjIndep) (ID : IsDep) (Γ : Type) [Fintype Γ] [Nonempty Γ] {Δ : Type}
    {Z : MixedSampleSpace → Δ} (h : Loc Z) : ∃ E : MixedSampleSpace → Γ, IsUniformLocal E ∧ Indep E Z := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨E, J, hd, hE, hJ⟩ := FU Γ I
  exact ⟨E, hE, DI (ID hJ) hI hd.symm⟩

/-- **Every uniform variable independent of `Z` is a renamed coordinate block, with `Z` off the block** (ours;
release `IsUniformLocal.rangeIdentity`): compare with a fresh uniform block by homogeneity. -/
theorem rangeRep_of (FU : FreshUniform) (HG : Homog) (DI : DisjIndep) (ID : IsDep) (LP : LocPair) (DL : DisjLocSet)
    (ML : MoveLocSet) {Γ Δ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}
    (hE : IsUniformLocal E) (h : Indep E Z) : ∃ B : FamElimInrDepNilData, B.Is E ∧ B.LocSetoidCondition Z := by
  have : Nonempty Γ := ⟨E 0⟩
  obtain ⟨I, hI⟩ := h.2.1
  obtain ⟨E₀, J, hd, u₀, hJ⟩ := FU Γ I
  have ind := DI (ID hJ) hI hd.symm
  obtain ⟨g, hg, hg'⟩ := HG (LP ind.1 ind.2.1) (LP h.1 h.2.1) (sameLaw_pair ind h (sameLaw_uniform u₀ hE) fun _ => rfl)
  exact ⟨(FamElimInrDepNilData.cardLeMul J).move g, hg ▸ moveIs hJ g, hg' ▸ ML (DL hd.symm hI) g⟩

/-- **Every uniform local variable is a renamed coordinate block** (ours; release `existsIndRangeIdentity`). -/
theorem indRange_of (FU : FreshUniform) (HG : Homog) (DI : DisjIndep) (ID : IsDep) (LP : LocPair) (DL : DisjLocSet)
    (ML : MoveLocSet) {Γ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) :
    ∃ B : FamElimInrDepNilData, B.Is E := by
  obtain ⟨E', -, ind⟩ := partner_of FU DI ID Unit h.1
  exact (rangeRep_of FU HG DI ID LP DL ML h (show Indep E E' from ⟨ind.2.1, ind.1, fun c z => by
    rw [mul_comm, ← ind.2.2 z c]; congr 1; funext ω; exact propext and_comm⟩)).imp fun _ hB => hB.1

/-- **A uniform pair splits its block into two disjoint renamed sub-blocks** (ours; release `fEqCoeff`). -/
theorem splitPair_of (FU : FreshUniform) (HI : HomogIs) (DI : DisjIndep) (ID : IsDep) (UK : UnionKer) (PU : PairUniform)
    {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : FamElimInrDepNilData} {E : MixedSampleSpace → Γ}
    {E' : MixedSampleSpace → Δ} (h : B.Is (pairVariables E E')) (hu : IsUniformLocal (pairVariables E E')) :
    ∃ B₁ B₂, B.ArithmeticCondition B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  have : Nonempty Γ := ⟨E 0⟩
  have : Nonempty Δ := ⟨E' 0⟩
  obtain ⟨Y, J, -, uY, hY⟩ := FU Γ ∅
  obtain ⟨Y', J', hd, uY', hY'⟩ := FU Δ J
  have hU : (FamElimInrDepNilData.cardLeMul (J ∪ J')).Is (pairVariables Y Y') := by
    show Setoid.ker (pairVariables Y Y') = coordinatePartition (J ∪ J')
    rw [UK, ← (show Setoid.ker Y = coordinatePartition J from hY), ← (show Setoid.ker Y' = coordinatePartition J' from hY')]
    exact Setoid.ext fun _ _ => Prod.ext_iff
  obtain ⟨g, hg, hF⟩ := HI h hU hu (PU.2 ⟨uY, uY', DI (ID hY) (ID hY') hd⟩)
  have e : moveVar g Y = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have e' : moveVar g Y' = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  exact ⟨⟨g, J⟩, ⟨g, J'⟩, ⟨g, J, J', hd, rfl, rfl, rfl, rfl, h.symm.trans (hg ▸ moveIs hU g), hF.symm⟩,
    e ▸ moveIs hY g, e' ▸ moveIs hY' g⟩

/-- **The digits of a uniform residue split its block** (ours; release `existsZModRange`). -/
theorem zModSplit_of (FU : FreshUniform) (HI : HomogIs) (DI : DisjIndep) (ID : IsDep) (UK : UnionKer)
    (PU : PairUniform) (DU : DigitsUnif) (DE : DigitExt) {p : ℕ} [Fact p.Prime] {j : ℕ}
    {E : MixedSampleSpace → ZMod (p ^ j)} {s : Finset ℕ} (hE : IsUniformLocal E) {B : FamElimInrDepNilData}
    (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.ArithmeticCondition B₁ B₂ ∧ B₁.Is (zMod_30 p s E) ∧ B₂.Is (zMod_30 p (Finset.range j \ s) E) := by
  refine splitPair_of FU HI DI ID UK PU ?_ (DU hE hs)
  show Setoid.ker _ = _
  rw [← (show Setoid.ker E = _ from hB)]
  refine le_antisymm (fun a b e => DE fun i hi => ?_) (fun a b e =>
    Prod.ext (funext fun i => congrArg (digitAt p i) e) (funext fun i => congrArg (digitAt p i) e))
  by_cases h : i ∈ s
  · exact congrFun (congrArg Prod.fst e) ⟨i, h⟩
  · exact congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩

/-- **The top and negative filtrations of a block are fixed off the block** (ours; release `subringTop`). -/
theorem subringTop_of (TE : TopEq) (FO : FixOn) (OC : OnCoord) (ON : OnNeg) {K : Type} [Field K] {W : GaussianGeometry K}
    (B : FamElimInrDepNilData) : B.subringInProof_3 (B.top W) ∧ B.subringInProof_3 (B.existsCharZeroIsAlgClosed W) := by
  refine ⟨?_, ?_⟩
  · show RenamingDisjointCondition B.I (B.g⁻¹ • B.top W)
    rw [TE B, inv_smul_smul]
    exact FO (OC B.I)
  · show RenamingDisjointCondition B.I (B.g⁻¹ • (B.g • negCoordinateFiltration W B.I))
    rw [inv_smul_smul]
    exact FO (ON B.I)

/-- **Fixed vectors of one half of a split are integrable for the other** (ours; release
`ArithmeticCondition.subringIffSubmoduleMatrix`). -/
theorem crossInt_of (FI : FixInt) (IC : IntCongr) (FC : FixCongr) {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]
    {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) {y : W.M.F} (hy : B₂.subringInProof_3 y) :
    B₁.subalgebraMvPolynomial W y := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, -, -⟩ := h
  exact (IC v₁ c₁ y).2 (FI ((FC v₂ c₂ y).1 hy) hd)

/-- **Integrability for a block passes to each half of a split** (ours; release `ArithmeticCondition.existsMvPolynomialAeval`). -/
theorem halfInt_of (IC : IntCongr) (IM : IntMono) {K : Type} [Field K] {W : GaussianGeometry K}
    {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) {y : W.M.F} (hy : B.subalgebraMvPolynomial W y) :
    B₁.subalgebraMvPolynomial W y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (IC v₁ c₁ y).2 (IM ((IC v c y).1 hy) Finset.subset_union_left)

/-! ## Leaves discharged by the release (measurement only) -/
theorem freshUniform_imp : FreshUniform := fun Γ _ _ I => finsuppIdentity Γ I
theorem homog_imp : Homog := fun h h' hl => ExportDependsOnTheory.residualByPowEqDecayLog h h' hl
theorem homogIs_imp : HomogIs := fun hX hY u u' => ExportDependsOnTheory.locEqMove_2 hX hY u u'
theorem disjIndep_imp : DisjIndep := fun h h' hd => indepInProof h h' hd
theorem isDep_imp : IsDep := fun h => ExportDependsOnTheory.dependsOnInProof_2 h
theorem locPair_imp : LocPair := fun h h' => h.evalEqZero h'
theorem disjLocSet_imp : DisjLocSet := fun hd _ h => ExportDependsOnTheory.elimConditionDisjointRight hd h
theorem moveLocSet_imp : MoveLocSet := fun h g => ExportDependsOnTheory.moveLoc_3 h g
theorem unionKer_imp : UnionKer := fun I J => ExportDependsOnTheory.valuationBoundIdentity_3 I J
theorem pairUniform_imp : PairUniform := indepIff
theorem digitsUnif_imp : DigitsUnif := fun hE hs => zModRange hE hs
theorem digitExt_imp : DigitExt := fun h => xEqY_10 h

theorem fixInt_imp : FixInt := fun h hd => RenamingDisjointCondition.existsMvPolynomialAeval h hd
theorem intCongr_imp : IntCongr := fun h h' y => FamElimInrDepNilData.iffSubringTopSubring h h' y
theorem fixCongr_imp : FixCongr := fun h h' y => FamElimInrDepNilData.subringIff_2 h h' y
theorem intMono_imp : IntMono := fun h hJ => StepIntegrableCondition.mono h hJ
theorem topEq_imp : TopEq := fun B => FamElimInrDepNilData.topEqSubmoduleSize B
theorem fixOn_imp : FixOn := fun h => moveIdentity_4 h
theorem onCoord_imp : OnCoord := fun _ => OwnAbc.S07G1.FiltOwn.F_on le_rfl
theorem onNeg_imp : OnNeg := fun _ => PartitionPath.submoduleCondition_2 le_top

end OwnAbc.S07G1.SplitOwn

section Audit
open OwnAbc.S07G1.SplitOwn
#g1_direct partner_of rangeRep_of indRange_of splitPair_of zModSplit_of subringTop_of crossInt_of halfInt_of
#g1_proof partner_of rangeRep_of indRange_of splitPair_of zModSplit_of subringTop_of crossInt_of halfInt_of
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; freshUniform_imp homog_imp homogIs_imp disjIndep_imp
  isDep_imp locPair_imp disjLocSet_imp moveLocSet_imp unionKer_imp pairUniform_imp digitsUnif_imp digitExt_imp fixInt_imp intCongr_imp fixCongr_imp intMono_imp topEq_imp fixOn_imp onCoord_imp onNeg_imp
end Audit
