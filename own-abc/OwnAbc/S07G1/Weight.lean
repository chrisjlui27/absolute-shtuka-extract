import OwnAbc.S07G1.Digit

/-!
# Gaussian groundwork G1f: the model's weighted digit filtrations are polar (ours, through `Orth.orth_off`)

Release `PrimeDigitModel.eqvRefl` (586 theorems outside the spectral base, 409 of them the orthogonality chain
`matrixEqZero_6` = `matrixEqZero_36` + extension). Plain math: a weighted digit filtration is a renamed copy of the
weighted projective model's `F γ (e₀)`; polarity of that against a renaming invariant `y` is the model's
"cone acknowledgement" (`coneAckMembershipNe`) once `y` satisfies the successor condition; and the successor
condition holds for `y` as soon as `y` is orthogonal to the model's generators `F 1 d`, `H 1 φ`. Each generator is
polar and fixed off a finite block (digit-model facts, leaves), so it is orthogonal to every renaming invariant by
our `orth_off`. That last step is the Gaussian content; it is ours here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.S07G1.Weight
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Orth OwnAbc.S07G1.Digit
open scoped NNReal

/-- (Transport) **A weighted digit filtration is a renamed copy of the model's `F γ e₀`** (release
`locIdentity_32`, `moveEqIndicatorIdentity`, `WeightedProjectiveModel.moveIdentity_6`). -/
def Transport : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0},
    IsBoundedWeight p γ → ∀ {e : MixedSampleSpace → ZMod p}, IsUniformLocal e →
      ∃ g : mixedRenamingGroup, D.weightedFiltration γ e = g • (D.B (.refl ℕ)).F γ (ResidueGeometry.e p 0)

/-- (ConeAck) **Successor condition ⇒ orthogonal to the model's `F γ d`** (release
`SuccCondition.coneAckMembershipNe`). -/
def ConeAck : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {B : WeightedProjectiveModel p W.M} {y : W.M.F},
    B.SuccCondition y → ∀ {γ : ℝ → ℝ≥0}, IsBoundedWeight p γ → ∀ d, d ≠ 0 → conePairing y (B.F γ d) = 0

/-- (SuccOrth) **Orthogonal to the generators ⇒ successor condition** (release `succCondition_4`). -/
def SuccOrth : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (B : WeightedProjectiveModel p W.M) {y : W.M.F},
    (∀ d, d ≠ 0 → conePairing y (B.F 1 d) = 0) →
    (∀ φ, IsNonzeroFinitelySupported p φ → conePairing y (B.H 1 φ) = 0) → B.SuccCondition y

/-- (GenF), (GenH) **The model's generators are polar and fixed off a finite block** (release `D.link`, `D.one`,
`matrixCondition`, `locRenamingZIdentity`; `D.H_one`, `atTopRange`, `matrixConditionForms`, `formsInProof_3`). -/
def GenF : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) (ι : ℕ ↪ ℕ) (d : FpSpace p),
    d ≠ 0 → IsPolarToInvariants ((D.B ι).F 1 d) ∧ ∃ I, RenamingDisjointCondition I ((D.B ι).F 1 d)

def GenH : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) (ι : ℕ ↪ ℕ) (φ : FpDual p),
    IsNonzeroFinitelySupported p φ → IsPolarToInvariants ((D.B ι).H 1 φ) ∧ ∃ I, RenamingDisjointCondition I ((D.B ι).H 1 φ)

/-- (FixF) **The model's `F 1 d` is fixed off a finite block** (release `D.link`, `D.one`, `locRenamingZIdentity`). -/
def FixF : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) (ι : ℕ ↪ ℕ) (d : FpSpace p),
    d ≠ 0 → ∃ Z : MixedSampleSpace → ZMod p, Loc Z ∧ (D.B ι).F 1 d = entropyFiltration W Z ∧
      ∃ I, RenamingDisjointCondition I ((D.B ι).F 1 d)

/-- (FixH) **The model's `H 1 φ` is fixed off a finite block** (release `D.H_one`, `atTopRange`, `formsInProof_3`). -/
def FixH : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) (ι : ℕ ↪ ℕ) (φ : FpDual p),
    IsNonzeroFinitelySupported p φ → ∃ I, RenamingDisjointCondition I ((D.B ι).H 1 φ)

/-- (PolarH) **`H 1 φ` is polar, given polarity of the coordinate filtrations and orthogonality of polar fixed
vectors to invariants** (release `matrixConditionForms` with `matrixCondition_5`, the Gaussian inputs
`matrixCondition`, `matrixCondition_11`, `matrixEqZero_10` taken as hypotheses). -/
def PolarH : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense],
    (∀ {Γ : Type} {Z : MixedSampleSpace → Γ}, Loc Z → IsPolarToInvariants (entropyFiltration W Z)) →
    (∀ I, IsPolarToInvariants (negCoordinateFiltration W I)) →
    (∀ I, L2Filtration.IsOpposite (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I)) →
    (∀ {I : Finset MixedAlphabetIndex} {y : W.M.F}, RenamingDisjointCondition I y →
      L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) y) →
    (∀ {a y : W.M.F}, IsPolarToInvariants a → (∃ I, RenamingDisjointCondition I a) → IsRenamingInvariant y →
      conePairing a y = 0) →
    ∀ (D : PrimeDigitModel W) (ι : ℕ ↪ ℕ) (φ : FpDual p), IsNonzeroFinitelySupported p φ →
      IsPolarToInvariants ((D.B ι).H 1 φ)

/-- (NegStep) **`negativeStep ⊤ I` is a path on `I`** (release `PartitionPath.submoduleCondition_2`). -/
def NegStep : Prop :=
  ∀ I : Finset MixedAlphabetIndex, (PartitionPath.negativeStep ⊤ I).IsFiltrationOn I

/-- (CancelSteps) **A vector fixed off `I` has cancelling pairings against the two coordinate filtrations of `I`,
step by step** (release `RenamingDisjointCondition.comapBound`, via `GaussianGeometry.valuationBound_40`: the
chain law at lifted paths). This is the one use of the Gaussian chain law left under the digit-orthogonality
branch. -/
def CancelSteps : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {I : Finset MixedAlphabetIndex} {y : W.M.F},
    RenamingDisjointCondition I y →
      L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) y

/-- (LiftZero) **Lifting `negativeStep ⊤ I` by 1 on `I` gives the zero path** (release
`PartitionPath.submoduleConditionEqAevalIff`). -/
def LiftZero : Prop :=
  ∀ I : Finset MixedAlphabetIndex, (PartitionPath.negativeStep ⊤ I).lift 1 I = PartitionPath.zero

/-! ## Ours -/

/-- **The coordinate filtration and the negative coordinate filtration are opposite** (ours, from the axiom `lift`
and `F 0 = 0`; release `GaussianGeometry.valuationBound_30`, which takes `F 0 = 0` from the chain law). -/
theorem opposite_coord (NS : NegStep) (LZ : LiftZero) {K : Type} [Field K] (W : GaussianGeometry K)
    (I : Finset MixedAlphabetIndex) :
    L2Filtration.IsOpposite (W.F (PartitionPath.F (coordinatePartition I))) (W.F (PartitionPath.negativeStep ⊤ I)) := by
  have h := W.lift 1 I _ (NS I)
  rw [NNReal.coe_one, LZ, OwnAbc.S07G1.Const.F_zero, one_smul] at h
  exact h.symm

/-- **Entropy filtrations of local variables are polar** (ours; release `matrixCondition`). -/
theorem polar_entropy (L : Leaves) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type}
    {Z : MixedSampleSpace → Γ} (h : Loc Z) : IsPolarToInvariants (entropyFiltration W Z) :=
  polar_F L (OwnAbc.S07G1.Pair.filtration_of_loc h)

/-- **Negative coordinate filtrations are polar** (ours; release `matrixCondition_11`). -/
theorem polar_negCoord (L : Leaves) (NS : NegStep) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}
    (I : Finset MixedAlphabetIndex) : IsPolarToInvariants (negCoordinateFiltration W I) :=
  polar_F L ⟨I, NS I⟩

/-- **Polar and fixed off a finite block ⇒ orthogonal to every renaming invariant** (ours; release
`matrixEqZero_6` with `I' = ∅`). -/
theorem pairing_invariant (L : Leaves) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {x y : W.M.F}
    (hN : IsPolarToInvariants x) (hx : ∃ I, RenamingDisjointCondition I x) (hy : IsRenamingInvariant y) :
    conePairing y x = 0 := by
  obtain ⟨I, hI⟩ := hx
  rw [pairing_symm]
  exact orth_off L hN hI (L.ex (fun g _ _ _ => hy g) (Finset.disjoint_empty_right I))

theorem genF_of (L : Leaves) (FF : FixF) : GenF := by
  intro p _ W _ D ι d hd
  obtain ⟨Z, hZ, e, hI⟩ := FF D ι d hd
  exact ⟨e ▸ polar_entropy L hZ, hI⟩

theorem genH_of (L : Leaves) (FH : FixH) (PH : PolarH) (NS : NegStep) (LZ : LiftZero) (CS : CancelSteps) : GenH := by
  intro p _ W _ D ι φ hφ
  refine ⟨PH (fun h => polar_entropy L h) (polar_negCoord L NS) (opposite_coord NS LZ W) CS (fun hN hx hy => ?_) D ι φ hφ,
    FH D ι φ hφ⟩
  rw [pairing_symm]
  exact pairing_invariant L hN hx hy

/-- **Renaming invariants satisfy the successor condition** (ours; release `succCondition_6`). -/
theorem succ_invariant (L : Leaves) (GF : GenF) (GH : GenH) (SO : SuccOrth) {p : ℕ} [Fact p.Prime]
    {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) (ι : ℕ ↪ ℕ) {y : W.M.F}
    (hy : IsRenamingInvariant y) : (D.B ι).SuccCondition y :=
  SO _ (fun d hd => pairing_invariant L (GF D ι d hd).1 (GF D ι d hd).2 hy)
    fun φ hφ => pairing_invariant L (GH D ι φ hφ).1 (GH D ι φ hφ).2 hy

/-- **Weighted digit filtrations are polar** (ours; release `PrimeDigitModel.eqvRefl`, polar part). -/
theorem weightPolar_of (L : Leaves) (TR : Transport) (CA : ConeAck) (GF : GenF) (GH : GenH) (SO : SuccOrth) :
    WeightPolar := by
  intro p _ W _ D γ hγ e he
  obtain ⟨g, hg⟩ := TR D hγ he
  rw [hg]
  refine (L.ac (W := W)).2 (fun y hy => ?_) g
  rw [pairing_symm]
  exact (CA (succ_invariant L GF GH SO D _ hy) hγ (ResidueGeometry.e p 0) (Finsupp.single_ne_zero.2 one_ne_zero)).le

/-- **Weighted digit filtrations are polar**, from the digit-model leaves only (ours). -/
theorem weightPolar_of' (L : Leaves) (TR : Transport) (CA : ConeAck) (FF : FixF) (FH : FixH) (PH : PolarH)
    (NS : NegStep) (LZ : LiftZero) (CS : CancelSteps) (SO : SuccOrth) : WeightPolar :=
  weightPolar_of L TR CA (genF_of L FF) (genH_of L FH PH NS LZ CS) SO

/-! ## Leaves discharged by the release (measurement only) -/
section Imp
open DupNamespaceIsDenseTheory DisjointLeftFactTheory

theorem transport_imp : Transport := by
  intro p _ W D γ hγ e he
  have h0 : ResidueGeometry.e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have hu := DisjointLeftFactTheory.linearIndependentUniqueIffLinear (ι := .refl ℕ) h0
  obtain ⟨g, rfl⟩ := conj' hu.1 he.1 fun c => (hu.2 c).trans (he.2 c).symm
  refine ⟨g, ?_⟩
  rw [D.link _ γ _ hγ h0, D.eqv γ hγ g _ hu]

theorem coneAck_imp : ConeAck := fun h _ hγ d hd => (h.coneAckMembershipNe hγ).1 d hd

theorem succOrth_imp : SuccOrth := fun B _ hF hH => B.succCondition_4 (fun d hd => (hF d hd).ge) fun φ hφ => (hH φ hφ).ge

theorem genF_imp : GenF := by
  intro p _ W _ D ι d hd
  rw [D.link ι 1 d (IsBoundedWeight.const 1) hd, D.one _ (DisjointLeftFactTheory.linearIndependentUniqueIffLinear ι hd)]
  exact ⟨matrixCondition (locInProof_8 d), _, locRenamingZIdentity subset_rfl⟩

theorem genH_imp : GenH := by
  intro p _ W _ D ι φ hφ
  obtain ⟨n, hn⟩ := (atTopRange hφ).exists
  rw [D.H_one ι φ n (finsuppEqZero.1 hn) hφ.1]
  exact ⟨matrixConditionForms _ φ, _, formsInProof_3 _ φ⟩

theorem fixF_imp : FixF := by
  intro p _ W _ D ι d hd
  rw [D.link ι 1 d (IsBoundedWeight.const 1) hd, D.one _ (DisjointLeftFactTheory.linearIndependentUniqueIffLinear ι hd)]
  exact ⟨_, locInProof_8 d, rfl, _, locRenamingZIdentity subset_rfl⟩

theorem fixH_imp : FixH := by
  intro p _ W _ D ι φ hφ
  obtain ⟨n, hn⟩ := (atTopRange hφ).exists
  rw [D.H_one ι φ n (finsuppEqZero.1 hn) hφ.1]
  exact ⟨_, formsInProof_3 _ φ⟩

theorem negStep_imp : NegStep := fun _ => PartitionPath.submoduleCondition_2 le_top
theorem liftZero_imp : LiftZero := fun _ => PartitionPath.submoduleConditionEqAevalIff
theorem cancelSteps_imp : CancelSteps := fun h => h.comapBound

/-- Copy of the release `matrixCondition_5` with its orthogonality input (`matrixIdentity_97`) as a hypothesis. -/
theorem boxPolar_copy {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {a a' x : W.M.F}
    (h : L2Filtration.IsOpposite a a')
    (o : ∀ y : W.M.F, IsRenamingInvariant y → conePairing a y = 0 ∧ conePairing a' y = 0)
    (hx : IsPolarToInvariants x) (hk : L2Filtration.PairingsCancelOnSteps a a' x) (c : ℝ≥0) :
    IsPolarToInvariants (x ⊞₂ c • a) ∧ IsPolarToInvariants (x ⊞₂ c • a') := by
  have h' : L2Filtration.IsOpposite a' a := (boxMidIdentityEq a' a).trans h
  have k97 : ∀ y : W.M.F, IsRenamingInvariant y →
      L2Filtration.PairingsCancelOnSteps a a' y ∧ conePairing a y = 0 ∧ conePairing a' y = 0 := fun y hy =>
    ⟨(h.sEqStep y).2 (by rw [matrixIdentity y, matrixIdentity y, (o y hy).1, (o y hy).2, add_zero]), (o y hy).1, (o y hy).2⟩
  have e2 : ∀ {b b' z q : W.M.F}, L2Filtration.IsOpposite b b' → IdealIndRenameBindData b b' z →
      IdealIndRenameBindData b b' q → ∀ c : ℝ≥0, conePairing (z ⊞₂ c • b) q = conePairing z q + c * conePairing b q :=
    fun {b b' z q} hb hz hq c => by
      rw [matrixIdentity, IdealIndRenameBindData.matrixBound (valueEqZero_12 hb c) (hz.stepCondition c)
        (hq.stepCondition c), matrixIdentity_2, matrixIdentity q, matrixIdentity q]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩ <;> obtain ⟨k, e, e'⟩ := k97 q hq
  · rw [e2 h ((h.sEqStep x).1 hk) ((h.sEqStep q).1 k), e, mul_zero, add_zero]
    exact hx q hq
  · rw [e2 h' (show IdealIndRenameBindData a a' x from (h.sEqStep x).1 hk).symm
      (show IdealIndRenameBindData a a' q from (h.sEqStep q).1 k).symm, e', mul_zero, add_zero]
    exact hx q hq

theorem polarH_imp : PolarH := by
  intro p _ W _ PE PN OP CB O D ι φ hφ
  obtain ⟨n, hn⟩ := (atTopRange hφ).exists
  rw [show (D.B ι).H 1 φ = formsInProof_2 W ι (Finset.range n) φ from D.H_one ι φ n (finsuppEqZero.1 hn) hφ.1]
  have top : DependsOn (submoduleSize (cardLeMul p ι (Finset.range n)))
      (cardLeMul p ι (Finset.range n) : Set MixedAlphabetIndex) := dependsOnIffElimInr.2 le_rfl
  have r := (boxPolar_copy (OP (cardLeMul p ι (Finset.range n)))
    (fun y hy => ⟨O (PE ⟨_, top⟩) ((submoduleMatrix_3 ⟨_, top⟩).monoSubsetUnionLeft ⟨_, top⟩) hy,
      O (PN _) ⟨_, leTopMatrixCondition _⟩ hy⟩)
    (PE ⟨_, dependsOnForms (ι := ι) (Finset.range n) φ⟩) (CB (formsInProof_5 (Finset.range n) φ)) 1).2
  simpa [formsInProof_2] using r
end Imp

end OwnAbc.S07G1.Weight

section Audit
open OwnAbc.S07G1.Weight
#g1_direct opposite_coord pairing_invariant succ_invariant weightPolar_of polar_entropy polar_negCoord genF_of genH_of weightPolar_of'
#g1_proof opposite_coord pairing_invariant succ_invariant weightPolar_of polar_entropy polar_negCoord genF_of genH_of weightPolar_of'
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; transport_imp coneAck_imp succOrth_imp genF_imp
  genH_imp fixF_imp fixH_imp negStep_imp liftZero_imp cancelSteps_imp polarH_imp
end Audit
