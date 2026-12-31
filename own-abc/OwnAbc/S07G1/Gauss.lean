import OwnAbc.S07G1.Pair

/-!
# Gaussian groundwork G1c: the Gaussian kernel (ours)

This is the only place the geometry's Gaussian law is read. Release pieces replaced:
* `GaussianGeometry.normIdentity` (209 outside the spectral theorem: it is a projection of the whole chain-law
  theorem `HasGaussianChainLaw.algebraMapMapRingHom`): for a path `x` on `I`, `F x` is centred and
  `|F x|² = P_I(x, x)` (the entropy-profile pairing). Ours `centred_radius`: read the chain law at `(x, x)`.
* `stepIdentity_79` (zero correlation ⇒ the joint step ranks factor) — ours `ranks_mul_of_tail`.
* `GaussianGeometry.matrixEqZero_14` (paths on disjoint blocks give orthogonal filtrations) — ours `pairing_disjoint`:
  axiom `add` + the radius formula + additivity of the profile pairing over disjoint blocks.
* `stepIdentity_84` (paths on disjoint blocks have independent step ranks) — ours `ranks_mul_disjoint`.

Classical content: for `(X, Y) = (pZ₁, qZ₁ + rZ₂)` with `Z₁, Z₂` independent standard normals,
`E[XY] = pq`, and if `pq = 0` the events `{X ≥ a}`, `{Y ≥ b}` are independent.
-/

set_option autoImplicit false

noncomputable section

namespace OwnAbc.S07G1.Gauss
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-! ## Leaves (L²-filtration calculus; all inside the spectral theorem's closure) -/

/-- (JointExt) **A finite measure with the step ranks as its quadrant masses is the joint rank measure** (release
`L2Filtration.measureIdentity`). -/
def JointExt : Prop :=
  ∀ {L : Type} [CompleteRankLattice L] (x y : L2Filtration L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ],
    (∀ a b, μ.real (Ici a ×ˢ Ici b) = RealValuedLattice.val (x.step a ⊓ y.step b)) → L2Filtration.jointRankMeasure x y = μ

/-- (PairInt) **The pairing is the mixed moment of the joint rank measure** (release `L2Filtration.lowIdentity`). -/
def PairInt : Prop :=
  ∀ {L : Type} [CompleteRankLattice L] (x y : L2Filtration L),
    conePairing x y = ∫ p, p.1 * p.2 ∂L2Filtration.jointRankMeasure x y

/-- (Marg) **Marginals of the joint rank measure are the step ranks** (release `L2Filtration.measureEqStep_2`,
`measureEqStep_3`). -/
def Marg : Prop :=
  ∀ {L : Type} [CompleteRankLattice L] (x y : L2Filtration L) (a b : ℝ),
    (L2Filtration.jointRankMeasure x y).real (Ici a ×ˢ univ) = RealValuedLattice.val (x.step a) ∧
    (L2Filtration.jointRankMeasure x y).real (univ ×ˢ Ici b) = RealValuedLattice.val (y.step b)

/-- (RadInt) **The squared radius is the second moment of the rank measure** (release `L2Filtration.powEqIntegral`). -/
def RadInt : Prop :=
  ∀ {L : Type} [CompleteRankLattice L] (x : L2Filtration L), radius x ^ 2 = ∫ a, a ^ 2 ∂x.rankMeasure

/-- (AddOn) **Two filtrations on disjoint blocks add to a filtration on the union** (release
`PartitionPath.IsFiltrationOn.add`). -/
def AddOn : Prop :=
  ∀ {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn I →
    x'.IsFiltrationOn I' → Disjoint I I' → (x.add x').IsFiltrationOn (I ∪ I')

/-- (ProfAdd) **The entropy-profile pairing is additive over disjoint blocks** (release
`RenamingLeBotIffTheory.unionEqAdd_3`; additivity of entropy for independent coordinate blocks). -/
def ProfAdd : Prop :=
  ∀ {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn I →
    x'.IsFiltrationOn I' → Disjoint I I' →
    PartitionPath.entropyProfilePairing (I ∪ I') (x.add x') (x.add x') =
      PartitionPath.entropyProfilePairing I x x + PartitionPath.entropyProfilePairing I' x' x'

/-! ## Gaussian computations (ours) -/

/-- The standard Gaussian on the plane. -/
abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

theorem joint_of_tail (JE : JointExt) {L : Type} [CompleteRankLattice L] {x y : L2Filtration L} {p q r : ℝ}
    (h : ∀ a b, RealValuedLattice.val (x.step a ⊓ y.step b) = bivariateGaussianTail p q r a b) :
    L2Filtration.jointRankMeasure x y = γ₂.map fun z => (p * z.1, q * z.1 + r * z.2) :=
  JE x y fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), h]
    rfl

theorem pairing_of_tail (JE : JointExt) (PI : PairInt) {L : Type} [CompleteRankLattice L] {x y : L2Filtration L}
    {p q r : ℝ} (h : ∀ a b, RealValuedLattice.val (x.step a ⊓ y.step b) = bivariateGaussianTail p q r a b) :
    conePairing x y = p * q := by
  have l2 : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have int : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := l2.integrable one_le_two
  have sq : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := 1)
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + r * z.2) = p * q * (z.1 ^ 2 * 1) + p * r * (z.1 * z.2) :=
    fun z => by ring
  rw [PI, joint_of_tail JE h, integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_add ((l2.integrable_sq.mul_prod (integrable_const 1)).const_mul _) ((int.mul_prod int).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t), sq]
  simp

/-- **Zero correlation ⇒ the step ranks factor** (ours; release `stepIdentity_79`). -/
theorem ranks_mul_of_tail (JE : JointExt) (PI : PairInt) (MG : Marg) {L : Type} [CompleteRankLattice L]
    {x y : L2Filtration L} {p q r : ℝ}
    (h : ∀ a b, RealValuedLattice.val (x.step a ⊓ y.step b) = bivariateGaussianTail p q r a b)
    (h0 : conePairing x y = 0) (a b : ℝ) :
    RealValuedLattice.val (x.step a ⊓ y.step b) = RealValuedLattice.val (x.step a) * RealValuedLattice.val (y.step b) := by
  have hx : RealValuedLattice.val (x.step a) = γ₂.real {z | a ≤ p * z.1} := by
    rw [← (MG x y a b).1, joint_of_tail JE h, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod .univ)]
    congr 1; ext; simp
  have hy : RealValuedLattice.val (y.step b) = γ₂.real {z | b ≤ q * z.1 + r * z.2} := by
    rw [← (MG x y a b).2, joint_of_tail JE h, map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1; ext; simp
  rw [h, hx, hy]
  delta bivariateGaussianTail
  rcases mul_eq_zero.1 ((pairing_of_tail JE PI h).symm.trans h0) with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [ha]
  · have e₁ : {z : ℝ × ℝ | a ≤ p * z.1 ∧ b ≤ 0 * z.1 + r * z.2} = {t | a ≤ p * t} ×ˢ {t | b ≤ r * t} := by
      ext; simp
    have e₂ : {z : ℝ × ℝ | a ≤ p * z.1} = {t | a ≤ p * t} ×ˢ Set.univ := by ext; simp
    have e₃ : {z : ℝ × ℝ | b ≤ 0 * z.1 + r * z.2} = Set.univ ×ˢ {t | b ≤ r * t} := by ext; simp
    rw [e₁, e₂, e₃]
    simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]

/-- The first marginal of the law `(pZ₁, qZ₁ + rZ₂)` is `pZ₁`. -/
theorem fst_map (p q r : ℝ) :
    (γ₂.map fun z => (p * z.1, q * z.1 + r * z.2)).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  have fst := Measure.map_fst_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  rw [measure_univ, one_smul] at fst
  rw [Measure.map_map measurable_fst (by fun_prop)]
  conv_rhs => rw [← fst]
  rw [Measure.map_map (by fun_prop) measurable_fst]
  rfl

/-- **Rank measure of a diagonal Gaussian law** (ours). -/
theorem rankMeasure_of_tail (JE : JointExt) {L : Type} [CompleteRankLattice L] {x : L2Filtration L} {p q r : ℝ}
    (h : ∀ a b, RealValuedLattice.val (x.step a ⊓ x.step b) = bivariateGaussianTail p q r a b) :
    x.rankMeasure = (gaussianReal 0 1).map fun z => p * z := by
  show (L2Filtration.jointRankMeasure x x).map Prod.fst = _
  rw [joint_of_tail JE h, fst_map]

theorem firstMoment_of_tail (JE : JointExt) {L : Type} [CompleteRankLattice L] {x : L2Filtration L} {p q r : ℝ}
    (h : ∀ a b, RealValuedLattice.val (x.step a ⊓ x.step b) = bivariateGaussianTail p q r a b) :
    x.firstMoment = 0 := by
  show ∫ a, a ∂x.rankMeasure = 0
  rw [rankMeasure_of_tail JE h, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal,
    mul_zero]

theorem radius_of_tail (JE : JointExt) (RI : RadInt) {L : Type} [CompleteRankLattice L] {x : L2Filtration L}
    {p q r : ℝ} (h : ∀ a b, RealValuedLattice.val (x.step a ⊓ x.step b) = bivariateGaussianTail p q r a b) :
    radius x ^ 2 = p ^ 2 := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [RI, rankMeasure_of_tail JE h, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

/-! ## Partition-path facts (ours) -/

/-- A filtration on `I` is on a common chain with itself. -/
theorem onCommonChain_self {x : PartitionPath MixedAlphabetIndex} {I : Finset MixedAlphabetIndex}
    (h : x.IsFiltrationOn I) : PartitionPath.OnCommonChain I x x := by
  refine ⟨h, h, fun s t => ?_⟩
  rcases le_total s t with hst | hst
  · exact Or.inl (sup_le_sup_right (h.mono hst) _)
  · exact Or.inr (sup_le_sup_right (h.mono hst) _)

/-- The entropy of a partition on a finite block is nonnegative. -/
theorem partitionEntropy_nonneg (I : Finset MixedAlphabetIndex) (Y : SamplePartition MixedAlphabetIndex) :
    0 ≤ partitionEntropy I Y := by
  classical
  unfold partitionEntropy
  refine Finset.expect_nonneg fun a _ => ?_
  rw [neg_nonneg]
  exact Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one)

theorem profile_self_nonneg {x : PartitionPath MixedAlphabetIndex} (I : Finset MixedAlphabetIndex) :
    0 ≤ PartitionPath.entropyProfilePairing I x x := by
  unfold PartitionPath.entropyProfilePairing
  exact intervalIntegral.integral_nonneg (partitionEntropy_nonneg _ _) fun _ _ => mul_self_nonneg _

/-! ## The geometry's kernel (ours) -/

/-- **Centred, with squared radius the profile pairing** (ours; release `GaussianGeometry.normIdentity` with
`normEqValuationBound`). The chain law at `(x, x)` with `p = q = √P`, `r = 0`. -/
theorem centred_radius (JE : JointExt) (RI : RadInt) {K : Type} [Field K] (W : GaussianGeometry K)
    {x : PartitionPath MixedAlphabetIndex} {I : Finset MixedAlphabetIndex} (h : x.IsFiltrationOn I) :
    (W.F x).firstMoment = 0 ∧ radius (W.F x) ^ 2 = PartitionPath.entropyProfilePairing I x x := by
  set P := PartitionPath.entropyProfilePairing I x x
  have hP : 0 ≤ P := profile_self_nonneg I
  have hs : √P ^ 2 = P := Real.sq_sqrt hP
  have law := W.chain I x x ⟨I, h⟩ ⟨I, h⟩ (onCommonChain_self h) (√P) (√P) 0 hs (by rw [← sq, hs])
    (by rw [hs]; ring)
  exact ⟨firstMoment_of_tail JE law, (radius_of_tail JE RI law).trans hs⟩

/-- **Paths on disjoint blocks give orthogonal filtrations** (ours; release `GaussianGeometry.matrixEqZero_14`). -/
theorem pairing_disjoint (JE : JointExt) (RI : RadInt) (BN : OwnAbc.S07R5Pyth.Pyth.BoxNorm) (AO : AddOn)
    (PA : ProfAdd) {p : ℕ} [Fact p.Prime] (W : ResidueGaussianGeometry p) {I I' : Finset MixedAlphabetIndex}
    {x x' : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : conePairing (W.F x) (W.F x') = 0 := by
  have sum := BN (W.F x) (W.F x')
  rw [← W.add I I' x x' h h' hd, (centred_radius JE RI W (AO h h' hd)).2, (centred_radius JE RI W h).2,
    (centred_radius JE RI W h').2, PA h h' hd] at sum
  linarith

/-- **Paths on disjoint blocks have independent step ranks** (ours; release `stepIdentity_84`). -/
theorem ranks_mul_disjoint (JE : JointExt) (PI : PairInt) (MG : Marg) (RI : RadInt)
    (BN : OwnAbc.S07R5Pyth.Pyth.BoxNorm) (AO : AddOn) (PA : ProfAdd) {p : ℕ} [Fact p.Prime]
    (W : ResidueGaussianGeometry p) {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}
    (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') (a b : ℝ) :
    FiniteMassSubmoduleSystem.rank ((W.F x).step a ⊓ (W.F x').step b) =
      FiniteMassSubmoduleSystem.rank ((W.F x).step a) * FiniteMassSubmoduleSystem.rank ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact ranks_mul_of_tail JE PI MG hn (pairing_disjoint JE RI BN AO PA W h h' hd) a b

/-! ## Leaves discharged by the release (measurement only) -/
theorem jointExt_imp : JointExt := fun x y _ _ h => L2Filtration.measureIdentity x y h
theorem pairInt_imp : PairInt := fun x y => L2Filtration.lowIdentity x y
theorem marg_imp : Marg := fun x y a b => ⟨L2Filtration.measureEqStep_2 x y a, L2Filtration.measureEqStep_3 x y b⟩
theorem radInt_imp : RadInt := fun x => L2Filtration.powEqIntegral x
theorem addOn_imp : AddOn := fun h h' hd => h.add h' hd
theorem profAdd_imp : ProfAdd := fun h h' hd => RenamingLeBotIffTheory.unionEqAdd_3 h h' hd

end OwnAbc.S07G1.Gauss

section Audit
open OwnAbc.S07G1.Gauss
#g1_direct centred_radius pairing_disjoint ranks_mul_disjoint ranks_mul_of_tail
#g1_proof centred_radius pairing_disjoint ranks_mul_disjoint
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; jointExt_imp pairInt_imp marg_imp radInt_imp
  addOn_imp profAdd_imp OwnAbc.S07R5Pyth.Pyth.boxNorm_imp
end Audit
