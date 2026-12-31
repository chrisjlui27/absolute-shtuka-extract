import OwnAbc.S07G1.Meas

/-!
# Gaussian groundwork G4a: the digit-measure argument, ours

Release `PrimeDigitModel.measureIdentity_2`: for `p ≥ 3` the digit measure `m` is the log measure `dμ/μ` on `[1,p)`.
The argument, in plain terms:
* **mass**: `m` lives on `[1,p)` and has total mass `log p` (pairing of the entropy filtration of a uniform digit with
  its weight-1 filtration, which is itself, so the radius² = entropy = `log p`);
* **self-similarity**: with `T μ = √2·μ` reduced into `[1,p)` by powers of `p`, `∫ γ² dm = ∫ (γ∘T)² dm` for every
  bounded weight. One digit with weight `γ` and the normalised sum `(x₀ ⊞ x₁)/√2` of two independent digits with weight
  `γ∘T` have the same radius (two isometric embeddings of one model), and the two summands are orthogonal, so
  radius² = ½(∫(γ∘T)² + ∫(γ∘T)²);
* **uniqueness**: a finite measure on `[1,p)` of mass `log p` invariant under `T` is `dμ/μ`, because `T` is the
  rotation by `log_p √2` on the circle `log_p μ mod 1`, irrational for `p ≥ 3`, and Weyl/unique ergodicity.
The two layers (`mass_of`, `selfSim_of`) and the assembly (`measure_log_of`) are ours. Leaves: the embedding
identity `Embed` (its Gaussian inputs as hypotheses), orthogonality of two coordinates `CoordOrth`, the pairing
formulas `LowInt`/`EntInt`, uniqueness `Unique`, and small facts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.S07G1.MeasOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction MeasureTheory
open ArithmeticProofFramework.ResidueGeometry.G1Copy ArithmeticProofFramework.ResidueGeometry.G3Copy
open ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.G3Meas
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Gauss OwnAbc.S07G1.Const OwnAbc.S07G1.Orth OwnAbc.S07G1.Weight
open OwnAbc.S07G1.Lift OwnAbc.S07G1.Flats OwnAbc.S07G1.Opp OwnAbc.S07G1.Digit OwnAbc.S07G1.Meas
open scoped NNReal

/-- The self-similarity map `μ ↦ √2 μ / p^⌊log_p (√2 μ)⌋`. -/
abbrev T (p : ℕ) : ℝ → ℝ := aevalIdentity_12 p √2

/-- (LowInt) pairing of two weighted filtrations of one uniform digit (release `PrimeDigitModel.lowIdentity`). -/
def LowInt : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)
    {e : MixedSampleSpace → ZMod p} {γ γ' : ℝ → ℝ≥0}, IsUniformLocal e → IsBoundedWeight p γ → IsBoundedWeight p γ' →
    conePairing (D.weightedFiltration γ e) (D.weightedFiltration γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m
/-- (EntInt) pairing with the entropy filtration (release `PrimeDigitModel.eNNRealLeMetric`). -/
def EntInt : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)
    {e : MixedSampleSpace → ZMod p} {γ : ℝ → ℝ≥0}, IsUniformLocal e → IsBoundedWeight p γ →
    conePairing (entropyFiltration W e) (D.weightedFiltration γ e) = ∫ μ, (γ μ : ℝ) ∂D.m
/-- (PairSelf) `⟨x,x⟩ = radius² x` (release `matrixEqPow`). -/
def PairSelf : Prop := ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (x : W.M.F), conePairing x x = radius x ^ 2
/-- (SmulRad) `radius (a • x) = a · radius x` (release `valuationIdentity_3`). -/
def SmulRad : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (a : ℝ≥0) (x : W.M.F), radius (a • x) = a * radius x
/-- (CoordUniform) the coordinates are uniform (release `coordInProof_17`, private). -/
def CoordUniform : Prop := ∀ {p : ℕ} [Fact p.Prime] (n : ℕ), IsUniformLocal (coordVar p n)
/-- (UniformEnt) a uniform digit has entropy `log p` (release `IsUniformLocal.H`). -/
def UniformEnt : Prop := ∀ {p : ℕ} [Fact p.Prime], H (coordVar p 0) = Real.log p
/-- (ModelSupport) the digit measure is finite and lives on `[1,p)` (release `WeightedProjectiveModel.icoEqZero`). -/
def ModelSupport : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (D : PrimeDigitModel W),
    IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0
/-- (OneBounded) the constant weight 1 is bounded (release `IsBoundedWeight.const`). -/
def OneBounded : Prop := ∀ {p : ℕ} [Fact p.Prime], IsBoundedWeight p 1
/-- (IndBounded) indicator weights are bounded (release `IsBoundedWeight.indicatorInProof`). -/
def IndBounded : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {A : Set ℝ}, MeasurableSet A → IsBoundedWeight p (A.indicator fun _ => (1 : ℝ≥0))
/-- (BoundedComp) composing a bounded weight with `T` keeps it bounded (release `aevalIdentity_72`). -/
def BoundedComp : Prop := ∀ {p : ℕ} [Fact p.Prime] {γ : ℝ → ℝ≥0}, IsBoundedWeight p γ → IsBoundedWeight p (γ ∘ T p)
/-- (MeasT) `T` is measurable (release `measurableAevalIdentity`). -/
def MeasT : Prop := ∀ (p : ℕ) [Fact p.Prime], Measurable (T p)
/-- (CoordOrth) **weighted filtrations of two different coordinates are orthogonal** (release
`WeightedProjectiveModel.matrixEqZero_7` through `link`). -/
def CoordOrth : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {γ γ' : ℝ → ℝ≥0},
    IsBoundedWeight p γ → IsBoundedWeight p γ' →
    conePairing (D.weightedFiltration γ (coordVar p 0)) (D.weightedFiltration γ' (coordVar p 1)) = 0
/-- (Embed) **one digit with weight `γ` has the radius of the normalised sum of two independent digits with weight
`γ∘T`** (release `existsSubalgebraAlgebraicIndependent` + isometry of the embeddings; Gaussian inputs as
hypotheses). -/
def Embed : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense], OrthFacts W → DigitFacts W → OppFacts W →
    MeasFacts W → ∀ (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0}, IsBoundedWeight p γ →
    radius (D.weightedFiltration γ (coordVar p 0)) =
      radius ((NNReal.sqrt 2)⁻¹ • (D.weightedFiltration (γ ∘ T p) (coordVar p 0) ⊞₂
        D.weightedFiltration (γ ∘ T p) (coordVar p 1)))
/-- (Unique) **a finite measure on `[1,p)` of mass `log p` invariant under `T` is `dμ/μ`** (release `mEqMeasure_2`:
Weyl for the irrational rotation by `log_p √2`). -/
def Unique : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], 3 ≤ p → ∀ (m : Measure ℝ) [IsFiniteMeasure m], m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
    m.real Set.univ = Real.log p → m.map (T p) = m → m = logMeasure p

/-! ## Ours -/

/-- **Mass**: the digit measure has total mass `log p` (ours; release `isFiniteMeasureEqReal`, mass part). -/
theorem mass_of (L : Leaves) (PE : ProfEnt) (EI : EntInt) (PS : PairSelf) (CU : CoordUniform) (UE : UniformEnt)
    (OB : OneBounded) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) :
    D.m.real Set.univ = Real.log p := by
  have h := EI D (CU 0) OB
  rw [D.one _ (CU 0), PS, radius_entropy L PE W (CU 0).1, UE] at h
  rw [h]
  simp only [Pi.one_apply, NNReal.coe_one, integral_const, smul_eq_mul, mul_one]

/-- **Self-similarity**: `∫ γ² dm = ∫ (γ∘T)² dm` (ours; release `integralEqAevalIdentity_2`). -/
theorem selfSim_of (LI : LowInt) (PS : PairSelf) (SR : SmulRad) (BN : BoxNorm) (CU : CoordUniform) (CO : CoordOrth)
    (BC : BoundedComp) (EM : Embed) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]
    (o : OrthFacts W) (d : DigitFacts W) (f : OppFacts W) (m : MeasFacts W) (D : PrimeDigitModel W)
    {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) :
    ∫ μ, (γ μ * γ μ : ℝ) ∂D.m = ∫ μ, ((γ ∘ T p) μ * (γ ∘ T p) μ : ℝ) ∂D.m := by
  have e := congrArg (· ^ 2) (EM o d f m D hγ)
  rw [SR, mul_pow, BN, ← PS, ← PS, ← PS, LI D (CU 0) hγ hγ, LI D (CU 0) (BC hγ) (BC hγ), LI D (CU 1) (BC hγ) (BC hγ),
    CO D (BC hγ) (BC hγ)] at e
  have s : (((NNReal.sqrt 2)⁻¹ : ℝ≥0) : ℝ) ^ 2 = 1 / 2 := by
    rw [NNReal.coe_inv, Real.coe_sqrt, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [s] at e
  linarith

/-- **The digit measure is the log measure** (ours; release `PrimeDigitModel.measureIdentity_2`). -/
theorem measure_log_of (L : Leaves) (PE : ProfEnt) (LI : LowInt) (EI : EntInt) (PS : PairSelf) (SR : SmulRad)
    (BN : BoxNorm) (CU : CoordUniform) (UE : UniformEnt) (MS : ModelSupport) (OB : OneBounded) (IB : IndBounded)
    (BC : BoundedComp) (MT : MeasT) (CO : CoordOrth) (EM : Embed) (U : Unique) {p : ℕ} [Fact p.Prime]
    {W : ResidueGaussianGeometry p} [W.IsDense] (o : OrthFacts W) (d : DigitFacts W) (f : OppFacts W)
    (m : MeasFacts W) (D : PrimeDigitModel W) (hp : 3 ≤ p) : D.m = logMeasure p := by
  obtain ⟨fin, supp⟩ := MS D
  refine U hp D.m supp (mass_of L PE EI PS CU UE OB D) (Measure.ext fun A hA => ?_)
  have sq : ∀ μ, ((A.indicator fun _ => (1 : ℝ≥0)) μ * (A.indicator fun _ => (1 : ℝ≥0)) μ : ℝ) =
      A.indicator 1 μ := fun μ => by by_cases h : μ ∈ A <;> simp [h]
  have := selfSim_of LI PS SR BN CU CO BC EM o d f m D (IB hA)
  simp only [Function.comp_apply] at this
  simp only [sq] at this
  have pre : (fun μ => A.indicator (1 : ℝ → ℝ) (T p μ)) = (T p ⁻¹' A).indicator 1 := funext fun μ => by
    by_cases h : T p μ ∈ A <;> simp [h]
  rw [integral_indicator_one hA, pre, integral_indicator_one (MT p hA)] at this
  rw [Measure.map_apply (MT p) hA, ← measureReal_eq_measureReal_iff, this]

/-- **(DigitMeasureLog), ours down to the embedding and uniqueness leaves** (release `measureIdentity_2`). -/
theorem digitMeasureLog_of' (L : Leaves) (WP : WeightPolar) (CS : ProfCS) (LP : LiftPath) (BCa : BoxCancel)
    (COn : CoordOn) (NS : NegStep) (LZ : LiftZero) (EIn : EntropyIndep) (EC : EntropyConst) (PE : ProfEnt)
    (LI : LowInt) (EI : EntInt) (PS : PairSelf) (SR : SmulRad) (BN : BoxNorm) (CU : CoordUniform) (UE : UniformEnt)
    (MS : ModelSupport) (OB : OneBounded) (IB : IndBounded) (BC : BoundedComp) (MT : MeasT) (CO : CoordOrth)
    (EM : Embed) (U : Unique) : DigitMeasureLog := by
  intro p _ W _ D hp
  exact measure_log_of L PE LI EI PS SR BN CU UE MS OB IB BC MT CO EM U (orthFacts_of L W) (digitFacts_of WP W)
    (oppFacts_of L CS LP BCa COn NS LZ EIn EC W) (measFacts_of L PE W) D hp

/-! ## Leaves discharged by the release (measurement only) -/
section Imp
open DisjointLeftFactTheory
theorem lowInt_imp : LowInt := by
  intro p _ W _ D e γ γ' he hγ hγ'
  exact D.lowIdentity hγ hγ' he
theorem entInt_imp : EntInt := by
  intro p _ W _ D e γ he hγ
  exact D.eNNRealLeMetric hγ he
theorem pairSelf_imp : PairSelf := fun x => matrixEqPow x
theorem smulRad_imp : SmulRad := fun a x => valuationIdentity_3 a x
theorem coordUniform_imp : CoordUniform := fun n => coordInProof17C n
theorem uniformEnt_imp : UniformEnt := by
  intro p _
  rw [(coordInProof17C 0).H, ZMod.card]
theorem modelSupport_imp : ModelSupport := fun {p} _ {W} D =>
  ⟨D.m_B (.refl ℕ) ▸ inferInstance, by
    have : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
      rw [← D.m_B (.refl ℕ)]
      exact (D.B _).icoEqZero
    exact ae_iff.1 this⟩
theorem oneBounded_imp : OneBounded := fun {p} _ => show IsBoundedWeight p 1 from IsBoundedWeight.const 1
theorem indBounded_imp : IndBounded := fun hA => (IsBoundedWeight.const 1).indicatorInProof hA
theorem boundedComp_imp : BoundedComp := fun h => aevalIdentity_72 h (by positivity)
theorem measT_imp : MeasT := fun _ _ => DisjointLeftFactTheory.measurableAevalIdentity _
theorem unique_imp : Unique := fun h3 m _ h0 h1 h => mEqMeasure_2 h3 m h0 h1 h
theorem coordOrth_imp : CoordOrth := by
  intro p _ W _ D γ γ' hγ hγ'
  have := (D.B all).matrixEqZero_7 hγ hγ' (linearIndependentZMod_3 (p := p) zero_ne_one)
  rwa [D.link _ _ _ hγ (valueNeZero_3 _), D.link _ _ _ hγ' (valueNeZero_3 _), e, e, finsuppEqCoord, finsuppEqCoord] at this
theorem embed_imp : Embed := by
  intro p _ W _ o d f m D γ hγ
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := existsSubalgebraAlgebraicIndependentC D (fun _ : Unit => 2) (fun _ => two_pos) (E := fun _ => coordVar p 0)
    (E' := fun a => coordVar p a.2) ((coordInProof17C 0).comp (uniqueApplySymmApply (Equiv.funUnique Unit _).symm))
    (coordGt2C.comp (uniqueApplySymmApply ((Equiv.uniqueSigma fun _ : Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := (coneIdentity_4 φ hφ (x ((), ⟨γ, hγ⟩))).trans (coneIdentity_4 ψ hψ _).symm
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [e, IsDenseEqvTheory_2.spanIdentity_6]
  rfl
end Imp

end OwnAbc.S07G1.MeasOwn

section Audit
open OwnAbc.S07G1.MeasOwn
#g1_direct mass_of selfSim_of measure_log_of digitMeasureLog_of'
#g1_proof mass_of selfSim_of measure_log_of digitMeasureLog_of'
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; lowInt_imp entInt_imp pairSelf_imp smulRad_imp
  coordUniform_imp uniformEnt_imp modelSupport_imp oneBounded_imp indBounded_imp boundedComp_imp measT_imp unique_imp
  coordOrth_imp embed_imp OwnAbc.S07G1.Meas.measureFrom_imp
end Audit
