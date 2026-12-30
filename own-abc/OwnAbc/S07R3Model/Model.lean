import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower
import OwnAbc.Audit

/-!
# Step 7 round 3: the lifting-model construction (`massSubgroupZMod`), three layers down

Plain math: `research/step7-core/round3/lifting-model-memo.md`. Release: `ResidueGeometry.massSubgroupZMod`
(6,619 theorems without projections, 5,871 beyond its vocabulary).

Ours (each proof cites no release theorem; the imported facts are explicit hypotheses):
* `modelExists_of`  — layer A: lifting model = directional ultralimit (UL) + eventual fixity (Fix) +
  point/hyperplane data in the limit (PH) + weighted projective model of such data (WPM).
* `spectral_of`     — layer B: every point–hyperplane model has a spectral representation, from
  (SpecBig) a spectral representation after enlargement, (Back) dense partner data for the original model after a
  further extension, (Dense) dense partner data ⇒ spectral representation, (Desc) descent along an embedding.
* `specBig_of`      — layer C: (SpecBig) from (Closure) a countable closed family of models with partners, (Rat)
  rational-parameter partner data from such a family, and (Dense).
* `closure_of`      — layer D: (Closure) from (Iter) the iterated one-step enlargement along an enumeration of tasks;
  the enumeration `tasks_enum` is ours (Mathlib only).
-/

set_option autoImplicit false

noncomputable section

namespace OwnAbc.S07R3Model
open Filter
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.PointHyperplaneModel
open scoped NNReal

/-! ## Layer A: the lifting model -/

/-- (UL) **Directional ultralimit exists** (release `subgroupMulAction`): a mass-1 system with a group action and
a sequence `V d` that every group element eventually fixes has a directional ultralimit. -/
def UltralimitExists : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ],
    M.mass = 1 → ∀ (a : Action Γ M) (V : ℕ → M.F), (∀ g, ∀ᶠ d in atTop, a.smul g (V d) = V d) →
      Nonempty (DirectionalUltralimit a V)

/-- (Fix) **Eventual fixity** (release `subgroupZModEqRangeRenaming`, first component): each element of the stable
group fixes the coordinate box sum `coordBoxSum G d` once `d` is large. -/
def EventuallyFixed : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ g : stableGLModPow p j, ∀ᶠ d in atTop, (stableGLAction W j).smul g (coordBoxSum G d) = coordBoxSum G d

/-- (PH) **The limit carries point/hyperplane data** (release `spanGtFinsuppSingle`): the ultralimits of the
subspace filtrations at lines, and the embedded hyperplane filtrations, satisfy the eleven conditions
`SubfieldMatrixConditionElimTagData` (GL-invariance of all ranks, scaling invariance, orthogonality, antipodality,
the two box identities). -/
def PointHyperplaneData : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G)),
    IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    SupportedEqSpanSingleSupportSingleTheory.SubfieldMatrixConditionElimTagData
      (fun d => T.low (subspaceFiltration G (Submodule.span (ZMod p) {d})))
      fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ)

/-- (WPM) **Weighted projective model of point/hyperplane data** (release
`SubfieldMatrixConditionElimTagData.measurableSetEqIoc`). -/
def WeightedModelExists : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}, N.mass = 1 →
    ∀ {F : FpSpace p → N.F} {H : FpDual p → N.F},
      SupportedEqSpanSingleSupportSingleTheory.SubfieldMatrixConditionElimTagData F H →
      ∃ Z : WeightedProjectiveModel p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧
        ∀ φ, IsNonzeroFinitelySupported p φ → Z.H 1 φ = H φ

/-- **Layer A (ours; release `massSubgroupZMod`).** -/
theorem modelExists_of (UL : UltralimitExists) (Fix : EventuallyFixed) (PH : PointHyperplaneData)
    (WPM : WeightedModelExists) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]
    {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j}
    (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) : Nonempty (LiftingModel D η l G) := by
  obtain ⟨T⟩ := UL W.mass (stableGLAction W j) (coordBoxSum G) (Fix h hG)
  obtain ⟨Z, hF, hH⟩ := WPM T.mass (PH T h hG)
  exact ⟨⟨T, Z, hF, hH⟩⟩

/-! ## Layer B: the spectral representation of a point–hyperplane model -/

/-- (SpecBig) **Spectral representation after enlargement** (release `existsNullCondition_4`). -/
def SpecAfterEnlarge : Prop :=
  ∀ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
    [IsAlgClosed K] (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (X : PointHyperplaneModel O.a),
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a)
      (X' : PointHyperplaneModel O'.a), d.NullCondition X X' ∧ Nonempty (SpectralRepresentation X')

/-- (Back) **Dense partner data for the original model** (release `SubringGenEvalCanData.existsSubgroupZModExt`):
from an enlargement `X ↦ X'` with a spectral representation of `X'`, after a further extension the original model
has dense partner data. -/
def PartnersBack : Prop :=
  ∀ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
    [IsAlgClosed K] (σ : SubringGenEvalCanData K p),
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T),
      Nonempty (DenseDenseBaseToNNRealCoeData (σ.X.topNullCondition E.i))

/-- (Dense) **Dense partner data give a spectral representation** (release
`DenseDenseBaseToNNRealCoeData.outPrime`): the monotone family of partners is a spectral family. -/
def DenseToSpectral : Prop :=
  ∀ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
    [IsAlgClosed K] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}, M.mass = 1 →
    ∀ {X : PointHyperplaneModel a}, DenseDenseBaseToNNRealCoeData X → Nonempty (SpectralRepresentation X)

/-- (Desc) **Descent of a spectral representation along an embedding** (release
`SpectralRepresentation.sizeBound`). -/
def SpectralDescent : Prop :=
  ∀ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
    [IsAlgClosed K] {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
    {b : Action (eventuallyFixingGL p) N}, M.mass = 1 → ∀ (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a),
    SpectralRepresentation (X.topNullCondition i) → Nonempty (SpectralRepresentation X)

/-- **Layer B (ours; release `ResidueGeometry.measurableSetEqIoc`).** -/
theorem spectral_of (SB : SpecAfterEnlarge) (BK : PartnersBack) (DS : DenseToSpectral) (DC : SpectralDescent)
    {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
    [IsAlgClosed K] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (hM : M.mass = 1)
    (X : PointHyperplaneModel a) : Nonempty (SpectralRepresentation X) := by
  obtain ⟨O', d, X', h, ⟨B⟩⟩ := SB ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := BK ⟨⟨⟨M, a, hM⟩, O', d⟩, X, X', h, B⟩
  obtain ⟨B'⟩ := DS T.src.one P
  exact DC hM E.i X B'

/-! ## Layer C: (SpecBig) -/

/-- (Closure) **A countable closed family with partners** (release `nullConditionMemBoxCondition`): after an
enlargement, `X` lies in a family `𝒟` of pairwise compatible models, closed under rational box combinations, in
which every model has a partner (`ExpSymCondition`). -/
def ClosedFamily : Prop :=
  ∀ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
    [IsAlgClosed K] (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (X : PointHyperplaneModel O.a),
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a)
      (X' : PointHyperplaneModel O'.a) (𝒟 : Set (PointHyperplaneModel O'.a)), d.NullCondition X X' ∧
      X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compatible Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, IsBoxSum ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, ExpSymCondition Y P

/-- (Rat) **Rational-parameter partner data from a closed family** (release `rangeNNRat`; its proof is the
monotonicity of partners, `downActSmul`). -/
def RationalPartners : Prop :=
  ∀ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
    [IsAlgClosed K] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}, M.mass = 1 →
    ∀ {X : PointHyperplaneModel a} {𝒟 : Set (PointHyperplaneModel a)}, X ∈ 𝒟 → (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compatible Y Z) →
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, IsBoxSum ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) →
      (∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, ExpSymCondition Y P) → Nonempty (DenseDenseBaseToNNRealCoeData X)

/-- **Layer C (ours; release `existsNullCondition_4`).** -/
theorem specBig_of (CF : ClosedFamily) (RP : RationalPartners) (DS : DenseToSpectral) : SpecAfterEnlarge := by
  intro K _ p _ _ _ _ _ _ O X
  obtain ⟨O', d, X', 𝒟, h, hX, hc, hs, hP⟩ := CF O X
  obtain ⟨P⟩ := RP O'.one hX hc hs hP
  exact ⟨O', d, X', h, DS O'.one P⟩

/-! ## Layer D: (Closure) from the iterated one-step enlargement -/

open CompatPerfectRingTheory_2 in
/-- (Iter) **Iterated one-step enlargement** (release `existsSubgroupZModNullCondition`): for any sequence of tasks
(`comb i j s t`: add the box sum of `s • Y i` and `t • Y j`; `adj i`: add a partner of `Y i`), there is one
enlargement carrying a sequence `Y` of pairwise compatible models, `Y 0` the image of `X`, with task `n` done at
step `n + 1`. -/
def IteratedEnlarge : Prop :=
  ∀ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
    [IsAlgClosed K] (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (X : PointHyperplaneModel O.a)
    (τ : ℕ → SubmoduleSystemSubElimInrDepthData),
    ∃ (Ω : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a Ω.a)
      (Y : ℕ → PointHyperplaneModel Ω.a), d.NullCondition X (Y 0) ∧
      (∀ i j, Compatible (Y i) (Y j)) ∧ ∀ n, combBoxCondition Y n (τ n)

open CompatPerfectRingTheory_2 in
/-- Every task occurs infinitely often in some enumeration (ours; Mathlib only). -/
theorem tasks_enum : ∃ τ : ℕ → SubmoduleSystemSubElimInrDepthData, ∀ t m, ∃ n ≥ m, τ n = t := by
  -- countability and nonemptiness proved here (not the release's derived instances)
  let code : SubmoduleSystemSubElimInrDepthData → (ℕ × ℕ × ℚ≥0 × ℚ≥0) ⊕ ℕ
    | .comb i j s t => .inl (i, j, s, t)
    | .adj i => .inr i
  have hcode : Function.Injective code := by
    rintro (⟨i, j, s, t⟩ | i) (⟨i', j', s', t'⟩ | i') h <;> simp_all [code]
  have : Countable SubmoduleSystemSubElimInrDepthData := hcode.countable
  have : Nonempty SubmoduleSystemSubElimInrDepthData := ⟨.adj 0⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat SubmoduleSystemSubElimInrDepthData
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨k.pair m, Nat.right_le_pair k m, by simp only [Nat.unpair_pair]⟩

open CompatPerfectRingTheory_2 in
/-- **Layer D (ours; release `nullConditionMemBoxCondition`).** The family is the range of `Y`; a box combination of
`Y i`, `Y j` is the model added at the first step `n ≥ max i j` where that task comes up, a partner likewise. -/
theorem closure_of (IT : IteratedEnlarge) : ClosedFamily := by
  intro K _ p _ _ _ _ _ _ O X
  obtain ⟨τ, hτ⟩ := tasks_enum
  obtain ⟨Ω, d, Y, h0, compat, done⟩ := IT O X τ
  refine ⟨Ω, d, Y 0, Set.range Y, h0, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact compat i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, e⟩ := hτ (.comb i j s t) (max i j)
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : combBoxCondition Y n (.comb i j s t)) (le_of_max_le_left hn)
      (le_of_max_le_right hn)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, e⟩ := hτ (.adj i) i
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : combBoxCondition Y n (.adj i)) hn⟩

/-! ## The imported versions (the release facts plugged in; these are *not* ours) -/

theorem ul_imported : UltralimitExists := fun hM a V h => subgroupMulAction hM a V h
theorem fix_imported : EventuallyFixed := fun h hG g =>
  (subgroupZModEqRangeRenaming h hG g).mono fun _ hd => hd.1
theorem ph_imported : PointHyperplaneData := fun T h hG =>
  SupportedEqSpanSingleSupportSingleTheory.spanGtFinsuppSingle T h hG
theorem wpm_imported : WeightedModelExists := fun hN _ _ h => h.measurableSetEqIoc hN
theorem model_imported {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]
    {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j}
    (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) : Nonempty (LiftingModel D η l G) :=
  modelExists_of ul_imported fix_imported ph_imported wpm_imported h hG

theorem specBig_imported : SpecAfterEnlarge := fun O X => existsNullCondition_4 O X
theorem back_imported : PartnersBack := fun σ => σ.existsSubgroupZModExt
theorem dense_imported : DenseToSpectral := fun hM _ P => P.outPrime hM
theorem desc_imported : SpectralDescent := fun hM i X B => B.sizeBound hM i X
theorem iter_imported : IteratedEnlarge := fun O X τ =>
  CompatPerfectRingTheory_2.existsSubgroupZModNullCondition O X τ
theorem rat_imported : RationalPartners := by
  intro K _ p _ _ _ _ _ _ M a hM X 𝒟 hX hc hs hP
  exact rangeNNRat hM hX hc hs hP
theorem spectral_imported {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K] [IsAlgClosed K] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
    (hM : M.mass = 1) (X : PointHyperplaneModel a) : Nonempty (SpectralRepresentation X) :=
  spectral_of (specBig_of (closure_of iter_imported) rat_imported dense_imported) back_imported dense_imported
    desc_imported hM X

end OwnAbc.S07R3Model

/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R3Model.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R3Model.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R3Model.walkable env n do continue
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
      if ctors then
        if let .inductInfo iv := ci then
          for d in iv.ctors do
            unless seen.contains d do stack := stack.push d
  return seen

open Lean Meta Elab Command in
def OwnAbc.S07R3Model.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
  let mut out : NameSet := {}
  for n in cl do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          (!withProj && env.isProjectionFn n) do
        out := out.insert n
  return out

open Lean Meta Elab Command in
def OwnAbc.S07R3Model.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R3Model.repoThmsOf env (OwnAbc.S07R3Model.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R3Model.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R3Model.repoThmsOf env (OwnAbc.S07R3Model.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r3_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r3_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R3Model.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r3_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r3_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R3Model.repoThms env c
    let sb := OwnAbc.S07R3Model.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r3_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r3_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R3Model.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r3_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r3_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R3Model.repoThms env ca
  let sb := OwnAbc.S07R3Model.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r3_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r3_direct " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let mut seen : NameSet := {}
    let mut stack : Array Name := #[c]
    let mut thms : Array Name := #[]
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      if seen.contains n then continue
      seen := seen.insert n
      match env.getModuleIdxFor? n with
      | some idx =>
        if OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! then
          if let some (.thmInfo _) := env.find? n then
            let last := match n with | .str _ s => s | _ => ""
            unless env.isProjectionFn n || n.isInternal || (n.toString.splitOn "_eq_").length > 1 ||
                n.toString.endsWith ".eq_def" || last.startsWith "eq_" || Lean.Meta.isInstanceCore env n do
              thms := thms.push n
        continue
      | none =>
        if let some ci := env.find? n then
          for d in ci.type.getUsedConstants do
            unless seen.contains d do stack := stack.push d
          if let some v := ci.value? (allowOpaque := true) then
            for d in v.getUsedConstants do
              unless seen.contains d do stack := stack.push d
    logInfo m!"{c}: release theorems cited directly {thms.size}: {(thms.qsort (·.toString < ·.toString)).toList}"

open Lean Meta Elab Command in
/-- `#r3_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r3_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R3Model.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R3Model.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R3Model.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r3_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r3_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R3Model.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R3Model.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"




section Audit
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
-- ours: release theorems cited directly (expected: none) and closure beyond the statement's vocabulary (expected 0)
#r3_direct OwnAbc.S07R3Model.modelExists_of OwnAbc.S07R3Model.spectral_of OwnAbc.S07R3Model.specBig_of
  OwnAbc.S07R3Model.closure_of OwnAbc.S07R3Model.tasks_enum
#r3_proof OwnAbc.S07R3Model.modelExists_of OwnAbc.S07R3Model.spectral_of OwnAbc.S07R3Model.closure_of
-- the imported versions reproduce the release weight
#r3_size OwnAbc.S07R3Model.model_imported OwnAbc.S07R3Model.spectral_imported
-- new leaves
#r3_size DenseDenseBaseToNNRealCoeData.outPrime rangeNNRat CompatPerfectRingTheory_2.existsSubgroupZModNullCondition
  CompatPerfectRingTheory_2.mvPolynomialInProof_2.polynomialIdentity_2 algebraMapEqIsUnit
  CompatPerfectRingTheory_2.valuedLeMultiplicative CompatPerfectRingTheory.subgroupEquivEqApp
  CompatPerfectRingTheory.MeasureSubgroupEquivCondition.polynomialEqEval_8 frobeniusLimit tendstoGtValuationBound
-- unique parts inside the spectral theorem (layer B/C/D leaves against each other)
#r3_minusU measurableSetEqIoc existsNullCondition_4
#r3_minusU existsNullCondition_4 SubringGenEvalCanData.existsSubgroupZModExt
#r3_minusU SubringGenEvalCanData.existsSubgroupZModExt existsNullCondition_4
#r3_minusU DenseDenseBaseToNNRealCoeData.outPrime CompatPerfectRingTheory_2.existsSubgroupZModNullCondition rangeNNRat SubringGenEvalCanData.existsSubgroupZModExt SpectralRepresentation.sizeBound
#r3_minusU SpectralRepresentation.sizeBound DenseDenseBaseToNNRealCoeData.outPrime CompatPerfectRingTheory_2.existsSubgroupZModNullCondition SubringGenEvalCanData.existsSubgroupZModExt
#r3_minusU CompatPerfectRingTheory_2.existsSubgroupZModNullCondition DenseDenseBaseToNNRealCoeData.outPrime SubringGenEvalCanData.existsSubgroupZModExt SpectralRepresentation.sizeBound
#r3_minusU rangeNNRat CompatPerfectRingTheory_2.existsSubgroupZModNullCondition DenseDenseBaseToNNRealCoeData.outPrime
#r3_minusU algebraMapEqIsUnit DenseDenseBaseToNNRealCoeData.outPrime SubringGenEvalCanData.existsSubgroupZModExt SpectralRepresentation.sizeBound
#r3_minusU CompatPerfectRingTheory_2.existsSubgroupZModNullCondition algebraMapEqIsUnit
#r3_minusU DenseDenseBaseToNNRealCoeData.outPrime CompatPerfectRingTheory.Spec.outPrime
#r3_minusU DenseDenseBaseToNNRealCoeData.outPrime frobeniusLimit
#r3_minusU DenseDenseBaseToNNRealCoeData.outPrime tendstoGtValuationBound
#r3_minusU measurableSetEqIoc tendstoGtValuationBound
#r3_minusU SupportedEqSpanSingleSupportSingleTheory.spanGtFinsuppSingle tendstoGtValuationBound
#r3_minusU SupportedEqSpanSingleSupportSingleTheory.spanGtFinsuppSingle SupportedEqSpanSingleSupportSingleTheory.matrixConditionGtFinsuppSingle
#r3_minusU SupportedEqSpanSingleSupportSingleTheory.matrixConditionGtFinsuppSingle measurableSetEqIoc
#r3_minusU massSubgroupZMod measurableSetEqIoc tendstoGtValuationBound
#r3_union measurableSetEqIoc SupportedEqSpanSingleSupportSingleTheory.spanGtFinsuppSingle
end Audit
