import P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Count
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Approx
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AevalNeIdeal
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.LogHeightLeFinrank
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.FinitePlaceLeInfinitePlace
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.SumIdentity
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Point
import OwnAbc.Audit

/-!
# Step 7 round 5: the PG(2,p) plane count `ResidueGeometry.finsuppEqAdd`, layers down

Plain math: `research/step7-core/round5/plane-count-memo.md`. Release: `ResidueGeometry.finsuppEqAdd` (2,078 theorems
w/o projections) = `CoeffConditionEvalEvalCondition.lhsLeRhs countImpl onePointInfty_5`.

Ours (each 0 release theorems beyond its statement's vocabulary):
* `countImpl_of`   — the finite-level count from the two Hilbert-function bounds (lower: restriction to all
                     p²+p+1 lines; upper: projection from the special point) and the two first-moment identities;
* `lhsLeRhs_of`    — passing the count to Frobenius limits by rescaling, rounding and continuity;
* `finsuppEqAdd_of` — the two composed;
* `upper_of`       — the upper Hilbert-function bound from the layer recursion and the one-filtration Abel sum;
* `projection_of`  — the layer recursion (projection from the special point) from the P¹ section bound;
* `lowerP_of`      — the lower bound for `P` from the generic lower bound over the p²+p+1 points.
Audit commands copied from `S07R4Partner/Partner.lean` (renamed `#r4_*` → `#r5_*`).
-/

set_option autoImplicit false
/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R5Plane.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R5Plane.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R5Plane.walkable env n do continue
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
def OwnAbc.S07R5Plane.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R5Plane.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R5Plane.repoThmsOf env (OwnAbc.S07R5Plane.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R5Plane.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R5Plane.repoThmsOf env (OwnAbc.S07R5Plane.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r5_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r5_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R5Plane.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r5_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r5_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R5Plane.repoThms env c
    let sb := OwnAbc.S07R5Plane.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r5_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r5_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R5Plane.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r5_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r5_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R5Plane.repoThms env ca
  let sb := OwnAbc.S07R5Plane.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r5_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r5_direct " ids:ident* : command => do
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
/-- `#r5_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r5_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R5Plane.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R5Plane.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R5Plane.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r5_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r5_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R5Plane.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R5Plane.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"





open Lean Meta Elab Command in
/-- `#r5_table main leaf₁ leaf₂ …`: closure sizes (w/o projections) of `main` and each leaf, `main` minus the union
of the leaves, and each leaf outside the union of the other leaves. Each closure is computed once. -/
elab "#r5_table " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R5Plane.repoThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R5Plane.repoThms env cb)
  let mut uni : NameSet := {}
  for s in sets do
    for n in s do uni := uni.insert n
  let mut k : Nat := 0
  let mut rest : Array Name := #[]
  for n in sa do
    unless uni.contains n do
      k := k + 1
      rest := rest.push n
  let mut lines : Array String := #[s!"{ca}: {sa.size}; minus ∪ leaves: {k}"]
  for i in [0:names.size] do
    let mut others : NameSet := {}
    for j in [0:names.size] do
      if j != i then
        for n in sets[j]! do others := others.insert n
    let mut own : Nat := 0
    for n in sets[i]! do
      unless others.contains n do own := own + 1
    lines := lines.push s!"  {names[i]!}: {sets[i]!.size} (own outside other leaves: {own})"
  logInfo m!"{String.intercalate "\n" lines.toList}\n  main-only sample: {((rest.qsort (·.toString < ·.toString)).toList.take 60)}"


namespace OwnAbc.S07R5Plane
open MeasureTheory Filter Topology
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms

/-! ## Layer 1: the finite-level count `countImpl` from the two rank bounds -/
section Count
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

/-- The finite-level plane count (statement of release `ComputableIrreducibleCondition.countImpl`):
Σ_{lines} |line limit|² − p·Σ_{points} |z|² ≤ |iterated limit|². -/
def PlaneCount (P : ComputableIrreducibleCondition p M) : Prop :=
  ∑ j, radius (P.onePointOnePoint j) ^ 2 + ∑ a, ∑ b, radius (P.onePointInfty_2 a b) ^ 2 -
    p * (radius P.c.z ^ 2 + ∑ j, ∑ a, radius (P.z j a) ^ 2) ≤ radius P.AddSubmonoidIsFormCondition ^ 2

/-- Lower Hilbert-function bound (statement of release `ComputableIrreducibleCondition.finitePlaceLeInfinitePlace`):
expected rank of the linear system E_n, corrected by the p²+p+1 lines. -/
def LowerBound (P : ComputableIrreducibleCondition p M) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * (onePoint_11 P.c.z P.c.R + ∑ j, ∑ a, onePoint_11 (P.z j a) P.c.R) -
      p * (onePoint_10 P.c.z P.c.R + ∑ j, ∑ a, onePoint_10 (P.z j a) P.c.R) +
      (∑ j, onePoint_10 (P.onePointOnePoint j) ((p + 1) * P.c.R) + ∑ a, ∑ b, onePoint_10 (P.onePointInfty_2 a b) ((p + 1) * P.c.R)) ≤
    FiniteMassSubmoduleSystem.rank (P.E n)

/-- Upper Hilbert-function bound (statement of release `ComputableIrreducibleCondition.logHeightLeFinrank_3`):
the rank of E_n is at most that of a single filtration, the iterated limit. -/
def UpperBound (P : ComputableIrreducibleCondition p M) : Prop :=
  ∀ᶠ n : ℕ in atTop, FiniteMassSubmoduleSystem.rank (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * onePoint_11 P.AddSubmonoidIsFormCondition ((p ^ 2 + p + 1) * P.c.R) +
      onePoint_10 P.AddSubmonoidIsFormCondition ((p ^ 2 + p + 1) * P.c.R)

/-- First moment of the iterated limit = total first moment (release `sumIdentity_158`; the column sum Jv). -/
def MomentTotal (P : ComputableIrreducibleCondition p M) : Prop :=
  P.AddSubmonoidIsFormCondition.firstMoment = P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment

/-- Σ over lines of first moments = (p+1)·Σ over points (release `sumIdentity_128`; each point on p+1 lines). -/
def MomentLines (P : ComputableIrreducibleCondition p M) : Prop :=
  ∑ j, (P.onePointOnePoint j).firstMoment + ∑ a, ∑ b, (P.onePointInfty_2 a b).firstMoment =
    (p + 1) * (P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment)

/-- **Ours.** The plane count from the two rank bounds: compare the n-linear terms (they cancel by the moment
identities) and the constant terms. -/
theorem countImpl_of (P : ComputableIrreducibleCondition p M) (lo : LowerBound P) (up : UpperBound P)
    (hT : MomentTotal P) (hP : MomentLines P) : PlaneCount P := by
  obtain ⟨n, h₁, h₂⟩ := (lo.and up).exists
  have h := h₁.trans h₂
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
    rw [this, Fintype.card_option, ZMod.card]; push_cast; ring
  unfold MomentTotal at hT
  unfold MomentLines at hP
  simp only [onePoint_11, onePoint_10, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hc, hT] at h
  have e : ∑ a, ∑ b, (P.onePointInfty_2 a b).firstMoment =
      (p + 1) * (P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment) - ∑ j, (P.onePointOnePoint j).firstMoment := by linarith
  rw [e] at h
  unfold PlaneCount
  nlinarith [h]

end Count

/-! ## Layer 2: the transfer to Frobenius limits `lhsLeRhs`, and the composite `finsuppEqAdd` -/
section Transfer
open CoeffConditionEvalEvalCondition
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]

/-- The facts used to pass from integer-step configurations to arbitrary ones (release names in brackets). -/
structure TransferFacts (K : Type) [Field K] [Infinite K] (M : FiniteMassSubmoduleSystem.{0} K) (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] : Prop where
  /-- [`continuousLhs`] the left side is continuous in the configuration -/
  contL : ∀ z₀ : M.F, Continuous (lhs (K := K) (p := p) z₀)
  /-- [`continuousRhs`] the right side is continuous in the configuration -/
  contR : ∀ (f : ℕ) (c : TopIntSmulSubData M) (s : OnePoint K), Continuous (rhs (p := p) f c · s)
  /-- [`rhsIdentity_2`] the right side does not depend on the fibre -/
  fibre : ∀ (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K),
    rhs f c z s = rhs f c z s'
  /-- [`approx` + `tendstoGtDist_7`] density: rescaled rounded integer-step configurations converge, with the cell
  of each approximant the rescaled cell -/
  approx : ∀ (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F),
    ∃ P : ℕ → ComputableIrreducibleCondition p M,
      (∀ i, (P i).c.z = (Frobenius.ofPerfectRing K p).Q i • c.z ∧ (P i).c.z' = (Frobenius.ofPerfectRing K p).Q i • c.z') ∧
      Tendsto (fun i j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • (P i).z j a) atTop (𝓝 z)
  /-- [`lhsEqValuationBound`] scaling of the left side -/
  lhsScale : ∀ {f i : ℕ} {c : TopIntSmulSubData M} {P : ComputableIrreducibleCondition p M},
    P.c.z = (Frobenius.ofPerfectRing K p).Q i • c.z →
    lhs (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.z j a) =
      (((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, radius (P.onePointOnePoint j) ^ 2 +
        ∑ a, ∑ b, radius (P.onePointInfty_2 a b) ^ 2 - p * (radius P.c.z ^ 2 + ∑ j, ∑ a, radius (P.z j a) ^ 2))
  /-- [`rhsEqValuationBound`] scaling of the right side -/
  rhsScale : ∀ {f i : ℕ} {c : TopIntSmulSubData M} {P : ComputableIrreducibleCondition p M},
    P.c.z = (Frobenius.ofPerfectRing K p).Q i • c.z → P.c.z' = (Frobenius.ofPerfectRing K p).Q i • c.z' →
    (∀ j, IsIntegerStepWithin (P.H j) ((p + 1) * P.c.R)) →
    rhs f c (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * radius P.AddSubmonoidIsFormCondition ^ 2

/-- **Ours.** The count over Frobenius limits, from the finite-level count for every integer-step configuration. -/
theorem lhsLeRhs_of (T : TransferFacts K M p) (count : ∀ P : ComputableIrreducibleCondition p M, PlaneCount P)
    (hH : ∀ (P : ComputableIrreducibleCondition p M) j, IsIntegerStepWithin (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  obtain ⟨P, hc, lim⟩ := T.approx f c z
  rw [T.fibre f c z s OnePoint.infty]
  refine le_of_tendsto_of_tendsto' (((T.contL _).tendsto z).comp lim)
    (((T.contR f c _).tendsto z).comp lim) fun i => ?_
  refine ((T.lhsScale (hc i).1).trans_le ?_).trans_eq (T.rhsScale (hc i).1 (hc i).2 (hH _)).symm
  exact mul_le_mul_of_nonneg_left (count _) (sq_nonneg _)

/-- **Ours.** The plane count of round 4 (statement of release `ResidueGeometry.finsuppEqAdd`), from the two rank
bounds, the moment identities, the integrality of the cell-evaluated line limits and the transfer facts. -/
theorem finsuppEqAdd_of (T : TransferFacts K M p)
    (lo : ∀ P : ComputableIrreducibleCondition p M, LowerBound P) (up : ∀ P : ComputableIrreducibleCondition p M, UpperBound P)
    (hT : ∀ P : ComputableIrreducibleCondition p M, MomentTotal P) (hP : ∀ P : ComputableIrreducibleCondition p M, MomentLines P)
    (hH : ∀ (P : ComputableIrreducibleCondition p M) j, IsIntegerStepWithin (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z
    let valuationBound_151 : M.F := ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z'
    ∑ j, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)) ^ 2 + ∑ a, ∑ b, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_13 z a b)) ^ 2 -
        p * (radius z₀ ^ 2 + ∑ j, ∑ a, radius (z j a) ^ 2) ≤
      radius (frobeniusLimit p (onePoint_7 p K) (onePoint_6 p fun j => (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)).subInProof_12 f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • valuationBound_151) ^ 2 :=
  lhsLeRhs_of T (fun P => countImpl_of P (lo P) (up P) (hT P) (hP P)) hH f c z s

end Transfer

/-! ## Layer 3: the upper bound (projection from the special point) -/
section Upper
open FiniteMassSubmoduleSystem FinRotateCeilSubNatCastTheory BinaryForms.FinRotateCeilSubNatCastTheory
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

/-- **Ours.** The upper Hilbert-function bound from: the layer recursion `proj` (release `rangeBound_12`), the
division by the special coordinate `div` (release `addBound_161`), the vanishing of the last layer in degree 0
(release `botIdentity_21`) and the Abel summation for the iterated limit, an integer-step filtration (release
`rangeLeAdd_4` with `boxSmul_2`). -/
theorem upper_of (P : ComputableIrreducibleCondition p M)
    (proj : ∀ n, rank (P.E n) ≤ rank (differentialEqAevalAeval P n (n + 1)) +
      ∑ d ∈ Finset.range (n + 1), rank (P.AddSubmonoidIsFormCondition.step ((p ^ 2 + p + 1) * P.c.R - d)))
    (div : ∀ n, rank (differentialEqAevalAeval P (n + 1) (n + 2)) ≤ rank (P.E n))
    (bot : rank (differentialEqAevalAeval P 0 1) = 0)
    (abel : ∀ {a : ℝ} {s : ℕ}, a + s = ((p ^ 2 + 3 * p + 1) * P.c.R : ℕ) → ∀ {n : ℕ}, 2 * ((p ^ 2 + 3 * p + 1) * P.c.R) ≤ n →
      ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), rank (P.AddSubmonoidIsFormCondition.step (a - i)) ≤
        ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * ResidueGeometry.onePoint_11 P.AddSubmonoidIsFormCondition a +
          ResidueGeometry.onePoint_10 P.AddSubmonoidIsFormCondition a) :
    UpperBound P := by
  have sum : ∀ n, rank (P.E n) ≤ ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1),
      rank (P.AddSubmonoidIsFormCondition.step ((p ^ 2 + p + 1) * P.c.R - i)) := fun n => by
    induction n with
    | zero => simpa [bot] using proj 0
    | succ n ih =>
      have r := (proj (n + 1)).trans (add_le_add (div n) le_rfl)
      exact (r.trans (add_le_add ih le_rfl)).trans_eq (Finset.sum_range_succ _ _).symm
  filter_upwards [eventually_ge_atTop (2 * ((p ^ 2 + 3 * p + 1) * P.c.R))] with n hn
  exact (sum n).trans (abel (s := 2 * p * P.c.R) (by push_cast; ring) hn)

/-- **Ours.** The layer recursion (projection from the special point, release `rangeBound_12`): peel off the layers
x₀^i, bound each by binary forms on the pencil of lines through the special point (the P¹ section bound
`p1`, release `rangeBound_17`), regroup by total weight d = i + r, and sum the graded pieces of the cell inside the box
sum (`split`, release `rangeBound_22`; `box`, release `stepBoundInProof_60`). -/
theorem projection_of (P : ComputableIrreducibleCondition p M)
    (start : ∀ n, rank (P.E n) ≤ rank (differentialEqAevalAeval P n 0))
    (layer : ∀ {n i : ℕ}, i ≤ n → rank (differentialEqAevalAeval P n i) ≤ rank (differentialEqAevalAeval P n (i + 1)) +
      rank (mapDomainEqDegree (aevalNeIdeal P) (subInProof_30 P.c (P.c.R - i)) i (n - i + 1)))
    (p1 : ∀ (i e : ℕ), rank (mapDomainEqDegree (aevalNeIdeal P) (subInProof_30 P.c (P.c.R - i)) i e) ≤
      ∑ r ∈ Finset.range e, rank (M := M) (subInProof_30 P.c (P.c.R - i) ⊓
        ((aevalNeIdeal P).saturatedFiltration.fiber (1, 0)).step ((aevalNeIdeal P).sumR - ((onePoint_7 p K).card * i + r : ℕ))))
    (box : ∀ i r : ℕ, subInProof_30 P.c (P.c.R - i) ⊓ ((aevalNeIdeal P).saturatedFiltration.fiber (1, 0)).step
      ((aevalNeIdeal P).sumR - ((onePoint_7 p K).card * i + r : ℕ)) ≤
        P.AddSubmonoidIsFormCondition.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)))
    (split : ∀ {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ), (∀ i < N, Y i ≤ T) →
      (∀ i, Y i ≤ subInProof_30 P.c (P.c.R - i)) → ∑ i ∈ Finset.range N, rank (Y i) ≤ rank T)
    (n : ℕ) : rank (P.E n) ≤ rank (differentialEqAevalAeval P n (n + 1)) +
      ∑ d ∈ Finset.range (n + 1), rank (P.AddSubmonoidIsFormCondition.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  let Y : ℕ → ℕ → M.Sub Unit := fun i r =>
    subInProof_30 P.c (P.c.R - i) ⊓ ((aevalNeIdeal P).saturatedFiltration.fiber (1, 0)).step ((aevalNeIdeal P).sumR - ((onePoint_7 p K).card * i + r : ℕ))
  have h : ∀ N ≤ n + 1, rank (P.E n) ≤ rank (differentialEqAevalAeval P n N) +
      ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range (n + 1 - i), rank (Y i r) := fun N hN => by
    induction N with
    | zero => simpa using start n
    | succ N ih =>
      rw [Finset.sum_range_succ, show n + 1 - N = n - N + 1 by omega]
      linarith [ih (by omega), layer (n := n) (i := N) (by omega), p1 N (n - N + 1)]
  refine (h _ le_rfl).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_range_diag_flip (n + 1) fun i r => rank (Y i r)]
  refine Finset.sum_le_sum fun d _ => split _ (fun i hi => ?_) fun _ => inf_le_left
  simpa only [show i + (d - i) = d by omega] using box i (d - i)

end Upper

/-! ## Layer 3': the lower bound (restriction to the p²+p+1 rational points) -/
section Lower
open FiniteMassSubmoduleSystem SubVecMulTheory
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

/-- **Ours** (Mathlib only; same proof as release `sumIdentity_388`). Incidence of PG(2,p): summing over the p²+p+1
rational points x and the p+1 rational lines through x counts every rational line p+1 times. -/
theorem incidence_of (f : IsAlgClosedCharZeroCondition p → ℝ) : ∑ x, ∑ t, f (SubVecMulTheory.onePointZMod_17 x t) = (p + 1) * ∑ l, f l := by
  have one : ∀ g : OnePoint (ZMod p) → ℝ, ∑ t, g t = g OnePoint.infty + ∑ s : ZMod p, g s :=
    fun g => Fintype.sum_option g
  have shift : ∀ s b : ZMod p, ∑ a, f (some (s, a + s * b)) = ∑ a, f (some (s, a)) := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) fun a => f (some (s, a))
  have off : ∑ a, ∑ b, ∑ s : ZMod p, f (some (s, a + s * b)) = p * ∑ s : ZMod p, ∑ a, f (some (s, a)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := ZMod p) (f := fun (a s : ZMod p) => f (some (s, a + s * _))), shift,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, one, SubVecMulTheory.onePointZMod_17, OnePoint.elim_infty,
    OnePoint.elim_some, Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

/-- **Ours** (Mathlib only; same proof as release `injectiveInProof_150`). The p+1 rational lines through a rational
point are distinct. -/
theorem lineInj_of (x : PointImpl p) : Function.Injective (SubVecMulTheory.onePointZMod_17 x) := by
  intro t t' h
  rcases x with j | x <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [SubVecMulTheory.onePointZMod_17]

/-- The generic lower bound (statement of release `SubVecMulTheory.finitePlaceLeInfinitePlace`). -/
def GenericLower (z : IsAlgClosedCharZeroCondition p → M.F) (R : ℕ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * ∑ l, onePoint_11 (z l) R - p * ∑ l, onePoint_10 (z l) R +
      ∑ x, onePoint_10 (onePointData (onePoint_7 p K) (onePoint_6 p fun t => z (SubVecMulTheory.onePointZMod_17 x t)) R OnePoint.infty) ((p + 1) * R) ≤
    rank (⨅ l, subInProof_63 (matrixInProof_531 K l) (z l) R n : M.Sub (ProjectiveVarietiesCondition n))

/-- **Ours.** The lower Hilbert-function bound from: the generic codimension lemma for conditions restricted to
separated jets `codim` (release `sumBound_66`), the separation of the q-jets at the p²+p+1 rational points for n ≫ 0
`sep` (release `matrixIdentity_353`), the jet of a line condition at a point of it `jet` (release
`matrixLeSubmoduleIdentity`), the P¹ count of the p+1 line conditions at a point `pencil` (release `matrixEqOnePoint`),
the codimension of one line condition `single` (release `subEqAdd_2`) and the number of monomials `top`
(release `rank_top_eq_card_mul_mass` + `cardEqAdd_3`); incidence is `incidence_of`. -/
theorem lower_of [DecidableEq (PointImpl p)] {z : IsAlgClosedCharZeroCondition p → M.F} {R : ℕ}
    (codim : ∀ {ι L X V τ : Type} [Fintype ι] [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
      (E : L → M.Sub ι) (ℓ : X → V → L), (∀ x, Function.Injective (ℓ x)) → ∀ (J : X → Matrix τ ι K)
      (S : X → Matrix ι τ K), (∀ x y, J x * S y = if x = y then 1 else 0) → ∀ (B : X → V → M.Sub τ),
      (∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) →
      ∑ x, (∑ v, subInProof_50 (B x v) - subInProof_50 (⨅ v, B x v)) ≤ ∑ l, subInProof_50 (E l) - subInProof_50 (⨅ l, E l))
    (sep : ∀ {n : ℕ}, (Fintype.card (PointImpl p) - 1) * (2 * ((p + 1) * R) * (2 * ((p + 1) * R))) + 2 * ((p + 1) * R) ≤ n →
      ∃ S : PointImpl p → Matrix (ProjectiveVarietiesCondition n) (MatrixCoeffCarrier (2 * ((p + 1) * R))) K,
        ∀ x y, matrixInProof_276 (fieldIdentity K x) (2 * ((p + 1) * R)) n * S y = if x = y then 1 else 0)
    (jet : ∀ (n : ℕ) (x : PointImpl p) (t : OnePoint (ZMod p)),
      (subInProof_63 (matrixInProof_531 K (SubVecMulTheory.onePointZMod_17 x t)) (z (SubVecMulTheory.onePointZMod_17 x t)) R n).map
          (matrixInProof_276 (fieldIdentity K x) (2 * ((p + 1) * R)) n) ≤
        subInProof_112 (toZeroMatrix (onePointEmbedding p t)) (z (SubVecMulTheory.onePointZMod_17 x t)) R (2 * ((p + 1) * R)))
    (pencil : ∀ x : PointImpl p,
      ∑ t, subInProof_50 (subInProof_112 (toZeroMatrix (onePointEmbedding p t)) (z (SubVecMulTheory.onePointZMod_17 x t)) R (2 * ((p + 1) * R))) -
          subInProof_50 (⨅ t, subInProof_112 (toZeroMatrix (onePointEmbedding p t)) (z (SubVecMulTheory.onePointZMod_17 x t)) R (2 * ((p + 1) * R))) =
        onePoint_10 (onePointData (onePoint_7 p K) (onePoint_6 p fun t => z (SubVecMulTheory.onePointZMod_17 x t)) R OnePoint.infty) ((p + 1) * R) -
          ∑ t, onePoint_10 (z (SubVecMulTheory.onePointZMod_17 x t)) R)
    (single : ∀ (n : ℕ) (l : IsAlgClosedCharZeroCondition p), 2 * R ≤ n + 1 →
      subInProof_50 (subInProof_63 (matrixInProof_531 K l) (z l) R n) = (n + 1) * onePoint_11 (z l) R - onePoint_10 (z l) R)
    (top : ∀ n : ℕ, rank (⊤ : M.Sub (ProjectiveVarietiesCondition n)) = ((n + 2).choose 2 : ℕ) * M.mass) :
    GenericLower (K := K) z R := by
  filter_upwards [Filter.eventually_ge_atTop
    ((Fintype.card (PointImpl p) - 1) * (2 * ((p + 1) * R) * (2 * ((p + 1) * R))) + 2 * ((p + 1) * R)),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn'
  obtain ⟨S, hS⟩ := sep hn
  have key := codim (fun l => subInProof_63 (matrixInProof_531 K l) (z l) R n) SubVecMulTheory.onePointZMod_17 lineInj_of
    (fun x => matrixInProof_276 (fieldIdentity K x) (2 * ((p + 1) * R)) n) S hS
    (fun x t => subInProof_112 (toZeroMatrix (onePointEmbedding p t)) (z (SubVecMulTheory.onePointZMod_17 x t)) R (2 * ((p + 1) * R)))
    (jet n)
  have e : subInProof_50 (⨅ l, subInProof_63 (matrixInProof_531 K l) (z l) R n : M.Sub (ProjectiveVarietiesCondition n)) =
      rank (⊤ : M.Sub (ProjectiveVarietiesCondition n)) - rank (⨅ l, subInProof_63 (matrixInProof_531 K l) (z l) R n) := rfl
  rw [Finset.sum_congr rfl fun x _ => pencil x, Finset.sum_sub_distrib,
    incidence_of fun l => onePoint_10 (z l) R, Finset.sum_congr rfl fun l _ => single n l (by omega), Finset.sum_sub_distrib,
    ← Finset.mul_sum, e, top] at key
  linarith

/-- **Ours.** The lower bound for a plane configuration `P`, by reindexing the p²+p+1 rational lines as
`Option (P¹(F_p) × F_p)` (same proof as release `ComputableIrreducibleCondition.finitePlaceLeInfinitePlace`). -/
theorem lowerP_of (P : ComputableIrreducibleCondition p M)
    (gen : ∀ {z : IsAlgClosedCharZeroCondition p → M.F} {R : ℕ}, (∀ l, IsIntegerStepWithin (z l) R) → GenericLower (K := K) z R) :
    LowerBound P := by
  let z : IsAlgClosedCharZeroCondition p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, IsIntegerStepWithin (z l) P.c.R := fun l => by
    cases l with
    | none => exact P.c.int
    | some x => exact P.int x.1 x.2
  have star : ∀ j, (onePoint_6 p fun t => z (SubVecMulTheory.onePointZMod_17 (.inl j) t)) = onePoint_12 P.c.z P.z j := fun j =>
    congrArg (onePoint_6 p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  have off : ∀ a b, (onePoint_6 p fun t => z (SubVecMulTheory.onePointZMod_17 (.inr (a, b)) t)) = onePoint_13 P.z a b := fun a b =>
    congrArg (onePoint_6 p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  have star' : ∀ j, onePointData (onePoint_7 p K) (onePoint_6 p fun t => z (SubVecMulTheory.onePointZMod_17 (.inl j) t)) P.c.R
      OnePoint.infty = P.onePointOnePoint j := fun j => congrArg (fun y => onePointData (onePoint_7 p K) y P.c.R OnePoint.infty) (star j)
  have off' : ∀ a b, onePointData (onePoint_7 p K) (onePoint_6 p fun t => z (SubVecMulTheory.onePointZMod_17 (.inr (a, b)) t)) P.c.R
      OnePoint.infty = P.onePointInfty_2 a b := fun a b =>
    congrArg (fun y => onePointData (onePoint_7 p K) y P.c.R OnePoint.infty) (off a b)
  unfold LowerBound
  have hn := gen hz
  unfold GenericLower at hn
  filter_upwards [hn] with n hn
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, iInf_option, iInf_prod, star', off'] at hn
  exact hn

end Lower

/-! ## Imported versions (release leaves plugged in), for measurement -/
section Imported
open CoeffConditionEvalEvalCondition FiniteMassSubmoduleSystem FinRotateCeilSubNatCastTheory BinaryForms.FinRotateCeilSubNatCastTheory
  SubmoduleSystem.Sub MvPolynomialMatrixCarrier
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem countImpl_imported (P : ComputableIrreducibleCondition p M) : PlaneCount P :=
  countImpl_of P P.finitePlaceLeInfinitePlace P.logHeightLeFinrank_3 P.sumIdentity_158 P.sumIdentity_128

theorem upper_imported (P : ComputableIrreducibleCondition p M) : UpperBound P :=
  upper_of P (rangeBound_12 P) (fun n => addBound_161 P (n := n))
    (by rw [botIdentity_21, FiniteMassSubmoduleSystem.rank_bot])
    (fun {_ _} ha {_} hn => rangeLeAdd_4 P.boxSmul_2 ha hn)

theorem projection_imported (P : ComputableIrreducibleCondition p M) (n : ℕ) :
    rank (P.E n) ≤ rank (differentialEqAevalAeval P n (n + 1)) +
      ∑ d ∈ Finset.range (n + 1), rank (P.AddSubmonoidIsFormCondition.step ((p ^ 2 + p + 1) * P.c.R - d)) :=
  projection_of P (fun n => powLePowLeftSuccLeSuccLe (stepIffLe P)) (fun hi => addBound_331 P hi)
    (fun i e => rangeBound_17 (aevalNeIdeal P) _ i (p := (1, 0)) (by simp) e) (stepBoundInProof_60 P)
    (fun N hT hY => rangeBound_22 P.c N hT hY) n

/-- `countImpl` with the upper bound replaced by ours (`upper_of` over `projection_of`). -/
theorem countImpl_imported_deep (P : ComputableIrreducibleCondition p M) : PlaneCount P :=
  countImpl_of P P.finitePlaceLeInfinitePlace
    (upper_of P (projection_imported P) (fun n => addBound_161 P (n := n))
      (by rw [botIdentity_21, FiniteMassSubmoduleSystem.rank_bot])
      (fun {_ _} ha {_} hn => rangeLeAdd_4 P.boxSmul_2 ha hn))
    P.sumIdentity_158 P.sumIdentity_128

theorem lower_imported {z : SubVecMulTheory.IsAlgClosedCharZeroCondition p → M.F} {R : ℕ} (hz : ∀ l, IsIntegerStepWithin (z l) R) :
    GenericLower (K := K) z R := by
  classical
  exact lower_of (fun E ℓ hℓ J S hS B hB => SubVecMulTheory.sumBound_66 E ℓ hℓ J S hS B hB)
    (fun hn => SubVecMulTheory.matrixIdentity_353 (SubVecMulTheory.detIdentity_21 (K := K)) SubVecMulTheory.matrixIdentity_581 _ hn)
    (fun n x t => SubVecMulTheory.matrixLeSubmoduleIdentity (by rw [matrixEqOne_2]; exact one_ne_zero)
      (SubVecMulTheory.matrixEqMul_56 x t).choose_spec _ R _ n)
    (fun x => SubVecMulTheory.matrixEqOnePoint (fun t => hz (SubVecMulTheory.onePointZMod_17 x t)) le_rfl)
    (fun n l h => SubVecMulTheory.subEqAdd_2 (SubVecMulTheory.matrixNeZero_51 l) (hz l) h)
    (fun n => by rw [rank_top_eq_card_mul_mass, SubVecMulTheory.cardEqAdd_3])

theorem upper_imported_deep (P : ComputableIrreducibleCondition p M) : UpperBound P :=
  upper_of P (projection_imported P) (fun n => addBound_161 P (n := n))
    (by rw [botIdentity_21, FiniteMassSubmoduleSystem.rank_bot])
    (fun {_ _} ha {_} hn => rangeLeAdd_4 P.boxSmul_2 ha hn)

theorem lowerP_imported_deep (P : ComputableIrreducibleCondition p M) : LowerBound P :=
  lowerP_of P fun hz => lower_imported hz

/-- `countImpl` with both Hilbert-function bounds replaced by ours. -/
theorem countImpl_imported_both (P : ComputableIrreducibleCondition p M) : PlaneCount P :=
  countImpl_of P (lowerP_imported_deep P) (upper_imported_deep P) P.sumIdentity_158 P.sumIdentity_128

variable [CharP K p] [PerfectRing K p]

theorem transferFacts_imported : TransferFacts K M p where
  contL := continuousLhs
  contR := continuousRhs
  fibre := rhsIdentity_2
  approx f c z := ⟨approx f c z, fun _ => ⟨rfl, rfl⟩,
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendstoGtDist_7 f c.R (z j a)⟩
  lhsScale hz := lhsEqValuationBound hz
  rhsScale hz hz' hH := rhsEqValuationBound hz hz' hH

theorem finsuppEqAdd_imported (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z
    let valuationBound_151 : M.F := ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z'
    ∑ j, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)) ^ 2 + ∑ a, ∑ b, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_13 z a b)) ^ 2 -
        p * (radius z₀ ^ 2 + ∑ j, ∑ a, radius (z j a) ^ 2) ≤
      radius (frobeniusLimit p (onePoint_7 p K) (onePoint_6 p fun j => (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)).subInProof_12 f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • valuationBound_151) ^ 2 :=
  finsuppEqAdd_of transferFacts_imported (fun P => P.finitePlaceLeInfinitePlace) (fun P => P.logHeightLeFinrank_3)
    (fun P => P.sumIdentity_158) (fun P => P.sumIdentity_128) (fun P => P.onePointInfty_5) f c z s

/-- All layers ours: transfer, count, both Hilbert-function bounds, the projection recursion. -/
theorem finsuppEqAdd_imported_deep (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z
    let valuationBound_151 : M.F := ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z'
    ∑ j, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)) ^ 2 + ∑ a, ∑ b, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_13 z a b)) ^ 2 -
        p * (radius z₀ ^ 2 + ∑ j, ∑ a, radius (z j a) ^ 2) ≤
      radius (frobeniusLimit p (onePoint_7 p K) (onePoint_6 p fun j => (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)).subInProof_12 f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • valuationBound_151) ^ 2 :=
  finsuppEqAdd_of transferFacts_imported lowerP_imported_deep upper_imported_deep
    (fun P => P.sumIdentity_158) (fun P => P.sumIdentity_128) (fun P => P.onePointInfty_5) f c z s

end Imported
end OwnAbc.S07R5Plane

/-! ## Audit -/
section Audit
open OwnAbc.S07R5Plane
#r5_proof countImpl_of lhsLeRhs_of finsuppEqAdd_of upper_of projection_of lower_of lowerP_of incidence_of lineInj_of
#r5_direct countImpl_of lhsLeRhs_of finsuppEqAdd_of upper_of projection_of lower_of lowerP_of incidence_of lineInj_of
#print axioms finsuppEqAdd_of
#print axioms upper_of
#print axioms projection_of
#print axioms lower_of
#print axioms lowerP_of
#r5_size countImpl_imported countImpl_imported_deep countImpl_imported_both upper_imported projection_imported lower_imported finsuppEqAdd_imported finsuppEqAdd_imported_deep
end Audit

/-! ## Leaves of the deepest composite, each with its own part (outside the other leaves) -/
section Leaves
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry CoeffConditionEvalEvalCondition SubVecMulTheory
open OwnAbc.S07R5Plane
#r5_table finsuppEqAdd_imported_deep continuousLhs continuousRhs rhsIdentity_2 tendstoGtDist_7 lhsEqValuationBound rhsEqValuationBound sumBound_66 matrixIdentity_353 matrixLeSubmoduleIdentity matrixEqOnePoint subEqAdd_2 FinRotateCeilSubNatCastTheory.addBound_331 BinaryForms.FinRotateCeilSubNatCastTheory.rangeBound_17 FinRotateCeilSubNatCastTheory.stepBoundInProof_60 BinaryForms.FinRotateCeilSubNatCastTheory.rangeBound_22 FinRotateCeilSubNatCastTheory.stepIffLe FinRotateCeilSubNatCastTheory.addBound_161 FinRotateCeilSubNatCastTheory.botIdentity_21 BinaryForms.FinRotateCeilSubNatCastTheory.rangeLeAdd_4 ComputableIrreducibleCondition.boxSmul_2 ComputableIrreducibleCondition.sumIdentity_158 ComputableIrreducibleCondition.sumIdentity_128 ComputableIrreducibleCondition.onePointInfty_5
#r5_table countImpl_imported_both sumBound_66 matrixIdentity_353 matrixLeSubmoduleIdentity matrixEqOnePoint subEqAdd_2 FinRotateCeilSubNatCastTheory.addBound_331 BinaryForms.FinRotateCeilSubNatCastTheory.rangeBound_17 FinRotateCeilSubNatCastTheory.stepBoundInProof_60 BinaryForms.FinRotateCeilSubNatCastTheory.rangeBound_22 FinRotateCeilSubNatCastTheory.stepIffLe FinRotateCeilSubNatCastTheory.addBound_161 FinRotateCeilSubNatCastTheory.botIdentity_21 BinaryForms.FinRotateCeilSubNatCastTheory.rangeLeAdd_4 ComputableIrreducibleCondition.boxSmul_2 ComputableIrreducibleCondition.sumIdentity_158 ComputableIrreducibleCondition.sumIdentity_128
#r5_minusU countImpl_imported_both BinaryForms.OnePointHzTheory.existsSubmonoidEndSub tendstoGtValuationBound submoduleIdentity_2 submoduleInProof_52
end Leaves
