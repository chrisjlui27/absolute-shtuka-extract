import P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Count
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointStep
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.OnePointSumComp
import OwnAbc.Audit

/-!
# Step 7 round 6: the P¹ half of the shared Frobenius-limit core, layers down

Plain math: `research/step7-core/round6/cell-evaluation-memo.md`.

Ours (each 0 release theorems beyond its statement's vocabulary):
* `onePointInfty_of`, `rangeIdentity_12_of`, `sumIdentity_3_of` — the fibre of the splitting filtration of a Hecke
  modification of the trivial bundle on P¹: integral steps in [−R, R], section count, degree. Stated for *any*
  filtration whose steps are a given family of saturated families (`hc`), so the statements do not mention the
  release construction `Data.saturatedFiltration`;
* `sumIdentity_236_of` — the P¹ count (defect of the jet conditions = second moment of the fibre filtration);
* `existsSubmonoidEndSub_of` — the cell-evaluation map on the completed object space, by extension of a
  1-Lipschitz, rank-preserving map from the dense set of finite-level generators;
* `lift_of`, `short_of`, `dense_of` — its three inputs (Frobenius lift of generators, shortness at a fixed
  level, density) from pull-back, monotonicity, rank and metric facts.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R6Cell.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R6Cell.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R6Cell.walkable env n do continue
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
def OwnAbc.S07R6Cell.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R6Cell.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R6Cell.repoThmsOf env (OwnAbc.S07R6Cell.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R6Cell.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R6Cell.repoThmsOf env (OwnAbc.S07R6Cell.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r6_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r6_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R6Cell.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r6_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r6_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R6Cell.repoThms env c
    let sb := OwnAbc.S07R6Cell.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r6_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r6_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R6Cell.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r6_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r6_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R6Cell.repoThms env ca
  let sb := OwnAbc.S07R6Cell.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r6_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r6_direct " ids:ident* : command => do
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
/-- `#r6_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r6_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R6Cell.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R6Cell.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R6Cell.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r6_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r6_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R6Cell.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R6Cell.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"





open Lean Meta Elab Command in
/-- `#r6_table main leaf₁ leaf₂ …`: closure sizes (w/o projections) of `main` and each leaf, `main` minus the union
of the leaves, and each leaf outside the union of the other leaves. Each closure is computed once. -/
elab "#r6_table " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R6Cell.repoThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R6Cell.repoThms env cb)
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



open Lean Meta Elab Command in
/-- The repository theorems used directly in the proof term of `c` (private ones included; equation lemmas,
projections and internal names excluded). -/
def OwnAbc.S07R6Cell.directThms (env : Environment) (c : Name) : Array Name := Id.run do
  let some ci := env.find? c | return #[]
  let some v := ci.value? (allowOpaque := true) | return #[]
  let mut out : Array Name := #[]
  for d in v.getUsedConstants do
    let some idx := env.getModuleIdxFor? d | continue
    unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do continue
    if let some (.thmInfo _) := env.find? d then
      unless env.isProjectionFn d || (d.toString.splitOn "_eq_").length > 1 || d.toString.endsWith ".eq_def" ||
          out.contains d do
        out := out.push d
  return out

open Lean Meta Elab Command in
/-- `#r6_children c b₁ b₂ …`: for each repository theorem cited directly in the proof of `c`: its closure, its
part outside the other children, and its part outside ∪ closure(bᵢ) (pass no b's for none). Each closure once. -/
elab "#r6_children " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R6Cell.repoThms env ca
  let mut core : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07R6Cell.repoThms env cb do core := core.insert n
  let kids := OwnAbc.S07R6Cell.directThms env ca
  let sets := kids.map (OwnAbc.S07R6Cell.repoThms env ·)
  let mut uni : NameSet := {}
  for s in sets do
    for n in s do uni := uni.insert n
  let mut k : Nat := 0
  for n in sa do
    unless uni.contains n do k := k + 1
  let mut kc : Nat := 0
  for n in sa do
    unless core.contains n do kc := kc + 1
  let mut lines : Array String := #[s!"{ca}: {sa.size}; minus ∪ children: {k}; minus core: {kc}"]
  for i in [0:kids.size] do
    let mut others : NameSet := {}
    for j in [0:kids.size] do
      if j != i then
        for n in sets[j]! do others := others.insert n
    let mut own : Nat := 0
    let mut oc : Nat := 0
    for n in sets[i]! do
      unless others.contains n do own := own + 1
      unless core.contains n do oc := oc + 1
    lines := lines.push s!"  {kids[i]!}: {sets[i]!.size} (own outside other children: {own}; outside core: {oc})"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r6_vocab c`: size of the vocabulary closure of `c`'s statement, and the closure size of each repository
constant in the statement (largest first, top 15). -/
elab "#r6_vocab " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let some ci := env.find? c | continue
    let sb := OwnAbc.S07R6Cell.vocabThms env c
    let mut rows : Array (Nat × Name) := #[]
    for d in ci.type.getUsedConstants do
      let some idx := env.getModuleIdxFor? d | continue
      unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do continue
      rows := rows.push ((OwnAbc.S07R6Cell.repoThmsOf env (OwnAbc.S07R6Cell.closureFrom env #[d] true)).size, d)
    rows := rows.qsort (fun x y => x.1 > y.1)
    logInfo m!"{c}: vocabulary {sb.size}; by constant: {(rows.toList.take 15)}"

/-- Size of `s` outside `t`. -/
def OwnAbc.S07R6Cell.outside (s t : Lean.NameSet) : Nat := Id.run do
  let mut k := 0
  for n in s do
    unless t.contains n do k := k + 1
  return k

open Lean Meta Elab Command in
/-- `#r6_tableC main leaf₁ leaf₂ …`: as `#r6_table`, and for `main` and each leaf also the part outside the round-4
Frobenius-limit core (`tendstoGtValuationBound` ∪ `submoduleIdentity_2` ∪ `submoduleInProof_52`, the other half
of the shared core) and the part outside `tendstoGtValuationBound` alone. Each closure is computed once. -/
elab "#r6_tableC " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R6Cell.repoThms env ca
  let tg := OwnAbc.S07R6Cell.repoThms env `ArithmeticProofFramework.ResidueGeometry.tendstoGtValuationBound
  let mut core : NameSet := tg
  for n in OwnAbc.S07R6Cell.repoThms env `ArithmeticProofFramework.ResidueGeometry.submoduleIdentity_2 do core := core.insert n
  for n in OwnAbc.S07R6Cell.repoThms env `ArithmeticProofFramework.ResidueGeometry.submoduleInProof_52 do core := core.insert n
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R6Cell.repoThms env cb)
  let mut uni : NameSet := {}
  for s in sets do
    for n in s do uni := uni.insert n
  let mut lines : Array String :=
    #[s!"{ca}: {sa.size}; minus ∪ leaves: {OwnAbc.S07R6Cell.outside sa uni}; outside core: {OwnAbc.S07R6Cell.outside sa core}; outside tendstoGt: {OwnAbc.S07R6Cell.outside sa tg}"]
  for i in [0:names.size] do
    let mut others : NameSet := {}
    for j in [0:names.size] do
      if j != i then
        for n in sets[j]! do others := others.insert n
    lines := lines.push s!"  {names[i]!}: {sets[i]!.size} (own outside other leaves: {OwnAbc.S07R6Cell.outside sets[i]! others}; outside core: {OwnAbc.S07R6Cell.outside sets[i]! core}; outside tendstoGt: {OwnAbc.S07R6Cell.outside sets[i]! tg})"
  logInfo m!"{String.intercalate "\n" lines.toList}"

namespace OwnAbc.S07R6Cell
open MeasureTheory Filter Topology
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms

/-! ## Part A: the fibre of the splitting filtration on P¹ (`Data.onePointInfty`, `rangeIdentity_12`, `sumIdentity_3`) -/
section Fibre
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

/-- What the proofs use about the step family `h e` (= saturated hull of the degree-`e` sections in the release;
release names in brackets). -/
structure FibreFacts (D : Data M k) (h : ℕ → SaturatedFamily M) : Prop where
  /-- [`SaturatedFamily.tendstoNhdsUniqueEq`] every nonzero fibre of a saturated family has its generic rank -/
  fibRank : ∀ (e : ℕ) {p : K × K}, p ≠ 0 → FiniteMassSubmoduleSystem.rank ((h e).fiber p) = (h e).rank
  /-- [`Data.isSaturatedEqMatrixZMod`] the hull of the degree-`e` sections has rank = new sections in degree `e` -/
  hullRank : ∀ e, (h e).rank = D.matrixZMod e
  /-- [`AntiSumRangeSuccTheory.isSaturatedEqConst`] the hull of nothing is 0 -/
  zero : h 0 = SaturatedFamily.const ⊥
  /-- [`AntiSumRangeSuccTheory.isSaturatedEqConst_2`] past degree 2ΣR the sections generate everything -/
  top : ∀ {e : ℕ}, 2 * D.sumR < e → h e = SaturatedFamily.const ⊤
  /-- [`SaturatedFamily.constEqS`] the fibre of a constant family -/
  constFib : ∀ (S : M.Sub Unit) (p : K × K), (SaturatedFamily.const S).fiber p = S
  /-- [`ValCastSuccValSuccTheory.valueEqZero_77`] no sections in degree 0 -/
  rank0 : FiniteMassSubmoduleSystem.rank (D.sections 0) = 0

theorem count_sub (D : Data M k) (j : ℕ) : D.sectionCoeffCountAt ((D.sumR : ℝ) - j) = j + 1 := by
  unfold Data.sectionCoeffCountAt
  rw [show ((D.sumR : ℝ) - j) = ((((D.sumR : ℤ) - j : ℤ)) : ℝ) by push_cast; ring, Int.ceil_intCast]
  omega

theorem step_fiber (c : SaturatedFiltration M) (p : K × K) (a : ℝ) : (c.fiber p).step a = (c.step a).fiber p := rfl

/-- **Ours.** The fibre filtration has integer steps in [−ΣR, ΣR] (`Data.onePointInfty`). -/
theorem onePointInfty_of (D : Data M k) {h : ℕ → SaturatedFamily M} (F : FibreFacts D h) (c : SaturatedFiltration M)
    (hc : ∀ a, c.step a = h (D.sectionCoeffCountAt a)) (p : K × K) : IsIntegerStepWithin (c.fiber p) D.sumR := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [step_fiber, step_fiber, hc, hc]
    unfold Data.sectionCoeffCountAt
    rw [Int.ceil_intCast]
  · have hcount : D.sectionCoeffCountAt (-(D.sumR : ℝ)) = 2 * D.sumR + 1 := by
      unfold Data.sectionCoeffCountAt
      rw [show (-(D.sumR : ℝ)) = (((-(D.sumR : ℤ)) : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
      omega
    rw [step_fiber, hc, hcount, F.top (Nat.lt_succ_self _), F.constFib]
  · have hcount : D.sectionCoeffCountAt ((D.sumR : ℝ) + 1) = 0 := by
      unfold Data.sectionCoeffCountAt
      rw [show ((D.sumR : ℝ) + 1) = ((((D.sumR : ℤ) + 1 : ℤ)) : ℝ) by push_cast; ring, Int.ceil_intCast]
      omega
    rw [step_fiber, hc, hcount, F.zero, F.constFib]

/-- **Ours.** Section count from the fibre filtration (`Data.rangeIdentity_12`): rank H⁰ in degree `e` is the sum
of the ranks of the first `e` steps (telescoping the new sections degree by degree). -/
theorem rangeIdentity_12_of (D : Data M k) {h : ℕ → SaturatedFamily M} (F : FibreFacts D h) (c : SaturatedFiltration M)
    (hc : ∀ a, c.step a = h (D.sectionCoeffCountAt a)) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (D.sections e) =
      ∑ j ∈ Finset.range e, FiniteMassSubmoduleSystem.rank ((c.fiber p).step (D.sumR - j)) := by
  have step : ∀ j : ℕ, FiniteMassSubmoduleSystem.rank ((c.fiber p).step (D.sumR - j)) =
      FiniteMassSubmoduleSystem.rank (D.sections (j + 1)) - FiniteMassSubmoduleSystem.rank (D.sections j) := fun j => by
    rw [step_fiber, hc, count_sub, F.fibRank _ hp, F.hullRank]
    unfold Data.matrixZMod
    rw [Nat.add_sub_cancel]
  simp only [step]
  rw [Finset.sum_range_sub (fun e => FiniteMassSubmoduleSystem.rank (D.sections e)), F.rank0, sub_zero]

/-- What `sumIdentity_3` adds: Riemann–Roch on P¹ in large degree, and the first-moment formula of an
integer-step filtration. -/
structure DegreeFacts (D : Data M k) : Prop where
  /-- [`Data.addEqSum_2` at e = 0] Riemann–Roch (Hermite interpolation): rank H⁰ in degree 2ΣR -/
  rr : FiniteMassSubmoduleSystem.rank (D.sections (2 * D.sumR)) = ∑ v, ((D.z v).firstMoment + D.R v * M.mass)
  /-- [`IsIntegerStepWithin.addEqRange`] first moment of an integer-step filtration -/
  moment : ∀ {z : M.F} {R : ℕ}, IsIntegerStepWithin z R →
    z.firstMoment + R * M.mass = ∑ i ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (z.step (R - i))

/-- **Ours.** The degree of the fibre filtration is the sum of the local degrees (`Data.sumIdentity_3`). -/
theorem sumIdentity_3_of (D : Data M k) {h : ℕ → SaturatedFamily M} (F : FibreFacts D h) (G : DegreeFacts D)
    (c : SaturatedFiltration M) (hc : ∀ a, c.step a = h (D.sectionCoeffCountAt a)) {p : K × K} (hp : p ≠ 0) :
    (c.fiber p).firstMoment = ∑ v, (D.z v).firstMoment := by
  have h₁ := G.rr
  rw [rangeIdentity_12_of D F c hc hp, ← G.moment (onePointInfty_of D F c hc p), Finset.sum_add_distrib,
    ← Finset.sum_mul] at h₁
  have hR : ((D.sumR : ℕ) : ℝ) = ∑ v, (D.R v : ℝ) := by unfold Data.sumR; push_cast; rfl
  rw [hR] at h₁
  linarith

end Fibre

/-! ## Part A′: the P¹ count `SubVecMulTheory.sumIdentity_236` -/
section Count
open SubVecMulTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- Bookkeeping facts of the graded jet spaces (release names in brackets). -/
structure CountFacts (M : FiniteMassSubmoduleSystem.{0} K) : Prop where
  /-- [`submoduleIdentityIdentity`] the graded space of an intersection -/
  infEq : ∀ {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)),
    ⨅ v, submoduleIdentity q (A v) = submoduleIdentity q fun e => ⨅ v, A v e
  /-- [`submoduleIdentityEqRange`] codimension of a graded space = sum over degrees -/
  codimSum : ∀ (q : ℕ) (A : ∀ e, M.Sub (Fin e)),
    subInProof_50 (submoduleIdentity q A) = ∑ d ∈ Finset.range q, subInProof_50 (A (d + 1))
  /-- [`rangeIdentity_145`] codimension from a rank formula -/
  codimRank : ∀ {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ}, FiniteMassSubmoduleSystem.rank A = ∑ j ∈ Finset.range e, a j →
    subInProof_50 A = ∑ j ∈ Finset.range e, (M.mass - a j)
  /-- [`rangeEqMul`] the Abel sum of an integer-step filtration over degrees < q -/
  abel : ∀ {x : M.F} {c : ℕ}, IsIntegerStepWithin x c → ∀ {q : ℕ}, 2 * c ≤ q →
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.mass - FiniteMassSubmoduleSystem.rank (x.step (c - j))) =
      q * onePoint_11 x c - onePoint_10 x c
  /-- [`mulIdentity_666`] the codimension of one point's jet conditions -/
  local1 : ∀ {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ {z : M.F} {R : ℕ}, IsIntegerStepWithin z R → ∀ {q : ℕ},
    2 * R ≤ q → subInProof_50 (subInProof_112 g z R q) = q * onePoint_11 z R - onePoint_10 z R

/-- **Ours.** The P¹ count (`SubVecMulTheory.sumIdentity_236`): the failure of the k points' jet conditions to be
independent, summed over degrees < q, is the second-moment excess of the fibre filtration. -/
theorem sumIdentity_236_of {k : ℕ} (D : Data M k) {h : ℕ → SaturatedFamily M} (F : FibreFacts D h) (G : DegreeFacts D)
    (C : CountFacts M) (c : SaturatedFiltration M) (hc : ∀ a, c.step a = h (D.sectionCoeffCountAt a))
    {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.sumR ≤ q) :
    ∑ v, subInProof_50 (subInProof_112 (D.g v) (D.z v) (D.R v) q) - subInProof_50 (⨅ v, subInProof_112 (D.g v) (D.z v) (D.R v) q) =
      onePoint_10 (c.fiber s) D.sumR - ∑ v, onePoint_10 (D.z v) (D.R v) := by
  have hR : ∀ v, 2 * D.R v ≤ q := fun v =>
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))).trans hq
  have h₁ : subInProof_50 (⨅ v, subInProof_112 (D.g v) (D.z v) (D.R v) q) =
      q * onePoint_11 (c.fiber s) D.sumR - onePoint_10 (c.fiber s) D.sumR := by
    rw [C.infEq, C.codimSum, ← C.abel (onePointInfty_of D F c hc s) hq]
    exact Finset.sum_congr rfl fun d _ => C.codimRank (rangeIdentity_12_of D F c hc hs (d + 1))
  have h₂ : onePoint_11 (c.fiber s) D.sumR = ∑ v, onePoint_11 (D.z v) (D.R v) := by
    simp only [onePoint_11, sumIdentity_3_of D F G c hc hs, Data.sumR, Nat.cast_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [h₁, h₂, Finset.sum_congr rfl fun v _ => C.local1 (D.det v) (D.int v) (hR v), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

end Count

/-! ## Part B: the cell-evaluation map `OnePointHzTheory.existsSubmonoidEndSub` -/
section CellMap
open OnePointHzTheory
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- The extension theorem for 1-Lipschitz maps from a dense subset of the completed object space
[`RealValuedLattice.existsShortDense`, specialised]. -/
def ExtendFact (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ {P : submonoidEnd_2 Λ M → M.Sub Unit → Prop},
    (∀ {a a' b b'}, P a a' → P b b' → RealValuedLattice.rel a' b' ≤ RealValuedLattice.rel a b) →
    (∀ a, a ∈ RealValuedLattice.isAlgClosedIsLocalRing {b | ∃ b', P b b'}) →
    (∀ {a a'}, P a a' → val a' = val a) →
    ∃ f : submonoidEnd_2 Λ M →o M.Sub Unit, (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a

/-- Lift of a generator to a higher Frobenius level [`OnePointHzTheory.exists_liftImpl`]. -/
def LiftFact (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (f k : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree), ∃ (𝔟' : SaturatedFamily M) (h' : 𝔟'.HasFiniteDegree),
    submonoidEnd_2.gen Λ (f + k) 𝔟' h' = submonoidEnd_2.gen Λ f 𝔟 h ∧
      ∀ s c, subInProof_82 Λ (f + k) s (c.smul (Λ.q ^ k)) 𝔟' = subInProof_82 Λ f s c 𝔟

/-- Shortness at a fixed Frobenius level [private `OnePointHzTheory.relBound_68`]. -/
def ShortFact (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) {𝔟 𝔟' : SaturatedFamily M} (h : 𝔟.HasFiniteDegree)
    (h' : 𝔟'.HasFiniteDegree), RealValuedLattice.rel (subInProof_82 Λ f s c 𝔟) (subInProof_82 Λ f s c 𝔟') ≤
      RealValuedLattice.rel (submonoidEnd_2.gen Λ f 𝔟 h) (submonoidEnd_2.gen Λ f 𝔟' h')

/-- Density of the generators of level ≥ j [`OnePointHzTheory.xMembership_9`]. -/
def DenseFact (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (j : ℕ) (x : submonoidEnd_2 Λ M), x ∈ RealValuedLattice.isAlgClosedIsLocalRing (aevalEqZero_3 Λ M j)

/-- The facts behind the cell-evaluation map (release names in brackets). -/
structure CellFacts (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop where
  extend : ExtendFact Λ M
  lift : LiftFact Λ M
  short : ShortFact Λ M
  dense : DenseFact Λ M
  /-- [`hzEq`] the evaluation depends on the cell only through its two filtrations (not on the bound R) -/
  hz : ∀ (f : ℕ) (s : OnePoint K) {c c' : TopIntSmulSubData M} (𝔟 : SaturatedFamily M), c'.z = c.z → c'.z' = c.z' →
    subInProof_82 Λ f s c' 𝔟 = subInProof_82 Λ f s c 𝔟
  /-- [`genIdentity_7` + `swapIdentityEq`] evaluation preserves rank -/
  val : ∀ (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
    val (subInProof_82 Λ f s c 𝔟) = val (submonoidEnd_2.gen Λ f 𝔟 h)

omit [Infinite K] in
theorem smul_z (c : TopIntSmulSubData M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  show ((b : ℝ≥0) • (a : ℝ≥0) • c.z) = ((b * a : ℕ) : ℝ≥0) • c.z
  rw [Nat.cast_mul, mul_smul]

omit [Infinite K] in
theorem smul_z' (c : TopIntSmulSubData M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  show ((b : ℝ≥0) • (a : ℝ≥0) • c.z') = ((b * a : ℕ) : ℝ≥0) • c.z'
  rw [Nat.cast_mul, mul_smul]

/-- **Ours.** The cell-evaluation map exists (`OnePointHzTheory.existsSubmonoidEndSub`): on the generators of
level ≥ j it is the cell evaluation of the saturated family with the cell rescaled by q^i; it is well defined
and 1-Lipschitz (lift both generators to a common level, then shortness), and extends from the dense set. -/
theorem existsSubmonoidEndSub_of (C : CellFacts Λ M) (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) :
    ∃ F : submonoidEnd_2 Λ M →o M.Sub Unit, OnePointSubmonoidEndSubGenData j s c F := by
  let P : submonoidEnd_2 Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = submonoidEnd_2.gen Λ (j + i) 𝔟 h ∧ S = subInProof_82 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have lift : ∀ {i : ℕ} {𝔟 : SaturatedFamily M} {h : 𝔟.HasFiniteDegree} (k : ℕ), ∃ 𝔟' h',
      submonoidEnd_2.gen Λ (j + i) 𝔟 h = submonoidEnd_2.gen Λ (j + (i + k)) 𝔟' h' ∧
      subInProof_82 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 = subInProof_82 Λ (j + (i + k)) s (c.smul (Λ.q ^ (i + k))) 𝔟' := by
    intro i 𝔟 h k
    obtain ⟨𝔟', h', e, e'⟩ := C.lift (j + i) k 𝔟 h
    refine ⟨𝔟', h', by rw [← e, Nat.add_assoc], ?_⟩
    rw [← e', Nat.add_assoc]
    exact C.hz _ _ _ (by rw [smul_z, pow_add, mul_comm]) (by rw [smul_z', pow_add, mul_comm])
  refine (C.extend (P := P) ?_ ?_ ?_).imp fun F hF => ⟨hF.2, fun i 𝔟 h => hF.1 _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨k, 𝔟₂, h₂, rfl, rfl⟩
    obtain ⟨𝔠, _, e₁, e₂⟩ := lift (i := i) (h := h) k
    obtain ⟨𝔡, _, e₁', e₂'⟩ := lift (i := k) (h := h₂) i
    rw [e₁, e₂, e₁', e₂', Nat.add_comm k i]
    exact C.short _ _ _ _ _
  · intro x ε hε
    obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, hlt⟩ := C.dense j x ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, hlt⟩
  · rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    exact C.val _ _ _ _ h

/-! ### Layer B2: the three inputs of the extension, one level down -/

theorem satLe {𝔟 𝔟' : SaturatedFamily M} (h : ∀ e, 𝔟.b e ≤ 𝔟'.b e) : 𝔟 ≤ 𝔟' := h

/-- **Ours.** Lifting a generator by k Frobenius levels (`OnePointHzTheory.exists_liftImpl`): pull the family
back k times; the generator is unchanged and the evaluation in the q^k-rescaled cell is unchanged. -/
theorem lift_of
    (hz : ∀ (f : ℕ) (s : OnePoint K) {c c' : TopIntSmulSubData M} (𝔟 : SaturatedFamily M), c'.z = c.z → c'.z' = c.z' →
      subInProof_82 Λ f s c' 𝔟 = subInProof_82 Λ f s c 𝔟)
    (pullEval : ∀ (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M),
      subInProof_82 Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = subInProof_82 Λ f s c 𝔟)
    (pullDeg : ∀ {𝔟 : SaturatedFamily M}, 𝔟.HasFiniteDegree → (𝔟.pull Λ).HasFiniteDegree)
    (pullGen : ∀ (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : (𝔟.pull Λ).HasFiniteDegree),
      submonoidEnd_2.gen Λ (f + 1) (𝔟.pull Λ) h' = submonoidEnd_2.gen Λ f 𝔟 h) : LiftFact Λ M := by
  intro f k 𝔟 h
  induction k with
  | zero =>
    refine ⟨𝔟, h, rfl, fun s c => hz f s 𝔟 ?_ ?_⟩
    · show ((Λ.q ^ 0 : ℕ) : ℝ≥0) • c.z = c.z
      rw [pow_zero, Nat.cast_one, one_smul]
    · show ((Λ.q ^ 0 : ℕ) : ℝ≥0) • c.z' = c.z'
      rw [pow_zero, Nat.cast_one, one_smul]
  | succ k ih =>
    obtain ⟨𝔟₁, h₁, e, e'⟩ := ih
    rw [← Nat.add_assoc]
    refine ⟨𝔟₁.pull Λ, pullDeg h₁, by rw [pullGen _ h₁, e], fun s c => ?_⟩
    rw [← e', ← pullEval (f + k) s]
    exact hz _ _ _ (by rw [smul_z, pow_succ']) (by rw [smul_z', pow_succ'])

/-- **Ours.** Shortness at a fixed level (private `relBound_68`): the evaluation of 𝔟 ⊓ 𝔟′ lies below both
evaluations and has the rank of gen 𝔟 ⊓ gen 𝔟′. -/
theorem short_of
    (evalMono : ∀ (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) {𝔟 𝔟' : SaturatedFamily M}, 𝔟 ≤ 𝔟' →
      subInProof_82 Λ f s c 𝔟 ≤ subInProof_82 Λ f s c 𝔟')
    (val' : ∀ (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
      val (subInProof_82 Λ f s c 𝔟) = val (submonoidEnd_2.gen Λ f 𝔟 h))
    (degInf : ∀ {𝔟 𝔟' : SaturatedFamily M}, 𝔟.HasFiniteDegree → 𝔟'.HasFiniteDegree → (𝔟.degreeOfLeN 𝔟').HasFiniteDegree)
    (genInf : ∀ (f : ℕ) {𝔟 𝔟' : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : 𝔟'.HasFiniteDegree)
      (h'' : (𝔟.degreeOfLeN 𝔟').HasFiniteDegree),
      submonoidEnd_2.gen Λ f (𝔟.degreeOfLeN 𝔟') h'' = submonoidEnd_2.gen Λ f 𝔟 h ⊓ submonoidEnd_2.gen Λ f 𝔟' h') :
    ShortFact Λ M := by
  intro f s c 𝔟 𝔟' h h'
  have le : subInProof_82 Λ f s c (𝔟.degreeOfLeN 𝔟') ≤ subInProof_82 Λ f s c 𝔟 ⊓ subInProof_82 Λ f s c 𝔟' :=
    le_inf (evalMono f s c (satLe fun _ => inf_le_left)) (evalMono f s c (satLe fun _ => inf_le_right))
  have hv := RealValuedLattice.strict.monotone le
  rw [val' f s c _ (degInf h h'), genInf f h h'] at hv
  unfold RealValuedLattice.rel
  rw [val' f s c 𝔟 h]
  linarith

/-- **Ours.** Density of the generators of level ≥ j (`OnePointHzTheory.xMembership_9`): approximate at some level
f by definition of the completed space, then lift to level f + j. -/
theorem dense_of (lift : LiftFact Λ M)
    (distPointwise : ∀ (x y : submonoidEnd_2 Λ M) (ε : ℝ),
      RealValuedLattice.rankDistance x y ≤ ε ↔ ∀ s, RealValuedLattice.rankDistance (x.1 s) (y.1 s) ≤ ε) :
    DenseFact Λ M := fun j x ε hε => by
  obtain ⟨f, 𝔟, h, hx⟩ := x.2 _ (half_pos hε)
  obtain ⟨𝔟', h', e, -⟩ := lift f j 𝔟 h
  rw [Nat.add_comm] at e
  exact ⟨submonoidEnd_2.gen Λ f 𝔟 h, ⟨f, 𝔟', h', e.symm⟩,
    ((distPointwise x (submonoidEnd_2.gen Λ f 𝔟 h) _).2 hx).trans_lt (half_lt_self hε)⟩

/-- The deepest leaves of the cell-evaluation map (release names in brackets). -/
structure DeepCellFacts (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop where
  /-- [`RealValuedLattice.existsShortDense`] -/
  extend : ExtendFact Λ M
  /-- [`hzEq` = `SaturatedFamily.submonoidEndIsomorphicEq`] independence of the cell bound R -/
  hz : ∀ (f : ℕ) (s : OnePoint K) {c c' : TopIntSmulSubData M} (𝔟 : SaturatedFamily M), c'.z = c.z → c'.z' = c.z' →
    subInProof_82 Λ f s c' 𝔟 = subInProof_82 Λ f s c 𝔟
  /-- [`smulIdentity_17` = `SaturatedFamily.pullIdentity_4`] Frobenius pull-back against the q-rescaled cell -/
  pullEval : ∀ (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M),
    subInProof_82 Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = subInProof_82 Λ f s c 𝔟
  /-- [`SaturatedFamily.pullIdentity_2`] pull-back keeps finite degree -/
  pullDeg : ∀ {𝔟 : SaturatedFamily M}, 𝔟.HasFiniteDegree → (𝔟.pull Λ).HasFiniteDegree
  /-- [`submonoidEnd_2.subfieldEqAlgebraMap`] the pull-back is the same generator one level up -/
  pullGen : ∀ (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : (𝔟.pull Λ).HasFiniteDegree),
    submonoidEnd_2.gen Λ (f + 1) (𝔟.pull Λ) h' = submonoidEnd_2.gen Λ f 𝔟 h
  /-- [`SaturatedFamily.iSupMonoInfLeInfRightLe`] evaluation is monotone -/
  evalMono : ∀ (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) {𝔟 𝔟' : SaturatedFamily M}, 𝔟 ≤ 𝔟' →
    subInProof_82 Λ f s c 𝔟 ≤ subInProof_82 Λ f s c 𝔟'
  /-- [`SaturatedFamily.swapIdentityEq`] evaluation preserves rank -/
  evalRank : ∀ (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M),
    FiniteMassSubmoduleSystem.rank (subInProof_82 Λ f s c 𝔟) = 𝔟.rank
  /-- [`submonoidEnd_2.genIdentity_7`] a generator has the family's rank -/
  genVal : ∀ (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree), val (submonoidEnd_2.gen Λ f 𝔟 h) = 𝔟.rank
  /-- [`SaturatedFamily.HasFiniteDegree.degreeOfLeN`] -/
  degInf : ∀ {𝔟 𝔟' : SaturatedFamily M}, 𝔟.HasFiniteDegree → 𝔟'.HasFiniteDegree → (𝔟.degreeOfLeN 𝔟').HasFiniteDegree
  /-- [`submonoidEnd_2.genIdentity_2`] generators of an intersection -/
  genInf : ∀ (f : ℕ) {𝔟 𝔟' : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : 𝔟'.HasFiniteDegree)
    (h'' : (𝔟.degreeOfLeN 𝔟').HasFiniteDegree),
    submonoidEnd_2.gen Λ f (𝔟.degreeOfLeN 𝔟') h'' = submonoidEnd_2.gen Λ f 𝔟 h ⊓ submonoidEnd_2.gen Λ f 𝔟' h'
  /-- [`submonoidEnd_2.iffSubBoundMonotone`] the metric of the completed space is the sup over points -/
  distPointwise : ∀ (x y : submonoidEnd_2 Λ M) (ε : ℝ),
    RealValuedLattice.rankDistance x y ≤ ε ↔ ∀ s, RealValuedLattice.rankDistance (x.1 s) (y.1 s) ≤ ε

/-- **Ours.** `CellFacts` from the deepest leaves. -/
theorem cellFacts_of (D : DeepCellFacts Λ M) : CellFacts Λ M :=
  have val' : ∀ (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
      val (subInProof_82 Λ f s c 𝔟) = val (submonoidEnd_2.gen Λ f 𝔟 h) := fun f s c 𝔟 h =>
    (D.evalRank f s c 𝔟).trans (D.genVal f 𝔟 h).symm
  have lift := lift_of D.hz D.pullEval D.pullDeg D.pullGen
  { extend := D.extend, lift := lift, short := short_of D.evalMono val' D.degInf D.genInf,
    dense := dense_of lift D.distPointwise, hz := D.hz, val := val' }

/-- **Ours.** The cell-evaluation map from the eleven deepest leaves. -/
theorem existsSubmonoidEndSub_of_deep (D : DeepCellFacts Λ M) (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) :
    ∃ F : submonoidEnd_2 Λ M →o M.Sub Unit, OnePointSubmonoidEndSubGenData j s c F :=
  existsSubmonoidEndSub_of (cellFacts_of D) j s c

end CellMap

/-! ## Part C: evaluating one saturated family in one cell (the 199 of the cell map outside the core) -/
section EvalOne
open IntSubTheory OnePointHzTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- Equal ranks and an inclusion force equality (release `aEqB_4`; here from strict monotonicity of rank). -/
theorem eq_of_le_rank {A B : M.Sub Unit} (h : A ≤ B) (h' : FiniteMassSubmoduleSystem.rank B ≤ FiniteMassSubmoduleSystem.rank A) :
    A = B := by
  by_contra hne
  have := RealValuedLattice.strict (L := M.Sub Unit) (lt_of_le_of_ne h hne)
  exact absurd h' (not_le.2 this)

/-- The facts about one cell evaluation (release names in brackets). -/
structure EvalFacts (M : FiniteMassSubmoduleSystem.{0} K) : Prop where
  /-- [`IntSubTheory.swapIdentity`] evaluation = apartment retraction of the leading-term space of the jets -/
  swapEq : ∀ (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M),
    𝔟.subInProof_12 g c = (swap c).subInProof_27 Unit (detLogIff 𝔟 g c)
  /-- [`TopIntSmulSubData.topIntMatrixEq`] the apartment retraction preserves rank (splitting idempotents exist) -/
  projRank : ∀ (c : TopIntSmulSubData M) (S : M.Sub Unit),
    FiniteMassSubmoduleSystem.rank (c.subInProof_27 Unit S) = FiniteMassSubmoduleSystem.rank S
  /-- [`IntSubTheory.addIdentityBotIdentityEq`] the leading-term space has the generic rank -/
  leadRank : ∀ {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M),
    FiniteMassSubmoduleSystem.rank (detLogIff 𝔟 g c) = 𝔟.rank
  /-- [`IntSubTheory.subIdentityWittVectorEq`, m = 0] the leading-term space does not depend on the cell bound R -/
  leadIndep : ∀ {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ (𝔟 : SaturatedFamily M) {c c' : TopIntSmulSubData M},
    c'.z = c.z → c'.z' = c.z' → detLogIff 𝔟 g c' = detLogIff 𝔟 g c

/-- **Ours.** Rank preservation (`IntSubTheory.swapIdentityEq`). -/
theorem swapIdentityEq_of (E : EvalFacts M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M)
    (c : TopIntSmulSubData M) : FiniteMassSubmoduleSystem.rank (𝔟.subInProof_12 g c) = 𝔟.rank := by
  rw [E.swapEq, E.projRank, E.leadRank hg]

/-- **Ours.** The apartment retraction only sees the two filtrations (`IntSubTheory.swapIdentity_4`, m = 0). -/
theorem proj_indep {c c' : TopIntSmulSubData M} (hz : c'.z = c.z) (hz' : c'.z' = c.z') (S : M.Sub Unit) :
    (swap c').subInProof_27 Unit S = (swap c).subInProof_27 Unit S := by
  obtain ⟨z₁, z₁', R₁, t₁, i₁⟩ := c'
  obtain ⟨z, z', R, t, i⟩ := c
  dsimp only at hz hz'
  subst hz hz'
  rfl

/-- **Ours.** Independence of the cell bound (`IntSubTheory.hzEq_2`). -/
theorem hzEq_of (E : EvalFacts M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M)
    {c c' : TopIntSmulSubData M} (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.subInProof_12 g c' = 𝔟.subInProof_12 g c := by
  rw [E.swapEq, E.swapEq, E.leadIndep hg 𝔟 hz hz', proj_indep hz hz']

/-- **Ours.** Frobenius pull-back of an evaluation (`OnePointHzTheory.smulIdentity_17`): the pulled-back family
evaluated in the q-rescaled cell contains nothing more than the original evaluation at the Frobenius-moved point
(`pullLe`, the jet comparison), and both have the same rank. -/
theorem pullEval_of [Infinite K] (E : EvalFacts M) {Λ : Frobenius K}
    (pullLe : ∀ (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M) (s : OnePoint K),
      (𝔟.pull Λ).subInProof_12 (toZeroMatrix s) (c.smul Λ.q) ≤ 𝔟.subInProof_12 (toZeroMatrix (Λ.up 1 s)) c)
    (pullRank : ∀ 𝔟 : SaturatedFamily M, (𝔟.pull Λ).rank = 𝔟.rank)
    (detNe : ∀ s : OnePoint K, (toZeroMatrix s).det ≠ 0)
    (upDown : ∀ (f : ℕ) (s : OnePoint K), Λ.up 1 (Λ.down (f + 1) s) = Λ.down f s)
    (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M) :
    subInProof_82 Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = subInProof_82 Λ f s c 𝔟 := by
  unfold subInProof_82
  rw [← upDown f s]
  refine eq_of_le_rank (pullLe 𝔟 c _) ?_
  rw [swapIdentityEq_of E (detNe _), swapIdentityEq_of E (detNe _), pullRank]

end EvalOne

/-! ## Imported versions (release leaves plugged in) -/
section Imported
open SubVecMulTheory OnePointHzTheory
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem fibreFacts_imported (D : Data M k) : FibreFacts D D.saturatedHull where
  fibRank := fun _ _ hp => SaturatedFamily.tendstoNhdsUniqueEq _ hp
  hullRank := D.isSaturatedEqMatrixZMod
  zero := AntiSumRangeSuccTheory.isSaturatedEqConst D
  top := fun he => AntiSumRangeSuccTheory.isSaturatedEqConst_2 D he
  constFib := SaturatedFamily.constEqS
  rank0 := ValCastSuccValSuccTheory.valueEqZero_77 _

theorem degreeFacts_imported (D : Data M k) : DegreeFacts D where
  rr := by
    have := D.addEqSum_2 0
    rwa [zero_add, Nat.cast_zero, zero_mul, zero_add] at this
  moment := fun h => h.addEqRange

theorem countFacts_imported : CountFacts M where
  infEq := fun q A => submoduleIdentityIdentity q A
  codimSum := submoduleIdentityEqRange
  codimRank := rangeIdentity_145
  abel := fun h _ hq => rangeEqMul h hq
  local1 := fun hg _ _ hz _ hq => mulIdentity_666 hg hz hq

theorem onePointInfty_imported (D : Data M k) {p : K × K} (_hp : p ≠ 0) :
    IsIntegerStepWithin (D.saturatedFiltration.fiber p) D.sumR :=
  onePointInfty_of D (fibreFacts_imported D) D.saturatedFiltration (fun _ => rfl) p

theorem rangeIdentity_12_imported (D : Data M k) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (D.sections e) = ∑ j ∈ Finset.range e, FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j)) :=
  rangeIdentity_12_of D (fibreFacts_imported D) D.saturatedFiltration (fun _ => rfl) hp e

theorem sumIdentity_3_imported (D : Data M k) {p : K × K} (hp : p ≠ 0) :
    (D.saturatedFiltration.fiber p).firstMoment = ∑ v, (D.z v).firstMoment :=
  sumIdentity_3_of D (fibreFacts_imported D) (degreeFacts_imported D) D.saturatedFiltration (fun _ => rfl) hp

theorem sumIdentity_236_imported (D : Data M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.sumR ≤ q) :
    ∑ v, subInProof_50 (subInProof_112 (D.g v) (D.z v) (D.R v) q) - subInProof_50 (⨅ v, subInProof_112 (D.g v) (D.z v) (D.R v) q) =
      onePoint_10 (D.saturatedFiltration.fiber s) D.sumR - ∑ v, onePoint_10 (D.z v) (D.R v) :=
  sumIdentity_236_of D (fibreFacts_imported D) (degreeFacts_imported D) countFacts_imported D.saturatedFiltration
    (fun _ => rfl) hs hq

variable {Λ : Frobenius K}

theorem deepCellFacts_imported : DeepCellFacts Λ M where
  extend := fun short dense val_eq => RealValuedLattice.existsShortDense short dense val_eq
  hz := fun _ _ _ _ 𝔟 hz hz' => hzEq 𝔟 hz hz'
  pullEval := fun f s c 𝔟 => smulIdentity_17 f s c 𝔟
  pullDeg := fun {𝔟} h => (𝔟.pullIdentity_2 Λ).2.1.2 h
  pullGen := fun f _ h _ => submonoidEnd_2.subfieldEqAlgebraMap f h
  evalMono := fun _ _ c _ _ h => SaturatedFamily.iSupMonoInfLeInfRightLe c h
  evalRank := fun _ _ _ 𝔟 => SaturatedFamily.swapIdentityEq (matrixNeZero_3 _) 𝔟 _
  genVal := fun f 𝔟 h => submonoidEnd_2.genIdentity_7 f 𝔟 h
  degInf := fun h h' => h.degreeOfLeN h'
  genInf := fun f _ _ h h' _ => submonoidEnd_2.genIdentity_2 f h h'
  distPointwise := submonoidEnd_2.iffSubBoundMonotone

theorem cellFacts_imported : CellFacts Λ M where
  extend := fun short dense val_eq => RealValuedLattice.existsShortDense short dense val_eq
  lift := fun f k 𝔟 h => exists_liftImpl f k 𝔟 h
  short := (cellFacts_of deepCellFacts_imported).short
  dense := xMembership_9
  hz := fun _ _ _ _ 𝔟 hz hz' => hzEq 𝔟 hz hz'
  val := (cellFacts_of deepCellFacts_imported).val

theorem existsSubmonoidEndSub_imported (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) :
    ∃ F : submonoidEnd_2 Λ M →o M.Sub Unit, OnePointSubmonoidEndSubGenData j s c F :=
  existsSubmonoidEndSub_of cellFacts_imported j s c

theorem existsSubmonoidEndSub_imported_deep (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) :
    ∃ F : submonoidEnd_2 Λ M →o M.Sub Unit, OnePointSubmonoidEndSubGenData j s c F :=
  existsSubmonoidEndSub_of_deep deepCellFacts_imported j s c

omit [Infinite K] in
theorem evalFacts_imported : EvalFacts M where
  swapEq := IntSubTheory.swapIdentity
  projRank := fun c S => c.topIntMatrixEq Unit S
  leadRank := fun hg 𝔟 c => IntSubTheory.addIdentityBotIdentityEq 𝔟 hg c
  leadIndep := fun hg 𝔟 _ _ hz hz' => IntSubTheory.subIdentityWittVectorEq (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem deepCellFacts_imported_C : DeepCellFacts Λ M :=
  { deepCellFacts_imported with
    hz := fun _ _ _ _ 𝔟 hz hz' => hzEq_of evalFacts_imported (matrixNeZero_3 _) 𝔟 hz hz'
    pullEval := pullEval_of evalFacts_imported (fun 𝔟 c s => (IntSubTheory.pullIdentity_4 𝔟 c Λ s).le)
      (fun 𝔟 => (𝔟.pullIdentity_2 Λ).1) matrixNeZero_3 (fun f s => Λ.addIdentity_84 f s)
    evalRank := fun _ _ _ 𝔟 => swapIdentityEq_of evalFacts_imported (matrixNeZero_3 _) 𝔟 _ }

theorem existsSubmonoidEndSub_imported_C (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) :
    ∃ F : submonoidEnd_2 Λ M →o M.Sub Unit, OnePointSubmonoidEndSubGenData j s c F :=
  existsSubmonoidEndSub_of_deep deepCellFacts_imported_C j s c

end Imported
end OwnAbc.S07R6Cell

/-! ## Audit and measurements -/
section Audit
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.BinaryForms
open OwnAbc.S07R6Cell
#r6_proof eq_of_le_rank swapIdentityEq_of proj_indep hzEq_of pullEval_of
#r6_direct eq_of_le_rank swapIdentityEq_of proj_indep hzEq_of pullEval_of
#r6_proof onePointInfty_of rangeIdentity_12_of sumIdentity_3_of sumIdentity_236_of existsSubmonoidEndSub_of lift_of short_of dense_of cellFacts_of existsSubmonoidEndSub_of_deep count_sub step_fiber smul_z smul_z' satLe
#r6_direct onePointInfty_of rangeIdentity_12_of sumIdentity_3_of sumIdentity_236_of existsSubmonoidEndSub_of lift_of short_of dense_of cellFacts_of existsSubmonoidEndSub_of_deep
#print axioms existsSubmonoidEndSub_of_deep
#print axioms sumIdentity_236_of
-- vocabulary of our statements vs the release ones
#r6_vocab onePointInfty_of rangeIdentity_12_of sumIdentity_3_of sumIdentity_236_of existsSubmonoidEndSub_of
#r6_size onePointInfty_imported rangeIdentity_12_imported sumIdentity_3_imported sumIdentity_236_imported existsSubmonoidEndSub_imported existsSubmonoidEndSub_imported_deep
#r6_size Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3 SubVecMulTheory.sumIdentity_236 OnePointHzTheory.existsSubmonoidEndSub
-- leaves of the P¹ fibre theory
#r6_tableC sumIdentity_236_imported SaturatedFamily.tendstoNhdsUniqueEq Data.isSaturatedEqMatrixZMod AntiSumRangeSuccTheory.isSaturatedEqConst AntiSumRangeSuccTheory.isSaturatedEqConst_2 SaturatedFamily.constEqS ValCastSuccValSuccTheory.valueEqZero_77 Data.addEqSum_2 IsIntegerStepWithin.addEqRange SubVecMulTheory.submoduleIdentityIdentity SubVecMulTheory.submoduleIdentityEqRange SubVecMulTheory.rangeIdentity_145 SubVecMulTheory.rangeEqMul SubVecMulTheory.mulIdentity_666
-- where the 490 of the vocabulary `Data.saturatedFiltration` sits: the proofs of its fields and of `saturatedHull`
#r6_children Data.saturatedFiltration tendstoGtValuationBound
#r6_children Data.saturatedHull tendstoGtValuationBound
-- leaves of the cell-evaluation map
#r6_tableC existsSubmonoidEndSub_imported_deep RealValuedLattice.existsShortDense OnePointHzTheory.hzEq OnePointHzTheory.smulIdentity_17 SaturatedFamily.pullIdentity_2 submonoidEnd_2.subfieldEqAlgebraMap SaturatedFamily.iSupMonoInfLeInfRightLe SaturatedFamily.swapIdentityEq submonoidEnd_2.genIdentity_7 SaturatedFamily.HasFiniteDegree.degreeOfLeN submonoidEnd_2.genIdentity_2 submonoidEnd_2.iffSubBoundMonotone
#r6_tableC existsSubmonoidEndSub_imported RealValuedLattice.existsShortDense OnePointHzTheory.exists_liftImpl OnePointHzTheory.xMembership_9 OnePointHzTheory.hzEq SaturatedFamily.iSupMonoInfLeInfRightLe SaturatedFamily.swapIdentityEq submonoidEnd_2.genIdentity_7 SaturatedFamily.HasFiniteDegree.degreeOfLeN submonoidEnd_2.genIdentity_2
-- one level further: the three heavy evaluation facts
#r6_children OnePointHzTheory.hzEq tendstoGtValuationBound
#r6_children OnePointHzTheory.smulIdentity_17 tendstoGtValuationBound
#r6_children SaturatedFamily.swapIdentityEq tendstoGtValuationBound
#r6_vocab OnePointHzTheory.hzEq OnePointHzTheory.smulIdentity_17 SaturatedFamily.swapIdentityEq
-- layer C plugged in
#r6_size existsSubmonoidEndSub_imported_C
#r6_tableC existsSubmonoidEndSub_imported_C RealValuedLattice.existsShortDense IntSubTheory.swapIdentity TopIntSmulSubData.topIntMatrixEq IntSubTheory.addIdentityBotIdentityEq IntSubTheory.subIdentityWittVectorEq IntSubTheory.pullIdentity_4 SaturatedFamily.pullIdentity_2 submonoidEnd_2.subfieldEqAlgebraMap SaturatedFamily.iSupMonoInfLeInfRightLe submonoidEnd_2.genIdentity_7 SaturatedFamily.HasFiniteDegree.degreeOfLeN submonoidEnd_2.genIdentity_2 submonoidEnd_2.iffSubBoundMonotone Frobenius.addIdentity_84 OnePointHzTheory.matrixNeZero_3
end Audit
