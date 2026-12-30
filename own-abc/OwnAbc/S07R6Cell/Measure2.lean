import P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Count
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointStep
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.OnePointSumComp
import OwnAbc.Audit

/-!
# Step 7 round 6: measurements one level inside the cell evaluation (nothing here is ours)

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

section M2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.BinaryForms
-- the 199 outside the core: three facts about the evaluation of one saturated family in one cell
#r6_tableC OnePointHzTheory.existsSubmonoidEndSub OnePointHzTheory.hzEq SaturatedFamily.pullIdentity_4 SaturatedFamily.swapIdentityEq RealValuedLattice.existsShortDense SaturatedFamily.iSupMonoInfLeInfRightLe
-- one level down: evaluation = cell projection of the leading-term space; rank of each; independence of R
#r6_tableC OnePointHzTheory.existsSubmonoidEndSub IntSubTheory.swapIdentity TopIntSmulSubData.topIntMatrixEq IntSubTheory.addIdentityBotIdentityEq IntSubTheory.subIdentityWittVectorEq IntSubTheory.swapIdentity_4 IntSubTheory.pullIdentity_4 RealValuedLattice.existsShortDense SaturatedFamily.iSupMonoInfLeInfRightLe
#r6_children IntSubTheory.swapIdentity tendstoGtValuationBound submoduleIdentity_2 submoduleInProof_52
#r6_children IntSubTheory.swapIdentityEq tendstoGtValuationBound submoduleIdentity_2 submoduleInProof_52
#r6_children IntSubTheory.addIdentityBotIdentityEq tendstoGtValuationBound submoduleIdentity_2 submoduleInProof_52
#r6_children TopIntSmulSubData.topIntMatrixEq tendstoGtValuationBound submoduleIdentity_2 submoduleInProof_52
#r6_children IntSubTheory.hzSwapIdentityEq tendstoGtValuationBound submoduleIdentity_2 submoduleInProof_52
#r6_children IntSubTheory.pullIdentity_4 tendstoGtValuationBound submoduleIdentity_2 submoduleInProof_52
#r6_children IntSubTheory.addIdentity_153 tendstoGtValuationBound submoduleIdentity_2 submoduleInProof_52
#r6_children IntSubTheory.leadEqSub tendstoGtValuationBound submoduleIdentity_2 submoduleInProof_52
#r6_proof IntSubTheory.swapIdentity IntSubTheory.addIdentityBotIdentityEq TopIntSmulSubData.topIntMatrixEq IntSubTheory.hzSwapIdentityEq IntSubTheory.pullIdentity_4 LeISupIdemTheory.existsIdemEvalDistinct
-- the vocabulary of the cell structure itself
#r6_vocab TopIntSmulSubData.topIntMatrixEq LeISupIdemTheory.existsIdemEvalDistinct
#r6_children TopIntSmulSubData.isIntegralIff tendstoGtValuationBound
-- the P¹ fibre theory against the cell evaluation (shared part)
#r6_tableC SubVecMulTheory.sumIdentity_236 OnePointHzTheory.existsSubmonoidEndSub Data.isSaturatedEqMatrixZMod Data.addEqSum_2 Data.isSaturated_2 AntiSumRangeSuccTheory.isSaturatedEqConst_2
end M2
