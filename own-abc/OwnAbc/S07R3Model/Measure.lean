import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower
import OwnAbc.Audit

/-! # Step 7 round 3: measurements of the lifting-model existence `massSubgroupZMod` (nothing here is ours) -/

set_option autoImplicit false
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



section M1
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
#r3_size massSubgroupZMod strictMonoEqUniv
#r3_size subgroupMulAction subgroupZModEqRangeRenaming spanGtFinsuppSingle
  SubfieldMatrixConditionElimTagData.measurableSetEqIoc ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc existsSub_5
  existsSubfieldSub FiniteMassSubmoduleSystem.subGt IntegralMonoUltrafilterTheory.filterEqIdealInclusion
  existsNullCondition_4 SubringGenEvalCanData.existsSubgroupZModExt
  CompatPerfectRingTheory.Spec.outPrime SpectralRepresentation.sizeBound
  matrixConditionGtFinsuppSingle stableGLAction
#r3_proof subgroupMulAction subgroupZModEqRangeRenaming spanGtFinsuppSingle
  SubfieldMatrixConditionElimTagData.measurableSetEqIoc ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc
#r3_minusU massSubgroupZMod ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc
#r3_minusU massSubgroupZMod spanGtFinsuppSingle
#r3_minusU ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc spanGtFinsuppSingle subgroupMulAction subgroupZModEqRangeRenaming
#r3_minusU spanGtFinsuppSingle ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc
#r3_minusU subgroupMulAction ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc spanGtFinsuppSingle
#r3_minusU subgroupZModEqRangeRenaming ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc spanGtFinsuppSingle
#r3_minusU SubfieldMatrixConditionElimTagData.measurableSetEqIoc ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc
end M1
