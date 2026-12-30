import P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Count
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Approx
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AevalNeIdeal
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.LogHeightLeFinrank
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.FinitePlaceLeInfinitePlace
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.SumIdentity
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Point
import OwnAbc.Audit

/-! # Step 7 round 5: measurements inside the plane count `ResidueGeometry.finsuppEqAdd` (nothing here is ours)

Audit commands copied from `S07R4Partner/Measure4.lean` (renamed `#r4_*` → `#r5_*`). -/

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


section M1
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open CoeffConditionEvalEvalCondition SubVecMulTheory
-- top split
#r5_table ResidueGeometry.finsuppEqAdd ComputableIrreducibleCondition.countImpl CoeffConditionEvalEvalCondition.lhsLeRhs
-- the transfer to Frobenius limits
#r5_table CoeffConditionEvalEvalCondition.lhsLeRhs continuousLhs continuousRhs rhsIdentity_2 tendstoGtDist_7 lhsEqValuationBound rhsEqValuationBound
-- the finite-level count
#r5_table ComputableIrreducibleCondition.countImpl ComputableIrreducibleCondition.finitePlaceLeInfinitePlace ComputableIrreducibleCondition.logHeightLeFinrank_3 ComputableIrreducibleCondition.sumIdentity_158 ComputableIrreducibleCondition.sumIdentity_128
-- upper bound: projection from the special point
#r5_table ComputableIrreducibleCondition.logHeightLeFinrank_3 ComputableIrreducibleCondition.addLeRange_5 ComputableIrreducibleCondition.boxSmul_2 BinaryForms.FinRotateCeilSubNatCastTheory.rangeLeAdd_4 FinRotateCeilSubNatCastTheory.rangeBound_12 FinRotateCeilSubNatCastTheory.botIdentity_21
#r5_table ComputableIrreducibleCondition.addLeRange_5 FinRotateCeilSubNatCastTheory.rangeBound_12 FinRotateCeilSubNatCastTheory.addBound_161
#r5_table FinRotateCeilSubNatCastTheory.rangeBound_12 FinRotateCeilSubNatCastTheory.addBound_331 BinaryForms.FinRotateCeilSubNatCastTheory.rangeBound_17 FinRotateCeilSubNatCastTheory.stepBoundInProof_60 BinaryForms.FinRotateCeilSubNatCastTheory.rangeBound_22 FinRotateCeilSubNatCastTheory.stepIffLe
-- lower bound: restriction to the p²+p+1 lines
#r5_table SubVecMulTheory.finitePlaceLeInfinitePlace sumBound_66 matrixIdentity_353 matrixEqOnePoint subEqAdd_2 sumIdentity_388 matrixLeSubmoduleIdentity detIdentity_21 matrixIdentity_581 injectiveInProof_150 matrixEqMul_56 matrixNeZero_51 cardEqAdd_3
#r5_table matrixEqOnePoint sumIdentity_236
-- the first-moment identities
#r5_table ComputableIrreducibleCondition.sumIdentity_158 FinRotateCeilSubNatCastTheory.onePointInfty_5 CoeffConditionEvalEvalCondition.onePointEqSum_2 CoeffConditionEvalEvalCondition.stepIdentityEq_3
-- the transfer layer, one down
#r5_table rhsEqValuationBound powEqImage valuationBoundIdentity_35 onePointEqValuationBound_2 addIdentity_366
#r5_table continuousRhs continuousOnePoint_2 continuousGt_19 continuousOnePoint_3
-- the Frobenius-limit core of round 4
#r5_minusU ResidueGeometry.finsuppEqAdd BinaryForms.OnePointHzTheory.existsSubmonoidEndSub tendstoGtValuationBound submoduleIdentity_2 submoduleInProof_52
#r5_minusU ComputableIrreducibleCondition.countImpl BinaryForms.OnePointHzTheory.existsSubmonoidEndSub tendstoGtValuationBound submoduleIdentity_2 submoduleInProof_52
end M1
