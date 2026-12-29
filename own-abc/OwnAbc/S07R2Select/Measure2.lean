import OwnAbc.Audit
import P.AbcPolynomialMethod.TowerConstants.ArithmeticPrimeCondition

/-! Measurement only: the 33 parts of the residue-geometry bundle `leRflHyPrimes` (1,611 beyond vocabulary), which
carries the level-condition calculus. No theorems. -/

/-! ## Audit (same definitions as `OwnAbc/S07Degree`; `#audit_proof` = repository theorems beyond the statement's
vocabulary) -/

open Lean Meta Elab Command in
def OwnAbc.S07R2Select.Measure2.repoThms (env : Environment) (c : Name) : NameSet := Id.run do
  let cl := OwnAbc.Audit.closure env c
  let mut out : NameSet := {}
  for n in cl do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
def OwnAbc.S07R2Select.Measure2.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  let mut seen : NameSet := {}
  let mut stack : Array Name := ci.type.getUsedConstants
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
      if let .inductInfo iv := ci then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  let mut out : NameSet := {}
  for n in seen do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
elab "#audit_proof_M2 " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R2Select.Measure2.repoThms env c
    let sb := OwnAbc.S07R2Select.Measure2.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 25}"

open ExplicitBounds ExplicitBounds.SubalgebraDifferentiableOnCondition
#audit_proof_M2 oneLePowPos
#audit_proof_M2 leRfl_26
#audit_proof_M2 leRflCast
#audit_proof_M2 hyPrimes
#audit_proof_M2 hEAddNonneg
#audit_proof_M2 matrixLam
#audit_proof_M2 sqSqrtMaxLe
#audit_proof_M2 hZNonnegLiftSpec
#audit_proof_M2 hcardErr
#audit_proof_M2 lamZMod
#audit_proof_M2 explicitBounds_54
#audit_proof_M2 liftDistBound
#audit_proof_M2 eIdentityHE
#audit_proof_M2 explicitBounds_76
#audit_proof_M2 submoduleCondition_33
#audit_proof_M2 distCondition_2
#audit_proof_M2 distCondition_4
#audit_proof_M2 leRfl_16
#audit_proof_M2 hyHyPrimes
#audit_proof_M2 mCondition
#audit_proof_M2 submoduleCondition_39
#audit_proof_M2 dsimpLam
#audit_proof_M2 hunitFilterPrimes_2
#audit_proof_M2 hunitFilterPrimes
#audit_proof_M2 submoduleCondition_40
#audit_proof_M2 submoduleCondition_41
#audit_proof_M2 submoduleMCondition
#audit_proof_M2 submoduleMCondition_3
#audit_proof_M2 submoduleCondition_42
#audit_proof_M2 distLeMul_56
#audit_proof_M2 submoduleMCondition_2
#audit_proof_M2 explicitBounds_78
#audit_proof_M2 smulLeOfEq_2
