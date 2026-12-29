import OwnAbc.Audit
import P.AbcPolynomialMethod.TowerConstants.ArithmeticPrimeCondition

/-! Measurement only: sizes (release theorems beyond the statement's vocabulary) of the pieces of
`filterVarArithmetic` below the round-1 leaves. No theorems. -/

/-! ## Audit (same definitions as `OwnAbc/S07Degree`; `#audit_proof` = repository theorems beyond the statement's
vocabulary) -/

open Lean Meta Elab Command in
def OwnAbc.S07R2Select.Measure.repoThms (env : Environment) (c : Name) : NameSet := Id.run do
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
def OwnAbc.S07R2Select.Measure.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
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
elab "#audit_proof_M " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R2Select.Measure.repoThms env c
    let sb := OwnAbc.S07R2Select.Measure.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 25}"

-- q
#audit_proof_M ExplicitBounds.PrimeLevels.LevelLevelData.BaseAlgebraMapCondition.existsDepFinrankBound
#audit_proof_M ExplicitBounds.PrimeLevels.LevelLevelData.BaseAlgebraMapCondition.depInProof_89
#audit_proof_M ExplicitBounds.PrimeLevels.LevelLevelData.BaseAlgebraMapCondition.valuationConditionDvdFinrankBound
#audit_proof_M ExplicitBounds.PrimeLevels.ValuationCondition_4.relativeInequalityAtGtInl
#audit_proof_M ExplicitBounds.PrimeLevels.oneLePow_4
#audit_proof_M ExplicitBounds.PrimeLevels.depEqAdd
#audit_proof_M ExplicitBounds.PrimeLevels.ValuationCondition_4.levelLevelCondition
#audit_proof_M ExplicitBounds.PrimeLevels.ValuationCondition_4.fieldIdentity_11
#audit_proof_M ExplicitBounds.PrimeLevels.ValuationCondition_4.fieldIdentityDep
#audit_proof_M ExplicitBounds.PrimeLevels.ValuationCondition_4.fieldIdentityGt
#audit_proof_M ExplicitBounds.PrimeLevels.ValuationCondition_4.fieldIdentity_15
#audit_proof_M ExplicitBounds.PrimeLevels.ValuationCondition_4.logLeLogFinrank
#audit_proof_M ExplicitBounds.PrimeLevels.depBound_10
#audit_proof_M ExplicitBounds.PrimeLevels.cardBound_13
#audit_proof_M ExplicitBounds.PrimeLevels.LevelLevelData.levelConditionIff_2
#audit_proof_M ExplicitBounds.PrimeLevels.LevelLevelData.LevelCondition.distLevel
#audit_proof_M ExplicitBounds.PrimeLevels.LevelLevelData.LevelCondition.succBoxMem
#audit_proof_M ExplicitBounds.PrimeLevels.LevelLevelData.LevelCondition.smul
#audit_proof_M ExplicitBounds.PrimeLevels.LevelLevelData.LevelCondition.valEMembership
#audit_proof_M ExplicitBounds.PrimeLevels.LevelLevelData.LevelCondition.mono
#audit_proof_M ExplicitBounds.PrimeLevels.levelFieldIdentity
-- assembly
#audit_proof_M Arithmetic.AbcPolynomialMethod.filterVarArithmetic
#audit_proof_M Arithmetic.AbcPolynomialMethod.filterVarArithmetic_2
#audit_proof_M ExplicitBounds.PrimeLevels.depEqMul
#audit_proof_M ExplicitBounds.PrimeLevels.aevalDistinctEqSmall
#audit_proof_M ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.idealBoundLevel
#audit_proof_M ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.IterateClass.submoduleEqAevalDistinct
#audit_proof_M ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.IterateClass.logLeLevel
#audit_proof_M ExplicitBounds.PrimeLevels.logLeLevel
-- bundles
#audit_proof_M ExplicitBounds.maxConditionCardCondition
#audit_proof_M ExplicitBounds.absLeZpowLeZpowRight
#audit_proof_M ExplicitBounds.zeroLtOneTransLe_2
#audit_proof_M ExplicitBounds.maxCondition_10
#audit_proof_M ExplicitBounds.absPowMulComm_2
#audit_proof_M ExplicitBounds.outZeroLtOne
#audit_proof_M ExplicitBounds.zpowNatCastAbsCast
#audit_proof_M ExplicitBounds.cardCondition_34
#audit_proof_M ExplicitBounds.hzErrPartsDep
#audit_proof_M ExplicitBounds.castNonneg_3
#audit_proof_M ExplicitBounds.submoduleConditionLocMeasure
#audit_proof_M ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes
#audit_proof_M ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass
#audit_proof_M ExplicitBounds.DependsOnRenamingTheory.submoduleCondition_9
