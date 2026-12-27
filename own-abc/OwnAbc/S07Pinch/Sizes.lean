import OwnAbc.Audit
import P.AbcPolynomialMethod.GradedOperatorSlices.PrimeConditionDepCoeff

/-! Refined audit (ours, this folder only): the release theorems that the **proof** of `c` adds, i.e. those in the
closure of `c` that are neither in the closure of the constants of its statement (its vocabulary: release definitions
and instances carry proofs of their own) nor projections of Prop-valued structure fields (field access on a
hypothesis). `raw` is the count of `#audit_ours`. -/
section RefinedAudit
open Lean Meta Elab Command
partial def closureFrom (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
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
  return seen
elab "#audit_proof " id:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some ci := env.find? c | throwError "unknown"
  let full := closureFrom env #[c]
  let voc := closureFrom env ci.type.getUsedConstants
  let mut thms : Array Name := #[]
  let mut projs : Nat := 0
  let mut raw : Nat := 0
  for n in full do
    let some idx := env.getModuleIdxFor? n | continue
    unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do continue
    let some (.thmInfo _) := env.find? n | continue
    if n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
      (match n with | .str _ s => s.startsWith "eq_" | _ => false) then continue
    raw := raw + 1
    if voc.contains n then continue
    let pre := n.getPrefix
    if (getStructureInfo? env pre).isSome && ((getStructureInfo? env pre).get!.fieldNames.contains n.getString!.toName) then
      projs := projs + 1; continue
    thms := thms.push n
  let shown := if thms.size ≤ 60 then m!"{thms.qsort (·.toString < ·.toString) |>.toList}" else m!"(list omitted)"
  logInfo m!"{c}: raw repository theorems {raw}; proof-added release theorems {thms.size} (field projections {projs}): {shown}"
end RefinedAudit

section Union
open Lean Elab Command
/-- Number of release theorems in the union of the closures of the given constants. -/
elab "#audit_union " ids:ident* : command => do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for id in ids do
    roots := roots.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id)
  let full := closureFrom env roots
  let mut raw : Nat := 0
  for n in full do
    let some idx := env.getModuleIdxFor? n | continue
    unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do continue
    let some (.thmInfo _) := env.find? n | continue
    if n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
      (match n with | .str _ s => s.startsWith "eq_" | _ => false) then continue
    raw := raw + 1
  logInfo m!"union of {roots.size} constants: {raw} repository theorems"
end Union

-- all 24 inputs (= the release's pinch closure)
#audit_union Arithmetic.AbcPolynomialMethod.prodIdentityStep_2 Arithmetic.AbcPolynomialMethod.primeCondition_11 Arithmetic.AbcPolynomialMethod.measurableSetSubring_7 Arithmetic.AbcPolynomialMethod.traceFilterUpwards Arithmetic.AbcPolynomialMethod.depLiftIdentity Arithmetic.AbcPolynomialMethod.depMvPolynomial_4 Arithmetic.AbcPolynomialMethod.depCoeff_3 Arithmetic.AbcPolynomialMethod.subRel_2 Arithmetic.AbcPolynomialMethod.arithmeticInProof_251 Arithmetic.AbcPolynomialMethod.toNNRealHVdef Arithmetic.AbcPolynomialMethod.scaleDep_2 Arithmetic.AbcPolynomialMethod.scaleDep Arithmetic.AbcPolynomialMethod.shiftLen Arithmetic.AbcPolynomialMethod.lenSignIdentity Arithmetic.AbcPolynomialMethod.scaleLen Arithmetic.AbcPolynomialMethod.boxBlock Arithmetic.AbcPolynomialMethod.scaleSignIdentity Arithmetic.AbcPolynomialMethod.depConstantTuple Arithmetic.AbcPolynomialMethod.depSqrtLog Arithmetic.AbcPolynomialMethod.depLinearMap_2 Arithmetic.AbcPolynomialMethod.hdistLog Arithmetic.AbcPolynomialMethod.scaleLen_2 Arithmetic.AbcPolynomialMethod.depUniv_5 Arithmetic.AbcPolynomialMethod.hzeroDepDepHcont
-- after this pass: the 19 remaining inputs plus the leaves of glue, upper, lower, Π, local inverse
#audit_union Arithmetic.AbcPolynomialMethod.prodIdentityStep_2 Arithmetic.AbcPolynomialMethod.primeCondition_11 Arithmetic.AbcPolynomialMethod.measurableSetSubring_7 Arithmetic.AbcPolynomialMethod.traceFilterUpwards Arithmetic.AbcPolynomialMethod.depLiftIdentity Arithmetic.AbcPolynomialMethod.depMvPolynomial_4 Arithmetic.AbcPolynomialMethod.depCoeff_3 Arithmetic.AbcPolynomialMethod.subRel_2 Arithmetic.AbcPolynomialMethod.arithmeticInProof_251 Arithmetic.AbcPolynomialMethod.toNNRealHVdef Arithmetic.AbcPolynomialMethod.scaleDep_2 Arithmetic.AbcPolynomialMethod.scaleDep Arithmetic.AbcPolynomialMethod.shiftLen Arithmetic.AbcPolynomialMethod.lenSignIdentity Arithmetic.AbcPolynomialMethod.scaleLen Arithmetic.AbcPolynomialMethod.boxBlock Arithmetic.AbcPolynomialMethod.scaleSignIdentity Arithmetic.AbcPolynomialMethod.depConstantTuple Arithmetic.AbcPolynomialMethod.depSqrtLog ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.CardSubMembershipCondition.existsAtTop Arithmetic.G.AtomsMeasurableSetBiInterTheory.depIdentity_7 Arithmetic.G.AtomsMeasurableSetBiInterTheory.valAlgebraMap Arithmetic.G.AtomsMeasurableSetBiInterTheory.zModZMOD ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.evalIdentity_5 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.wittVectorIdentity_5 Arithmetic.G.AtomsMeasurableSetBiInterTheory.depIdentity_15 ArithmeticProofFramework.RealValuedLattice.relNonneg ArithmeticProofFramework.RealValuedLattice.relBound_2 ArithmeticProofFramework.RealValuedLattice.relBound_14 ArithmeticProofFramework.RealValuedLattice.relBound_3 ArithmeticProofFramework.FiniteMassSubmoduleSystem.subIdentity_6 ArithmeticProofFramework.FiniteMassSubmoduleSystem.strictMono_rank ArithmeticProofFramework.FiniteMassSubmoduleSystem.subCardEq ArithmeticProofFramework.SubmoduleSystem.Sub.galoisConnectionSub ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.sBoundSubLe ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.sBound_3 ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.unionEqAdd ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.univEqOne_2 ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.inlIdentitySumEqSingleEq ArithmeticProofFramework.SubmoduleSystem.Sub.mulIdentity_15 ArithmeticProofFramework.SubmoduleSystem.Sub.monotoneLLe ArithmeticProofFramework.SubmoduleSystem.Sub.botIdentity ArithmeticProofFramework.SubmoduleSystem.Sub.addBound_11 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.instFiniteSubtypeIdealMvPowerSeriesMemSubmoduleSubmoduleDep_5 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depMembership_16 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.trdegIdentity_2 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depEqAlgHom
-- the Witt action alone
#audit_union ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.CardSubMembershipCondition.existsAtTop
-- the remaining inputs without the Witt action
#audit_union Arithmetic.AbcPolynomialMethod.prodIdentityStep_2 Arithmetic.AbcPolynomialMethod.primeCondition_11 Arithmetic.AbcPolynomialMethod.measurableSetSubring_7 Arithmetic.AbcPolynomialMethod.traceFilterUpwards Arithmetic.AbcPolynomialMethod.depLiftIdentity Arithmetic.AbcPolynomialMethod.depMvPolynomial_4 Arithmetic.AbcPolynomialMethod.depCoeff_3 Arithmetic.AbcPolynomialMethod.subRel_2 Arithmetic.AbcPolynomialMethod.arithmeticInProof_251 Arithmetic.AbcPolynomialMethod.toNNRealHVdef Arithmetic.AbcPolynomialMethod.scaleDep_2 Arithmetic.AbcPolynomialMethod.scaleDep Arithmetic.AbcPolynomialMethod.shiftLen Arithmetic.AbcPolynomialMethod.lenSignIdentity Arithmetic.AbcPolynomialMethod.scaleLen Arithmetic.AbcPolynomialMethod.boxBlock Arithmetic.AbcPolynomialMethod.scaleSignIdentity Arithmetic.AbcPolynomialMethod.depConstantTuple Arithmetic.AbcPolynomialMethod.depSqrtLog Arithmetic.G.AtomsMeasurableSetBiInterTheory.depIdentity_7 Arithmetic.G.AtomsMeasurableSetBiInterTheory.valAlgebraMap Arithmetic.G.AtomsMeasurableSetBiInterTheory.zModZMOD ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.evalIdentity_5 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.wittVectorIdentity_5 Arithmetic.G.AtomsMeasurableSetBiInterTheory.depIdentity_15 ArithmeticProofFramework.RealValuedLattice.relNonneg ArithmeticProofFramework.RealValuedLattice.relBound_2 ArithmeticProofFramework.RealValuedLattice.relBound_14 ArithmeticProofFramework.RealValuedLattice.relBound_3 ArithmeticProofFramework.FiniteMassSubmoduleSystem.subIdentity_6 ArithmeticProofFramework.FiniteMassSubmoduleSystem.strictMono_rank ArithmeticProofFramework.FiniteMassSubmoduleSystem.subCardEq ArithmeticProofFramework.SubmoduleSystem.Sub.galoisConnectionSub ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.sBoundSubLe ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.sBound_3 ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.unionEqAdd ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.univEqOne_2 ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.inlIdentitySumEqSingleEq ArithmeticProofFramework.SubmoduleSystem.Sub.mulIdentity_15 ArithmeticProofFramework.SubmoduleSystem.Sub.monotoneLLe ArithmeticProofFramework.SubmoduleSystem.Sub.botIdentity ArithmeticProofFramework.SubmoduleSystem.Sub.addBound_11 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.instFiniteSubtypeIdealMvPowerSeriesMemSubmoduleSubmoduleDep_5 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depMembership_16 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.trdegIdentity_2 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depEqAlgHom
-- the 19 remaining inputs alone
#audit_union Arithmetic.AbcPolynomialMethod.prodIdentityStep_2 Arithmetic.AbcPolynomialMethod.primeCondition_11 Arithmetic.AbcPolynomialMethod.measurableSetSubring_7 Arithmetic.AbcPolynomialMethod.traceFilterUpwards Arithmetic.AbcPolynomialMethod.depLiftIdentity Arithmetic.AbcPolynomialMethod.depMvPolynomial_4 Arithmetic.AbcPolynomialMethod.depCoeff_3 Arithmetic.AbcPolynomialMethod.subRel_2 Arithmetic.AbcPolynomialMethod.arithmeticInProof_251 Arithmetic.AbcPolynomialMethod.toNNRealHVdef Arithmetic.AbcPolynomialMethod.scaleDep_2 Arithmetic.AbcPolynomialMethod.scaleDep Arithmetic.AbcPolynomialMethod.shiftLen Arithmetic.AbcPolynomialMethod.lenSignIdentity Arithmetic.AbcPolynomialMethod.scaleLen Arithmetic.AbcPolynomialMethod.boxBlock Arithmetic.AbcPolynomialMethod.scaleSignIdentity Arithmetic.AbcPolynomialMethod.depConstantTuple Arithmetic.AbcPolynomialMethod.depSqrtLog
-- the small leaves of this pass (everything except the 19 inputs and the Witt action)
#audit_union Arithmetic.G.AtomsMeasurableSetBiInterTheory.depIdentity_7 Arithmetic.G.AtomsMeasurableSetBiInterTheory.valAlgebraMap Arithmetic.G.AtomsMeasurableSetBiInterTheory.zModZMOD ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.evalIdentity_5 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.wittVectorIdentity_5 Arithmetic.G.AtomsMeasurableSetBiInterTheory.depIdentity_15 ArithmeticProofFramework.RealValuedLattice.relNonneg ArithmeticProofFramework.RealValuedLattice.relBound_2 ArithmeticProofFramework.RealValuedLattice.relBound_14 ArithmeticProofFramework.RealValuedLattice.relBound_3 ArithmeticProofFramework.FiniteMassSubmoduleSystem.subIdentity_6 ArithmeticProofFramework.FiniteMassSubmoduleSystem.strictMono_rank ArithmeticProofFramework.FiniteMassSubmoduleSystem.subCardEq ArithmeticProofFramework.SubmoduleSystem.Sub.galoisConnectionSub ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.sBoundSubLe ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.sBound_3 ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.unionEqAdd ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.univEqOne_2 ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.inlIdentitySumEqSingleEq ArithmeticProofFramework.SubmoduleSystem.Sub.mulIdentity_15 ArithmeticProofFramework.SubmoduleSystem.Sub.monotoneLLe ArithmeticProofFramework.SubmoduleSystem.Sub.botIdentity ArithmeticProofFramework.SubmoduleSystem.Sub.addBound_11 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.instFiniteSubtypeIdealMvPowerSeriesMemSubmoduleSubmoduleDep_5 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depMembership_16 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.trdegIdentity_2 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depEqAlgHom
#audit_proof ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.subringBGtSubmodule
