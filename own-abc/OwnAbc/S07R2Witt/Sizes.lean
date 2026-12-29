import OwnAbc.Audit
import P.AbcPolynomialMethod.GradedOperatorSlices.ExistsAtTop
import P.AbcPolynomialMethod.WittExtensionAxioms.NeZeroPowNeZero
import P.AbcPolynomialMethod.WittExtensionAxioms.FgSpanSingletonAdm
import P.ResidueGeometry.GroupActionModules.CeilAnti
import P.CellFunctionalCalculus.FrobeniusLimitApproximation.MvPolynomialIdentity
import P.Framework.PointHyperplaneModels.SL2Representations.DistCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegerStep
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC
import P.CellFunctionalCalculus.CellStabilisers.IsComplStep
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import P.ResidueGeometry.FibreBounds.RelIndexIdentity
import P.ResidueGeometry.GroupActionModules.GroupWithZeroEqZeroOrUnit
import P.ResidueGeometry.GroupActionModules.MonoidAlgebraMapDomainAdd
import P.ResidueGeometry.GroupActionModules.TorEraseNe
section FastAudit
open Lean Meta Elab Command
def isOwnOrRepo (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    OwnAbc.Audit.isRepoModule m || m.getRoot == `OwnAbc

partial def fastClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless isOwnOrRepo env n do continue
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
      -- a structure of hypotheses (our `Leaves…`) is its constructor's fields
      if let .inductInfo iv := ci then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return seen

def isCountedThm (env : Environment) (n : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? n | return false
  unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do return false
  let some (.thmInfo _) := env.find? n | return false
  if n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
    (match n with | .str _ s => s.startsWith "eq_" | _ => false) then return false
  return true

elab "#audit_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let some ci := env.find? c | throwError "unknown"
    let full := fastClosure env #[c]
    let voc := fastClosure env ci.type.getUsedConstants
    let mut thms : Array Name := #[]
    let mut projs : Nat := 0
    let mut raw : Nat := 0
    for n in full do
      unless isCountedThm env n do continue
      raw := raw + 1
      if voc.contains n then continue
      let pre := n.getPrefix
      if (getStructureInfo? env pre).isSome && ((getStructureInfo? env pre).get!.fieldNames.contains n.getString!.toName) then
        projs := projs + 1; continue
      thms := thms.push n
    let shown := if thms.size ≤ 40 then m!"{thms.qsort (·.toString < ·.toString) |>.toList}" else m!"(list omitted)"
    logInfo m!"AUDIT {c}: raw {raw}; proof-added {thms.size} (field projections {projs}): {shown}"

/-- Number of release theorems in the union of the closures of the given constants. -/
elab "#audit_union " lbl:str ids:ident* : command => do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for id in ids do
    roots := roots.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id)
  let full := fastClosure env roots
  let mut raw : Nat := 0
  for n in full do
    if isCountedThm env n then raw := raw + 1
  logInfo m!"UNION {lbl.getString} ({roots.size} constants): {raw} release theorems"
end FastAudit

section FindAudit
open Lean Meta Elab Command
/-- `#audit_named "s₁" "s₂" …`: audit every release theorem whose last name component is one of the given strings. -/
elab "#audit_named " ss:str* : command => do
  let env ← getEnv
  let mut hits : Array Name := #[]
  for (n, ci) in env.constants.toList do
    match n with
    | .str _ last =>
      if ss.any (·.getString == last) then
        if let .thmInfo _ := ci then
          if isCountedThm env n then hits := hits.push n
    | _ => pure ()
  for n in hits do
    let some ci := env.find? n | continue
    let full := fastClosure env #[n]
    let voc := fastClosure env ci.type.getUsedConstants
    let mut raw : Nat := 0
    let mut add : Nat := 0
    for m in full do
      unless isCountedThm env m do continue
      raw := raw + 1
      if voc.contains m then continue
      let pre := m.getPrefix
      if (getStructureInfo? env pre).isSome && ((getStructureInfo? env pre).get!.fieldNames.contains m.getString!.toName) then continue
      add := add + 1
    logInfo m!"SIZE {n} raw {raw} added {add}"
end FindAudit
section UnionAdded
open Lean Meta Elab Command
/-- `#audit_union_added "label" c₁ … cₙ`: release theorems in the union of the closures of the `cᵢ` that are not in the
union of the closures of their statements' constants (the joint "+proof" of a group of leaves). -/
elab "#audit_union_added " lbl:str ids:ident* : command => do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut voc : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    roots := roots.push c
    if let some ci := env.find? c then voc := voc ++ ci.type.getUsedConstants
  let full := fastClosure env roots
  let vc := fastClosure env voc
  let mut raw : Nat := 0
  let mut add : Nat := 0
  for n in full do
    unless isCountedThm env n do continue
    raw := raw + 1
    if vc.contains n then continue
    let pre := n.getPrefix
    if (getStructureInfo? env pre).isSome && ((getStructureInfo? env pre).get!.fieldNames.contains n.getString!.toName) then continue
    add := add + 1
  logInfo m!"UNIONADDED {lbl.getString} ({roots.size} constants): raw {raw}, joint +proof {add}"
end UnionAdded

/-! Third run: the joint "+proof" of groups of leaves (what the imported material adds beyond its own vocabulary). -/
#audit_union_added "Frobenius-limit facts used (mono, shift, Lipschitz, split fibre, dilation, degree)" ArithmeticProofFramework.ResidueGeometry.stepBoundInProof_9 ArithmeticProofFramework.ResidueGeometry.natAbsIdentity_7 ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.distBound_141 ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.subfieldOnePointEq ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.powEqSubfield ArithmeticProofFramework.ResidueGeometry.sumIdentity_12
#audit_union_added "Langer convergence tendstoAtTop_5 alone" ArithmeticProofFramework.ResidueGeometry.tendstoAtTop_5
#audit_union_added "FL facts + tendstoAtTop_5" ArithmeticProofFramework.ResidueGeometry.stepBoundInProof_9 ArithmeticProofFramework.ResidueGeometry.natAbsIdentity_7 ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.distBound_141 ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.subfieldOnePointEq ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.powEqSubfield ArithmeticProofFramework.ResidueGeometry.sumIdentity_12 ArithmeticProofFramework.ResidueGeometry.tendstoAtTop_5
#audit_union_added "Lucas/Hasse core" ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory.SubringGenEvalCanData.relLeLab ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory.SubringGenEvalCanData.labLeMul ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory.SubringGenEvalCanData.notInPrimeBound_2
#audit_union_added "part (a) explicit section powMemLab" ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.powMemLab
#audit_union_added "FL facts + Lucas core + powMemLab" ArithmeticProofFramework.ResidueGeometry.stepBoundInProof_9 ArithmeticProofFramework.ResidueGeometry.natAbsIdentity_7 ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.distBound_141 ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.subfieldOnePointEq ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.powEqSubfield ArithmeticProofFramework.ResidueGeometry.sumIdentity_12 ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory.SubringGenEvalCanData.relLeLab ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory.SubringGenEvalCanData.labLeMul ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory.SubringGenEvalCanData.notInPrimeBound_2 ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.powMemLab
#audit_union_added "node 9a (release)" ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.mvPolynomialIdentity_81
#audit_union_added "node 9 (release)" ArithmeticProofFramework.PrimePowerModules.subfieldTor
#audit_union_added "node 14 gamGt_2" ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.gamGt_2
#audit_union_added "atom calculus (addGt_32, gamGt_3/4, subfieldGtMvPolynomial, mvPolynomialGt_5)" ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.addGt_32 ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.gamGt_3 ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.gamGt_4 ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.subfieldGtMvPolynomial ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.mvPolynomialGt_5
#audit_union_added "node 14 + atom calculus" ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.addGt_32 ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.gamGt_3 ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.gamGt_4 ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.subfieldGtMvPolynomial ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.mvPolynomialGt_5 ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.gamGt_2
#audit_union_added "node 11 subringBGtSubmodule" ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.subringBGtSubmodule
#audit_union_added "node 10 submoduleTor" ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory.submoduleTor
#audit_union_added "node 12 subringConditionFinsupp_3" ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.subringConditionFinsupp_3
#audit_union_added "torus multiplicativity torInProof + powBoundGt" ArithmeticProofFramework.PrimePowerModules.torInProof ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.powBoundGt
#audit_union_added "node 15 (release)" ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.matrixSubmoduleSubfield
#audit_union_added "existsAtTop (release)" ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.CardSubMembershipCondition.existsAtTop
#audit_named "valuationBound_147" "valuationBound_13" "subringConditionFinsupp_3" "isCMConditionSubmodule_2" "aevalIffGt_2"
