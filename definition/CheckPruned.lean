import PrunedDefinition
import Lean

/-! The pruned Definition: axioms, and the closure of `PrunedDefinition.abc`.
* existence theorems absent (the Definition is the only input);
* clause 3 and clause F (the Frobenius–affine law) appear as theorems; for each clause-F lemma we
  report whether its *statement* mentions the datum (`LocalLogVolumeFamily`, `AdelicModel`,
  `GaussianModel`) — if not, it is a fact about `ℙ¹` in characteristic `ℓ` that holds with no input;
* counted-prime Frobenius (`IsFrobenius`, the Stepanov swap) absent: clause 8 is RH-only. -/

#print axioms PrunedDefinition.abc
#print axioms PrunedDefinition.sernauAbc
#print axioms PrunedDefinition.toFamily_ofFamily
#print axioms PrunedDefinition.normalize_layerConstant
#print axioms PrunedDefinition.ofFamily_toFamily_normalize
#print axioms PrunedDefinition.nonempty

open Lean Elab Command

def prunedClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for m in ci.getUsedConstantsAsSet.toList do
          unless seen.contains m do todo := m :: todo
  return seen

def datumNames : List Name :=
  [`Gaussian.LocalLogVolumeFamily, `AdelicModel, `GaussianModel, `WorkingDefinition,
   `ShtukaDefinition.SchmidtDatum]

elab "#pruned_check" : command => do
  let env ← getEnv
  let full := prunedClosure env [``PrunedDefinition.abc]
  logInfo m!"closure of PrunedDefinition.abc: {full.size} constants"
  for n in [`AdelicModel.nonempty, `Gaussian.LocalLogVolumeFamily.nonempty,
      `PrunedDefinition.nonempty, `WorkingDefinition.holds] do
    logInfo m!"existence {n} (in env: {env.contains n}) in closure: {full.contains n}"
  logInfo m!"--- clause 3"
  for n in [`Discrete.Uniform.inner_info_le, `ModP.EntropyCone.centered_subset_closure,
      `ModP.DependsOnVar.inner_info_coneAdd_nonneg] do
    logInfo m!"{n} (in env: {env.contains n}) in closure: {full.contains n}"
  logInfo m!"--- clause F (Frobenius–affine law); statement mentions the datum?"
  for n in [`ParabolicBundle.RationalMap.pow, `ParabolicBundle.RationalMap.hasFibres_pow_char,
      `ParabolicBundle.RationalMap.le_multiplicity_pow_char, `OnePoint.map_pow_primeFieldPoint,
      `ParabolicBundle.mul_localParabolicDegree_le_pullback,
      `ParabolicBundle.LimitBundleFiltration.HasFiniteDegree.sum_sub_le_parabolicDegree_pullback,
      `ParabolicBundle.fibre_hnFiltration_pullback,
      `ModP.CenteredFamily.leastSaturating_pow_smul, `ModP.CenteredFamily.pencilFibre_smul_leAlong,
      `ModP.Indicator.keepArc_inf_keepArc_le, `ModP.SpectralMeasure.hasOrbit_line,
      `ModP.SpectralMeasure.reflection_mem_hom, `ModP.SpectralMeasure.pow_eq_zero_of_add_eq_one,
      `WittVector.exists_ringHom_teichmuller, `ModP.SpectralMeasure.exists_isTeichmullerAction,
      `FiltrationCone.IsPeriodSum.red_digitPoint, `ModP.exists_spectralMeasure] do
    match env.find? n with
    | none => logInfo m!"{n}: NOT IN ENV"
    | some ci =>
      let tyConsts := ci.type.getUsedConstants
      let mentions := datumNames.filter fun d => tyConsts.any fun c => d.isPrefixOf c
      logInfo m!"{n}: in closure {full.contains n}; statement mentions datum: {mentions}"
  logInfo m!"--- clause 8 (counted-prime Frobenius), expected absent"
  for n in [`FiltrationCone.SplittingHoms.IsFrobenius,
      `FiltrationCone.SplittingHoms.IsFrobenius.inner_red_coneAdd_le_swap,
      `FiltrationCone.SplittingHoms.IsFrobenius.samePairing_polygon,
      `FiltrationCone.eventually_isFrobenius,
      `ParabolicBundle.LimitBundleFiltration.HasFiniteDegree.mul_parabolicDegree_le_pullback_pow] do
    logInfo m!"{n} (in env: {env.contains n}) in closure: {full.contains n}"

#pruned_check
