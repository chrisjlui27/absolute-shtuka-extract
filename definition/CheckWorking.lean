import WorkingDefinition
import Lean

/-! Axioms of the working-Definition theorems, and a field-by-field and clause-by-clause reading of
the closure of the threaded abc proof: which fields of the datum it consumes, and which modules
build the derivative clauses (4 to 6) inside the proof rather than assuming them. -/

#print axioms WorkingDefinition.abcInequality_of_workingDefinition
#print axioms WorkingDefinition.sernauAbc_of_workingDefinition
#print axioms WorkingDefinition.holds
#print axioms WorkingDefinition.submodular
#print axioms WorkingDefinition.clause3_seesNoMore
#print axioms WorkingDefinition.toLocalLogVolumeFamily_ofLocalLogVolumeFamily

open Lean Elab Command

def usedClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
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

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `current

elab "#working_check" : command => do
  let env ← getEnv
  let full := usedClosure env [``WorkingDefinition.abcInequality_of_workingDefinition]
  logInfo m!"closure: {full.size} constants"
  -- Existence theorems must be absent.
  for n in [``AdelicModel.nonempty, ``Gaussian.LocalLogVolumeFamily.nonempty,
      ``ShtukaThreaded.hasDefinition, ``WorkingDefinition.holds] do
    logInfo m!"contains {n}: {full.contains n}"
  -- Fields of the datum, as projections: which does the proof read downstream of the map?
  let core := usedClosure env [``ShtukaThreaded.abcInequality_of_definition]
  for n in [``ValuedModule.LogVolume.mul_mul_le, ``ValuedModule.LogVolume.add_le,
      ``ValuedModule.LogVolume.fromBlocks_eq, ``Gaussian.ConvexLogVolume.one,
      ``Gaussian.ConvexLogVolume.invariant, ``Gaussian.ConvexLogVolume.convexOn,
      ``Gaussian.GaussianLogVolume.homogeneous, ``Gaussian.GaussianLogVolume.pairLogVolume_zero_le,
      ``Gaussian.GaussianLogVolume.le_pairLogVolume_sub, ``Gaussian.LocalLogVolumeFamily.Δ,
      ``Gaussian.LocalLogVolumeFamily.hasOrderGE, ``Gaussian.LocalLogVolumeFamily.sum_loss_mem_Icc]
      do
    logInfo m!"field {n} read by the threaded abc proof: {core.contains n}"
  -- Clause 3 as a theorem inside the proof.
  for n in [`Discrete.Uniform.inner_info_le, `ModP.EntropyCone.centered_subset_closure,
      `ModP.DependsOnVar.inner_info_coneAdd_nonneg] do
    logInfo m!"contains {n} (in env: {env.contains n}): {core.contains n}"
  -- Modules that build the derivative clauses, and clause 8's Frobenius.
  for pre in [`New.ModP.Family, `New.ModP.CenteredPoint, `New.Lift.Pencil.CheapestLifts,
      `New.Lift, `New.ModP.SpectralMeasure.Orbit.Scalars,
      `New.WittVanishing.JetDuality.WittAction, `New.WittVanishing.JetElimination,
      `New.WittVanishing.DigitHeight, `ShtukaThreaded.WittVanishing] do
    let cs := core.toList.filter fun c => pre.isPrefixOf (moduleOf env c)
    logInfo m!"constants from {pre}: {cs.length}"
  let frob := core.toList.filter fun c => !(`Mathlib).isPrefixOf (moduleOf env c) &&
    (c.toString.splitOn "IsFrobenius").length > 1
  logInfo m!"constants named IsFrobenius: {frob.length} {frob.map fun c => (c, moduleOf env c)}"

#working_check
