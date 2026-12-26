import LayerConstant
import Lean

/-! The layer-constant test: axioms, and the closure must not contain the existence theorems. -/

#print axioms LayerConstant.abc_explicit_of_workingDefinition
#print axioms LayerConstant.abc_of_workingDefinition
#print axioms LayerConstant.abc_of_gaussianLayerWith

open Lean Elab Command

def usedClosureLC (env : Environment) (roots : List Name) : NameSet := Id.run do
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

elab "#layer_check" : command => do
  let env ← getEnv
  let full := usedClosureLC env [``LayerConstant.abc_explicit_of_workingDefinition,
    ``LayerConstant.abc_of_workingDefinition, ``LayerConstant.abc_of_gaussianLayerWith]
  logInfo m!"closure: {full.size} constants"
  for n in [``AdelicModel.nonempty, ``AdelicModel.exists_tailExp_eq_zero,
      ``Gaussian.LocalLogVolumeFamily.nonempty, ``Gaussian.LocalLogVolumeFamily.exists_layerExp_eq_zero,
      ``DigitHeight.exists_heightScales, ``DigitHeight.exists_heightScales_of_definition,
      ``AdelicModel.exists_of_localLogVolumeFamily, ``Gaussian.GaussianLogVolume.layerExp] do
    logInfo m!"contains {n}: {full.contains n}"

#layer_check
