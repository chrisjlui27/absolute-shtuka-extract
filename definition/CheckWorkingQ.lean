import ShtukaThreadedQ.Working
import Lean

/-! The ℚ-only threaded proof: axioms, and its closure must not contain the existence theorems. -/

#print axioms ShtukaThreadedQ.abcInequality_of_definition_rat
#print axioms ShtukaThreadedQ.abcInequality_of_workingDefinition_rat
#print axioms ShtukaThreadedQ.sernauAbc_of_workingDefinition_rat

open Lean Elab Command

def usedClosureQ (env : Environment) (roots : List Name) : NameSet := Id.run do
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

elab "#rat_check" : command => do
  let env ← getEnv
  let full := usedClosureQ env [``ShtukaThreadedQ.abcInequality_of_workingDefinition_rat]
  logInfo m!"closure: {full.size} constants"
  for n in [``AdelicModel.nonempty, ``Gaussian.LocalLogVolumeFamily.nonempty,
      ``ShtukaDefinition.exists_gaussianLayer, ``WorkingDefinition.holds,
      ``DigitHeight.exists_heightScales, ``DigitHeight.exists_heightScales_of_definition,
      ``ShtukaThreadedQ.HasDefinitionAt.nonempty_adelicModel] do
    logInfo m!"contains {n}: {full.contains n}"

#rat_check
