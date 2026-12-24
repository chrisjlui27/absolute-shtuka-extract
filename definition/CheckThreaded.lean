import ShtukaThreaded
import Lean

/-! Axioms of the threaded theorem, and its closure: it must not contain the existence theorems
`AdelicModel.nonempty`, `LocalLogVolumeFamily.nonempty` or `ShtukaThreaded.hasDefinition`. -/

#print axioms ShtukaThreaded.abcInequality_of_definition
#print axioms ShtukaThreaded.sernauAbc_of_definition
#print axioms ShtukaThreaded.hasDefinition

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

def existenceModule (m : Name) : Bool :=
  [`New.Seed, `New.Model.Geodesic, `New.Model.Gaussian.Rank, `New.Model.Gaussian.ProductFormula,
    `New.Model.Gaussian.Main, `New.Model.Adelic.Main].any (·.isPrefixOf m)

elab "#threaded_check" : command => do
  let env ← getEnv
  let full := usedClosure env [``ShtukaThreaded.abcInequality_of_definition]
  logInfo m!"closure: {full.size} constants"
  for n in [``AdelicModel.nonempty, ``Gaussian.LocalLogVolumeFamily.nonempty,
      ``ShtukaThreaded.hasDefinition, ``ShtukaDefinition.exists_gaussianLayer,
      ``ShtukaDefinition.nonempty_adelicModel, ``DigitHeight.exists_heightScales,
      ``DigitHeight.exists_heightScales_of_definition] do
    logInfo m!"contains {n}: {full.contains n}"
  let ex := full.toList.filter (existenceModule <| moduleOf env ·)
  logInfo m!"constants from existence modules (steps 1–3 and Adelic.Main): {ex.length}"
  logInfo m!"their modules: {(ex.map (moduleOf env)).eraseDups}"
  logInfo m!"examples: {ex.take 40}"

#threaded_check
