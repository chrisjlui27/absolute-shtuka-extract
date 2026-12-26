import Theorems.Abc
import Common
open Lean Elab Command
elab "#who_uses_mk" : command => do
  let env ← getEnv
  let cutc := Ref.closureCut env [`Theorems.abc_explicit] [`AdelicModel.nonempty]
  for target in [`AdelicModel.mk, `GaussianModel.mk] do
    let users := cutc.toList.filter fun n => match env.find? n with
      | some ci => ci.getUsedConstantsAsSet.contains target
      | none => false
    logInfo m!"{target} used directly by {users.length}: {users.take 25}"
#who_uses_mk
