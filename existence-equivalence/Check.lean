import P.Framework.TensorValuations.ExistenceEquivalence
import P.Framework.TensorValuations.CroftonNoGo
open Lean Meta Elab Command

partial def closureOf (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := [root]
  while !stack.isEmpty do
    let n := stack.head!; stack := stack.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet do
        unless seen.contains m do stack := m :: stack
  return seen

elab "#closure_report " root:ident : command => do
  let env ← getEnv
  let c := closureOf env root.getId
  let watch := [`ArithmeticProofFramework.DyadicCycleBound.dyadicCycleLowerBound,
    `ArithmeticProofFramework.DyadicCycleBound.dualNumber_3,
    `ArithmeticProofFramework.DyadicCycleLowerBound.maxConditionMemUniv,
    `ArithmeticProofFramework.ForAllDataTranscendentalCondition.notPosHdiam,
    `ArithmeticProofFramework.MaxCondition_2.finsuppEqAdd,
    `ArithmeticProofFramework.FlatCondition_2.flatCondition]
  logInfo m!"{root.getId}: closure size {c.size}"
  for w in watch do
    logInfo m!"  {w}: {if env.contains w then (if c.contains w then "IN closure" else "not in closure") else "absent from environment"}"

#print axioms ArithmeticProofFramework.dyadicCycleLowerBound_tfae
#print axioms ArithmeticProofFramework.dyadicCycleLowerBound_iff_exists_flat
#print axioms ArithmeticProofFramework.nonempty_liouvilleFlatCertificate_of_exists_flat
#print axioms ArithmeticProofFramework.TensorValuation.val_pairTensor_add_le
#print axioms ArithmeticProofFramework.Flat.val_pairTensor_add_lt_crofton
#closure_report ArithmeticProofFramework.dyadicCycleLowerBound_tfae
#closure_report ArithmeticProofFramework.dyadicCycleLowerBound_iff_exists_flat
#closure_report ArithmeticProofFramework.Flat.val_pairTensor_add_lt_crofton
-- #check @ArithmeticProofFramework.dyadicCycleLowerBound_tfae
-- #check @ArithmeticProofFramework.dyadicCycleLowerBound_iff_exists_flat
-- #check @ArithmeticProofFramework.Flat.val_pairTensor_add_lt_crofton
-- the release theorem itself, for comparison (needs its module imported)
