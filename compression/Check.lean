import Compression
import P.Framework.TensorValuations.DyadicCycleApproximation.DualNumber
open Lean Elab Command

/-- All constants reachable from `n` through types and values. -/
partial def closureOf (env : Environment) (n : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := [n]
  while !stack.isEmpty do
    let x := stack.head!
    stack := stack.tail!
    if seen.contains x then continue
    seen := seen.insert x
    if let some ci := env.find? x then
      for y in ci.type.getUsedConstants do stack := y :: stack
      if let some v := ci.value? (allowOpaque := true) then
        for y in v.getUsedConstants do stack := y :: stack
  return seen

elab "#closure_report " root:ident : command => do
  let env ← getEnv
  let c := closureOf env root.getId
  let pre := `ArithmeticProofFramework.DyadicCycleBound
  let probes := [pre ++ `PrimeCharPCondition_11.accAcc, pre ++ `cardLeRank_2, pre ++ `AbsProdMapDomainRingHomTheory.oneLeDet,
    pre ++ `midCells, pre ++ `dualNumber_3, pre ++ `compressionRelease, pre ++ `midCellsCompressed,
    `DualNumber3.not_halfIdentityCompressed, `DualNumber3.card_le_rank_mul_log,
    `DualNumber3.two_mul_card_le_rank_mul_log]
  let proj := c.toList.filter fun x => (`ArithmeticProofFramework).isPrefixOf x || (`Compression).isPrefixOf x ||
    (`DualNumber3).isPrefixOf x
  logInfo m!"closure of {root.getId}: {c.size} constants, {proj.length} outside Mathlib/core"
  for p in probes do
    logInfo m!"  {p}: {if env.contains p then (if c.contains p then "IN closure" else "not in closure") else "absent from environment"}"

#print axioms Compression.dualNumber_3
#print axioms Compression.compression
#print axioms ArithmeticProofFramework.DyadicCycleBound.compressionRelease
#print axioms ArithmeticProofFramework.DyadicCycleBound.dualNumber_3
#closure_report Compression.dualNumber_3
#closure_report Compression.compression
#check @Compression.dualNumber_3
#check @Compression.compression
