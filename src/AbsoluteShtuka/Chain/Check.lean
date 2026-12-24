import AbsoluteShtuka.Chain
import AbsoluteShtuka.Check

/-!
# Checks for the eleven-step chain

* axioms of the unconditional theorems;
* the release's own `dualNumber_3`, `dyadicCycleLowerBound`, `nonempty_binaryGaussianModel`, `maxIdentity_39` and
  parity lemmas are not in the proof of `AbsoluteShtuka.Chain.abc` (our step 8 replaces them);
* the existence-side constants that are in it.
-/

open Lean Elab Command

#print axioms AbsoluteShtuka.Chain.abc
#print axioms AbsoluteShtuka.Chain.abc_release
#print axioms AbsoluteShtuka.Chain.abc_every_eps
#print axioms AbsoluteShtuka.Chain.existence
#print axioms AbsoluteShtuka.Chain.lowerBound
#print axioms AbsoluteShtuka.Chain.step10_lowerBound_iff_flat

elab "#chain_report" : command => do
  let env ← getEnv
  let cl := AbsoluteShtuka.closureOf env #[`AbsoluteShtuka.Chain.abc]
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => `this
  let proj := cl.toList.filter fun n =>
    let r := (modOf n).getRoot
    r == `P || r == `Q || r == `Statements || r == `AbsoluteShtuka || r == `Compression || r == `DualNumber3
  logInfo m!"closure of AbsoluteShtuka.Chain.abc: {cl.size} constants, {proj.length} outside Mathlib/core"
  let mods := proj.foldl (fun (s : NameSet) n => s.insert (modOf n)) {}
  logInfo m!"modules touched: {mods.size}"
  for n in [`ArithmeticProofFramework.DyadicCycleBound.dualNumber_3,
            `ArithmeticProofFramework.DyadicCycleBound.dyadicCycleLowerBound,
            `ArithmeticProofFramework.DyadicCycleBound.PrimeCharPCondition_11.accAcc,
            `ArithmeticProofFramework.DyadicCycleBound.cardLeRank_2,
            `ArithmeticProofFramework.DyadicCycleBound.AbsProdMapDomainRingHomTheory.oneLeDet,
            `ArithmeticProofFramework.DyadicCycleBound.midCells,
            `Arithmetic.G.nonempty_binaryGaussianModel,
            `Arithmetic.AbcPolynomialMethod.maxIdentity_39,
            `Compression.dualNumber_3,
            `DualNumber3.two_mul_card_le_rank_mul_log,
            `ArithmeticProofFramework.ForAllDataTranscendentalCondition.permCondition,
            `ArithmeticProofFramework.DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate,
            `ArithmeticProofFramework.FlatRealization.nonempty_binaryGaussianModel_of_liouvilleFlat,
            `ArithmeticProofFramework.nonempty_arithmeticGaussianGeometry_of_binaryModel,
            `Arithmetic.AbcPolynomialMethod.budget_of_geometry] do
    let tag := if !(env.contains n) then "not in environment" else if cl.contains n then "IN proof" else "not in proof"
    logInfo m!"{n}: {tag}"
  for pat in ["DyadicCycleBound", "TensorValuations", "FlatPrimeFunctionals", "GaussianModels", "GaussianModelRealization"] do
    let ms := mods.toList.filter fun m => (m.toString.splitOn pat).length > 1
    logInfo m!"modules matching {pat} in the proof: {ms.length}"

#chain_report
