import AbsoluteShtuka.WittDerivative
import AbsoluteShtuka.AbcFromShtuka

/-!
# Checks for `WittDerivative.lean`

* `#print axioms` for the headline theorems.
* `#shift_report`: for the release's pieces of the abc proof, whether their proof closure contains
  - the **shift identity** `finsuppIdentity_21` (`D_{(l,i)}^p = D_{(l,i+1)}`, the Definition's axiom),
  - the Witt-Taylor operator `D` at all,
  - any constant from the `TensorValuations` modules (the minimal Strassen-type valuation of track 45:
    `TensorValuation`, `Flat`, `LiouvilleFlatCertificate`, ...),
  - the geometry `ArithmeticGaussianGeometry`.
  It also lists the constants of the elimination package whose *own* value mentions `finsuppIdentity_21`
  (the direct users of the shift).
-/

open Lean Elab Command

#print axioms AbsoluteShtuka.WittDerivative.ShiftDerivation.elim_step
#print axioms AbsoluteShtuka.WittDerivative.ShiftDerivation.ofWitt
#print axioms AbsoluteShtuka.WittDerivative.jet_elim_fails
#print axioms AbsoluteShtuka.WittDerivative.WittTranslationBase.exists_base_ne_zero
#print axioms AbsoluteShtuka.WittDerivative.pushNot_of_base
#print axioms AbsoluteShtuka.WittDerivative.shift_does_not_choose_prime

/-- All constants reachable from the roots through types and values (as in `Check.lean`). -/
partial def AbsoluteShtuka.WittDerivative.closure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots.toList
  while !stack.isEmpty do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if seen.contains c then continue
      seen := seen.insert c
      if let some ci := env.find? c then
        for d in ci.type.getUsedConstants do stack := d :: stack
        if let some v := ci.value? (allowOpaque := true) then
          for d in v.getUsedConstants do stack := d :: stack
  return seen

elab "#shift_report" : command => do
  let env ← getEnv
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => `this
  let shift := `ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.FinsuppWeightTheory.finsuppIdentity_21
  let shiftAlt := (env.constants.toList.filter fun (c, _) =>
    c.componentsRev.head? == some `finsuppIdentity_21).map (·.1)
  logInfo m!"shift identity constants named finsuppIdentity_21: {shiftAlt}"
  let shiftName := shiftAlt.headD shift
  let Dname := `ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.D
  let roots : List (String × Name) := [
    ("elimination (elim, FactorialMvPolynomialCondition)", `Arithmetic.WittCoordinateVanishing.elim),
    ("vanishing transfer (arithmeticInProof_46, `span` input of the criterion)", `Arithmetic.WittCoordinateVanishing.arithmeticInProof_46),
    ("lifting input (primeConditionDepCoeff, `subfieldIff` input)", `primeConditionDepCoeff),
    ("prime selection from the geometry (arithmeticCondition_19_of)", `Arithmetic.AbcPolynomialMethod.arithmeticCondition_19_of),
    ("criterion budget (budget_of_geometry)", `Arithmetic.AbcPolynomialMethod.budget_of_geometry),
    ("abc from one geometry", `Arithmetic.AbcPolynomialMethod.abc_of_nonempty)]
  for (label, r0) in roots do
    -- resolve by last component if the full name is not found
    let r := if env.contains r0 then r0 else
      ((env.constants.toList.filter fun (c, _) => c.componentsRev.head? == r0.componentsRev.head? &&
        (modOf c).getRoot == `P).map (·.1)).headD r0
    if !env.contains r then
      logInfo m!"{label}: root {r0} NOT FOUND"
      continue
    let cl := AbsoluteShtuka.WittDerivative.closure env #[r]
    let tv := cl.toList.filter fun n => ((modOf n).toString.splitOn "TensorValuations").length > 1
    let agg := cl.toList.filter fun n => n.componentsRev.head? == some `ArithmeticGaussianGeometry
    logInfo m!"{label} [{r}]: closure {cl.size}; shift identity: {cl.contains shiftName}; Witt-Taylor D: {cl.contains Dname}; TensorValuations constants: {tv.length}; ArithmeticGaussianGeometry: {!agg.isEmpty}"
  -- direct users of the shift identity inside the abc closure
  let r := `Arithmetic.AbcPolynomialMethod.abc_of_nonempty
  if env.contains r then
    let cl := AbsoluteShtuka.WittDerivative.closure env #[r]
    let users := cl.toList.filter fun n => match env.find? n with
      | some ci => (ci.value? (allowOpaque := true)).any fun v => v.getUsedConstants.contains shiftName
      | none => false
    logInfo m!"direct users of the shift identity in the abc closure: {users}"

#shift_report
