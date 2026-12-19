import AbsoluteShtuka.Check

/-!
# Second proof-closure report

Uses `AbsoluteShtuka.closureOf` and `#absent` from `AbsoluteShtuka.Check`. As there, names are
matched by their last component, and only constants from this project's modules (`P`, `Q`,
`Statements`, `AbsoluteShtuka`) count.

* `#proof_report2`: which of the radical / Mason / Frobenius / prime-selection mechanisms are in
  the proof of `AbsoluteShtuka.abc_of_shtuka`.
* `#star_extremal_in_dep_coeff`: whether the closure of `primeConditionDepCoeff` contains
  `IsStarExtremal` (track 39 says no).
* `#radical_mentions`: the project constants in the closure whose type mentions
  `naturalRadical`, `Nat.primeFactors` or `Nat.factorization`.
-/

open Lean Elab Command

namespace AbsoluteShtuka.Report

/-- The module a constant comes from; `this` for the current file. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `this

/-- Modules of this project (as in `#proof_report`). -/
def isProjectModule (m : Name) : Bool :=
  let r := m.getRoot
  r == `P || r == `Q || r == `Statements || r == `this || r == `AbsoluteShtuka

/-- Project constants in the proof closure of `AbsoluteShtuka.abc_of_shtuka`. -/
def projectClosure (env : Environment) : NameSet × List Name :=
  let cl := AbsoluteShtuka.closureOf env #[`AbsoluteShtuka.abc_of_shtuka]
  (cl, cl.toList.filter fun n => isProjectModule (moduleOf env n))

end AbsoluteShtuka.Report

/-- In-proof / NOT-in-proof for the radical, Mason (P¹), Frobenius and prime-selection mechanisms. -/
elab "#proof_report2" : command => do
  let env ← getEnv
  let (cl, proj) := AbsoluteShtuka.Report.projectClosure env
  logInfo m!"proof closure: {cl.size} constants, {proj.length} from this project"
  for key in [`vAddLeCard, `wronskianLeMul, `polynomialNeZero, `mulEqPow_11, `hULogBound, `relLeAdd,
      `filterPrimes_4, `filterLeMul_7, `zModMembership_8, `valuationConditionDvdFinrankBound,
      `group_prime_powers_with_radical_bound, `smallRadicalEncoding_of_primePowerGrouping,
      `primeFactorsBound, `IsStarExtremal, `arithmeticInProof_60] do
    let hits := proj.filter fun n => n.componentsRev.head? == key.componentsRev.head?
    logInfo m!"{key}: {if hits.isEmpty then m!"NOT in proof" else m!"in proof as {hits}"}"

/-- Does the closure of `primeConditionDepCoeff` contain `IsStarExtremal`? -/
elab "#star_extremal_in_dep_coeff" : command => do
  let env ← getEnv
  let target := Name.mkSimple "IsStarExtremal"
  let roots := env.constants.toList.filterMap fun (c, _) =>
    if c.componentsRev.head? == some (Name.mkSimple "primeConditionDepCoeff") then some c else none
  if roots.isEmpty then
    logInfo m!"primeConditionDepCoeff: absent"
    return
  let cl := AbsoluteShtuka.closureOf env roots.toArray
  let direct := cl.toList.filter fun n => n.componentsRev.head? == some target
  let inside := cl.toList.filter fun n => n.components.contains target
  logInfo m!"closure of {roots}: {cl.size} constants"
  logInfo m!"IsStarExtremal: {if direct.isEmpty then m!"NOT in closure" else m!"in closure as {direct}"}"
  logInfo m!"constants with an IsStarExtremal name component: {inside.length} {inside.take 20}"

/-- Project constants in the proof closure whose type mentions `naturalRadical` (either copy),
`Nat.primeFactors` or `Nat.factorization`. Names and count, capped at 60. -/
elab "#radical_mentions" : command => do
  let env ← getEnv
  let (_, proj) := AbsoluteShtuka.Report.projectClosure env
  let targets : List Name := [`AbcStatement.naturalRadical,
    `AbcInequalityRationals.AbcStatement.naturalRadical, `Nat.primeFactors, `Nat.factorization]
  let hits := proj.filter fun n =>
    match env.find? n with
    | some ci => ci.type.getUsedConstants.any fun d => targets.contains d
    | none => false
  logInfo m!"closure constants from this project whose type mentions naturalRadical / Nat.primeFactors / Nat.factorization: {hits.length}"
  logInfo m!"{hits.take 60}"

#proof_report2

#star_extremal_in_dep_coeff

#radical_mentions

#absent uniformPrimeVanishing_of_lifting_inputs
