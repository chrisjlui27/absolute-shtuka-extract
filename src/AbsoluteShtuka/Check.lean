import AbsoluteShtuka.Definition
import AbsoluteShtuka.AbcFromShtuka
import AbsoluteShtuka.Core

open Lean Elab Command

/-- abc from one shtuka (geometry); the proof lives entirely in this pruned tree. -/
theorem AbsoluteShtuka.abc_of_shtuka (h : Nonempty AbsoluteShtuka.Shtuka) : AbcStatement.AbcInequality :=
  Arithmetic.AbcPolynomialMethod.abc_of_nonempty h

#print axioms AbsoluteShtuka.abc_of_shtuka

/-- The existence chain is not merely unused: its declarations are absent from this environment. -/
elab "#absent " ns:ident* : command => do
  let env ← getEnv
  for n in ns do
    let present := env.constants.toList.any fun (c, _) => c.componentsRev.head? == some n.getId.componentsRev.head!
    logInfo m!"{n.getId}: {if present then "PRESENT" else "absent"}"

#absent nonempty_binaryGaussianModel nonempty_arithmeticGaussianGeometry_of_binaryModel maxIdentity_39 abcInequalityRationals

/-- The referee's seam, now a theorem. -/
theorem ShtukaCore.seam_proved : ShtukaCore.Seam := fun ⟨A⟩ =>
  ⟨_, Arithmetic.AbcPolynomialMethod.budget_of_geometry A⟩

#print axioms ShtukaCore.seam_proved

/-- All constants reachable from the roots through types and values. -/
partial def AbsoluteShtuka.closureOf (env : Environment) (roots : Array Name) : NameSet := Id.run do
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

/-- What the proof of abc-from-one-shtuka actually uses (tracks 39/40 questions). -/
elab "#proof_report" : command => do
  let env ← getEnv
  let cl := AbsoluteShtuka.closureOf env #[`AbsoluteShtuka.abc_of_shtuka]
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => `this
  let proj := cl.toList.filter fun n => let r := (modOf n).getRoot; r == `P || r == `Q || r == `Statements || r == `this || r == `AbsoluteShtuka
  logInfo m!"proof closure: {cl.size} constants, {proj.length} from this project"
  let mods := proj.foldl (fun (s : NameSet) n => s.insert (modOf n)) {}
  logInfo m!"project modules touched by the proof: {mods.size}"
  for key in [`zMod_43, `IsStarExtremal, `PrimeDigitModel, `LiftingModel, `frobeniusLimit, `frobeniusLimitFp, `DepCardCondition, `primeConditionDepCoeff, `nonempty_binaryGaussianModel, `nonempty_arithmeticGaussianGeometry_of_binaryModel] do
    let hits := proj.filter fun n => n.componentsRev.head? == key.componentsRev.head?
    logInfo m!"{key}: {if hits.isEmpty then m!"NOT in proof" else m!"in proof as {hits}"}"
  for pat in ["Ultralimits.DataAt", "DyadicCycleBound", "TensorValuations", "FlatPrimeFunctionals", "GaussianGeometryExistence", "CAT0Ultralimits"] do
    let ms := mods.toList.filter fun m => (m.toString.splitOn pat).length > 1
    logInfo m!"modules matching {pat} used by the proof: {ms.length} {ms.take 8}"

#proof_report
