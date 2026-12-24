import ShtukaDefinition
import Theorems.Abc
import Lean

/-! Axioms of the headline theorems, and the closure check: the abc proof of Sernau's tree reaches
the existence theorem of steps 1–3 only through `Gaussian.LocalLogVolumeFamily.nonempty`, so the
candidate Definition (a Schmidt datum with a Gaussian layer, over every number field) is all that it
takes from them. -/

#print axioms ShtukaDefinition.nonempty_adelicModel
#print axioms ShtukaDefinition.nonempty_adelicModel_of_localLogVolumeFamily
#print axioms ShtukaDefinition.exists_gaussianLayer
#print axioms ShtukaDefinition.SchmidtDatum.localLogVolumeFamilyEquiv
#print axioms ShtukaDefinition.not_gaussianLayer_of_profileBlind
#print axioms ShtukaDefinition.pairLogVolume_const
#print axioms ShtukaDefinition.Bridge.exp_le_tower
#print axioms ShtukaDefinition.Bridge.abcInequality_of_explicit
#print axioms ShtukaDefinition.Bridge.abc_of_abcInequality
#print axioms ShtukaDefinition.Bridge.abcInequality

open Lean Elab Command

/-- Constants used by `root`, transitively, not looking inside the constants of `stop`. -/
def usedClosure (env : Environment) (roots : List Name) (stop : NameSet) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut fuel := 10000000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if stop.contains n then continue
      if let some ci := env.find? n then
        for m in ci.getUsedConstantsAsSet.toList do
          unless seen.contains m do todo := m :: todo
  return seen

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `current

/-- Modules of steps 1–3 that hold the existence argument (seed, geodesic functional, ranks,
invariant mean over rank families, and the existence theorem itself). -/
def existenceModule (m : Name) : Bool :=
  [`New.Seed, `New.Model.Geodesic, `New.Model.Gaussian.Rank, `New.Model.Gaussian.ProductFormula,
    `New.Model.Gaussian.Main].any (·.isPrefixOf m)

elab "#closure_check" : command => do
  let env ← getEnv
  let roots := [``Theorems.abc, ``Theorems.abc_explicit, ``ShtukaDefinition.Bridge.abcInequality]
  let full := usedClosure env roots {}
  logInfo m!"abc closure: {full.size} constants; contains LocalLogVolumeFamily.nonempty: \
    {full.contains ``Gaussian.LocalLogVolumeFamily.nonempty}; contains AdelicModel.nonempty: \
    {full.contains ``AdelicModel.nonempty}"
  let fullEx := full.toList.filter (existenceModule <| moduleOf env ·)
  logInfo m!"constants from existence modules in the full closure: {fullEx.length}"
  let cut := usedClosure env roots (NameSet.empty.insert ``Gaussian.LocalLogVolumeFamily.nonempty)
  let cutEx := cut.toList.filter fun n =>
    existenceModule (moduleOf env n) && n != ``Gaussian.LocalLogVolumeFamily.nonempty
  logInfo m!"closure with LocalLogVolumeFamily.nonempty opaque: {cut.size} constants; from existence \
    modules besides it: {cutEx.length}"
  let mods := (cutEx.map (moduleOf env)).eraseDups
  logInfo m!"their modules: {mods}"
  logInfo m!"examples: {cutEx.take 40}"

#closure_check

/-- The constants of the abc closure that use `AdelicModel.nonempty` transitively: the declarations
a version of the proof with the Definition as a hypothesis would have to restate. -/
elab "#threading_check" : command => do
  let env ← getEnv
  let roots := [``ShtukaDefinition.Bridge.abcInequality]
  let full := usedClosure env roots {}
  let target := ``AdelicModel.nonempty
  -- memoised "uses target" over the closure
  let mut uses : Std.HashMap Name Bool := {}
  let mut order : Array Name := #[]
  -- iterative DFS post-order
  let mut stack : List (Name × Bool) := roots.map (·, false)
  let mut visited : NameSet := {}
  while !stack.isEmpty do
    match stack with
    | [] => break
    | (n, done) :: rest =>
      stack := rest
      if done then
        order := order.push n
      else if !visited.contains n then
        visited := visited.insert n
        stack := (n, true) :: stack
        if n != target then
          if let some ci := env.find? n then
            for m in ci.getUsedConstantsAsSet.toList do
              unless visited.contains m do stack := (m, false) :: stack
  for n in order do
    let mut u := n == target
    if !u then
      if let some ci := env.find? n then
        for m in ci.getUsedConstantsAsSet.toList do
          if uses.getD m false then u := true
    uses := uses.insert n u
  let path := full.toList.filter (uses.getD · false)
  let mods := (path.map (moduleOf env)).eraseDups
  logInfo m!"declarations in the abc closure that use AdelicModel.nonempty: {path.length} in {mods.length} modules"
  logInfo m!"modules: {mods}"
  logInfo m!"declarations: {path}"

#threading_check
