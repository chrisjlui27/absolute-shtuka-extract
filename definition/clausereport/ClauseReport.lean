import Lean

/-!
# Clause report: which clauses of the working Definition a proof term reads

`#clause_report root` walks the constants used by `root` (types and values, transitively) and
reports, clause by clause, the markers of the Definition it reaches: the twelve fields of the datum
(clauses 1 and 2), the theorems and modules that build clauses 3 to 8 and the Frobenius axiom
inside the proof, the existence theorems (which must be absent), and Mathlib's Frobenius. Used by
`CheckRH.lean` (Riemann hypothesis) and `CheckRHAbc.lean` (abc, same markers).
-/

open Lean Elab Command

namespace ClauseReport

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

def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Exact names: the existence theorems and the twelve datum fields. -/
def exactMarkers : List (String × Name) :=
  [("existence", `AdelicModel.nonempty), ("existence", `Gaussian.LocalLogVolumeFamily.nonempty),
   ("existence", `ShtukaDefinition.exists_gaussianLayer), ("existence", `WorkingDefinition.holds),
   ("hypothesis", `ShtukaThreadedQ.HasDefinitionAt.nonempty_adelicModel),
   ("clause 1 field", `ValuedModule.LogVolume.mul_mul_le),
   ("clause 1 field", `ValuedModule.LogVolume.add_le),
   ("clause 1 field", `ValuedModule.LogVolume.fromBlocks_eq),
   ("clause 1 field", `Gaussian.ConvexLogVolume.one),
   ("clause 1 field", `Gaussian.ConvexLogVolume.convexOn),
   ("clause 1 field", `Gaussian.LocalLogVolumeFamily.Δ),
   ("clause 1 field", `Gaussian.LocalLogVolumeFamily.hasOrderGE),
   ("clause 1 field", `Gaussian.LocalLogVolumeFamily.sum_loss_mem_Icc),
   ("extra hyp Homogeneous", `Gaussian.GaussianLogVolume.homogeneous),
   ("clause 2 field", `Gaussian.ConvexLogVolume.invariant),
   ("extra hyp ChernoffTail", `Gaussian.GaussianLogVolume.pairLogVolume_zero_le),
   ("clause 2 field (LayerScale)", `Gaussian.GaussianLogVolume.le_pairLogVolume_sub),
   ("clause 3 theorem", `Discrete.Uniform.inner_info_le),
   ("clause 3 theorem", `ModP.EntropyCone.centered_subset_closure),
   ("clause 3 theorem", `ModP.DependsOnVar.inner_info_coneAdd_nonneg),
   ("clause 5+7 Witt action", `ModP.SpectralMeasure.exists_isTeichmullerAction),
   ("clause 5+7 Witt action", `WittVector.exists_ringHom_teichmuller)]

/-- Substrings of constant names (non-Mathlib constants only unless the tag says Mathlib). -/
def subMarkers : List (String × String) :=
  [("clause 6 residue law (8c)", "red_digitPoint"),
   ("clause 8a/8b Frobenius on sheets", "IsFrobenius"),
   ("clause 8 eventually Frobenius", "eventually_isFrobenius"),
   ("clause 8b swap (Stepanov)", "inner_red_coneAdd_le_swap"),
   ("clause 8a orbit invariance", "samePairing_polygon"),
   ("clause 8 local pairing law", "IsLocalPairing"),
   ("clause 8 disc pairing", "discPairing"),
   ("clause F power map", "RationalMap.pow"),
   ("clause F power map", "hasFibres_pow_char"),
   ("clause F power map", "map_pow_primeFieldPoint"),
   ("clause F power map", "leastSaturating_pow_smul"),
   ("field contains √-1", "HeightBoundParameters.I_sq"),
   ("Witt vanishing (abc's aux prime)", "WittVanishing"),
   ("auxiliary polynomial", "AuxiliaryPolynomial")]

def modulePrefixes : List Name :=
  [`New.Model.Gaussian, `New.Model.Adelic, `New.ModP.Family, `New.ModP.CenteredPoint,
   `New.Lift.Pencil.CheapestLifts, `New.Lift, `New.ModP.SpectralMeasure.Orbit.Scalars,
   `New.ModP.SpectralMeasure, `New.WittVanishing.JetDuality.WittAction,
   `New.WittVanishing.JetElimination, `New.WittVanishing.DigitHeight, `New.WittVanishing,
   `ShtukaThreadedQ.WittVanishing, `New.Zeta.FixedPrime, `New.Zeta.HeightUpperBound,
   `New.Zeta.HeightLowerBound, `New.Zeta, `New.Lift.DigitPoint.Frobenius, `Lib.LFunction]

elab "#clause_report " root:ident : command => do
  let env ← getEnv
  let rootName := root.getId
  let full := usedClosure env [rootName]
  logInfo m!"[{rootName}] closure: {full.size} constants"
  for (tag, n) in exactMarkers do
    logInfo m!"[{rootName}] {tag}: {n} (in env: {env.contains n}) reached: {full.contains n}"
  let own := full.toList.filter fun c => !(`Mathlib).isPrefixOf (moduleOf env c)
  for (tag, s) in subMarkers do
    let hits := own.filter fun c => hasSub c.toString s
    let shown := (hits.take 4).map fun c => (c, moduleOf env c)
    logInfo m!"[{rootName}] {tag}: \"{s}\" {hits.length} constants, e.g. {shown}"
  for pre in modulePrefixes do
    let cs := full.toList.filter fun c => pre.isPrefixOf (moduleOf env c)
    logInfo m!"[{rootName}] constants from {pre}: {cs.length}"
  -- Mathlib's Frobenius (Galois theory) reached by the proof.
  let mfrob := full.toList.filter fun c => (`Mathlib).isPrefixOf (moduleOf env c) &&
    (hasSub c.toString "Frob" || hasSub c.toString "frob")
  logInfo m!"[{rootName}] Mathlib Frobenius constants: {mfrob.length}, e.g. {(mfrob.take 12).map fun c => (c, moduleOf env c)}"

/-- Closure that does not enter the constants in `cuts` (they are kept as leaves). -/
def usedClosureCut (env : Environment) (roots cuts : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if cuts.contains n then continue
      if let some ci := env.find? n then
        for m in ci.getUsedConstantsAsSet.toList do
          unless seen.contains m do todo := m :: todo
  return seen

/-- Which fields of the model structures the proof reads *downstream of the model*: the closure is
cut at `cut` (the step datum ⇒ model), so the construction of the model is not counted. -/
elab "#model_fields_report " root:ident cut:ident : command => do
  let env ← getEnv
  let rootName := root.getId
  let full := usedClosureCut env [rootName] [cut.getId]
  logInfo m!"[{rootName}] closure cut at {cut.getId}: {full.size} constants"
  for st in [`AdelicModel, `GaussianModel, `GlobalLattices] do
    match getStructureInfo? env st with
    | none => logInfo m!"no structure {st}"
    | some info =>
      let fs := info.fieldNames.toList
      let read := fs.filter fun f => full.contains (st ++ f)
      let idle := fs.filter fun f => !full.contains (st ++ f)
      logInfo m!"[{rootName}] {st} fields read: {read}; not read: {idle}"
  -- the datum fields, downstream of the model (should be none: the datum is used only to build it)
  for (tag, n) in exactMarkers do
    if (tag.splitOn "field").length > 1 || (tag.splitOn "extra").length > 1 then
      logInfo m!"[{rootName}] downstream of model, {tag}: {n}: {full.contains n}"

end ClauseReport
