import Lean
open Lean Elab Command

namespace Ref

def closureCut (env : Environment) (roots : List Name) (cut : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if cut.contains n then continue
      if let some ci := env.find? n then
        for m in ci.getUsedConstantsAsSet.toList do
          unless seen.contains m do todo := m :: todo
  return seen

def fieldsOf (env : Environment) (st : Name) : List Name :=
  match getStructureInfo? env st with
  | none => []
  | some info => info.fieldNames.toList

/-- report for one root -/
def report (root : Name) (cut : List Name) (consumers : List String) : CommandElabM Unit := do
  let env ← getEnv
  let some ci := env.find? root | logInfo m!"MISSING ROOT {root}"
  logInfo m!"=== {root} : {ci.type}"
  let full := closureCut env [root] []
  logInfo m!"full closure: {full.size}"
  for n in [`AdelicModel.nonempty, `Gaussian.LocalLogVolumeFamily.nonempty, `PrunedDefinition.nonempty,
      `WorkingDefinition.holds, `ShtukaDefinition.exists_gaussianLayer, `sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler] do
    logInfo m!"  {n}: in env {env.contains n}, in closure {full.contains n}"
  -- any theorem in the closure concluding Nonempty/Exists of a model structure, with no model hypothesis
  let mut exist : Array Name := #[]
  for n in full.toList do
    if let some c := env.find? n then
      if c matches .thmInfo _ then
        let ty := c.type
        let concl := ty.getForallBody
        let head := concl.getAppFn
        if head.isConstOf ``Nonempty || head.isConstOf ``Exists then
          let cs := concl.getUsedConstants
          if cs.any (fun x => x == `AdelicModel || x == `Gaussian.LocalLogVolumeFamily || x == `GaussianModel) then
            -- hypotheses mention a model/datum?
            let all := ty.getUsedConstants
            exist := exist.push n
            let _ := all
  logInfo m!"  theorems in closure concluding Nonempty/∃ mentioning a model structure: {exist.toList}"
  -- axioms among closure
  let axs := full.toList.filter fun n => match env.find? n with | some (.axiomInfo _) => true | _ => false
  logInfo m!"  axioms in closure: {axs}"
  let cutc := closureCut env [root] cut
  logInfo m!"closure cut at {cut}: {cutc.size}"
  for st in [`AdelicModel, `GaussianModel, `LocalLattices, `Gaussian.LocalLogVolumeFamily, `Gaussian.GaussianLogVolume, `Gaussian.ConvexLogVolume] do
    let fs := fieldsOf env st
    logInfo m!"  {st}: read {fs.filter fun f => cutc.contains (st ++ f)}; NOT read {fs.filter fun f => !cutc.contains (st ++ f)}"
    for aux in [`rec, `casesOn, `recOn, `mk, `noConfusion] do
      if cutc.contains (st ++ aux) then logInfo m!"    uses {st ++ aux}"
  -- consumers: by last-component match
  let fields := (fieldsOf env `AdelicModel).map (`AdelicModel ++ ·) ++ (fieldsOf env `GaussianModel).map (`GaussianModel ++ ·)
  for s in consumers do
    let hits := full.toList.filter fun n => n.toString.endsWith s && !n.isInternal
    for h in hits.take 3 do
      let cl := closureCut env [h] cut
      logInfo m!"  consumer {h}: in closure; fields in its own closure: {fields.filter cl.contains |>.map (·.getString!)}"
    if hits.isEmpty then logInfo m!"  consumer *{s}: NOT in closure"

elab "#ref_report " root:ident " cut " cut:ident* : command => do
  report root.getId (cut.toList.map (·.getId))
    ["GaussianModel.inner_copy_filtration", "AdelicModel.fibre", "dist_info_truncate_le",
     "lipschitzHeight_condProj_le", "liouville_inequality_filtration", "SpectralMeasure.exists_isTeichmullerAction",
     "DistributionModel.translation_div_mem", "SpectralMeasure.exists_jetDuality", "Atlas.exists_vanishingChain",
     "ModP.norm_info_sq", "slope_inequality_row", "IsFrobenius", "lipschitzHeight_point"]

end Ref
