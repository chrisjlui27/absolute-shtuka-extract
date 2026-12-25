import Theorems.Riemann
import Theorems.Abc
import Lean
open Lean Meta Elab Command

/-- Closure of `root`, not entering any name in `stops`. -/
def closureStop (env : Environment) (root : Name) (stops : Array Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  seen := seen.insert root
  let mut stack := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if stops.contains n && n != root then continue
    match env.find? n with
    | none => pure ()
    | some ci =>
      let v : Option Expr := match ci with
        | .thmInfo t => some t.value
        | .defnInfo d => some d.value
        | .opaqueInfo o => some o.value
        | _ => none
      let extra : Array Name := match ci with
        | .inductInfo i => i.ctors.toArray
        | .ctorInfo c => #[c.induct]
        | .recInfo r => r.all.toArray
        | _ => #[]
      let used := ci.type.getUsedConstants ++ (v.map (·.getUsedConstants)).getD #[] ++ extra
      for m in used do
        if !seen.contains m then
          seen := seen.insert m
          stack := stack.push m
  return seen

def stopsList : Array Name := #[
  `FiltrationCone.IsPeriodSum.red_digitPoint,
  `ModP.SpectralMeasure.exists_isTeichmullerAction]

def targets : Array Name := #[
  `ParabolicBundle.mul_localParabolicDegree_le_pullback,
  `ParabolicBundle.LimitBundleFiltration.HasFiniteDegree.sum_sub_le_parabolicDegree_pullback,
  `ParabolicBundle.LimitBundleFiltration.HasFiniteDegree.mul_parabolicDegree_le_pullback_pow,
  `ParabolicBundle.LimitBundleFiltration.HasFullContactBeside.pullback_pow,
  `ParabolicBundle.fibre_hnFiltration_pullback,
  `ParabolicBundle.RationalMap.hasFibres_pow_char,
  `ParabolicBundle.RationalMap.le_multiplicity_pow_char,
  `ParabolicBundle.RationalMap.pow,
  `OnePoint.map_pow_primeFieldPoint,
  `ModP.CenteredFamily.leastSaturating_pow_smul,
  `ModP.SpectralMeasure.leastSaturating_filtration_leAlong,
  `ModP.SpectralMeasure.hasOrbit_line,
  `ModP.SpectralMeasure.reflection_mem_hom,
  `ModP.SpectralMeasure.pow_eq_zero_of_add_eq_one,
  `WittVector.exists_ringHom_teichmuller,
  `ModP.SpectralMeasure.exists_isTeichmullerAction,
  `FiltrationCone.IsPeriodSum.red_digitPoint,
  `FiltrationCone.SplittingHoms.IsFrobenius,
  `FiltrationCone.SplittingHoms.IsFrobenius.inner_red_coneAdd_le_swap,
  `FiltrationCone.SplittingHoms.IsFrobenius.samePairing_polygon,
  `FiltrationCone.eventually_isFrobenius,
  `ModP.CenteredFamily.pencilFibre_smul_leAlong,
  `ModP.Indicator.keepArc_inf_keepArc_le_sup,
  `ModP.Indicator.keepArc_inf_keepArc_le,
  `ModP.exists_spectralMeasure,
  `IsDedekindDomain.HeightOneSpectrum.pairing]

def roots : Array Name := #[
  `Theorems.abc, `Theorems.riemannHypothesis,
  `ModP.SpectralMeasure.exists_isTeichmullerAction,
  `FiltrationCone.SplittingHoms.IsFrobenius.inner_red_coneAdd_le_swap,
  `FiltrationCone.SplittingHoms.IsFrobenius.samePairing_polygon,
  `FiltrationCone.IsPeriodSum.red_digitPoint,
  `ModP.exists_spectralMeasure]

elab "#sharedreport " file:str : command => do
  let env ← getEnv
  let mut lines : Array String := #[]
  for t in targets do
    if (env.find? t).isNone then lines := lines.push s!"MISSING NAME {t}"
  for stop in [false, true] do
    lines := lines.push s!"===== stops at red_digitPoint / exists_isTeichmullerAction: {stop}"
    for r in roots do
      let c := closureStop env r (if stop then stopsList else #[])
      lines := lines.push s!"--- root {r} ({c.size} constants)"
      for t in targets do
        lines := lines.push s!"   {if c.contains t then "YES" else "no "}  {t}"
  IO.FS.writeFile file.getString (String.intercalate "\n" lines.toList ++ "\n")
  logInfo m!"written"

#sharedreport "/tmp/depcheck/shared-report.txt"
