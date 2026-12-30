import GaussianModel.AbcAndZeta.Vojta.Abc.SlopeTwo
import GaussianModel.AbcAndZeta.Zeta.RiemannHypothesis.Main
import Reciprocity.FontaineMazur.WeightZeroFiniteImage
open Lean Meta Elab Command

partial def closureOf (env : Environment) (root : Name) (stop : NameSet := {}) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut st : Array Name := #[root]
  while h : st.size > 0 do
    let n := st.back
    st := st.pop
    if seen.contains n || stop.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet.toList do
        if !seen.contains m then st := st.push m
  return seen

def fields : List Name := [
  `GaussianModel.M, `GaussianModel.action, `GaussianModel.filtration, `GaussianModel.filtration_smul,
  `GaussianModel.filtration_nnreal_smul, `GaussianModel.filtration_ofCoeffs_add, `GaussianModel.tail_le,
  `GaussianModel.IsGenerated.dense, `GaussianModel.IsVarianceNormalized.norm_sq_eq,
  `AdelicModel.isGenerated, `AdelicModel.isVarianceNormalized,
  `AdelicModel.lattices, `AdelicModel.lattice_step_mem_uIcc, `AdelicModel.degree, `AdelicModel.deg_action,
  `SubspaceHeight.isClosedUnderMatrices, `SubspaceHeight.top_mem, `SubspaceHeight.η, `SubspaceHeight.nonneg,
  `SubspaceHeight.directSum, `SubspaceHeight.infKer_add_le, `SubspaceHeight.top_le,
  `LocalLattices.isValuedBy, `LocalLattices.placeAction, `LocalLattices.isEquivariant,
  `ProfileModel.proposition_one, `ProfileModel.IsGood]

-- existence roots: their closures are "existence side"
def existenceRoots : List Name := [`AdelicModel.nonempty, `ProfileModel.proposition_one,
  `ProfileModel.exists_system, `ExactProducts.exists_model]

def targets : List Name := [`Abc.absLogHeight₁_le_slope_two, `NumberField.riemannHypothesis,
  `FontaineMazurTheory.weightZeroImpliesFiniteImage]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut ex : NameSet := {}
  for r in existenceRoots do
    if env.contains r then ex := (closureOf env r).foldl (fun s n => s.insert n) ex
    else IO.println s!"missing existence root {r}"
  IO.println s!"existence side: {ex.size} constants"
  let fset : NameSet := fields.foldl (fun s f => s.insert f) {}
  for t in targets do
    -- consumption side = closure of t with existence roots cut
    let stop : NameSet := existenceRoots.foldl (fun s f => s.insert f) {}
    let cl := closureOf env t stop
    let mut users : Std.HashMap Name (Array Name) := {}
    for n in cl.toList do
      if ex.contains n then continue
      if let some ci := env.find? n then
        for f in ci.getUsedConstantsAsSet.toList do
          if fset.contains f then users := users.insert f ((users.getD f #[]).push n)
    let mut lines : Array String := #[s!"== {t}: consumption closure {cl.size} (existence roots cut, existence-side constants skipped)"]
    for f in fields do
      let us := users.getD f #[]
      let exs := (us.qsort (fun a b => a.toString < b.toString)).toList.take 5
      lines := lines.push s!"  {if us.size > 0 then "USED" else "----"}  {f}  {us.size}  {exs}"
    IO.println (String.intercalate "\n" lines.toList)
