import GaussianModel.AbcAndZeta.Vojta.Abc.SlopeTwo
import GaussianModel.AbcAndZeta.Zeta.RiemannHypothesis.Main
import Reciprocity.FontaineMazur.WeightZeroFiniteImage
open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  match env.find? `SubspaceHeight.top_sub_le, env.find? `SubspaceHeight.nonneg, env.find? `SubspaceHeight.top_le with
  | some _, none, none => logInfo "fields: top_sub_le present; nonneg, top_le absent"
  | _, _, _ => logInfo "fields: UNEXPECTED"
#print axioms Abc.absLogHeight₁_le_slope_two
#print axioms NumberField.riemannHypothesis
#print axioms FontaineMazurTheory.weightZeroImpliesFiniteImage
