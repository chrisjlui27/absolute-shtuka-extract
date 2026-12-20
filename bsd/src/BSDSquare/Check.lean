import BSDSquare.Square
import BSDSquare.Seams
import BSDSquare.Fidelity

/-! Axiom report for every theorem stated in this project. -/

#print axioms BSDSquare.arithmetic_of_station
#print axioms BSDSquare.upper_of_station
#print axioms BSDSquare.lowerShort_of_stages
#print axioms BSDSquare.main_of_seams
#print axioms BSDSquare.Fidelity.meromorphicOrderAt_eq_of_eqOn_halfPlane
#print axioms BSDSquare.Fidelity.weakBSD_iff_forall
#print axioms BSDSquare.Fidelity.order_ne_top_of_weakBSD
#print axioms BSDSquare.Fidelity.finrank_eq_zero_of_infinite_rank
#print axioms BSDSquare.Fidelity.rank_lt_aleph0_of_main
#print axioms BSDSquare.Fidelity.weakBSD_of_main

-- Which release theorems are in this environment (existence and modularity should be absent):
open Lean Elab Command in
elab "#absent " n:ident : command => do
  let env ← getEnv
  logInfo m!"{n.getId} present: {env.contains n.getId}"

#absent OAI.NumberTheory.EllipticRank.production
#absent OAI.NumberTheory.EllipticRank.arithmetic
#absent OAI.NumberTheory.EllipticRank.upper
#absent OAI.NumberTheory.RankCircuits.LT.modularity
#absent OAI.NumberTheory.BSD.RADCOM.Join.LowerShort
#absent OAI.NumberTheory.BSD.RADCOM.main
#absent WeierstrassCurve.Affine.Rat.weakBSD
#absent OAI.NumberTheory.EllipticRank.Down.finish
#absent OAI.NumberTheory.BSD.RADCOM.Spine.lowerShort
