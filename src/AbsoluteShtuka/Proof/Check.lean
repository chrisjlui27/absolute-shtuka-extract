import AbsoluteShtuka.Proof
import AbsoluteShtuka.Core

/-! Axiom and agreement checks for the readable layer. Output: `reports/proof-layer-check-output.txt`. -/

open AbsoluteShtuka.Proof

-- the readable main theorem agrees with the extract's original statement
example : AbsoluteShtuka.Proof.AbcInequality = AbcStatement.AbcInequality := rfl
example : AbsoluteShtuka.Proof.Existence = ShtukaCore.Existence := rfl
example : (∃ F, CriterionBudget F) = ShtukaCore.PrimeSelection := rfl
example : ShtukaCore.Seam := fun h => h.elim fun A => ⟨_, criterionBudget_of_geometry A⟩

#print axioms AbsoluteShtuka.Proof.abc
#print axioms AbsoluteShtuka.Proof.abc_of_geometry
#print axioms AbsoluteShtuka.Proof.logRadicalBound_of_geometry
#print axioms AbsoluteShtuka.Proof.criterionBudget_of_geometry
#print axioms AbsoluteShtuka.Proof.radicalBound_of_budget
#print axioms AbsoluteShtuka.Proof.abc_of_budget
#print axioms AbsoluteShtuka.Proof.PrimeRanking.abc
#print axioms AbsoluteShtuka.Proof.flat_val_lt_crofton
