import ShtukaThreadedRH
import ClauseReport

/-! Axioms of the threaded Riemann hypothesis, and which clauses of the working Definition its
proof reads (`#clause_report`). Output: `threadedrh/check-output.txt`. -/

#print axioms ShtukaThreadedRH.riemannHypothesis_of_definitionAt_gaussian
#print axioms ShtukaThreadedRH.riemannHypothesis_of_workingDefinition
#print axioms ShtukaThreadedRH.numberField_riemannHypothesis_of_workingDefinition
#print axioms ShtukaThreadedRH.generalizedRiemannHypothesis_of_workingDefinition
#print axioms ShtukaThreadedRH.riemannHypothesis
#print axioms ShtukaThreadedRH.extendedRiemannHypothesis_entire

#clause_report ShtukaThreadedRH.riemannHypothesis_of_workingDefinition

#model_fields_report ShtukaThreadedRH.riemannHypothesis_of_workingDefinition ShtukaThreadedQ.HasDefinitionAt.nonempty_adelicModel
