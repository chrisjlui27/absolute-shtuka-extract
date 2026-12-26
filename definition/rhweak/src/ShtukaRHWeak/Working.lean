import ShtukaRHWeak.Riemann

/-!
# RH from the working Definition with any layer constant `c > 0` (RH-weak fork)

In the fork (no thin-tail field in `AdelicModel`, any layer constant), Sernau's proof of the Riemann
hypothesis still compiles: so RH needs, beyond clauses 1 and 2, only `Homogeneous` and
`ChernoffTail`. `LayerScale` (`c ≥ exp (-5)`) is not needed, and the thin-tail bound with its
`2 ^ 17` is not used. abc does not compile in this fork: `WittVanishing.DigitHeight.ProjectionsAndTails`
reads `dist_truncate_sq_le`.
-/

namespace ShtukaRHWeak

/-- **The working Definition over `ℚ(i)`, with any layer constant `c > 0`, gives the Riemann
hypothesis.** No `LayerScale`. -/
theorem riemannHypothesis_of_workingDefinition (W : WorkingDefinition GaussianField)
    (hom : W.Homogeneous) (tail : W.ChernoffTail) : _root_.RiemannHypothesis :=
  haveI : HasDefinitionAt GaussianField := ⟨⟨W, hom, tail⟩⟩
  riemannHypothesis_of_definitionAt_gaussian

/-- The extended Riemann hypothesis for every `K` embedded in a Galois `L ∋ √-1`, from one working
Definition over `L` with any layer constant. -/
theorem numberField_riemannHypothesis_of_workingDefinition (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Fact (IsSquare (-1 : L))]
    (W : WorkingDefinition L) (hom : W.Homogeneous) (tail : W.ChernoffTail) (i : K →+* L) :
    NumberField.RiemannHypothesis K :=
  haveI : HasDefinitionAt L := ⟨⟨W, hom, tail⟩⟩
  NumberField.riemannHypothesis_of_embedding K L i

end ShtukaRHWeak
