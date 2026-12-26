import ShtukaThreadedRH.Riemann
import WorkingDefinition.Basic

/-!
# The working Definition gives the Riemann hypothesis

The hypothesis of `ShtukaThreadedRH` is the candidate Definition (a Schmidt datum with a Gaussian
layer). Here it is the working Definition (clauses 1 and 2 of the Dec 25 wording, as the structure
`WorkingDefinition`) with the same three named hypotheses that abc needed: `Homogeneous`,
`ChernoffTail`, `LayerScale`. Clauses 3 to 8, and the Frobenius axiom, are not hypotheses: the
proof builds them (see `CheckRH.lean`).
-/

open NumberField

namespace ShtukaThreadedRH

/-- A working Definition over `K` with the three hypotheses is the candidate Definition over `K`. -/
theorem hasDefinitionAt_of_working {K : Type} [Field K] [NumberField K] (W : WorkingDefinition K)
    (hom : W.Homogeneous) (tail : W.ChernoffTail) (scale : W.LayerScale) :
    ShtukaThreadedQ.HasDefinitionAt K :=
  ⟨⟨W.toSchmidtDatum hom tail, W.gaussianLayer hom tail scale⟩⟩

/-- **The working Definition over `ℚ(i)` gives the Riemann hypothesis.** -/
theorem riemannHypothesis_of_workingDefinition (W : WorkingDefinition GaussianField)
    (hom : W.Homogeneous) (tail : W.ChernoffTail) (scale : W.LayerScale) :
    _root_.RiemannHypothesis :=
  haveI := hasDefinitionAt_of_working W hom tail scale
  riemannHypothesis_of_definitionAt_gaussian

/-- **The working Definition over one Galois `L ∋ √-1` gives the extended Riemann hypothesis for
every number field that embeds in `L`.** -/
theorem numberField_riemannHypothesis_of_workingDefinition (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Fact (IsSquare (-1 : L))]
    (W : WorkingDefinition L) (hom : W.Homogeneous) (tail : W.ChernoffTail)
    (scale : W.LayerScale) (i : K →+* L) : NumberField.RiemannHypothesis K :=
  haveI := hasDefinitionAt_of_working W hom tail scale
  NumberField.riemannHypothesis_of_embedding K L i

/-- The working Definition over every Galois `L ∋ √-1` is the hypothesis of the threaded file. -/
theorem hasDefinitionGaloisI_of_working
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Fact (IsSquare (-1 : L))],
      ∃ W : WorkingDefinition L, W.Homogeneous ∧ W.ChernoffTail ∧ W.LayerScale) :
    HasDefinitionGaloisI :=
  ⟨fun L _ _ _ _ => let ⟨W, hom, tail, scale⟩ := h L; hasDefinitionAt_of_working W hom tail scale⟩

/-- **Generalized Riemann hypothesis** (Dirichlet), from working Definitions over the Galois fields
containing `√-1`. -/
theorem generalizedRiemannHypothesis_of_workingDefinition
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Fact (IsSquare (-1 : L))],
      ∃ W : WorkingDefinition L, W.Homogeneous ∧ W.ChernoffTail ∧ W.LayerScale)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (zero : χ.LFunction s = 0) (pos : 0 < s.re) (lt_one : s.re < 1) : s.re = 1 / 2 :=
  haveI := hasDefinitionGaloisI_of_working h
  generalizedRiemannHypothesis χ zero pos lt_one

end ShtukaThreadedRH
