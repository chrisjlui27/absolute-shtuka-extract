import ShtukaThreadedRH.CyclotomicZeta

/-!
# The Riemann hypothesis from the candidate Definition

Threaded copy of Sernau's `Theorems.Riemann` (`lsernau/abc-lean` @ `6b1a33c`), in the namespace
`ShtukaThreadedRH`. Each statement carries the Definition as a hypothesis instead of using Sernau's
existence theorem. Two forms:

* `HasDefinitionGaloisI`, the Definition over every Galois number field `L ∋ √-1`, gives every
  statement of Sernau's file (Riemann, Dirichlet, Dedekind);
* `riemannHypothesis_of_definitionAt_gaussian`: **the Definition over the one field `ℚ(i)`**
  (`CyclotomicField 4 ℚ`) gives the Riemann hypothesis for `riemannZeta`. The proof embeds `ℚ`
  (as the first cyclotomic field) in `ℚ(i)`, which is Galois and contains `√-1`.

The field matters: Sernau's proof of Castelnuovo–Severi evaluates a Harder–Narasimhan curve on `ℙ¹`
marked at `0, 1, -1, ∞` at the point `i` (`HeightBoundParameters.I`), so it calls the existence
theorem over a Galois field containing `√-1`, never over `ℚ`. abc asks for the Definition over `ℚ`
(`ShtukaThreadedQ`); the Riemann hypothesis asks for it over `ℚ(i)`.
-/

open NumberField

set_option linter.concreteInstances false

noncomputable section

namespace ShtukaThreadedRH

section Gaussian

/-- `ℚ(i)`, the fourth cyclotomic field. -/
abbrev GaussianField : Type := CyclotomicField 4 ℚ

instance : IsCyclotomicExtension {4} ℚ GaussianField := CyclotomicField.isCyclotomicExtension 4 ℚ

instance : IsGalois ℚ GaussianField := IsCyclotomicExtension.isGalois {4} ℚ GaussianField

instance : Fact (IsSquare (-1 : GaussianField)) := by
  refine ⟨⟨IsCyclotomicExtension.zeta 4 ℚ GaussianField, ?_⟩⟩
  have h4 := IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField
  have h2 : IsPrimitiveRoot (IsCyclotomicExtension.zeta 4 ℚ GaussianField ^ 2) 2 :=
    IsPrimitiveRoot.pow (by norm_num) h4 (by norm_num : (4 : ℕ) = 2 * 2)
  rw [← h2.eq_neg_one_of_two_right, sq]

/-- `ℚ`, as the first cyclotomic field, embeds in `ℚ(i)`. -/
def embedOne : CyclotomicField 1 ℚ →+* GaussianField :=
  have : IsCyclotomicExtension {1} ℚ (CyclotomicField 1 ℚ) :=
    CyclotomicField.isCyclotomicExtension 1 ℚ
  (algebraMap ℚ GaussianField).comp <|
    (Algebra.botEquiv ℚ (CyclotomicField 1 ℚ)).toRingHom.comp <|
      (Subalgebra.equivOfEq _ _ (IsCyclotomicExtension.singleton_one ℚ _).symm).toRingHom.comp
        (Subalgebra.topEquiv (R := ℚ) (A := CyclotomicField 1 ℚ)).symm.toRingHom

/-- **The Riemann hypothesis from the Definition over `ℚ(i)` alone.** -/
theorem riemannHypothesis_of_definitionAt_gaussian [ShtukaThreadedQ.HasDefinitionAt GaussianField] :
    _root_.RiemannHypothesis := by
  intro s zero nontrivial ne_one
  have pos : 0 < s.re := lt_of_not_ge fun le ↦
    nontrivial ((riemannZeta_eq_zero_iff_of_re_nonpos le).1 zero)
  exact Theorems.Bridge.re_eq_half_of_LFunction_eq_zero (N := 1)
    (NumberField.riemannHypothesis_of_embedding _ GaussianField embedOne) 1 pos ne_one
    (by rwa [DirichletCharacter.LFunction_modOne_eq])

end Gaussian

variable [HasDefinitionGaloisI]

/-- **The Riemann hypothesis**, from the Definition over every Galois `L ∋ √-1`. -/
theorem riemannHypothesis : _root_.RiemannHypothesis := by
  -- The zeros with `Re s ≤ 0` are the trivial ones, and `ζ` is the L-function modulo `1`.
  intro s zero nontrivial ne_one
  have pos : 0 < s.re := lt_of_not_ge fun le ↦
    nontrivial ((riemannZeta_eq_zero_iff_of_re_nonpos le).1 zero)
  exact Theorems.Bridge.re_eq_half_of_LFunction_eq_zero (N := 1)
    (NumberField.riemannHypothesis _) 1 pos ne_one
    (by rwa [DirichletCharacter.LFunction_modOne_eq])

/-- **The generalized Riemann hypothesis** for Dirichlet L-functions, from the Definition. -/
theorem generalizedRiemannHypothesis {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (zero : χ.LFunction s = 0) (pos : 0 < s.re) (lt_one : s.re < 1) : s.re = 1 / 2 :=
  Theorems.Bridge.re_eq_half_of_LFunction_eq_zero (NumberField.riemannHypothesis _) χ pos
    (ne_of_apply_ne Complex.re lt_one.ne) zero

/-- **The extended Riemann hypothesis, with the continuation**, from the Definition. -/
theorem extendedRiemannHypothesis_entire (K : Type) [Field K] [NumberField K] :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2 :=
  ⟨entireZeta K, differentiable_entireZeta K, fun _ ↦ entireZeta_eq_sub_one_mul_dedekindZeta K,
    fun _ ↦ Theorems.Bridge.re_eq_half_of_entireZeta_eq_zero K (NumberField.riemannHypothesis K)⟩

end ShtukaThreadedRH

end
