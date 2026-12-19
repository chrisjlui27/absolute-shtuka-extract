import AbsoluteShtuka.Check
import Statements.AbcInequalityRationals
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.FLT.MasonStothers

/-!
# Bridges: the extract's statements vs. the release's and Mathlib's

* `naturalRadical_eq_radical`, `release_naturalRadical_eq_radical`: both copies of the hand-rolled
  `naturalRadical m = ∏ p ∈ m.primeFactors, p` are Mathlib's `UniqueFactorizationMonoid.radical`.
* `abcInequality_iff_release`: the extract's `AbcStatement.AbcInequality` is the release's
  `AbcInequalityRationals.AbcStatement.AbcInequality` (the two files define `tower`,
  `NaturalInequalityAt` and `naturalRadical` separately but identically).
* `abc_release_of_shtuka`: one shtuka gives the release's own `AbcInequalityRationals.Statement`.
* `logRadical_of_shtuka`: one shtuka gives the explicit `AbcStatement.LogarithmicRadicalBound`.
* `abc_radical_of_shtuka`, `logRadical_radical_of_shtuka`: the same with Mathlib's `radical`.
* `PolyNaturalInequality`, `polyNaturalInequality_holds`: the function-field statement in the same
  shape, proved from Mathlib's Mason–Stothers theorem `Polynomial.abc`.
-/

open Polynomial

namespace AbsoluteShtuka

/-! ### Radicals -/

/-- The extract's `AbcStatement.naturalRadical` is Mathlib's radical on `ℕ`. -/
theorem naturalRadical_eq_radical (m : ℕ) :
    AbcStatement.naturalRadical m = UniqueFactorizationMonoid.radical m := by
  unfold AbcStatement.naturalRadical
  exact Nat.radical_eq_prod_primeFactors.symm

/-- The release statement file's copy `AbcInequalityRationals.AbcStatement.naturalRadical` is
Mathlib's radical on `ℕ`. -/
theorem release_naturalRadical_eq_radical (m : ℕ) :
    AbcInequalityRationals.AbcStatement.naturalRadical m = UniqueFactorizationMonoid.radical m := by
  unfold AbcInequalityRationals.AbcStatement.naturalRadical
  exact Nat.radical_eq_prod_primeFactors.symm

/-! ### The extract's abc statement is the release's -/

/-- The two copies of `tower` agree. -/
theorem tower_eq : ∀ h x : ℕ,
    AbcStatement.tower h x = AbcInequalityRationals.AbcStatement.tower h x
  | 0, _ => rfl
  | h + 1, x => by
    simp only [AbcStatement.tower, AbcInequalityRationals.AbcStatement.tower, tower_eq h x]

/-- The two copies of `NaturalInequalityAt` agree definitionally (identical bodies, identical
`naturalRadical` bodies). -/
theorem naturalInequalityAt_iff (ε K : ℝ) :
    AbcStatement.NaturalInequalityAt ε K ↔ AbcInequalityRationals.AbcStatement.NaturalInequalityAt ε K :=
  Iff.rfl

/-- The extract's `AbcStatement.AbcInequality` is the release's
`AbcInequalityRationals.AbcStatement.AbcInequality`. -/
theorem abcInequality_iff_release :
    AbcStatement.AbcInequality ↔ AbcInequalityRationals.AbcStatement.AbcInequality := by
  simp only [AbcStatement.AbcInequality, AbcInequalityRationals.AbcStatement.AbcInequality,
    tower_eq, naturalInequalityAt_iff]

/-- **One shtuka ⇒ the release's statement** `AbcInequalityRationals.Statement`. -/
theorem abc_release_of_shtuka (h : Nonempty Shtuka) : AbcInequalityRationals.Statement :=
  abcInequality_iff_release.mp (abc_of_shtuka h)

/-- **One shtuka ⇒ the explicit logarithmic radical bound.** -/
theorem logRadical_of_shtuka (h : Nonempty Shtuka) : AbcStatement.LogarithmicRadicalBound :=
  h.elim fun A => (Arithmetic.AbcPolynomialMethod.abc_and_logRadical_of_geometry A).2

/-- `abc_of_shtuka` with Mathlib's `radical` in place of `naturalRadical`. -/
theorem abc_radical_of_shtuka (h : Nonempty Shtuka) (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hc : a + b = c) :
    (c : ℝ) ≤ ((AbcStatement.tower 3 (12 * n + 90) : ℕ) : ℝ) *
      ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by
  rw [← naturalRadical_eq_radical]
  exact abc_of_shtuka h n a b c ha hb hab hc

/-- `logRadical_of_shtuka` with Mathlib's `radical` in place of `naturalRadical`. -/
theorem logRadical_radical_of_shtuka (h : Nonempty Shtuka) (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hc : a + b = c) (h4 : 4 ≤ c)
    (hl : 78 < Real.logb 2 (Real.logb 2 (Real.logb 2 c))) :
    Real.log c - Real.log (UniqueFactorizationMonoid.radical (a * b * c) : ℕ) ≤
      12 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 78) := by
  rw [← naturalRadical_eq_radical]
  exact logRadical_of_shtuka h a b c ha hb hab hc h4 hl

/-! ### The function-field counterpart -/

/-- The function-field statement in the shape of `AbcStatement.NaturalInequalityAt`, with exponent
`1` and constant `1` (degree plays the role of `log`): for nonzero `a b c : k[X]`, `a` and `b`
coprime, `a + b = c`, and not all three derivatives zero,
`deg c + 1 ≤ deg (radical (a * b * c))`.

This is Mason–Stothers, the function-field counterpart of abc (Mathlib's `Polynomial.abc`).
The excluded "all derivatives zero" branch is the Frobenius case: in characteristic `p`,
`a, b, c` are `p`-th powers and there is no bound. On `P¹` the extract handles that case with
its own `polynomialNeZero` and `mulEqPow_11`
(`P/Framework/PointHyperplaneModels/SL2Representations/OnePointEqId.lean`), next to the
Wronskian bounds `wronskianLeMul` and `vAddLeCard` (`…/SL2Representations/GEqMul.lean`). -/
def PolyNaturalInequality (k : Type*) [Field k] [DecidableEq k] : Prop :=
  ∀ a b c : k[X], a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b = c →
    ¬ (Polynomial.derivative a = 0 ∧ Polynomial.derivative b = 0 ∧ Polynomial.derivative c = 0) →
    c.natDegree + 1 ≤ (UniqueFactorizationMonoid.radical (a * b * c)).natDegree

/-- Mason–Stothers in the shape above, from Mathlib's `Polynomial.abc` applied to `(a, b, -c)`. -/
theorem polyNaturalInequality_holds (k : Type*) [Field k] [DecidableEq k] :
    PolyNaturalInequality k := by
  intro a b c ha hb hc hab hsum hder
  have hsum' : a + b + -c = 0 := by rw [hsum, add_neg_cancel]
  rcases Polynomial.abc ha hb (neg_ne_zero.mpr hc) hab hsum' with h | h
  · have h3 := h.2.2
    rwa [Polynomial.natDegree_neg, mul_neg, UniqueFactorizationDomain.radical_neg] at h3
  · exact (hder ⟨h.1, h.2.1,
      neg_eq_zero.mp ((Polynomial.derivative_neg c).symm.trans h.2.2)⟩).elim

end AbsoluteShtuka
