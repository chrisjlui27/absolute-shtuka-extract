import AbsoluteShtuka.Proof.Degree
import P.ResidueGeometry.ResidueBoundAssembly.Arithmetic
import P.AbcPolynomialMethod.TowerConstants.ArithmeticCondition

/-!
# §7b Lifts: where the Liouville estimate's inputs come from

Readable proof, §7 "From geometry to a good prime", the lifts step (doc subsection "Where the Liouville estimate's
inputs come from: lifts").

Given a degree `d` with the 2000-bound and scales `t ≤ J` in the regime fixed by `scaleChoice` (§9), the geometry
yields a *lift family*: Gaussian `⊞`-sums of lifts with a Markov bound at `J⁻²`, interpolated column by column
through `Q^122` sheared translates (`liftFamily`, the reading edition's `provide_lifts`). From it, for any set `𝔖`
of window sizes in `[t², 2J]` with `100 n |𝔖| ≤ t³`, one gets *root-prime data* whose sizes are exactly `𝔖`
(`rootPrimeData_of_lifts`). None of this sees `a + b = c`.

| readable name | release name |
|---|---|
| `LiftFamily`, `liftFamily` | `Arithmetic.E.WidthExponentTheory.MaxLogCondition`, `arithmeticInProof_60` |
| `RootPrimeData`, `rootPrimeData_of_lifts` | `Arithmetic.AbcPolynomialMethod.LogCardCondition_4`, `arithmeticCondition_10 arithmeticInProof_60` |
-/

namespace AbsoluteShtuka.Proof

/-- **Lift family.** For every geometry, degree `d` with the 2000-bound, and scales in the regime: the
residue-level lift data `ScaleRegime.resLog` exist. -/
abbrev LiftFamily : Prop := Arithmetic.E.WidthExponentTheory.MaxLogCondition

theorem liftFamily : LiftFamily := @Arithmetic.E.WidthExponentTheory.arithmeticInProof_60

/-- **Root-prime data with prescribed sizes.** -/
abbrev RootPrimeData : Prop := Arithmetic.AbcPolynomialMethod.LogCardCondition_4

theorem rootPrimeData_of_lifts : RootPrimeData :=
  Arithmetic.AbcPolynomialMethod.arithmeticCondition_10 @liftFamily

end AbsoluteShtuka.Proof
