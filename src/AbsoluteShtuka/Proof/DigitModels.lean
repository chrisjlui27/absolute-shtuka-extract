import AbsoluteShtuka.Proof.Geometry
import P.AbcPolynomialMethod.GradedOperatorSlices.PrimeConditionDepCoeff
import P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint

/-!
# §7c Frobenius limit and digit models

Readable proof, §7 "From geometry to a good prime", the digit-model step (doc section "The Frobenius limit and digit
models").

At a prime `p`, the residue geometry's `frobeniusLimitFp` is a strong Harder–Narasimhan (Langer) limit of a
parabolic bundle on `P¹` read at the `p + 1` points of `P¹(F_p)`; for integer-step data it is already reached at
`f = 0` (`AbsoluteShtuka.FrobeniusLine.frobeniusLimitFp_eq_onePointData`). Its cap `S ≤ (p − 1) r` with equality
`IsStarExtremal` (weights on the grid `μ · p^ℤ`, `AbsoluteShtuka.FrobeniusLine.isStarExtremal_iff_ae_grid`) feeds
the digit model on Bruhat–Tits neighbours. The output used by abc is the **pinch** `digitModelPinch`: for a family of
Witt lengths `dep ≤ n` on `c` coordinates, a representation datum of size `≤ logSqrtLog c n E` controls every
residue geometry's digit sample at every prime.

| readable name | release name |
|---|---|
| `DigitModelPinch`, `digitModelPinch` | `DepCardCondition logSqrtLog`, `primeConditionDepCoeff` |
| `frobeniusLimitFp` | `ArithmeticProofFramework.ResidueGeometry.frobeniusLimitFp` |
-/

namespace AbsoluteShtuka.Proof

/-- **The digit-model pinch** at size `logSqrtLog c n E`. -/
abbrev DigitModelPinch : Prop := Arithmetic.AbcPolynomialMethod.DepCardCondition Arithmetic.AbcPolynomialMethod.logSqrtLog

theorem digitModelPinch : DigitModelPinch := Arithmetic.AbcPolynomialMethod.primeConditionDepCoeff

end AbsoluteShtuka.Proof
