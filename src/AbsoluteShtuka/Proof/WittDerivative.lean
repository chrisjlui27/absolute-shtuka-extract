import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim
import AbsoluteShtuka.WittDerivative

/-!
# §3 Witt digits and the local derivative

Readable proof, §3 "Witt digits and the local derivative".

The auxiliary polynomial is read in Witt coordinates at a prime `p`: an integer `z` becomes its Witt vector
`(z₀, z₁, …)` over `F̄_p`, and weight = degree in the digits. Two facts about these coordinates are used, both
proved unconditionally in the release, both local at `p`, and neither chooses `p`.

* `wittInterpolation` (the release's "span" input): a form of controlled degree that vanishes to order `θ' + θ`
  at the Witt points of all small integer tuples vanishes to order `θ'` at the Witt point of every integer tuple,
  once `p` exceeds the explicit bound `(n−1)! (2ndM + 1)^n`.
* `wittElimination`: a nonzero form of bounded weight has a nonzero homogeneous polynomial `h` of degree
  `≤ (2(m+1)+2)·N·(2m)!·(N+1)^(2m)` (the eliminant bound `κ`) in its derivative ideal of index `4m + 3`, once
  `p` exceeds that bound. The Witt-specific step is the shift identity: the translation derivative in digit `j`
  has `p`-th power equal to the one in digit `j + 1`. Jets fail it (track 48).

The shift identity as a definition, and what follows from it alone, is in `AbsoluteShtuka.WittDerivative`
(`ShiftDerivation`, `WittTranslationBase`, `ShiftDerivation.elim_step`, `shift_does_not_choose_prime`).

| readable name | release name |
|---|---|
| `wittBound` | `Arithmetic.WittCoordinateVanishing.arithmeticExplicitInequalities` |
| `WittInterpolation`, `wittInterpolation` | `PrimeIsAlgClosedCondition arithmeticExplicitInequalities`, `arithmeticInProof_46` |
| `WittElimination`, `wittElimination` | `MvPolynomialCertIsHomogeneousData`, `WittCoordinateVanishing.elim` |
| `eliminantDegree` | `WittCoordinateVanishing.factorialInProof_5` |
-/

namespace AbsoluteShtuka.Proof

/-- The prime threshold for interpolation: `(n − 1)! · (2ndM + 1)^n`. -/
abbrev wittBound (d n M : ℕ) : ℕ := Arithmetic.WittCoordinateVanishing.arithmeticExplicitInequalities d n M

/-- The eliminant degree bound `κ(r, m, N) = (r(m+1) + 2) · N · (rm)! · (N+1)^(rm)`. -/
abbrev eliminantDegree (r m N : ℕ) : ℕ := Arithmetic.WittCoordinateVanishing.factorialInProof_5 r m N

/-- **Interpolation in Witt coordinates.** For `p > wittBound d n M`: vanishing to order `θ' + θ` at the Witt
points of the integer box `[0, wittBound d n M]^d` implies vanishing to order `θ'` at every integer point. -/
abbrev WittInterpolation : Prop :=
  Arithmetic.WittCoordinateVanishing.PrimeIsAlgClosedCondition Arithmetic.WittCoordinateVanishing.arithmeticExplicitInequalities

theorem wittInterpolation : WittInterpolation := Arithmetic.WittCoordinateVanishing.arithmeticInProof_46

/-- **Derivative elimination in Witt coordinates.** In every characteristic `p` field: a nonzero form of
weight `≤ N` with `eliminantDegree r m N < p` has a nonzero homogeneous `h` of degree `≤ eliminantDegree r m N`
in its derivative ideal of index `2rm + 1 + r`. -/
abbrev WittElimination : Prop := Arithmetic.WittCoordinateVanishing.MvPolynomialCertIsHomogeneousData

theorem wittElimination : WittElimination := Arithmetic.WittCoordinateVanishing.elim

/-- The shift identity as a candidate definition (one-digit form), from `AbsoluteShtuka.WittDerivative`. -/
abbrev ShiftDerivation (p : ℕ) (A : Type*) [CommRing A] := AbsoluteShtuka.WittDerivative.ShiftDerivation p A

/-- The shift identity, all digits at once. -/
abbrev WittTranslationBase (p : ℕ) (σ K : Type*) [CommRing K] := AbsoluteShtuka.WittDerivative.WittTranslationBase p σ K

end AbsoluteShtuka.Proof
