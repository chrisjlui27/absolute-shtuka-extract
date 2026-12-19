import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.ConstantH
import AbsoluteShtuka.CriterionBasics

/-!
# §4 The prime-vanishing criterion as the interface

Readable proof, §4 "The prime-vanishing criterion as the interface".

`PrimeVanishingCriterion ι κ φ n s k J₀ Q` says: for an integer point `z` of small height on relations `ρ`, with `s`
stages of pairwise coprime factors `u_j` whose multiplicities `g_j` beat the stage budgets `γ_j`, and any nonzero
`M` with `log |M| ≤ kJ`, there is a prime `p > k`, `p ∤ M`, such that every element of the staged null space at `p`
(Witt length `n`) vanishes at the Witt point of `z`. At `n = 1` this is Liouville at one `p`-adic place.

The proof splits at this statement. Everything after it (§5) is elementary: encode, eliminate, certify, contradict.
Everything before it (§7) supplies, uniformly in the shape `(a, s, n, k)`, the scale `J₀ = Q = F a s n k` at which the
criterion holds: a `CriterionBudget`.

| readable name | release name |
|---|---|
| `PrimeVanishingCriterion` | `Arithmetic.IntegerPrimeVanishingCriterion` |
| `CriterionBudget F` | `Arithmetic.RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion F` |
| `CoprimeCriterionBudget F` | `UniformCriterionBudget Arithmetic.E.PairwiseIsCoprimeCondition F` |
| `criterionBudget_of_coprime` | `ExplicitBounds.IntegerPointReduction.constantHInProof` |
-/

namespace AbsoluteShtuka.Proof

/-- **The integer prime-vanishing criterion** (see `AbsoluteShtuka.CriterionBasics` for the per-prime clause
`GoodAt`, and `AbsoluteShtuka.BadPrimeCriterion` for a prime, `p = 11`, where it fails on admissible data). -/
abbrev PrimeVanishingCriterion (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  Arithmetic.IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q

/-- **A criterion budget** `F`: for all index types of size `≤ a`, `0 < a ≤ k`, `0 < n ≤ k`, `s ≤ k`, the criterion
holds with `J₀ = Q = F a s n k`. The geometry's whole output for rational abc is one such `F`. -/
abbrev CriterionBudget (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  Arithmetic.RationalAbc.UniformCriterionBudget Arithmetic.IntegerPrimeVanishingCriterion F

/-- The same with the stage factors replaced by coprime divisors `w_{j,f} ∣ M` of a single integer: the form in which
prime selection (§7) delivers it. -/
abbrev CoprimeCriterionBudget (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  Arithmetic.RationalAbc.UniformCriterionBudget Arithmetic.E.PairwiseIsCoprimeCondition F

/-- **From coprime divisors to polynomial factors.** A coprime-form budget `F` gives a criterion budget
`(10⁴ k⁸ (F((4s+2)a, s, n, 1000k⁸) + 1))²`. -/
theorem criterionBudget_of_coprime :
    ∀ F, CoprimeCriterionBudget F → CriterionBudget (Arithmetic.RationalAbc.arithmeticInProof_16 F) :=
  ExplicitBounds.IntegerPointReduction.constantHInProof

end AbsoluteShtuka.Proof
