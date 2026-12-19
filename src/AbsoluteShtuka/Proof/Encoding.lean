import AbsoluteShtuka.Proof.Statement
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.PrimeFactorsFactorization
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.LtOfLtOfLeHxpos

/-!
# §2 Small radical to multiplicities: grouping and encoding

Readable proof, §2 "Small radical to multiplicities".

A triple with small radical is rewritten as a point with large multiplicities. `primePowerGrouping` is the
squarefull-part idea made quantitative: `x = w · ∏_{e<r} u_e^(e+1)` with pairwise coprime `u_e` and
`(1 − 2/r) log x − log rad x ≤ Σ e log u_e`. `smallRadicalEncoding` packages a triple with
`log rad(abc) ≤ (1 − 1/j) log c` as an integer point `z` (with `z₀ = a`, `z₁ = b`) on the factorization relations,
whose stage factors carry multiplicities meeting the stage-0 and stage-1 budgets of the criterion (§4).

| readable name | release name |
|---|---|
| `PrimePowerGrouping` | `Arithmetic.RationalAbc.PrimePowerGroupingBound` |
| `primePowerGrouping` | `ExplicitBounds.EffectiveInequalities.RationalAbc.group_prime_powers_with_radical_bound` |
| `SmallRadicalEncoding` | `Arithmetic.RationalAbc.SmallRadicalEncoding` |
| `smallRadicalEncoding` | `…smallRadicalEncoding_of_primePowerGrouping primePowerGrouping` |
-/

namespace AbsoluteShtuka.Proof

/-- **Grouping lemma.** Every `x > 0` and `r > 0`: `x = w · ∏_{e<r} u_e^(e+1)`, the `u_e` pairwise coprime, and
`(1 − 2/r) log x − log rad x ≤ Σ_e e · log u_e`. -/
abbrev PrimePowerGrouping : Prop := Arithmetic.RationalAbc.PrimePowerGroupingBound

theorem primePowerGrouping : PrimePowerGrouping :=
  ExplicitBounds.EffectiveInequalities.RationalAbc.group_prime_powers_with_radical_bound

/-- **Encoding.** A coprime triple with `log rad(abc) ≤ (1 − 1/j) log c` becomes an integer point with small
heights (`τ ≤ 1/4` at scale `4 log c`) on the factorization relations, whose two stages of pairwise coprime factors
have multiplicities beating the stage degree bounds. -/
abbrev SmallRadicalEncoding : Prop := Arithmetic.RationalAbc.SmallRadicalEncoding

theorem smallRadicalEncoding : SmallRadicalEncoding :=
  ExplicitBounds.EffectiveInequalities.RationalAbc.smallRadicalEncoding_of_primePowerGrouping primePowerGrouping

end AbsoluteShtuka.Proof
