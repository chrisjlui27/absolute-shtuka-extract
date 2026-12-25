# Closing the Dec 25 Definition wordings

Machine check for `research/definition-wordings/definition-wordings-memo.md` (project files, Dec 25).
Lean 4.36.0, Mathlib v4.36.0, Mathlib only.

**Power maps (`src/DefinitionWordings/UniformPowerMap.lean`).** The priced power-map clause cannot have
a constant independent of `L`.

- `perL_uniform_imp_allPrimes`: one constant for every `L` gives the all-primes first-order clause.
- `allPrimes_imp_wieferich_finite`: the all-primes clause, applied to `1 + 1 = 2`, gives finitely many
  base-2 Wieferich primes (open; heuristically false).
- `uniform_price_imp_wieferich_finite`: the composite.

**Laurent form of the cheapest lift (`src/DefinitionWordings/HullLaurent.lean`).** Abstract coefficient
monoid, admissible submonoid, weights `w m > 0`, evaluation `ev m : M →+ M`.

- `sInf_presCost_eq_sInf_laurentCost`: monomial lifts priced by `ψ` and Laurent lifts priced
  coefficientwise by the subadditive hull `hull ψ A` have the same infimum (unconditional).
- `hull_add_le`, `hull_eq_of_subadditive`, `hull_mul_le` (sub-multiplicative for a bilinear product),
  `hull_eq_rpow` (two legs, `G ≥ Vleft`: the hull is `ψ`).

Axioms: `[propext, Classical.choice, Quot.sound]` (`check-output.txt`).
Build: `lake build` (run `lake exe cache get` in `.lake/packages/mathlib` first).
