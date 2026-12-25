# abc with a Wieferich (ramification) term

Machine check of the main step of `research/definition-predictions/definition-predictions-memo.md`
(project files, Dec 25). Lean 4.36.0, Mathlib v4.36.0. `AbcStatement` is word for word
`Statements.abc` of `lsernau/abc-lean` @ `6b1a33c`, which that tree proves; here it is a hypothesis,
so this package builds on Mathlib alone.

**Theorems (`src/WieferichAbc/Basic.lean`).**

- `abc_wieferich`: assume abc. For `ε > 0` there is `K` (the same as for abc) such that for coprime
  `0 < a < c`, `L ≥ 1`, and `c^L − a^L = (c − a)·E·T` with every prime of `E` dividing `T`,
  `c^L ≤ K·(rad(a(c−a)c)·L·c^(L−1)/E)^(1+ε)`.
- `abc_wieferich_prime`: the case `L = P − 1`, `E = P^e` for an odd prime `P ∤ c − a` with
  `P^(e+1) ∣ c^(P−1) − a^(P−1)`. The Wieferich depth `e` of `a/c` at `P` is saved from the radical.

The proof applies abc to the Kummer pullback `a^L + (c^L − a^L) = c^L`
(`radical_pullback_dvd`, `pow_sub_pow_le_real`). No Belyi map is used. Taking logarithms and
`ε = η/L` gives `(1 − η)·log c + Σ_P e_P·log P ≤ (1 + η/L)·log rad(abc) + log L + log K`.

Axioms: `[propext, Classical.choice, Quot.sound]` (`check-output.txt`).
Build: `lake build` (with `lake exe cache get` in `.lake/packages/mathlib` first).
