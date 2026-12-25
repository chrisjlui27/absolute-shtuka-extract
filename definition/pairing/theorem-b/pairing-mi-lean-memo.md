# Theorem B in Lean: the pairing is at most the mutual information

*Dec 25 2026. Thread "Formalize the pairing bound in Lean". Follows `research/pairing-mi-clause/` (memo §2, Theorem B). Branch `claude/project-thread-un1ptp` of `absolute-shtuka-extract`, folder `definition/pairing/PairingBound/`.*

## Bottom line

**Theorem B now compiles end to end.** For every entropy cone `X` of Sernau's refactor (`lsernau/abc-lean` @ `6b1a33c`, Lean 4.36.0, Mathlib v4.36.0) and all local variables `Z`, `Z'`:

```
ModP.inner_info_le_mutualInfo' :
  ⟪info X Z, info X Z'⟫ ≤ entropy Z + entropy Z' - entropy (pair Z Z')
```

No `sorry`; every theorem depends only on `[propext, Classical.choice, Quot.sound]` (20 statements in `definition/pairing/check-output.txt`). `lake build PairingBound CheckPairing`: 18,337 jobs, about 1,100 new lines. Nothing in the memo's hand proof turned out wrong. Steps 2 to 4 were hand proofs this morning; all of them are now compiled. One step was replaced by a simpler one (below).

## What compiles, by step of the memo

| memo step | Lean | file |
|---|---|---|
| 1. cone step with slack | `inner_info_add_entropy_le_add_sqrt` (PR 35) | `Slack.lean` |
| n copies on disjoint sites | `pairing_powMap`: s(κⁿ, κ'ⁿ) = n·s; `entropy_powMap` | `Tensor.lean` |
| 3. uniform Z: limit argument | `pairing_le_of_codingAt` | `Coding.lean` |
| 4. any Z: limit argument | `pairing_le_mutualInfo` | `Coding.lean` |
| 2. second-moment colouring lemma | `expect_sum_abs_sub_le` (random colouring, 𝔼 Σₘ dev ≤ √(M q ΣQ)) | `InfoTheory/Colouring.lean` |
| second moments, Chebyshev on Γⁿ | `expect_sq_sum`, `prob_le_of_expect_sq` | `InfoTheory/SecondMoment.lean` |
| typical sequences | `prob_typical_le` (product formula for P(Yⁿ|Zⁿ), Chebyshev: bad mass ≤ V/(nδ²)) | `InfoTheory/Typical.lean` |
| 3. exact coupling on a fresh site | `exists_balanced_card_ne_le`, glued over fibres: `exists_coupling` | `InfoTheory/Fano.lean`, `OneShot.lean` |
| 3. Fano | `condEntropy_le_prob_ne_mul_log_add`: H(W|Y) ≤ P(W ≠ g(Y)) log M + log 2 | `InfoTheory/Fano.lean` |
| coding lemma (assembly, ε–n bookkeeping) | `codingLemma` | `InfoTheory/CodingLemma.lean` |

How the pieces fit. All information theory is isolated in one cone-free statement, `ModP.CodingLemma`: for a balanced κ (uniform Z) and any κ' on a finite set Γ, and every ε > 0, there are n, M and ω : Γⁿ × Fin M → Fin M with (κⁿ, ω) balanced (ω exactly uniform and exactly independent of Zⁿ), log M ≥ n(H(κ'|κ) − ε) and H(ω | κ'ⁿ) ≤ nε. `Coding.lean` proves Theorem B from it using only the cone lemmas, and `InfoTheory/` proves it. Pairings and entropies are computed on Sernau's information families over a finite Γ (`infoComp`), which makes "n independent copies" a product of finite sets rather than a statement about sites.

## The choice met, and how it closed

**Step 4 (non-uniform Z): type classes vs the coding lemma again.** The memo replaces Zⁿ by U = (index in its type class mod M), which needs lower bounds for type-class sizes. A second route: U = the ω of the coding lemma applied with nothing to be independent of (κ constant). Then H(U | Zⁿ) ≤ nε by the lemma and H(Zⁿ | U) ≤ 2nε by the chain rule, which is all Step 4 needs. Both are correct. The second needs no method of types, so one information-theoretic statement serves Steps 3 and 4. **Closed in favour of the second**; the type-class route was not formalised and is not needed.

**Typicality: law of large numbers vs Chebyshev.** Only Chebyshev is used (variance V of the conditional surprisal), so the error per copy is explicit: O(exp(−nε/4) + V/(nε²) + 1/n).

## Small points found on the way (not errors)

* The memo's Step 4 needs one extra entropy inequality, H(Yⁿ | U) ≥ H(Yⁿ | Zⁿ) − H(U | Zⁿ), via "conditioning on more reduces entropy". Sernau's library had only the unconditional form; `condEntropy_pair_le` adds it.
* Steps 3 and 4 need nothing from the cone beyond PR 35's four lemmas plus `info_pair`, `inner_prod`, `infoComp_comap` and `norm_infoComp_sq`. In particular no new axiom of the layer is used: the bound is a theorem of Sernau's `EntropyCone` class as it stands.
* The coding lemma is stated with values of κ' in any type. It reduces to finitely many values by replacing κ' with a representative map (`condEntropy_congr`).

## What this does not touch

The open questions of the clause memo are unchanged: whether s = I (flatness, open at frequent carries), the lower bound L, and Rokhlin-metric embeddings. Theorem B is the "at most" half, which is the half the abc proof uses.

## Build

`definition/` of the repository; `lake exe cache get` inside `.lake/packages/mathlib` (cache.mathlib.org is allowed), then `lake build PairingBound CheckPairing` (about 4 min after the cache; the lakefile now globs `PairingBound.+`). Axiom report: `lake env lean CheckPairing.lean`.
