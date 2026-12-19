# The existence equivalence, compiled, and why the minimal flat is not the Crofton flat

*Dec 19 2026. Built against github.com/AndrewVSutherland/alpoge-anon-claude @ 91ea0fd, project 11 (Lean 4.34.1,
Mathlib d13f23b from source, 9,074 jobs, no errors, no `sorry`). Files: `ExistenceEquivalence.lean`, `CroftonNoGo.lean`,
`Check.lean`, `check-output.txt`, `crofton_add.py`, `crofton_collinear.py` and their outputs.*

## Bottom line

1. **The equivalence is now one Lean theorem.** These five statements are equivalent:
   - the dyadic cycle lower bound (LB);
   - a 4-point non-tree valuation exists, for the threshold class `memUniv`;
   - a flat exists, for `memUniv`;
   - a 4-point non-tree valuation exists, for `memConst`;
   - a flat exists, for `memConst`.

   The theorem is `dyadicCycleLowerBound_tfae`. The headline form is `dyadicCycleLowerBound_iff_exists_flat : DyadicCycleLowerBound ↔ ∃ F : Flat, F.MemUnivCondition`. It uses only the standard axioms (propext, Classical.choice, Quot.sound).
2. **The equivalence does not use the hard theorem.** `dyadicCycleLowerBound` and `dualNumber_3` are not just unused: their modules are not imported, so they are absent from the environment the theorem is checked in. The proof uses `maxConditionMemUniv` (duality), `finsuppEqAdd` (placing the 4 points in the plane) and `notPosHdiam` (gadget comparison). The only new lemma is the class-inclusion monotonicity (`memConst.mem ⊆ memUniv.mem = univ`). So **the whole existence question is exactly LB.** `dualNumber_3` is the only new mathematics on the existence side, and nothing can route around it.
3. **The minimal flat is not the Crofton flat. The Crofton functional is not a flat at all.** It breaks the release's max-plus axiom `TensorValuation.add`. This is Lean-checked for every flat (`Flat.val_pairTensor_add_lt_crofton`), with the Crofton value computed outside Lean:
   - **Test tensor.** Take three legs at collinear, unit-spaced points. Let S = [z₀ = z₁] (leg 2 free) and T = [z₁ = z₂] (leg 0 free), with labels Fin 8.
   - **Every flat** gives S + T a value below 2 log 8 = 4.159. In fact the value is ≤ log 8 + 2 log 2 = 3.466. This follows from `add`, from the exact pair values F(S) = F(T) = log 8 (release lemma `logIdentity`), and from bounding the 3-leg equality tensor by a restriction of the path tensor.
   - **Crofton** gives |01|·log rank(0|12) + |12|·log rank(01|2) = 2 log 8. Both flattenings have rank 8.
   - The general version holds for every N > 4 and every tensor valuation (`TensorValuation.val_pairTensor_add_le`).
4. **Why: flats are tropical on sums, and Crofton averages.** The axiom F(S+T) ≤ max(F S, F T) + F(GHZ) makes a flat behave like the log of a *single* spectral point. Any positive average over lines of log flattening ranks is a sum of such points, so it overshoots on S ⊕ T-type tensors. The equilateral-triangle version fails already at N = 2 (`crofton_add.py`). It fails for every non-degenerate triangle at large N, because the half-perimeter exceeds the longer of two sides.

## What the earlier toy got right and wrong

Track 43 checked `mul`, `mono`, `const` and d = dist for the Crofton model on random tensors. Those checks are right. It also reported "`add` holds", which is wrong in general: random tensors don't hit the counterexample. These release facts hold for every flat, and they also hold for Crofton:
- the 3-point equality tensor has value log 2 · Vleft (`vleftIdentity`: half-perimeter);
- 2-leg tensors have value log rank · distance;
- convexity in positions holds (`polynomialGt`);
- translation invariance holds (`evalIdentity_10`).

That is why the two looked alike. The difference shows up only on sums of tensors that are expensive across different lines.

## Where this leaves "which flat is minimal"

- The minimal flat is chosen by Zorn's lemma inside K, the set of `memUniv`-monotone, positively homogeneous flats (`gEqF`, `FlatCondition_2.flatCondition`). There is still no formula for it.
- **New constraint.** Any formula must be max-plus on sums. Line integrals, and more generally positive mixtures of spectral points, are ruled out.
- **Natural next candidate.** A *supremum* over measures on lines, with a cost (a Legendre-type sup of ∫ log rank dμ − cost(μ)), keeps max-plus behaviour while d stays Euclidean. Not tested.
- OpenAI's minimal H (track 45) is ruled out as a Crofton integral for the same reason.

## Reproduce

Clone the release at 91ea0fd and copy `ExistenceEquivalence.lean` and `CroftonNoGo.lean` into `projects/11-abc-roth-subspace-class-groups/src/P/Framework/TensorValuations/`. Then run:

```
lake build P.Framework.TensorValuations.ExistenceEquivalence P.Framework.TensorValuations.CroftonNoGo
lake env lean Check.lean
```

On 4 cores the first build takes about 3.5 h. No Mathlib cache is reachable here.

`CroftonNoGo.lean` imports only modules that are already in the absolute-shtuka-extract repo. `ExistenceEquivalence.lean` needs existence-side modules that the extract leaves out, so it builds only against the release.
