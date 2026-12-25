# The Laurent form of the cheapest lift at three or more legs (Dec 25 2026)

Question (summary's open item 3, from the wordings thread §6): is the Gauss weight ψ(s) = exp(F(s)/G)
subadditive at three or more legs in the temperature range the release uses (G ≥ Vleft)? This decides
whether the plain Laurent form of the cheapest lift (one coefficient per degree) equals `sInfLog`.

## Answer: yes, at every number of legs, and the range is exactly sharp

**Theorem (compiled).** For every `TensorValuation F` (not only flats), every labelling y and every
number of legs, with 0 < G:

  ψ is subadditive  ⟺  F.g(y) ≤ G,   where F.g(y) = F(equality tensor)/log 2.

For a flat, F.g(y) = Vleft(y) (`vleftIdentity`), so the subadditive range is exactly the release's range
Vleft(y) ≤ G (the hypothesis in `PolynomialLeLog`, `PostForallTrueLeft`, `VleftIdentityLeRfl`). Hence the
Laurent form `sInf(mergedCostSet) = sInfLog` holds on the release's whole range, at any number of legs.

## Why (plain math)

**⇐ (this is in the release already).** `TensorValuation.expBound_68` in
`src/P/Framework/TensorValuations/LabelSpaceGeometry/ComapSubmodule.lean` proves exactly
exp(F(S+T)/G) ≤ exp(F(S)/G) + exp(F(T)/G) whenever F.g(y) ≤ G. The argument is a tensor-power trick:

1. (S+T)^{⊗n} is the sum of 2ⁿ products, one per subset A of the n copies; the product for A is
   isomorphic to S^{⊗k}⊗T^{⊗(n−k)} (k = |A|), so its value is k·a + (n−k)·b (a = F(S), b = F(T)).
2. The release's `add` axiom costs g·log 2 per binary sum. Summing the C(n,k) terms of class k in a
   balanced tree costs at most g·log 2·⌈log₂ C(n,k)⌉ ≈ g·log C(n,k); summing the n+1 classes costs
   O(g log n).
3. The binomial theorem: e^{(ka + (n−k)b)/g}·C(n,k) ≤ (e^{a/g} + e^{b/g})ⁿ. So
   n·F(S+T) ≤ n·g·log(e^{a/g} + e^{b/g}) + O(g log n). Divide by n, let n → ∞:
   exp(F(S+T)/g) ≤ exp(a/g) + exp(b/g). For G ≥ g, raise to the power g/G ≤ 1 (concave, zero at zero).

Nothing here uses the number of legs or flatness: the "free energy at temperature g" of a tensor
valuation is always subadditive. The two-leg case of PR 39 (ψ = rank^{g/G}) is the special case where F
is g·log rank.

**⇒ (sharpness, new).** With at least one leg, the qubit equality tensor is the sum of the two constant
product tensors (all legs 0, all legs 1). Each has value 0, so weight 1; the equality tensor has weight
2^{g/G}. Subadditivity forces 2^{g/G} ≤ 2, i.e. g ≤ G. So below the threshold subadditivity fails for
every tensor valuation with g > 0, on the smallest possible tensor. PR 38's counterexample (I₂ = the
two-leg equality tensor, flattening log-rank, G = 1/2 < g = 1) is this witness.

## Lean

Archive tree (Lean 4.34.1, Mathlib d13f23b), file `src/AbsoluteShtuka/LaurentFormRange.lean`, check
`LaurentFormRangeCheck.lean`, output `reports/laurent-form-range/check-output.txt`. All seven theorems
depend only on propext, Classical.choice, Quot.sound; no sorry.

| theorem | statement |
|---|---|
| `gaussSubadditive_of_g_le` | 0 < G, F.g y ≤ G ⇒ `GaussSubadditive X F G y` (any X, any legs) |
| `g_le_of_gaussSubadditive` | V nonempty, subadditive on qubit tensors ⇒ F.g y ≤ G |
| `gaussSubadditive_iff` | the two together |
| `sInf_mergedCostSet_eq_of_g_le` | Laurent form = `sInfLog` for F.g y ≤ G, T ≠ 0 |
| `Flat.gaussSubadditive_of_vleft_le`, `Flat.gaussSubadditive_iff_vleft_le` | same with Vleft (flats) |
| `Flat.sInf_mergedCostSet_eq_of_vleft_le` | Laurent form on the release's range, for flats |

## What changes

* Definition wording: "read at each prime by the cheapest lift along t = ℓ", with *lift* = Laurent
  polynomial Σ_m s_m t^m, is **correct on the release's whole range** (G ≥ Vleft), at any number of legs.
  The hull form ψ̂ (PR 39) is no longer needed there; it is still the right form below the range.
* The wordings memo's §6 open item is closed. The lean-anchor-gaps §3 statement "false in general" stays
  true only for G < F.g(y), which the release never uses.
* The "c₁ sub-multiplicative" claim for Laurent lifts holds with ψ itself on the range (ψ̂ = ψ there).
* Reading: on the range, exp(F/G) is a subadditive, sub-multiplicative, monotone weight on tensors, i.e.
  a Strassen-style upper functional raised to the power g/G. The temperature G ≥ g is the condition
  that the Gauss weight is a seminorm-like size on each coefficient space.

Not done: whether `isAlgClosedIsLocalRing` (tensor-power regularisation) sees any gap between monomial
and Laurent lifts below the range; irrelevant on the range since the two infima are already equal.
