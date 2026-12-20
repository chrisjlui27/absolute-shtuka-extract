# Piece 3 of the prime-ranking object: the compatibility, stated, tested, and placed in the literature

*Dec 19 2026, thread "Pin down the global prime-ranking object", follow-up to `../prime-ranking-object-memo.md`. Scripts in this folder: `reduction_test.py` → `reduction-out.txt`, `lift_counting.py` → `lift-out.txt`. Lean: extract `src/AbsoluteShtuka/PrimeRankingPiece3.lean`.*

## 0. Short answer

Piece 3 splits into two parts. Neither is new mathematics.

- **3a, faithful reduction.** Off the ranking divisor, reduction mod pⁿ commutes with sums and intersections. For classical lattices this is a theorem, not an extra axiom. It holds at depth n exactly when p does not divide the saturation index. The size of the failure is a **truncation of the ranking divisor**, Σ_i min(n, v_p(d_i)). So pieces 2 and 3a are one object. In the literature this is the *good reduction* or *lucky primes* of a subspace arrangement (§3).
- **3b, one global lift.** A single global object reduces to the local models at almost all primes of the window, at a cost that does not grow with the number of primes. A counting argument shows this forces the local models to be the reductions of one global object, up to the exceptional set. That is the standard notion of an *integral model* / *spreading out*. In the release it holds by construction: the local models are the residue geometries `A.res p` of one geometry A. The one non-classical ingredient is that each local model is the Gaussian **digit** model of Witt depth n, and it lifts with cost linear in depth, (j+1)·κ·z.

**Verdict.** We have reconstructed and explained a useful abstract piece of abc's proof. It is not a new notion. The prime-selection half of Alpöge's proof is:

- an integral model (3b), plus
- its good-reduction locus, which is the support of the torsion divisor (2 + 3a), plus
- the product-formula budget (2), which bounds that divisor.

Each piece is classical. The decomposition is clean and, as far as we can find, nobody has written it down for this proof. What stays new is the same as before:

- that the Witt-depth digit model spreads out over all window primes from one global object (the Witt part of 3b);
- the existence step (dualNumber_3).

## 1. Piece 3 stated on its own

Setting: a lattice Λ ≅ ℤ^N, and admissible subspaces U ⊆ ℚ^N represented by saturated sublattices U^sat = U ∩ Λ. For a prime p and depth n, let red_{p,n}(U) be the image of U^sat in Λ/pⁿΛ ≅ (ℤ/pⁿ)^N. It is free of rank rk U.

**(3a) Faithful reduction.** For admissible U, U′ and every p outside supp D(U,U′):

- red_{p,n}(U ⊔ U′) = red U + red U′, and
- red_{p,n}(U ⊓ U′) = red U ∩ red U′,

for all n ≥ 1. By induction over a formula tree, if p avoids the divisor at every node, reducing the value of any lattice formula equals evaluating the formula on the reductions.

**(3b) Global lift.** Local models 𝒥_p are given at the window primes p ∈ S, for example the depth-n digit filtrations. There is one global admissible object y, of degree −deg y ≤ K, with red_{p,n}(y) = 𝒥_p (or ε-close in rank) for all p ∈ S outside an exceptional set of proportion ≤ ε. The cost K does **not** depend on #S.

In the release these are `zModMembership_8`'s closeness bound |rank_global − rank_digit model at P| ≤ size·6/Q⁴ (3a, approximate) and `lift_spec` / `arithmeticInProof_60` with cost (j+1)·κ·z and exceptional proportion t⁻⁵ (3b).

## 2. Tests on classical lattices

**3a theorem (plain proof).** Let T = (U+U′)^sat/(U+U′), finite with elementary divisors d_i, the nonzero Smith invariants of the stacked basis matrix.

- red(U+U′)^sat = red U + red U′ + pⁿ-part. The image of U+U′ in Λ/pⁿ has index |T_p / pⁿT_p| = p^{Σ min(n, v_p d_i)} in the image of (U+U′)^sat, which is free of rank rk(U+U′).
- red(U∩U′) ⊆ red U ∩ red U′. Since |red U ∩ red U′| = |red U|·|red U′| / |red U + red U′|, the meet has excess exactly the same number.

So both commute ⇔ T_p = pⁿT_p ⇔ p ∤ |T| ⇔ jd_p(U,U′) = 0, for every n. At n = 1 the deficit is the number of elementary divisors divisible by p, which is the "depth-1 defect e" from the function-field memo. As n → ∞ it rises to the full length jd_p. **Witt depth sees the ranking divisor truncated at n.**

**Numerics** (`reduction_test.py`):

- 300 random pairs of saturated sublattices of ℤ³ of ranks 1–2;
- p ∈ {2, 3, 5, 7}, n ∈ {1, 2, 3}, with subgroups of (ℤ/pⁿ)³ enumerated by brute force;
- 3,000 (pair, p, n) checks, 477 of them with a nonzero predicted deficit.

Results:

| Check | Passed |
|---|---|
| join size = n·rk(U+U′) − Σ min(n, v_p d_i) | 3000/3000 |
| meet size = n·rk(U∩U′) + Σ min(n, v_p d_i) | 3000/3000 |
| commutes ⇔ p ∤ \|T\| | 3000/3000 |

**3b counting** (`lift_counting.py`). Take lines in ℚ² (r = 1, N = 2), with the local model at p a point of P¹(F_p). The lifts form a lattice of covolume Π_S p, so the cheapest lift has height ≈ (Π p)^{1/2}. In general, at least H^N saturated rank-r lattices of height ≤ H are needed to hit Π|Gr(r,N)(F_p)| ≈ Π p^{r(N−r)} independent targets. That forces log H ≥ (r(N−r)/N)·Σ_S log p for a positive proportion of choices, and allowing an ε-exceptional set does not change the linear growth.

| #S | Σ log p | ½Σ log p | random local models: mean log H | reductions of one line (2,7): log H |
|---|---|---|---|---|
| 1 | 4.6 | 2.3 | 1.5 | 1.95 |
| 8 | 38.0 | 19.0 | 18.4 | 1.95 |
| 64 | 353.8 | 176.9 | 176.3 | 1.95 |

So a lift cost independent of #S, as in the release, is possible only when the local models are reductions of one global object.

**Lean** (`PrimeRankingPiece3.lean`; no sorry; axioms propext / Classical.choice / Quot.sound). On the bad-prime Sylvester pair:

- `syl_map_det`: the reduced determinant is 11 in ZMod p.
- `reduction_faithful_iff`: the reduced rows span (ZMod p)⁵ ⇔ p ≠ 11.
- `faithful_iff_unranked`: reduction is faithful at ℓ ⇔ classicalDefect ℓ = 0.

This is 3a ⇔ piece 2 on the example.

## 3. Literature check

| Notion | Where | Relation to piece 3 |
|---|---|---|
| Good / lucky primes of a hyperplane or subspace arrangement: primes where the intersection lattice of the reduction mod p equals the one over ℚ; all but finitely many primes qualify | Athanasiadis's finite field method (1996), building on Crapo–Rota; Björner–Ekedahl, *Subspace arrangements over finite fields* ([arXiv math/9612217](https://arxiv.org/abs/math/9612217)); Kamiya–Takemura–Terao lcm-period; Palezzato–Torielli, *Combinatorially equivalent hyperplane arrangements* ([arXiv 1906.05463](https://arxiv.org/pdf/1906.05463)): A ∼ A_p ⇔ p ∤ ρ₀ (Cor. 7.9) | **3a is this notion**, for the finitely many subspaces a proof uses. Our deficit formula gives the bad set as the support of the saturation-index divisor. |
| Flatness and Tor-vanishing of the integral closure; specialisation of ℤ-points of Grassmannians (Gr(ℤ) = Gr(ℚ) by properness) | Standard (EGA IV) | 3a is Tor₁(T, ℤ/pⁿ) = 0 for the exact sequence 0 → U∩U′ → U⊕U′ → U+U′ → 0. |
| Spreading out / integral models: an object over ℚ extends over ℤ[1/N] and has good reduction outside N | EGA IV §8 | **3b is this notion**. The counting shows nothing weaker achieves a #S-independent cost. |
| Greenberg's approximation theorem: solutions mod pⁿ lift to ℤ_p solutions | Greenberg 1966; [Artin approximation survey, arXiv 1506.04717](https://arxiv.org/pdf/1506.04717) | Per-prime and depth-direction only. It does not give one global object for many primes, so it is **not** the relevant notion. |
| Λ-rings: commuting Frobenius lifts at every prime = descent data from ℤ to "F₁" through big Witt vectors | Borger, *Λ-rings and the field with one element* ([arXiv 0906.3146](https://arxiv.org/abs/0906.3146)) | The closest known notion for the **Witt part of 3b**: one global structure whose p-adic Witt/Frobenius data at every p are compatible. This is a lead and has not been checked against the release's digit model. It echoes our early Habiro/Λ-ring unifier note (track 3). |

Nothing found states the full package of budget, Markov over a window, faithful reduction and one-prime Liouville together. Heath-Brown's p-adic determinant method comes closest in shape (see `../angle-literature-hints.md`).

## 4. What this means for the Definition

- The three-piece candidate collapses to two:
  - (i) the Witt translation base;
  - (ii) an **integral model with Arakelov degree**. Its torsion divisor ranks primes (2) and marks exactly where reduction stops being faithful (3a).
- The only part not covered by classical notions is the requirement that the local Witt-depth digit models are the reductions of global lifts at cost (j+1)·κ·z. That requirement is a Witt-vector spreading-out condition, and Borger's Λ-structures are the natural known candidate to compare against next.
