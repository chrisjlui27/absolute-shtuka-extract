# The global prime-ranking object: synthesis (Dec 19 2026)

*Thread "Pin down the global prime-ranking object". Four parallel angle memos in this folder (`angle-source-axioms.md`, `angle-existence-delta.md`, `angle-literature-hints.md`, `angle-ff-gaussian.md`) plus this synthesis, a random stress test (`synthesis/`), and a Lean file in the extract (`src/AbsoluteShtuka/PrimeRanking.lean`, see §5 for its build status).*

## 0. Short answer

The object that ranks primes is **the torsion divisor of an adelic lattice, priced by its Arakelov degree**. Concretely:

- The ranking object is a degree `deg` on the lattice of (step-generated) subspaces of a global ℚ-structure, with deg ≤ 0. Each prime ℓ also carries a join defect jd_ℓ(U,U′), the ℓ-adic length of the torsion of (U+U′)^sat / (U^sat + U′^sat). The two are tied by **saturated supermodularity**:

  deg U + deg U′ + Σ_ℓ log ℓ · jd_ℓ(U,U′) − C ≤ deg(U⊔U′) + deg(U⊓U′).

- The **rank** of a prime ℓ is its weight in the divisor D = Σ_nodes Σ_ℓ jd_ℓ · [ℓ], summed over the joins and meets in the finitely many lattice formulas the proof uses. A prime is good if it sits in the window [J¹⁰, 2J¹⁰], its weight in D is below η, ℓ ∤ M and ℓ ≠ q. Markov plus the union bound show such a prime exists, because log-deg D ≤ Σ (C − deg U − deg U′).
- This is **classical Arakelov geometry**. It is Schmidt's 1967 height inequality H(U+U′)H(U∩U′) ≤ H(U)H(U′), refined place by place (Struppeck–Vaaler 1990). For Euclidean lattices it is an exact identity, with C = 0 and a non-negative archimedean "angle" term. The release's C = 4·|ι| is a bookkeeping constant: its abstract degree has no infinite place, so the 4 absorbs both the angle term and the shear cost.

**Consequence for the Definition hunt.** The ranking object is not where anything new lives. A full candidate Definition has three pieces:

1. the Witt translation base (track 49), which handles elimination;
2. a prime-ranking degree (this memo), which chooses the prime;
3. a **compatibility**: at every prime outside supp D, reducing the global lattice mod ℓⁿ reproduces the local Witt-depth-n digit model. In the release this is `lift_spec` and `zModMembership_8`'s closeness bound.

Pieces 1 and 2 are known mathematics. The abc content on this side sits in the global `liouville` inequality, which is transferred to the chosen prime, and in piece 3. What remains new is piece 3 and the existence step (dualNumber_3).

## 1. What each angle found

| Angle | Finding | Memo |
|---|---|---|
| Source axioms | `ArakelovDegree` has 9 fields. Ranking needs only `nonpos` plus `degBoundInProof` (from `rationalImage` at [[1,1],[0,1]], `cut`, `directSum`, deg ⊥ = 0) and `summable`. `liouville` additionally needs `act`, the q-structure and the move(z) twist. jd_ℓ is fixed by A's `pl`/`realize`. deg is a Hahn–Banach/Farkas choice (`nonempty_arakelovDegree`), so it is not canonical. | angle-source-axioms.md |
| Existence Δ_ℓ | jd_ℓ is **not** a submodularity defect of Δ_ℓ, because Δ_ℓ is additive. Its existence-side counterpart is the gap J − Δ_ℓ: the naive column lattice against its saturation (`grpOverEqENNReal`, `eNNRealBound_34`). Summability chain: C.liouville → logBound_135 → Hahn–Banach sandwich → star → primeDefectBound → degree exists → degBoundInProof. | angle-existence-delta.md |
| Literature + hints | Exact Euclidean identity confirmed with proof and numerics. Ancestors: Schmidt 1967, Struppeck–Vaaler 1990 ("Thue–Siegel principle"), Bost slopes, Chen–Moriwaki. The *selection shape* (one prime in a range, avoiding divisors of a bounded integer) is Heath-Brown's p-adic determinant method (2002). The *transfer shape* is Bombieri's Thue–Siegel principle. No classical source packages budget + Markov + one-prime Liouville together. Public: Tau Ceti ArakelovDegrees targets and the reading edition's `HeightScoreSubmodularity.lean` state the same inequality. Nothing from Alpöge on selection. | angle-literature-hints.md |
| Function field + Gaussian | On P¹ the identity is exact, with the torsion divisor of 𝒰+𝒰′ ⊂ Oⁿ. For resultant data it equals div Res. Constant coefficients give an empty divisor, so every place is good, which matches track 47. The Gaussian `normal` field is **transfer only** (rank distance at a fixed good prime) and excludes no prime. | angle-ff-gaussian.md |

## 2. The candidate definition, stated

**Definition (prime-ranking degree).** Let L be a lattice with an admissible sublattice closed under ⊔ and ⊓. A prime-ranking degree on L consists of:

- deg : L → ℝ;
- jd : Primes × L × L → ℝ≥0, log-summable over ℓ for admissible pairs;
- a constant C,

such that admissible elements satisfy

- deg ≤ 0, and
- deg a + deg b + Σ_ℓ log ℓ·jd_ℓ(a,b) − C ≤ deg(a⊔b) + deg(a⊓b).

**Classical instance.** L = rational subspaces of ℚⁿ, deg U = −log covol(U∩ℤⁿ), jd_ℓ the ℓ-length of ((U+U′)∩ℤⁿ)/(U∩ℤⁿ + U′∩ℤⁿ), and C = 0.

**Release instance.** L = A.M.Sub ι, admissible = step-generated, jd = `localJoinDefect`, C = 4|ι|. This is proved for every ArakelovDegree of every geometry (§5).

**Selection theorem (generic).** Take finitely many admissible pairs, M ≠ 0, and primes all ≥ m > 1. If Σ(C − deg a_i − deg b_i)/(η log m) + log|M|/log m < #s, then some prime in s divides no M and has every jd ≤ η.

## 3. Tests

**Lean (§5).** Four results:

- the abstract definition, its budget, Markov and selection theorems;
- `ofArakelovDegree`: the release's degree *is* an instance;
- on the bad-prime-11 data, the Sylvester determinant is 11, so the classical torsion divisor of the Sylvester pair is exactly [11];
- the criterion fails at 11 (`not_goodAt_eleven`), and any prime the criterion supplies there has classical rank 0 (`criterion_prime_unranked`).

**Numerics** (`synthesis/stress_ranking.py` → `stress-out.txt`). The test used 120 random cases: coprime pairs of integer polynomials of degree 2–4 with coefficients in [−3,3], g ∈ {1,2}, k ∈ {8,12}, n = 1, window primes 11..61, using the track 38 exact engine. 8 more cases timed out at 20 s and were skipped.

- **(S) Every criterion-bad prime lies in the join-defect support: 120/120.** 52 cases had nonempty support and 19 had a bad prime.
- The support over-approximates. Many supported primes are still good, which is consistent with the release, whose exceptional set is a Markov over-estimate.
- (R) The sibling's sharper rule "bad ⇔ ℓ ∈ supp and g·e_ℓ·τ ≥ 1/k" held in only 111/120. It over-predicts on (3,3)-degree pairs with g = 2 (8 cases). It under-predicts once, for the reducible u₂ = x(x+3) at ℓ = 13. So the threshold depends on more than e_ℓ, and only the containment (S) is robust.

The earlier hand-picked table (`ff-gauss/`, 6 ℤ cases and 6 F_q[t] cases including Pell) also had (S) throughout. Pell needs the compactified module: the defect sits against the line at infinity.

## 4. What this settles and what stays open

**Settled (our reading, plus the checks above):**

- The ranking is the classical torsion divisor.
- Its price is the Arakelov degree.
- Selection is generic.
- The Gaussian law and Witt depth play no part in ranking.

**Open:**

- (a) Do the release's selection formulas (zModMembership_8's 𝒲) contain Sylvester-type pairs, so that the classical divisor is literally part of its exceptional set? Today this is only shown to have the same shape.
- (b) Piece 3, the compatibility "global reduction = local digit model off supp D", as a stand-alone axiom: can it be stated without the AGG machinery, and does it follow from (1)+(2) for a classical Euclidean lattice? This is the natural next step.
- (c) Is deg canonical up to bounded error? In the classical case it is −log covol. In the release it is a Hahn–Banach choice.

## 5. Lean status

Compiled Dec 19 2026 in the extract (Lean 4.34.1, Mathlib d13f23b, 9,738 jobs), branch `claude/project-thread-48tz4q`: `src/AbsoluteShtuka/PrimeRanking.lean` and `PrimeRankingCheck.lean`. No `sorry`, no warnings in the new files; every headline theorem depends only on `[propext, Classical.choice, Quot.sound]` (`reports/prime-ranking/check-output.txt`, copy in `synthesis/lean-check-output.txt`). Theorems: `PrimeRankingDegree.{budget, card_bad_mul_le, exists_good_prime}`, `ofArakelovDegree`, `release_budget`, `syl_det`, `classicalDefect_ne_zero_iff`, `bad_prime_is_ranked`, `criterion_prime_unranked` (the last is conditional on the criterion, as in `criterion_prime_ne_eleven`).
