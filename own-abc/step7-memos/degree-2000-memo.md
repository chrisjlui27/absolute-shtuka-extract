# Step 7, part C: the estimates at 2000 and the prime selection that uses them

*Dec 27 2026. Part C of the step-7 pass (brief: `research/step7-core/BRIEF.md`). Lean files:
`own-abc/OwnAbc/S07Degree/Degree2000.lean`, `Selection.lean`, `PrimeSets.lean`, audit output in
`own-abc/OwnAbc/S07Degree/audit-output.txt`. All three files compile with `lake env lean` (Lean 4.34.1). No `sorry`,
no new axiom. `#print axioms` gives `propext, Classical.choice, Quot.sound` on every theorem below.*

## 0. One thing about the audit first

`#audit_ours` cannot reach 0 for any theorem whose **statement** names the degree-bound fields. The release's
`BinaryForms` vocabulary (`E.ringHomBound`, `fiber`, `sections`, …) is built from definitions whose bodies use
release theorems. Our `assemble` is just the structure constructor, and it already shows **780** repository theorems (861 when
projections are counted). `NumberFieldAlgebraMapCondition.mk` has the same 780 by itself. Audit.lean also counts the projections of `Prop` structures
(e.g. `OrderReductionHypotheses.k`) as theorems. Those are field accessors.

So in these files I added `#audit_proof c`. It reports the repository theorems in the closure of `c` that the
statement's vocabulary does not already reach. The vocabulary is the closure of the constants in `c`'s type, with
structure constructors included and projections not counted. "Ours" below means **0 beyond the vocabulary**, plus
the plain `#audit_ours` = 0 wherever the statement allows it. Imported sizes are given both ways:
full closure / beyond the vocabulary. (Correction C1 below.)

## (a) Status table

### Part 1: the degree bound at 2000

| name (Lean) | plain math | status | size (full / proof) | source |
|---|---|---|---|---|
| `OwnAbc.S07Degree.assemble` | the ten fields give `NumberFieldAlgebraMapCondition C` | **ours** | 780 / **0** | §(b)1 |
| `OwnAbc.S07Degree.gaussian_cap` | `(3 + 4√3)π ≤ 2000` | **ours** | **0** / 0 | §(b)1 |
| `OwnAbc.S07Degree.degreeBound_of_estimates` | the bound at 2000 from the base estimates at their own constants plus the six derivation lemmas: the whole constant bookkeeping | **ours** | 780 / **0** | §(b)1 |
| `degreeBound_imported` (= `degLog_2`) | the same, fed with the release's lemmas | imported | 2,476 / 1,636 (`degLog_2`: 2,485 / 1,645) | — |
| `gaussianRealIdentity_8` | E[Z⁴] = 3 | imported, understood | 3 / 3 | textbook |
| `finInlBound` | field `filterLocal` at `C ≥ (3+4√E Z⁴)π` | imported, understood on paper modulo the Gaussian rank law | 731 / 315 | §(b)2.1 |
| `degLog_3` | field `box` at `C ≥ 96` | imported, structure understood (96 = 24·4); the box lemma `stepBoundInProof_10` not read | 884 / 465 | §(b)2.2 |
| `eNNRealToRealNonneg` | `LogDegCondition 90` (base) | imported, not understood (90 traced in gap5; `logLeDeg` not read) | 1,464 / 924 | §(b)2.10 |
| `logBound_58` | `LogCondition_6 90` (base, twisted) | imported, not understood | 1,460 / 923 | §(b)2.10 |
| `mulLeMulOfNonnegRightMulNonneg` | `PrimesIsCoprimeCondition 200` (base, "star") | imported, not understood | 1,697 / 983 | §(b)2.10 |
| `FromColsCardSumTheory.oneLeLog_4` | row-polynomial defect ≤ mean·log x + 160 R² log 2R | imported, not understood | 910 / 491 | §(b)2.10 |
| `hpSumLeSum` | field `goodReduction` at `C ≥ 90` | imported, not understood | 1,683 / 883 | §(b)2.6 |
| `fixedSizeLe` | `box C₀ ⇒` field `clsInProof_5` at `18C₀ + 33` | imported, not understood (field unused by abc) | 1,617 / 1,040 | §(b)2.3 |
| `massFin` | `LogDeg C₀ ⇒` field `node` at `16C₀ + 416` | imported, constants understood (gap5); field unused by abc | 1,661 / 863 | §(b)2.7 |
| `finInProof_7` | `LogDeg C₀ ⇒` field `stepBoundInProof_2` at `C₀ + 96` | imported, not understood | 1,626 / 834 | §(b)2.8 |
| `lowGam` | `(LogSupp C₁, star C₂) ⇒` field `clsInProof` at `8C₁ + C₂` | imported, not understood | 931 / 233 | §(b)2.4 |
| `dataShare` | `(LogSupp C₁, star C₂) ⇒` field `clsInProof_3` at `4C₁ + C₂ + 10` | imported, not understood | 1,068 / 370 | §(b)2.5 |
| `finRangeInProof` | `(star, LogSupp, poly) ⇒` field `clsInProof_4` at `C₁ + 8C₂ + 2C₃ + 329` | imported, not understood (field unused by abc) | 1,793 / 1,079 | §(b)2.9 |

(Leaf sizes overlap heavily. They share the `ArakelovDegree` and `BinaryForms` calculus, so they do not add up.)

### Part 2: the selection skeleton

| name (Lean) | plain math | status | size (full / proof) | source |
|---|---|---|---|---|
| `OwnAbc.S07Degree.goodPrimeSelection_of_inputs` | `maxIdentity_39_of` + `arithmeticCondition_19_of` re-done: steps 1–10 of §(b)3 | **ours** | 69 / **0** | §(b)3 |
| `hyp_facts`, `logJ_le_t`, `scaleData`, `windowSizes`, `big_t`, `tol_le` | the arithmetic of the skeleton: regime facts, log J ≤ t, the scale package, the window sizes in [t², 2J] with 100n·#𝔖 ≤ t³, 10⁶(M+1)³ ≤ Q²⁰⁰, Q¹² ≤ geometryRule | **ours** | **0** / 0 each | §(b)3 |
| `OwnAbc.S07Degree.preTol_of` | `preTol` = transfer ∘ (choose q, p) ∘ formula bounds | **ours** | 69 / **0** | §(b)3 |
| `goodPrimeSelection_imported` | the skeleton with the release's inputs | imported | 12,739 / 11,800 | — |
| `goodPrimeSelection_of_geometry` (release) | same statement | imported | 12,745 / 11,806 | — |
| `rootPrimeData_of_lifts` (`hL`) | lift data with prescribed window sizes | **part A's input** | 11,045 / 10,084 | part A |
| `scaleChoice` | the scale t (§9) | imported, understood (other thread) | 3 / 3 | §9 |
| `nonempty_arakelovDegree` | every geometry has a degree | imported (step 6) | 1,222 / 799 | step 6 |
| `degLog_2` | the bound at 2000 | see part 1 | 2,485 / 1,645 | part 1 |
| `forAllDataLeRules` | the rule formulas have bounded atoms, Σ size ≤ 35m³ | imported, understood on paper (bookkeeping) | 23 / 22 | §(b)3 step 9a |
| `filterVarArithmetic` | choose q, then p, and the relative-inequality data at q, so that every formula's rank moves by ≤ size·ε at p | imported, partly understood (see (d)1) | 3,596 / 2,617 | §7.1–7.4 of part1-steps-6-7 |
| `maxIdentity_55` | transfer: the rules-sum inequality at p from closeness at p (`sumLeRel`, `relLeAdd_2`) | imported, understood on paper (§7.5 "Transfer", [S]) | 123 / 54 | §(b)3 step 9c |
| `PrimeSets.mono, and2, andFin, pigeon, all` | exceptional-prime calculus: monotone, union bound, finite union bound, pigeonhole, empty set | **ours** (release statements `PrimesCondition_5/7/6`, `PrimesCardCondition_9/8`) | **0** / 0 | §(b)4 |
| `PrimeSets.markov` | Lemma 7.1.2 (Markov over primes), release statement `PrimesLogCondition_10` | **ours** | **0** / 0 (release `filterNotLt`: 2) | §(b)4 |
| `PrimeSets.divisors` | Lemma 7.1.3 (≤ 2T window primes divide u; elsewhere u is a unit mod Pⁿ), release statement `ExpIsUnitCondition_2` | **ours** | **0** / 0 (release `filterPrimes_4`: 3) | §(b)4 |

Overlap with part A: `goodPrimeSelection_of_geometry` minus `rootPrimeData_of_lifts` = **1,700** repository
theorems (degree bound, degree existence, q/p choice beyond what the lifts already contain, transfer, skeleton);
`preTol` minus the lifts = **888**. Most of preTol's closure is shared with the lift family.

Deeper sizes, for the not-understood list. These are pieces of `filterVarArithmetic`, all overlapping:
`existsDepFinrankBound` (choice of q) 3,423 / 2,445; `zModMembership_8` (choice of p) 2,955 / 1,993;
`HasFDerivAtFderivCondition.eval` (formula induction, i.e. join step + atom closeness) 2,451 / 1,610;
`logLeLevel` (Liouville estimate 7.4.1) 2,074 / 1,493; `maxConditionCardCondition` (the 16-part exceptional-prime
bundle) 2,303 / 1,476. Of its 16 parts, the 7 elementary ones are now ours (`PrimeSets`). The weight sits in the other 9.
`sumLeRel` 43 / 42, `relLeAdd_2` 72 / 4.

## (b) Plain math newly written

### 1. The bound at 2000 is constant bookkeeping (ours: `degreeBound_of_estimates`)

`NumberFieldAlgebraMapCondition C` = `0 ≤ C` plus nine estimates E1–E9, each with `C` in an error term. The release
proves base estimates at fixed constants and derives the rest with linear thresholds:

| field | estimate | derived from | threshold |
|---|---|---|---|
| `filterLocal` | E1 `InlBoundCondition` | Gaussian | (3 + 4√3)π ≈ 31.1 |
| `box` | E2 `LogPrimesLogCondition` | base | 96 |
| `clsInProof_5` | E3 `SubgroupEquivPrimesCondition` | box(96) | 18·96 + 33 = 1761 |
| `clsInProof` | E4 `IsCoprimeLogCondition` | LogSupp(90), star(200) | 8·90 + 200 = 920 |
| `clsInProof_3` | E5 `IsCoprimeSuppCondition` | LogSupp(90), star(200) | 4·90 + 200 + 10 = 570 |
| `goodReduction` | E6 `EvalPrimesCondition` | base | 90 |
| `node` | E7 `IsCoprimeMassCondition` | LogDeg(90) | 16·90 + 416 = 1856 |
| `stepBoundInProof_2` | E8 `PrimesLogCondition_3` | LogDeg(90) | 90 + 96 = 186 |
| `clsInProof_4` | E9 `SupportMonomialDataCondition` | star(200), LogSupp(90), poly(160) | 200 + 720 + 320 + 329 = 1569 |

Proof of the bound at 2000 (Lean `degreeBound_of_estimates`, all steps ours):
1. E[Z⁴] = 3 (input `gauss`). So the E1 threshold is (3 + 4√3)π ≤ 11·4 = 44 ≤ 2000 (`gaussian_cap`: √3 ≤ 2, π ≤ 4).
2. Each other threshold in the table is ≤ 2000 (`norm_num`).
3. Feed every derivation lemma its base estimate at the base constant and the target 2000; put the ten fields
   together (`assemble`).

So both readings are right. `degLog_4` asks for **both** `(3+4√3)π ≤ C` and `1856 ≤ C`. 2000 caps 1856 (the largest
threshold), and the Gaussian condition is a separate, slack one.

### 2. The nine estimates: statements, proofs, where understanding stops

Notation. `A` is a geometry, `d` a degree. A *filtration* `y : A.M.F` is a decreasing family of step-generated
subspaces `y_a` indexed by `a ∈ ℝ`. Its *degree deficit* is `D(y) = −∫ deg(y_a) da ≥ 0`. `y ⊞ z` is the Gaussian
sum. `scalarColumnImage_ℓ(y, z)` is the local join defect at ℓ, integrated over the level. `E` is a *binary-form
datum*: k matrices `g_v ∈ SL₂(ℤ)` with entries ≤ H, and filtrations `z_v` with integer steps in `[−R_v, R_v]`;
`sumR = Σ R_v`. `E.ringHomBound(p)` is the fibre at a coprime pair `p = (p₁, p₂)` of the combined filtration, and
`ht p = log max(|p₁|, |p₂|)`.

**2.1 E1 `filterLocal` (`finInlBound`), threshold (3 + 4√3)π.** *Statement.* For a finitely supported path `x`,
discretise the Gaussian filtration `A.F x` at mesh δ and offset θ, and truncate at `a`. The result is finitely
step-generated, and `D ≤ C·(‖x‖ + δ)`.
*Proof* (read; understood on paper):
1. Each non-trivial step of the discretisation is a step subspace `U` of `A.F x`. Its rank is a Gaussian tail mass
   at a level `b` within δ of the step's level `a` (`stepEqNorm`, the geometry's Gaussian rank law).
2. Degree axiom `step`: `deg U ≥ −h(rank U)`, with `h` the binary entropy.
3. `h(P(|σZ| ≥ |b|))·b² ≤ 2√(E Z⁴)·σ²` (Chebyshev with the 4th moment, plus `h(p) ≤ 2√p`;
   `binEntropyLeGaussianReal_2`). With `h ≤ 1` this gives `−deg(y_a) ≤ (3 + 4√E Z⁴)/(1 + (a/(σ+δ))²)`
   (`binEntropyLeGaussianReal`).
4. Integrate: `∫ (1 + (a/s)²)⁻¹ da = π s`, with `s = ‖x‖ + δ`. So `D ≤ (3 + 4√3)π(‖x‖ + δ)`.

Understanding stops at: the Gaussian rank law (a geometry field) and the elementary entropy inequality in step 3,
which was read but not re-derived.

**2.2 E2 `box` (`degLog_3`), threshold 96.** *Statement.* For finitely step-generated `y, z` that are δ-step
functions supported in `[−R, R]`:
`D y + D z − D(y ⊞ z) − Σ_ℓ log ℓ·scalarColumnImage_ℓ(y, z) ≥ −C·R·log(2R/δ)`.
In words: `D` is subadditive under `⊞`, up to the local join defects, at a cost `C R log(2R/δ)`.
*Proof* (read):
1. Apply `stepBoundInProof_10`, a general "box" lemma, to `χ = deg`. If `χ` is supermodular up to a cost `e`
   (`χS + χS' + Σ w_ℓ·defect_ℓ − e ≤ χ(S ⊔ S') + χ(S ⊓ S')`), then `∫χ(y_a) + ∫χ(z_a) + Σ w_ℓ·colImage_ℓ − 24 R log(2R/δ)·e ≤ ∫χ((y ⊞ z)_a)`.
2. For `deg`, the join inequality holds with `e = 4` and `w_ℓ = log ℓ`. That is Theorem 6.B / C1 with its
   4 per coordinate (`degBoundInProof`).
3. `24·4 = 96`.

Understanding stops at the box lemma itself (`stepBoundInProof_10` via `toRingHomEqFinrank`). It is a discrete
convolution of two step functions with `2R/δ` steps each. Its 24 and its log factor are not traced.

**2.3 E3 `clsInProof_5` (`fixedSizeLe` from box), threshold 1761.** *Statement.* Take blocks `I_1..I_B` of
coordinates and local base points `n_ℓ` (ℓ ∈ supp ν) fixed by the conjugated block stabilisers, with
`Σ_{ℓ in block i} dist(n_ℓ, o)·log ℓ ≤ a`. Then
`−suppLog_ν y ≤ 5B^{3/4}·a·radius(y − mean) + C·B^{3/2}·R·log(2 + RBa)`.
**abc does not read this field.** Proof not read.

**2.4 E4 `clsInProof` (`lowGam`), threshold 920.** *Statement.* For a binary-form datum and coprime p (with the
fibre condition): `D(fibre at p) ≤ Σ_v D(z_v) + sumR²·ht p + C·sumR²·log(2H·sumR)`. This is the deficit of the
fibre at a coprime point: height cost `sumR² ht p`, entropy cost `C sumR² log`. Derived from the twisted lower bound
`LogCondition_6 90` (8 copies, hence 8·90) and the "star" estimate (200). Proof not read.

**2.5 E5 `clsInProof_3` (`dataShare`), threshold 570.** *Statement.* Three local–global inequalities at a coprime
p, for local primes ℓ ∤ u_v(p):
- (i) `ht p·radius(fibre − mean)² − Σ suppLog(z_v) − λ₇ − 4kR²·Σ_v max(ht p − log|u_v(p)|, 0)` is at most
  `Σ_v (local ℓ-terms of u_v(p)) − suppLog(fibre)`;
- (ii) each local term is ≤ `ht p·radius·radius + λ₇`;
- (iii) a variant of (i) with the row-polynomial defect `logBound_16` when one `g_v = 1`.

Here `λ₇ = C k³R² log 2H + C(kR)² log(2kR)`. Derived from `LogCondition_6 90` (4 copies) + star(200) + 10. Proof
not read.

**2.6 E6 `goodReduction` (`hpSumLeSum`), threshold 90.** *Statement.* There is an error function `err ≥ 0` on
primes with `Σ_{P∈s} err(P) log P ≤ 2 sumR·(Σ D(z_v) + C sumR² log(2H sumR))` for every finite `s`. At every P, for
the reduced datum: radius² of every fibre goes up by exactly `2 err(P)`, and `dist²(reduced fibre, fibre of the
reduction) ≤ 4 sumR·err(P)`. Proof (read): `err` is the sum over `j ≤ 2 sumR` of the local image defects of the
section spaces (`evalLeRange`). Each summand is bounded by `logBound_49` = `LogDegCondition`'s prime-error budget.
Summing `2 sumR` copies gives the factor `2 sumR`. The local identities `powEqEval` and `distIdentity_31` were not read.

**2.7 E7 `node` (`massFin`), threshold 1856.** Statement: as gap5-constants (fibre at a coprime p is finite with
`D ≤ λ₁₄` plus a prime error with `dist² ≤ 4 sumR·err`). **abc does not read this field.**

**2.8 E8 `stepBoundInProof_2` (`finInProof_7`), threshold 186.** *Statement.* At the base point (0, 1): there is
`τ₀ ≥ 0` on primes with `Σ τ₀(ℓ) log ℓ ≤ Σ D(z_v) + C sumR² log(2H sumR)`. For every u ≠ 0 with the fibre
condition, and every integer-step filtration `z'` of width R', the ℓ-adic valuation inequality is
`v_ℓ(u)·(pairing − mean·Σ means) − 2R'τ₀(ℓ) ≤ b_ℓ(fibre at (u, 1), v_ℓ(u)·z')`. Derived from LogDeg(90) + 96.
Proof not read.

**2.9 E9 `clsInProof_4` (`finRangeInProof`), threshold 1569.** The abc-shaped four-form estimate (rows
`[1,0], [−1,1], [0,1], [c,−a]`, a + b = c). **abc does not read this field.** (The abc proof gets its a + b = c
information elsewhere, through the encoding and the criterion.)

**2.10 The base estimates.** `LogDegCondition 90` (`eNNRealToRealNonneg`): the section spaces of a datum have
`deg ≥ −Σ D(z_v) − 90 sumR² log(2H sumR)`, with a prime error δ_P bounding the rank jump at reduction. The 90 is
traced in gap5-constants (`logBound_9`: 6 + 3·28). The inequality `logLeDeg` behind it is not read.
`LogCondition_6 90` is the ν-twisted version. The star estimate `PrimesIsCoprimeCondition 200` (130 lines,
`ArithmeticDataShare2.lean:24`) and the row bound 160 (`oneLeLog_4`) are not read.

### 3. The selection skeleton (ours: `goodPrimeSelection_of_inputs`, `preTol_of`)

Given a rule system T in the order-reduction regime at size m, rule bounds `hl`, and
`J ≥ geometryRule n m = ((100m³)²⁰⁰·3^{100n²})^K`, with `K = 530 b`, `b = 84n + 94 + M`, `M = max(n, 10, 2000)`:
1. `hyp_facts`: `n ≤ k ≤ m`, `0 < n` (a dimension `0 < dep l ≤ n`), so with `Q = 100m³`: `100 ≤ Q`, `n ≤ Q`.
2. Choose a degree d on A (imported: existence) and its bound at 2000 (part 1).
3. Scale (imported, §9): `t` with `Q²⁰⁰ ≤ t`, `t^K ≤ J`, `5(2 log J + 4)^n ≤ √t`.
4. `big_t`: `M + 1 ≤ n + 2001 ≤ 100Q ≤ Q²` and `10⁶ ≤ Q³`. So `10⁶(M + 1)³ ≤ Q⁹ ≤ Q²⁰⁰ ≤ t`.
5. `logJ_le_t`: `log J ≥ 0`. So `log J ≤ 2 log J + 4 ≤ (2 log J + 4)^n ≤ √t ≤ t`.
6. `scaleData`: `t ≥ 10⁶`, so `log t ≥ 1` and `K ≤ K log t = log t^K ≤ log J ≤ t`. Also `11n + 20 ≤ 10⁶(M + 1) ≤ t`,
   `2000 ≤ t²`, `20 ≤ t ≤ J`, `20 ≤ 94 ≤ b`, and `t^{10(b+30)} ≤ t^K ≤ J` (since `10(b + 30) ≤ 530b`).
7. `windowSizes`: `8t² ≤ t³ ≤ J`. The sizes are `t²` and `J/Q¹² + 2t² + i·J/Q¹³` for `i ≤ Q¹³ + 1`. All are
   `≥ t²`, and all are `≤ J/100 + 2t² + J + J/100 ≤ 2J`. Their number is `≤ Q¹³ + 3 ≤ 4Q¹³`, so
   `100n·#𝔖 ≤ 400Q¹⁴ ≤ Q¹⁶ ≤ Q⁶⁰⁰ ≤ t³`.
8. Lift data (imported, part A): root-prime data S with sizes 𝔖, its window-count field `J⁹/2 ≤ #W`, and the scale package.
9. `preTol_of`. Let 𝒲 be the list of rule formulas (for each rule: the source, the source ∩ K_r, and the source ∩
   P_f and source ∩ atom_f per factor):
   - (a) every formula in 𝒲 has admissible atoms, and `Σ size ≤ 35m³` (`forAllDataLeRules`, imported, bookkeeping);
   - (b) choose q ∤ M in the window, the relative-inequality data L at q, then p ∤ qM, such that every formula's rank
     at p is within `size·ε` of its global rank, `ε = 1/(1200m⁶)` (`filterVarArithmetic`, imported);
   - (c) transfer: the rules-sum inequality at p (`maxIdentity_55`, imported).
10. `tol_le`: `Q¹² ≤ Q²⁰⁰ ≤ Q²⁰⁰·3^{…} ≤ (…)^K = geometryRule n m`. Also `0 ≤ J`.

### 4. The exceptional-prime calculus (ours: `PrimeSets`)

For the window prime set W = `S.idealNeZero`, "q holds outside m primes" means: there is B with |B| ≤ m and q(P)
for every P ∈ W \ B.
1. `mono`: keep B.
2. `and2`: take B ∪ B′, and |B ∪ B′| ≤ |B| + |B′|.
3. `andFin`: take ⋃ B_i, and |⋃ B_i| ≤ Σ|B_i| ≤ |s|·m.
4. `pigeon`: if m < |W|, then W ⊄ B.
5. `all`: B = ∅.
6. `markov`: B = {P ∈ W : f(P) > ε}. Then `|B|·ε/2 < Σ_B f(P) log P ≤ T`, because `log P ≥ log 2 > 1/2`. So `|B| ≤ 2T/ε`.
7. `divisors`: B = {P ∈ W : P | u}. Then `|B| ≤ ω(|u|)`, and `2^{ω(|u|)} ≤ ∏_{p | u} p ≤ |u| ≤ e^T`, so
   `|B| log 2 ≤ T` and `|B| ≤ 2T`. Off B, P ∤ u, so `IsCoprime(P, u)`, so `IsCoprime(Pⁿ, u)`, so u is a unit mod Pⁿ.

## (c) Corrections to the earlier memos

- **C1 (audit standard).** Neither `degree_bound` nor anything that mentions its fields can have `#audit_ours` = 0.
  The statement vocabulary alone reaches 780 release theorems (861 when `Prop`-structure projections are counted):
  `BinaryForms` definitions with proofs inside. `NumberFieldAlgebraMapCondition.mk` alone reaches 780. Audit.lean also counts `Prop`-structure projections as
  theorems. Proposal: the ledger's "ours" = 0 theorems beyond the statement's vocabulary (`#audit_proof`, in these
  files). For the earlier ledger rows (Mathlib-only statements) the two standards agree.
- **C2 (the degree-bound size).** The ledger's "degree bound 2,678" counts the vocabulary and the projections.
  `degLog_2` has 2,485 repository theorems once projections are filtered, and **1,645 beyond its statement's
  vocabulary** (our `degreeBound_imported`: 2,476 / 1,636). That is the size of the proofs of the nine estimates.
- **C3 ("abc reads six of nine": confirmed, and which six).** In the closure of
  `abc_of_arithmeticGaussianGeometry`, the projections read are `nonneg, filterLocal, box, clsInProof, clsInProof_3, goodReduction, stepBoundInProof_2`. No `casesOn`/`rec` and no raw
  projections of the structure occur (`#fields_read`, Selection.lean). So abc reads `nonneg`, `filterLocal`, `box`, `clsInProof`,
  `clsInProof_3`, `goodReduction` and `stepBoundInProof_2`. It never reads `clsInProof_5` (E3), `node` (E7) or
  `clsInProof_4` (E9). The lift data (part A) reads `nonneg, filterLocal, box, clsInProof, clsInProof_3, goodReduction`. The q/p choice `preTol` reads `nonneg, box, clsInProof, goodReduction, stepBoundInProof_2`.
- **C4 (2000 vs 1856).** part1-steps-6-7 §6.5 and gap5-constants say 2000 caps the binding 1856 = 16·90 + 416. That
  is true for the structure. But 1856 belongs to `node`, **which abc does not read**. The largest threshold among the
  fields abc reads is **920** (E4, 8·90 + 200). The Gaussian condition (3 + 4√3)π ≈ 31.1 is a second, slack
  requirement of `degLog_4`, not a contradiction. Fields E3, E7 and E9 and their proofs (`fixedSizeLe`, `massFin`,
  `finRangeInProof`) are dead weight for abc, apart from what they share with the read fields.
- **C5 (96 traced).** gap5-constants lists 96 (degLog_3) as untraced. 96 = 24·4: the box lemma
  `stepBoundInProof_10` loses `24R log(2R/δ)` per unit of join cost, and the join cost of `deg` is 4 per coordinate
  (`degBoundInProof`).
- **C6 (where the Liouville estimate sits).** part1-steps-6-7 §7.4 places `logLeLevel` (7.4.1) next to the lift
  family. In the Lean, the q-adic Liouville estimate is used inside the **choice of q and of the relative-inequality
  data** (`filterVarArithmetic_2 → submoduleEqAevalDistinct → logLeLevel`), and also in `ZModMembership.lean`. It is
  part of `preTol`'s closure, not of `rootPrimeData_of_lifts`. The transfer step `maxIdentity_55`
  (`sumLeRel`, `relLeAdd_2`) is small: 54 theorems beyond its vocabulary.
- **C7 (the degree bound is read twice).** The degree bound enters the selection both through `hL` (part A, as a
  hypothesis of `LogCardCondition_4`) and through preTol's own K-level data (`RootAckScaleLargeScaleData` carries a
  copy, `finrankFinrankPos_2`). The exceptional-prime bundle `maxConditionCardCondition` alone reads `box`.
- **C8 (Markov, divisors).** Lemmas 7.1.2 and 7.1.3 hold exactly as stated in part1-steps-6-7 (with 2X/ε, and 2T
  rather than X/(10 log J)). They are now ours in Lean, at 0.

## (d) What remains not understood (ranked by size, proof part = beyond vocabulary)

1. **The choice of q and p with the q-adic data: `filterVarArithmetic`, 2,617** (full 3,596). Smallest sub-lemmas a
   human proof needs:
   - (i) the choice of q, `existsDepFinrankBound` (2,445): the K-package "clean prime" lemma
     `valuationConditionDvdFinrankBound` and the frame data at q;
   - (ii) the relative-inequality data L at q, `submoduleEqAevalDistinct` via `logLeLevel` (2,074 / 1,493): (L1)–(L4)
     of §7.4, with (upper)/(lower) supplied by the lift data;
   - (iii) the choice of p, `zModMembership_8` (1,993): formula induction `HasFDerivAtFderivCondition.eval`
     (2,451 / 1,610; it contains the join step 7.2.2 and atom closeness (I2), the exact Gaussian law), the frame lemma
     `levelInProof_3` (I3), and the remaining 9 parts of `maxConditionCardCondition`.

   The union-bound and Markov parts are now ours. The 7.2.2 join step itself is a private lemma
   (`valuationPrimesEqZero`) inside `eval`.
2. **The nine estimates: `degLog_2`, 1,645.** Only six are needed. Per field (proof part, overlapping): see the table
   in (a). Smallest sub-lemmas:
   - the box lemma `stepBoundInProof_10` (E2);
   - `logLeDeg` with `logBound_9` (base LogDeg 90, which feeds E6 and E8);
   - the star estimate (200, which feeds E4 and E5);
   - the Gaussian rank law plus the entropy/Chebyshev inequality (E1).
3. **Existence of a degree: `nonempty_arakelovDegree`, 799.** Step 6, not this part.
4. **Transfer: `maxIdentity_55`, 54.** Understood on paper (§7.5 [S]). The next cheapest to make ours, with
   `sumLeRel` (43 / 42) and `relLeAdd_2` (72 / 4) as inputs.
5. **`forAllDataLeRules`, 22.** Bookkeeping, could be ours next.
