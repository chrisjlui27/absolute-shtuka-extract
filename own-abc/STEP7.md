# Step 7 opened: the analytic core, ours vs imported

*Dec 27 2026. Thread "Understand step 7's analytic core". Follows `LEDGER.md` (level 2, PR 94). Lean 4.34.1, same tree.*

Step 7 (`AbsoluteShtuka.Proof.criterionBudget_of_geometry`, 16,144 release theorems in the level-2 ledger) was the one
block marked "not understood". This pass splits it into its three parts, writes our own Lean for every layer we
understand, and leaves as imported hypotheses only the leaves we do not. Lean: `own-abc/OwnAbc/S07Lifts`,
`S07Pinch`, `S07Degree`. Memos with the plain math, per-input tables and corrections:
`own-abc/step7-memos/{lift-family,pinches,degree-2000}-memo.md` (also in the project folder research/step7-core/).

## A refinement of the "ours" test

The level-2 test was: 0 release theorems in the closure (`#audit_ours`). For step 7 that is unreachable for any
statement at all: the release's vocabulary (filtrations with their `dist` and cone structure, the `BinaryForms`
calculus) is *defined* with release theorems inside it. The bare statement `MaxLogCondition` already reaches 573
release theorems; `NumberFieldAlgebraMapCondition.mk` reaches 780. So step 7 uses:

- **ours** = written here from our plain math, and the proof adds **0 release theorems beyond its statement's
  vocabulary** (`#audit_proof` / `#audit_direct`, defined in the S07 files). Where the statement allows it, the plain
  `#audit_ours` is 0 as well (all the arithmetic and prime-counting lemmas below).
- sizes of imported pieces are given as *full closure / beyond the vocabulary*.
The level-2 rows in `LEDGER.md` are unaffected (their statements have 0 vocabulary theorems).

## What became ours

| part | our theorem | replaces (release) | proof adds |
|---|---|---|---|
| lifts | `S07Lifts.liftFamily_of` (21 named inputs → `MaxLogCondition`) | `arithmeticInProof_60` / `topSizes` | 0 |
| lifts | `levelInduction` (sub-lemma (e): induction over Witt levels, errors (5R^j−4)u, degree κjz+(2R^j−1)λ^256) | `leastSymDistinct` (880) | 0 |
| lifts | `rootPrimeData_of` (lifts → root-prime data), `logScaleData_of`, `dyadic`, `cover`, `kappa_bounds`, `degBudget`, `errRec`, `degRec`, `floorExpHalf` | `arithmeticCondition_10` glue, `containsSpecialLinearMax`, `logLeT_2` | 0 (arith. lemmas 0 in full) |
| pinches | `S07Pinch.pinch_of_inputs` (24 inputs → `DepCardCondition logSqrtLog`) | `signIdentityScale` | 0 |
| pinches | `glue` (pinch sizes F·5b/σ ≤ 1/k, F·rel ≥ 1) | `hzeroDepDepHcont` (+2,276) | 0 |
| pinches | `upperPinch`, `lowerPinch`, `interpolation`, `localInverse` | `hdistLog`, `scaleLen_2`, `depLinearMap_2`, `depUniv_5` | 0 |
| pinches | `ruleBudget_of_pinch` (shrink-and-transfer, no imported leaf) | `cardLeSelfPow` | 0 |
| 2000 | `S07Degree.degreeBound_of_estimates` (the bound at 2000 from base estimates + six derivation lemmas), `assemble`, `gaussian_cap` | `degLog_2`/`degLog_4` bookkeeping | 0 |
| selection | `goodPrimeSelection_of_inputs`, `preTol_of` (+ `hyp_facts`, `logJ_le_t`, `scaleData`, `windowSizes`, `big_t`, `tol_le`) | `maxIdentity_39_of`, `arithmeticCondition_19_of`, `preTol` | 0 (arith. 0 in full) |
| selection | `PrimeSets.markov` (Markov over primes), `divisors`, `mono`, `and2`, `andFin`, `pigeon`, `all` | `filterNotLt`, `filterPrimes_4`, five `PrimesCondition_*` | 0 in full |

"Glue", "Upper" and "Lower" were re-derived and checked by us but follow the release's arithmetic closely.

## What is imported and understood on paper (next to make ours)

Lifts: `distInProof_4` (cone identity, 467), `unfoldCons` (tower pairings, 1,979), `algebraicClosureZMod_3` (1,188),
`htposFactorialBound` (570), `fibreWide` (radius doubling, 2,538), `logBoundPlaceForm` (1,072), `logBoundRed` (1,913),
`arithmeticInProof_30` (level 0, 842), two numerics (9, 12). Pinches: (Kill) `scaleSignIdentity` (+3), (Res)
`depCoeff_3` (+182), Box/SL/Wd/Len/shift/Gaussian package facts, congruence transfer (+53). Selection: transfer
`maxIdentity_55` (+54), `forAllDataLeRules` (+22), `finInlBound` (filterLocal, +315), `degLog_3` (box, +465;
96 = 24·4).

## What we do not understand (the residue of step 7)

Sizes overlap heavily; they do not add.

1. **The digit tower and the dense-geometry base case of the lift family.** `submoduleHj` (tower step
   `GoodRuleTower.step`, `Lift.box`, 8,698); local tower families `combEqAdd_2` inside `sizesResPrimes` (10,522);
   base case `dense_succ` 10,054, `numSucc` 9,595, `dense_zero` 9,493, `dense_small` 4,469 (the column fixed-point
   iteration; only its triangular induction is understood). This is where most of the 11,765 of the lift family sits.
2. **The Witt action under the pinch** (`CardSubMembershipCondition.existsAtTop`, 3,211 / +2,190; 2,203 theorems
   reached only through it): the step-function calculus. Understanding of (a) "Frobenius limit of an integer-step
   three-point datum = torus translate" (`mvPolynomialIdentity_81`) stops at `powMemLab`/`subfieldOnePointEq`
   (split-configuration fibre, identification with Langer's limit); (b) stability of step comparisons and (c) the
   functional calculus f ↦ f(N) are understood as statements only. Plus package inputs `depLiftIdentity` (+454,
   Artin–Hasse truncation), `primeCondition_11` (+268), `traceFilterUpwards` (+142), `measurableSetSubring_7` (+91).
3. **Choosing q and p with the q-adic data** (`filterVarArithmetic`, 3,596 / +2,617): choice of q
   `existsDepFinrankBound` (+2,445), the Liouville estimate `logLeLevel` (+1,493, on paper modulo its inputs),
   choice of p `zModMembership_8` (+1,993) with the formula induction `HasFDerivAtFderivCondition.eval` (+1,610;
   join step + atom closeness through the exact Gaussian law).
4. **Frobenius-limit interpolation in the lifts**: `logBoundUnfold` (1,721), `evalIdentity_9` (1,965), `haveILeRfl`
   (1,215, reduction commutes with interpolation at Q/1).
5. **The estimates at 2000** (`degLog_2`, 2,485 / +1,645). abc reads six of the ten fields (filterLocal, box,
   clsInProof, clsInProof_3, goodReduction, stepBoundInProof_2, plus nonneg); it never reads clsInProof_5, node,
   clsInProof_4. Not understood: the base estimates LogDeg 90 (+924), star 200 (+983), row bound 160 (+491), and the
   derivation lemmas `hpSumLeSum`, `finInProof_7`, `lowGam`, `dataShare`.

## Corrections to the level-2 ledger and earlier memos

1. The ledger's step-7 sizes count vocabulary: the pinch's proof adds 3,660 (not 4,287), the degree bound's 1,645
   (not 2,678). The lift family's 11,772 is real proof weight ("≈1,800 decls" was an import count).
2. The constant: the 2000 that abc meets is `(3+4√3)π ≤ 2000` plus a largest read threshold of 920
   (clsInProof = 8·90 + 200). The binding 1856 = 16·90 + 416 belongs to `node`, which abc never reads.
3. `cardLeSelfPow` is the shrink-and-transfer step (F ≥ 4, e ≤ 1/4), not the K = 8k⁴ vanishing; that vanishing is
   `completionIdentityIntermediate`, on the coprime-budget side (the other thread's step 4/5 territory).
4. `logLeLevel` sits inside the choice of q, not in the lift family.
5. R = 2 log J + 4 counts radius doublings per level, not a per-step loss factor; level 0 is the zero filtration.

## Build

`lake build OwnAbc.S07Lifts.LiftFamily OwnAbc.S07Pinch.Assembly …` (all twelve S07 modules) from the repo root after
`lake exe cache get`; each file ends with its audit lines and `#print axioms` (propext, Classical.choice, Quot.sound).
Audit outputs: `S07*/audit-output.txt`. The audit lines make the build slow (tens of minutes).

---

# Round 2 (Dec 29): the five pieces

Lui, Dec 27: "Start on the five step 7 pieces". Lean in `own-abc/OwnAbc/S07R2Lifts`, `S07R2Witt`, `S07R2Select`;
memos in `own-abc/step7-memos/round2/`. Same standard: a theorem is ours when its proof adds 0 release theorems
beyond its statement's vocabulary. +proof counts depend on a file's imports, so compare them only within one run.

## Main finding: the residue is a few classical-looking cores, and pieces 1 and 4 are one block

- **Pieces 1 + 4 (lifts) are one block.** The tower existence `strictMonoEqUniv` alone is 8,843 theorems; the lift
  family is 10,860, and only 2,017 of it lies outside the tower existence. The dense base case adds 600–700 per step
  on top (`dense_zero` 613, `dense_succ` 665, `dense_small` 142, `numSucc` 104); the Frobenius-limit interpolation
  leaves add 5, 19, 52. Inside the tower, about 6,600 is **lifting-model existence** (`massSubgroupZMod`: an ultralimit
  of the stable GL action plus a weighted projective model), the framework's own construction, with no classical
  result to cite. About 1,560 is the existence/convergence of the Frobenius limit.
- **Piece 2 (Witt action) reduces to one classical theorem plus Lucas.** Below node 9 the weight is Langer
  convergence `tendstoAtTop_5` (+538, a theorem to cite: strong HN of a parabolic bundle on P¹), the Lucas/Hasse core
  (`relLeLab`, `labLeMul`, `notInPrimeBound_2`, +168; binomial step functions act on fibre sections as Hasse
  derivatives) and one explicit section `powMemLab` (+50). `subfieldOnePointEq` is not its own obstacle (round 1
  corrected). Still imported between the two ours-lines: nodes 11–14 (the four-coordinate climb, `TorCondition`
  transport of node 12, +851), and the atom calculus `addGt_32` (+1,205, sharing 969 with node 14). The plain math is
  written for these; the Lean is not.
- **Pieces 3 + 5 (choice of q and p, base estimates at 2000).** The choice of p, the formula induction, the frame
  lemma, atom closeness, the Liouville core `logLeLevel` (including the pairing step L4, which was [S]), and the clean
  prime q are now ours. In `maxConditionCardCondition` all 1,455 theorems sit in one part, `hzErrPartsDep` (the
  window of primes). The level-condition calculus (about 1,610 each) seems to count that window only because a whole
  bundle is destructured. A rewrite is expected to bring each to ≲200 (unconfirmed).

## What became ours in round 2

| piece | our theorem | replaces (release) | release size |
|---|---|---|---|
| 1 | `S07R2Lifts.cons_of`, `towerExists_of` (tower glue) | `submoduleHj`, `strictMonoEqUniv` | 8,698, 9,474 (barely shrink: weight is in the leaves) |
| 4 | `test_of`, `pairing_of`, `fl_radius_le` | `logBoundUnfold`, r=0 case of `Ultralimits.distLeMatrix_3`, `sumBound_9` | 1,721 |
| 1 | `halfDist` (no cone identity needed), `fibre_of` | `distInProof_4`, `logBoundPlaceForm` | 467, 1,072 |
| 2 | nodes 20, 19, 18, 16, 15 (`matrixSubmoduleSubfield`) of the main line; `existsAtTop_deeper` | `existsAtTop` chain down to node 14 | 3,211 |
| 2 | side line nodes 3–10: (b) `stepBoundInProof_16` (needs only monotone + shift-equivariant), (c) `stepBoundInProof_2` down to `relLeLab`, `subfieldTor`, `submoduleTor` (freshman's dream), node 9a | release nodes 3–10 | node 10 +1,257 |
| 3 | `choiceP_of`, `eval_of`, `atomClose_of`, `frame_of` | `zModMembership_8`, `HasFDerivAtFderivCondition.eval`, I2, I3 | 1,993, 1,610 |
| 3 | `logLeLevel_of` (with L4) | `logLeLevel` | 1,493 |
| 3 | `cleanPrime_of` | `valuationConditionDvdFinrankBound` | 1,809 |
| 5 | `logDeg_of`, `goodReduction_of`, `rowBound_of`, `star_of`, `box_of`, numerics for 90/160/200 | the base-estimate assemblies | box 465 → box lemma 116 + Theorem 6.B 383 |

Not ours despite the file name: `S07R2Select.Derive.lowGam_of` adds 231, believed to come from the release definition
`CharZeroInjectiveCondition.triv` but not checked.

## Ranked residue after round 2

1. **Lifting-model existence** (~6,600): an ultralimit of the stable GL action + a weighted projective model. This is
   framework construction (shared with steps 6/11), with no classical source known. The biggest single block in abc's step 7.
2. **Frobenius-limit existence/convergence** (~1,560 in lifts; Langer convergence +538 in the Witt action): to be
   cited as Langer's theorem, then the Lean bridges written.
3. **Witt-action nodes 11–14 + atom calculus** (+851, +1,205 overlapping): plain math written, Lean not ported.
4. **Level-condition calculus** (~1,610 each, probably mostly window bookkeeping): the cheapest large next step.
5. **q-package fields** `fieldIdentity_11/15`, `logLeLogFinrank` (the Liouville (move) input), `depInProof_89`,
   `levelLog`: these sit on item 4.
6. **Dense base case steps, lift calculus over a model** (~600–700 per step; ~2,000 shared), `logBoundRed`,
   `fibreWide` (946, 1,796, more than round 1 implied).
7. **Base estimates still imported**: `logLeDeg` (905), `towerBoundInProof_12` (479), `coeffLeCard` (671),
   `dataShare` (370), `finInProof_7` (834), `stepLevelLam` (895).

## Corrections to round 1

- STEP7.md items 1 and 4 are one block, not separate weights (above).
- `subfieldOnePointEq` is not an obstacle; (a) and (b) reduce to Langer convergence plus six facts adding 89.
- The smallest sub-lemmas round 1 named are settled: (b) is `Op.mul`, elementary and ours; (c) is `outPrime_12`, a span over the binomial basis.
- `logBoundRed`/`fibreWide` are not cheap glue (946 / 1,796 beyond vocabulary).
- Of `maxConditionCardCondition`'s 9 non-elementary parts, 8 are trivial; all the weight is `hzErrPartsDep`.

---

# Round 3 (Dec 30): level-condition calculus and the lifting model

Lean in `own-abc/OwnAbc/S07R3Level`, `S07R3Model`. Memos are in `own-abc/step7-memos/round3/`.

## Level-condition calculus: confirmed as window bookkeeping

`leRfl_26` and `leRflCast` destructure `maxConditionCardCondition` but read only its mono/and2 fields. That drags
the prime-window construction `hzErrPartsDep` (1,455) into every lemma touching the bundle `leRflHyPrimes`. In our
rewrite (`S07R3Level/Level.lean`), `*_of` takes the parts it reads as hypotheses, and `*'` is a drop-in with the
release's inputs:

| lemma | release | ours `*_of` | drop-in `*'` |
|---|---|---|---|
| `leRfl_26`, `leRflCast` | 1,545 each | 0, 0 | 22, 20 |
| `leRflHyPrimes` (bundle without the window) | 1,611 | — | 727 |
| `mono` / `smul` / `valEMembership` / `distLevel` | ~1,610–1,628 | 9 / 23 / 0 / 17 | 9 / 57 / 6 / 220 |
| `renameToRingHom` / `levelInProof` / `levelConditionIff_2` | 1,612 / 2,040 / 1,614 | 0 / 0 / 2 | 22 / 181 / 31 |
| frame lemma `levelInProof_3` | 1,618 | — | 186 (180 = equidistribution) |
| (I2)'s level condition | 1,630 | 39 (`levelCond_of`) | 77 |

Three lemmas stay at 276–503 because of a real estimate (the degree of a box sum, as in piece 5): `succBoxMem`
1,937 → 503, `levelConditionGeMul` 1,613 → 276, `valuationLeSize` 1,621 → 284.

Consumers, as counterfactual closures with our drop-ins substituted (type-checked, not re-proved: they use private
release helpers): `depInProof_89` 1,632 → 89, `levelLevelCondition` 1,744 → 560, `levelLog` 1,787 → 864,
`logLeLogFinrank` 1,980 → 852, `fieldIdentity_15` 2,270 → 1,461, `fieldIdentity_11` 2,398 → 1,653.
What stops them: the 10-part bundle `PrimesStepTheory.sumCongrMatrixBound` (1,196, holding round 2's Liouville
leaves), the three degree lemmas, `distLevel`'s pigeonhole, place geometry (~215) and equidistribution (180).

## Lifting model `massSubgroupZMod`: four layers ours, weight traced

Ours (`S07R3Model/Model.lean`, each 0 beyond vocabulary): `modelExists_of`, `spectral_of`, `specBig_of`, `closure_of`.
With release leaves plugged in: 6,618 (release 6,619).

Plain math: the lifting model is a **directional ultralimit T** together with a **weighted projective model Z**.
- T is an ultralimit over d → ∞ (hyperfilter on ℕ) of transversal spaces at ideal points [V_d], V_d = `coordBoxSum G d`,
  with distance inf_t d(x ⊞ tV, y ⊞ tV), built from the associated graded of V_d, an ultraproduct of mass systems and
  glued GL actions. It costs only 70 theorems of its own. Its kin: Karpelevich and Leeb (transversal spaces), Kleiner–Leeb (ultralimits of buildings).
- Z is a point–hyperplane model with a spectral representation: a measure on [1, p) and a functional calculus
  γ ↦ X_γ (classical in form: integral against an orthogonally scattered measure). Its weights are the γ the lifts use.
- The weight sits in the spectral theorem `ResidueGeometry.measurableSetEqIoc` (5,059) and in the rank invariance of the
  limit data `matrixConditionGtFinsuppSingle` (4,425; 1,334 outside the spectral theorem). Together they cover 6,539 of 6,619.
- Inside the spectral theorem, the route is partner existence `algebraMapEqIsUnit` (4,235), with its seven steps P1–P7 measured. The deepest
  step is the tail signature `powBoundInProof_565` (3,940). **Where it stops:** `matrixBound_54`, ε-approximate tail
  signatures from cell decompositions of P¹ (3,153; 1,290 of its own), not read.
- Frobenius-limit existence `tendstoGtValuationBound` (1,483) is not a separate block. It lies inside the spectral
  theorem's dense-data step.
- No classical source is known for the star-extremal "partners" (equality p − 1 = |N| − 2 in the off-node bound),
  their existence, or their p-periodic monotonicity. GIT/Kempf–Ness, HN/Langer, Bruhat–Tits and Faltings–Totaro are not involved.

## Ranked residue after round 3

1. **Partner existence / tail signatures** in the spectral theorem (`algebraMapEqIsUnit` 4,235 → `matrixBound_54` 3,153). This is the core
   of the lifting model, with no known source.
2. **Rank invariance of the limit data** (1,334 outside the spectral theorem). It is the cheapest large lifting-model target.
3. **The bundle `sumCongrMatrixBound`** (1,196) under `fieldIdentity_11/15`. Next step: re-prove `subgroupEquiv_16`,
   `logBoundLtOfLtOfLe`, `hyHB_3` with only bundle parts 4 and 32 as hypotheses.
4. Witt-action nodes 11–14 (round 2); the box-sum degree estimate (shared by three level lemmas and piece 5).
5. Tent lift via `lab`, rounding limit, good-of-lift (not reached this round).

Correction to round 2: "ultralimit plus weighted projective model" describes the structure, not where the weight is.
"No classical source" holds only for the partners.

---

# Round 4 (Dec 30): rank invariance and the partner construction

Lean in `own-abc/OwnAbc/S07R4Rank`, `S07R4Partner`. Memos are in `own-abc/step7-memos/round4/`.

## Rank invariance `matrixConditionGtFinsuppSingle`: the 1,334 is one identity

Ours (`S07R4Rank/Rank.lean`, each 0 beyond vocabulary): `rank_of` (R0), `transport_of`, `split_of` (R1),
`moveLimit_of`, `hyperplaneSplit_of`, `oppositePair_of` (R2), assembled as `rank_of_leaves` from 14 named leaves.
With release leaves plugged in: 4,400 (release 4,425); outside the spectral theorem 1,309 (release 1,334).

- **1,100 of the 1,334 are one finite-level fact, `rowHaEq`**: the subspace filtration of a good rule does not depend
  on the adapted basis. Every finite-level leaf (equivariance, square integrability, hyperplane split, opposite pair)
  reaches it; their closures intersect in exactly that block.
- Ours (`S07R4Rank/Core.lean`): `rowHaEq_of`, `boxRow_of`, assembled as `rowHaEq_of_leaves`. Plain math: Gaussian
  elimination over Z/p^{j+1} plus three invariances of the box sum (unit scaling, shear, digit carry). With release
  leaves: 4,132 (release 4,135), residue 0.
- **932 of the 1,100 sit in one identity, `IsGoodRule.injectiveNotMemRange`**: G(E) ⊞ Off(E) = Ent(E) with
  ⟨G, Off⟩ = 0, the equality case of a Pythagoras estimate (memo §4).
- Budget of the 1,334: 932 in that identity, 168 in the rest of the core, 207 in limit-layer leaves outside the core
  (FinAdd 88, FinOpp 82, Swap 57, USI 56, HypAt 46, AtTop 36, …), 25 replaced by our own elementary lemmas.
- **Where it stops:** the digit-filtration calculus under the identity, not read: `spanRangeIdentity` 697,
  `spanRange_5` 677, `matrixSpanRange` 636, `spanRangeIdentity_2` 565 (chain rule over digits), `matrixIdentity_74` 374,
  `IsGoodRule.powEqFinrank` (129 own). Classical shadow: the entropy chain rule for the digits of a uniform variable.

## Partner construction: `matrixBound_54` read, four layers ours

Ours (`S07R4Partner/Partner.lean`, each 0 beyond vocabulary): `matrixBound_54_of`, `icoEqTop_of`, `icoGe_2_of`,
`extremal_of`. With release leaves plugged in: 3,148 (release 3,153).

Plain math (memo §2): the tail signature is the fibre at 0 of the Frobenius limit of the lines through e₀, read after
an elementary modification along the rounded pair p^j·(f₀, h₀), with a phase θ. That Frobenius limit is Langer's strong
HN filtration (track 37), the object of Brenner's HK slopes, Trivedi, and Han–Monsky's δ* in rank 2 with three points.
The proof is three steps plus an inequality chase: **Cut** (`existsSubalgebraEndSubmoduleSystem`, projecting onto a cell
balances the signature against every model), **Sig** (`icoEqTop`, the explicit signature meets all signature conditions),
**Align** (`icoGe_2`, random-phase rounding averaged, then convergence at a fixed Frobenius level). The p^j rescaling with a
phase resembles Monsky–Teixeira p-fractals; phase averaging is the standard random-shift argument.

| leaf | closure | own |
|---|---|---|
| plane count `ResidueGeometry.finsuppEqAdd` | 2,078 | 222 |
| phase averaging `zIdentityLeMul` | 1,352 | 175 |
| fixed-level convergence `distGe_4` | 1,935 | 146 |
| 15 small facts | 1,200 | 104 |
| `elimInr` bound | 2,041 | 59 |
| cut | 2,063 | 40 |

Shared core (Frobenius limit plus cell evaluation) 1,759; `matrixBound_54` minus the core 1,394.

- **The one inequality with no source we know: the plane count.** Over the p²+p+1 points and lines of PG(2,p),
  (sum of squared line limits) − p·(sum of squared point radii) ≤ (iterated limit)². It makes the signature extremal.
  It splits as `countImpl` (1,214: lower bound `finitePlaceLeInfinitePlace` 70 own, upper bound by degree recursion
  `logHeightLeFinrank_3` 569 own) plus `lhsLeRhs` (863 outside `countImpl`, passing the count to Frobenius limits).
- Still not read: private `stepLeReal_2` (blocks averaging), fixed-level cell approximation `submonoidEndBound_2` (1,232),
  cut transfer `ComputableSizedCondition.finsuppEqAdd` (159 outside the core), and the other half of
  `powBoundInProof_565` (`existsLimSig`, `existsDiagAct`, `matrixLeMul_5`).

## Corrections to round 3

- Rank invariance is "bookkeeping on top of equivariance" only in the limit layer; its weight is the basis-independence
  fact `rowHaEq`. `appCone_2` is small (57); `moveSubgroupZModEq` and `linearMapIdentity_3` own only 12 and 18.
- The "cells" in `matrixBound_54` are integer splittings of the mass system (apartments), not cell decompositions of P¹
  or Farey cells. Its "1,290 own" was measured against siblings in `powBoundInProof_565`; its own assembly is 107.
- "No classical source" for the partners narrows: the core object is Langer's strong HN filtration; the unsourced
  piece is the PG(2,p) plane count.

## Ranked residue after round 4

1. **Plane count** `countImpl` (1,214) and its transfer `lhsLeRhs` (863). Next: `countImpl_of`.
2. **The identity `injectiveNotMemRange`** (932). Next: `injectiveNotMemRange_of` with the span lemmas as hypotheses,
   then read `spanRangeIdentity_2`.
3. Other half of `powBoundInProof_565`; `submonoidEndBound_2`; `stepLeReal_2`.
4. Bundle `sumCongrMatrixBound` (1,196); Witt nodes 11–14; box-sum degree estimate; tent lift, rounding, good-of-lift.

---

# Round 5 (Dec 30): the plane count and the Pythagoras identity

Lean in `own-abc/OwnAbc/S07R5Plane`, `S07R5Pyth`. Memos are in `own-abc/step7-memos/round5/`.

## Plane count `ResidueGeometry.finsuppEqAdd`: classical, every layer ours

**Source.** The count is the incidence identity of PG(2,p), NᵀN = pI + J (Bose; a 2-design with λ = 1): for vectors
v_P on the points and line sums L_ℓ, Σ_ℓ|L_ℓ|² − p·Σ_P|v_P|² = |Σ v_P|². The release's count is this identity with
"sum" replaced by the Frobenius limit and "=" weakened to "≤"; read on the pencil through c the total is
Σ_{ℓ∋c} L_ℓ − p·v_c (`AddSubmonoidIsFormCondition`). In one apartment it is an equality (checked on paper only).
Proof method: the rank of E_n is squeezed between a lower bound (q-jets at the p²+p+1 rational points, each a P¹ count:
Grothendieck splitting) and an upper bound (Castelnuovo's residual sequence along a line, iterated).

Ours (`S07R5Plane/Plane.lean`, nine theorems, each 0 beyond vocabulary): `countImpl_of`, `lhsLeRhs_of`,
`finsuppEqAdd_of`, `upper_of`, `projection_of`, `lower_of`, `lowerP_of`, and `incidence_of`, `lineInj_of` (Mathlib only).

| piece | release | with release leaves plugged in |
|---|---|---|
| `finsuppEqAdd` | 2,078 | 2,075 top layer; 2,067 every layer ours |
| `countImpl` | 1,214 | 1,205 with both bounds ours |
| upper bound | 1,113 | 1,111 |
| lower bound | 612 | 609 |

About 25 leaves remain, none owning more than 38 outside the others (`addBound_331` 38, `rhsIdentity_2` 35,
`rhsEqValuationBound` 18, `continuousRhs` 12, `matrixEqOnePoint` 10). Against round 4's Frobenius-limit core (1,759),
`countImpl` has 214 outside it and `lhsLeRhs` 118: round 4's "569 own" and "863 outside countImpl" are almost all that
shared core (cell evaluation `existsSubmonoidEndSub` 1,004; saturated families on P¹ `Data.onePointInfty` 505,
`Data.rangeIdentity_12` 503, `Data.sumIdentity_3` 508).

## Pythagoras identity `IsGoodRule.injectiveNotMemRange`: assembled, weight is Gaussian-model foundations

Ours (`S07R5Pyth/Pyth.lean`, each 0 beyond vocabulary): `injectiveNotMemRange_of` (with `pyth_of`, `powEqFinrank_of`),
9 leaves, 3,959 / 924 outside spectral with release leaves (release 3,967 / 932). Second layer: `digitEqv_of`
(equivariance half of `spanRange_5`), `digitChain_of` (chain rule `spanRangeIdentity_2`: Ent(E) = ⊞ Ent(digit_i), the
shadow of H(E) = Σ H(digit_i) for a uniform Z/p^j variable), `digitSpan_of` (`spanRangeIdentity`: box sums add
termwise in a flat), `windowMass_of`; assembled as `injectiveNotMemRange_of_deep` from 21 leaves, 3,948 / 913.

Budget of the 913: Gaussian realization of partitions 211; independence ⇒ orthogonality (`matrixEqZero_3`) 211;
centredness `PrimeDigitModel.eqvRefl` 117; digit measure = dμ/μ 124; independence ⇒ Ent additive 82; opposite pair 61;
flats through independent elements 50; digit-specific 49; rest 8. The digit measure: D.m is invariant under rotation by
log √2 on ℝ/log p, irrational, so by Weyl it is the logarithmic measure; the non-classical step is the model's
self-similarity `existsSubalgebraAlgebraicIndependent` (89 own).

## Corrections to round 4

- The plane count has a classical source (Bose incidence identity); the filtrations sit on the rational lines of
  P²(K) and limits are taken at points (PG(2,p) is self-dual, so the count is unchanged).
- Round 4's four digit lemmas overlap almost entirely (own parts 8, 0, 38, 7); `powEqFinrank`'s "129 own" is the
  D.m = dμ/μ identification.

## Ranked residue after round 5

1. **The shared Frobenius-limit core** (1,759: cell evaluation + saturated families on P¹). Classical in kind
   (Hecke modification on P¹, Grothendieck splitting, Langer's strong HN), shared by the partner construction.
2. **Gaussian-model foundations** (~690): independence ⇒ orthogonality and additivity (`matrixEqZero_3` → `_8`,
   `Indep.rangeIdentity`), Gaussian realization of partitions, centredness `eqvRefl`.
3. Self-similarity `existsSubalgebraAlgebraicIndependent`; small bookkeeping leaves `addBound_331`, `matrixSpanRange`.
4. From round 4: other half of `powBoundInProof_565`, `submonoidEndBound_2`, `stepLeReal_2`; bundle
   `sumCongrMatrixBound`; Witt nodes 11–14; box-sum degree estimate; tent lift, rounding, good-of-lift.

---

# Round 6 (Dec 30): the shared Frobenius-limit core

Lean in `own-abc/OwnAbc/S07R6Frob`, `S07R6Cell`. Memos are in `own-abc/step7-memos/round6/`. The Gaussian groundwork
under the Pythagoras identity (~690) moved to its own thread ("Own step 7's Gaussian groundwork").

## Frobenius-limit existence `tendstoGtValuationBound`: a contraction argument, layers ours

Plain math: the degree condition says h is the Harder–Narasimhan vector of the parabolic trivial bundle on the
perfection of P¹: T_z(ξ) ≤ ⟨ξ,h⟩ for every finite-degree ξ, and T_z(h) = |h|². Existence in four steps:
A1 finite level, p^{-f}·Sat(F^{f*} data) works for rounded data (`labGt_2` = Frobenius descent `starPosSpec` +
finite-level HN `Data.eRealSubmonoidEnd`); A2 stability d(h,h') ≤ Σ d(z_v,z'_v), a monotone-operator argument on the
mixed Lipschitz bound `subLeDist_7`; A3 the rounded data converge; A4 completeness. So it is a contraction argument on
the CAT(0) cone, not Langer's boundedness argument and not Fekete.

Ours (`S07R6Frob/Frob.lean`, 20 theorems, each 0 beyond vocabulary): layer 1 `stab_of`, `cauchy_of`,
`tendsto_point_of`, `closed_of`; layer 2 `tendstoGtValuationBound_of`, `submoduleIdentity_2_of`, `submoduleInProof_52_of`,
`lipschitz_of`, `continuous_of`, `fibre_lipschitz_of`; layer 3 `mixedLip_of`, `starPosSpec_of`, `labGt_2_of`, `qpos_of`,
`updown_of`; layer 4 `eRealSubmonoidEnd_of`; plus Mathlib-only cone algebra.

| statement | release | all layers ours, release leaves plugged in |
|---|---|---|
| `tendstoGtValuationBound` | 1,483 | 1,470 |
| `submoduleIdentity_2` | 1,537 | 1,471 (no longer needs `tendstoAtTop_5`) |
| `submoduleInProof_52` | 1,498 | 1,478 |
| shared core | 1,759 | 1,686 |

651 of the 1,483 are statement vocabulary (the parabolic weight is a `choose` of its Lipschitz-extension theorem, 828).
No leaf owns more than 28 outside the others.

## Cell evaluation `existsSubmonoidEndSub`: extension by continuity, layers ours

Plain math: a 1-Lipschitz, rank-preserving map extended from the dense set of Frobenius-level generators. Evaluation
is the retraction onto the apartment of the leading-term space of the z-weighted jets (`IntSubTheory.swapIdentity`);
rank is preserved because initial forms keep dimension. Ours (`S07R6Cell/Cell.lean`, each 0 beyond vocabulary):
`existsSubmonoidEndSub_of` (B1); `lift_of`, `short_of`, `dense_of`, `cellFacts_of` (B2); `swapIdentityEq_of`, `hzEq_of`,
`proj_indep`, `pullEval_of`, `eq_of_le_rank` (C). With release leaves: 996 (release 1,004), 16 leaves, 199 outside the
core: 86 apartment splitting of an opposite pair (`TopIntSmulSubData.iccIff`, `existsIdemEvalDistinct`), 121 jet /
leading-term calculus (`IntSubTheory`, private `leadIdentity_7/_8`).

The saturated-family trio `Data.onePointInfty`/`rangeIdentity_12`/`sumIdentity_3` is one vocabulary block: each is 499
of definition `Data.saturatedFiltration` (490, around `Data.isSaturated_3` 214) plus 6/4/9, all inside
`tendstoGtValuationBound`. Plain math: Grothendieck splitting of the Hecke modification of the trivial bundle (steps in
[−ΣR, ΣR], section count, degree = Σ local degrees by Riemann–Roch / Hermite interpolation). Ours: `onePointInfty_of`,
`rangeIdentity_12_of`, `sumIdentity_3_of`, `sumIdentity_236_of` (502/502/502/521 vs release 505/503/508/528).

## Corrections to rounds 4–5

- The trio is not three ~500 pieces; it is one vocabulary block inside the Frobenius-limit half.
- The "Cauchy" step is stability applied to rounded data, not a Frobenius estimate.
- Our fibre Lipschitz bound (1,489) is larger than the release's `distBound_8` (1,083) alone: ours is not cheaper for every consumer.

## Gaussian groundwork round G1 (`S07G1/`): orthogonality chain ours, the residue is mostly not Gaussian

Memo `step7-memos/gaussian-g1/gaussian-g1-memo.md`, audit `step7-memos/gaussian-g1/audit-output.txt`. Ours (each
0 cited, 0 beyond vocabulary): `entropyConst_of` (F 0 = 0 from `scale`), `entropyIndep_of` (rename + `add`),
Gaussian kernel `centred_radius`, `pairing_disjoint`, `ranks_mul_disjoint`; orthogonality chain `polar_F`,
`pairing_F_off`, `natAbs_pairing_add`, `polar_natAbs`, `ranks_mul_off` (= `stepWord`), `orth_off`, `orth_block`,
`indep_orth` (= `matrixEqZero_3`); `digitOrth_of`; `opposite_coord` (= `valuationBound_30` from `lift`), `polar_entropy`,
`pairing_invariant`, `succ_invariant`, `weightPolar_of'` (= `eqvRefl`, polar part).

Count: digit orthogonality 635 → 608; Pythagoras 913 → 912. The chain law now enters the digit branch only through
the leaf (CancelSteps) = `RenamingDisjointCondition.comapBound` (146). What the "~690 Gaussian foundations" really
are: averaging lemma (Avg/Ort 155), renaming bookkeeping (~130), CancelSteps (146), digit-model facts (~117); the
other round-5 leaves (digit flats 79, opposite 89, digit measure 118) still reach the release chain separately.
Next: CancelSteps from the chain law at lifts; reroute `entropyFlat`/`digitOpposite` through `Orth`; averaging lemma.

## Gaussian groundwork round G2 (`S07G1/Lift`, `Flats`): the Gaussian law at lifts is ours

Memo `step7-memos/gaussian-g2/gaussian-g2-memo.md`. Ours (0 cited, 0 beyond vocabulary): `pairing_chain`
(= `matrixIdentity_249`, chain law at a lift gives a bivariate Gaussian tail, pairing 0), `cancel_lift`
(= `valuationBound_40`), `cancelSteps_of` (= `comapBound`), `orthFacts_of`, `digitFacts_of`, `entropyFlat_of`
(= `zModStrictBound`), `digitFlat_of` (= `PrimeDigitModel.flat`); flat construction kept as leaves `FlatOf`, `ModelFlat`.
Count: digit orthogonality 608 → 506; Pythagoras 912 → 910. The release chain law now enters Pythagoras only through
`DigitOpposite` (208, `matrixSpanRange`) and `DigitMeasureLog` (130, `D.m = logMeasure`).

## Gaussian groundwork round G3 (`S07G1/Opp`, `Meas`): Pythagoras no longer reaches the release Gaussian law

Memo `step7-memos/gaussian-g3/gaussian-g3-memo.md`. Ours (0 cited, 0 beyond vocabulary): `oppFacts_of`,
`digitOpposite_of` (= `matrixSpanRange`), `entropyAdditive_of` (= `matrixIdentity_74`), `radius_entropy`
(= `radius_sq_entropyFiltration_eq_entropy`), `measFacts_of`, `digitMeasureLog_of` (= `measureIdentity_2`); constructions
kept as leaves `OppositeFrom` 277, `AdditiveFrom` 187, `MeasureFrom` 436. Pythagoras 910 → 738, and `#g1_has` confirms
its closure no longer contains `HasGaussianChainLaw.algebraMapMapRingHom`. Remaining 738 is non-Gaussian: averaging,
renaming, box-sum constructions, and the digit-measure argument (self-similarity + Weyl).

## Gaussian groundwork round G4 (`S07G1/MeasOwn`, `AvgOwn`): digit measure and averaging lemma ours

Memo `step7-memos/gaussian-g4/gaussian-g4-memo.md`. Ours (0 cited, 0 beyond vocabulary): `mass_of`, `selfSim_of`,
`measure_log_of`, `digitMeasureLog_of'` (= `measureIdentity_2`: mass + self-similarity under `μ ↦ √2μ mod p` + Weyl
uniqueness), `rNonpos_own`, `nonpos_of` (= `valueNonpos_21`), `avg_of` (= `valueEqZero_304`), `ort_of` (= `matrixEqZero_31`).
Pythagoras 738 → 735; residue by leaf: two-embedding existence `Embed` 286, box-sum opposite construction 141,
weighted-model flat 61, √N bound 38, profile additivity 39, step-lattice facts 29, lift paths 27, rest small.

## Gaussian groundwork G5 (shared constructions; S07G1/SubOwn.lean, memo step7-memos/gaussian-g5/)

* Two-embedding existence (`Embed`, 286): closure step `existsSub7_of` and power-law step `powerPairs_of` ours (0/0).
  The power law is the geometry's `power` axiom; the 79 is only the box-sum normalisation (78). Remaining pieces:
  abstract embedding theorem (2), realisability (85 + 57), weight extension (~110).
* Box-sum opposite pair (`OppositeFrom`, 277 alone): mapped, not rebuilt. It is digit splitting of a uniform residue
  mod p^j into independent groups, written as renaming representations (76 + 36 + 68 + 25 + small 72). No Gaussian input.
* Pythagoras count unchanged (735). Open targets: T1 none; T2 and T4 sharper (power axiom pinned).

## Gaussian groundwork G6 (opposite pair and two-embedding rebuilt; S07G1/SplitOwn, OppOwn, EmbOwn, Assemble8; memo step7-memos/gaussian-g6/)

* Ours (0/0): digit splitting layers, `oppositeFrom_of` (whole `matrixSpanRange` argument), `embed_of` (`existsSub_3`,
  charts, radius identity). Remaining release citations are explicit leaf classes (`OL`, `EL` via `type_of%`; `SL`, `SubL`).
* Pythagoras 735 → 727 (chain-law free). The count only falls when leaves are proved from scratch. The content of
  the leaves: finite-cube homogeneity, fresh coordinates, approximation of fixed vectors, realisability and weight
  extension. About 20 recurring theorems are `mixedRenamingGroup` vocabulary.

## Gaussian groundwork G7 (leaves from scratch; S07G1/CylOwn … PPathOwn, Assemble9–12; memo step7-memos/gaussian-g7/)

* Ours from Mathlib only (0/0): block law `cyl`, homogeneity on block cubes, uniformity/independence leaves,
  renaming tools, uniform linear forms, digit-model operations (`model_at` → add/scale/zero/pairing/mass), model
  flat, filtration sum on disjoint blocks, spreading by block swaps. About 35 leaves in all.
* Pythagoras 727 → 700. Finding: 410 of the 700 are shared by ≥2 of the 235 remaining entry points (renaming-group
  vocabulary ~20 reached ~108 times; partition-path filtration calculus). Single leaves now give 0–3 each. The next
  drop needs the PartitionPaths filtration calculus owned as a unit.

## Gaussian groundwork G8 (partition-path toolkit as one unit; S07G1/FiltOwn, ProfOwn, EntOwn, AddOwn, Assemble13; memo step7-memos/gaussian-g8/)

* Ours (0/0): filtration calculus (move, support, renamings, step paths, disjoint and finite sums) swapped into all
  copies; entropy profiles (quantiles, Cauchy–Schwarz, lift path, one-step profile, kernel entropy = Shannon,
  additivity over disjoint blocks via product cubes and quantile laws).
* Pythagoras 700 → 613; partition-path share 309 → 222. The remaining share is renaming vocabulary, keyed variables
  and independence/range lemmas behind the copied flat/opposite proofs.

## Gaussian groundwork G9 (independence and range lemmas as one unit; S07G1/RangeOwn, Assemble14; memo step7-memos/gaussian-g9/)

* The copied flat and opposite proofs now read `Indep.rangeIdentity`, `IsUniformLocal.rangeIdentity`, `isRatLeSqrt`
  and `pairwiseGtDisjoint` as leaves; all four are ours (the last new: shifted copies on disjoint column ranges,
  product law by induction, `transport`).
* Pythagoras 613 → 590 (346 shared, 244 exclusive). Next: averaging leaves, then the two-embedding leaf.

## Gaussian groundwork G10 (averaging leaves; S07G1/RootOwn, CopyOwn, Assemble15; memo step7-memos/gaussian-g10/)

- √N bound (`mulBoundInProof_63`) ours: limit of projections onto fixed-vector cones of an exhaustion, made invariant by swap renamings, so polar vectors pair ≤ 0 off their block; leaf 87 → 26 (release instances for the action).
- Disjoint copies (`actEqS` + `integralEqSum`) and renamings-fix-filtrations-off-block (`moveIdentity_13`, `IsFiltrationOn.moveEqX`) ours; 57 → 23 and 41 → 23 (renaming vocabulary).
- Pythagoras 590 → 547.
- G11: `stepSub` rank calculus (release `SubPower`) owned as a unit (S07G1/SubCopy, Assemble16): Pythagoras 547 → 529.
- G11b/c: weight extension by disjoint blocks (`spanIdentity_40`, S07G1/SpanCopy, Assemble17) and digit-measure uniqueness by Weyl (`mEqMeasure_2`, S07G1/WeylCopy, Assemble18) owned: Pythagoras 529 → 509 → 495. 
- G12: NatAbs (S07G1/NatCopy, Assemble19) and orthogonal-cones-as-product (S07G1/BoxCopy in FlatCopy) owned: Pythagoras 495 → 479 → 469. Remaining frontier ≤ 10 per piece (conj', coneAck, indepZMod, indicatorBaseIdentity); ~315 shared vocabulary.

- Paused Dec 31 (Lui: pause for the week). Handoff: step7-memos/gaussian-handoff/HANDOFF-tue.md.

## Ranked residue after round 6

The core's proofs are ours; what remains is its foundation, all classical in kind:
1. **Finite-level HN** (Grothendieck splitting): `tendstoBound_9` 381, `powBoundInProof_308` 332, `matrixBound_183` 316.
2. **Parabolic weight's Lipschitz calculus**: `subLeDist_5` 358, `subLeDist_14` 198, `isAdmissibleEqRange` 148.
3. Frobenius scaling `matrixIdentity_709` 132 (deg F* = p·deg); `onePointEqValuationBound_2` (by uniqueness via `stab_of`, memo §6).
4. Degree lower semicontinuity `matrixLeLiminf` 118; jet calculus 121; apartment splitting 86.
5. Gaussian groundwork (~690, other thread; round G1 above: mostly averaging and renaming bookkeeping); earlier residue (rounds 4–5).

---

# Round 7 (Dec 30): the core's foundations (finite-level HN, parabolic Lipschitz calculus)

Lean in `own-abc/OwnAbc/S07R7HN`, `S07R7Lip`. Memos are in `own-abc/step7-memos/round7/`.

## Finite-level HN `Data.eRealSubmonoidEnd`: every layer ours; most of it was not HN

- `tendstoBound_9` is not HN: 358 of its 381 outside the cell half are `subLeDist_5` (the Lipschitz calculus), entering
  only through continuity of ξ ↦ Σ_v Φ_v(z_v, ξ) (`continuousGtSum`); the rest is density with degree (`distLeAdd_24`).
- The real finite-level HN, outside both the cell half and the Lipschitz calculus, is **143** (release 159), not 381+332+316.
- Plain math: every finite-degree saturated sub-bundle 𝔟 satisfies pdeg 𝔟 ≤ ⟨[𝔟_p], Sat_p⟩, from Riemann–Roch for
  𝔟 ∩ E (`tendstoGt_34`), an evaluation count at one point (`isSaturatedHs`) and an integer-step pairing count
  (`matrixEqRange_2`); layer cake integrates it over steps (`finrankPos`); hulls give equality (`onePointInftyEq`).
  Classical reading: Faltings–Totaro / Shatz polygon, Mehta–Seshadri parabolic degree. **No Grothendieck splitting is
  ever built**; splitting is only the classical reading.
- Frobenius compatibility Sat(F*D) = F*Sat(D) with weights ×p (`dataImageIdentity`) is the real input under
  `matrixBound_183`: stepwise ≤ plus equal degree (`sumIdentity_3` twice) gives equality (`xEqY_5`).
- Ours (`S07R7HN/HN.lean`, each 0 beyond vocabulary): `eRealSubmonoidEnd_of`, `tendstoBound_9_of`, `continuousGtSum_of`,
  `matrixBound_183_of`, `powBoundInProof_308_of`, `finrankPos_of`, `intEqLe_of`, `onePointInftyEq_of`,
  `leOfTendstoTendstoGtLe_of`, `matrixEqRange_5_of`, `dataImageIdentity_of`, `dataImageIdentity_3_of`,
  `powIdentity_303_of`; Mathlib-only (0 repo theorems): `pairing_self_of`, `tendsto_pairing_of`, `qpos_of`, `q0_of`,
  `down0_of`, `qsucc_of`, `count_of`. `eRealSubmonoidEnd` 1,423 → 1,407 with release leaves (936 is vocabulary).
- Leaves outside both halves (none owns more than 23): Frobenius stepwise inclusion 54 (`famIdentity_21`: H⁰(F*E(e)) is
  the Frobenius pull of H⁰(E)), relabelling `natAbsIdentity_4` 27, density with degree `distLeAdd_24` 21, level-f point
  term 12, Riemann–Roch for 𝔟 ∩ E 10, layer cake 9.

## Parabolic Lipschitz calculus: every target has its own layer; a vocabulary floor of ~828

Ours (`S07R7Lip/Lip.lean`, 54 theorems, each 0 beyond vocabulary): McShane step + generator compatibility for
`existsSubmonoidEndGenCondition` (`existsGen_of`, `genCompat_of`, `sameLevel_of`, `mcshane_of`; Birkhoff triangle
`rank_tri_of`, `sqrt_tri_of` from Mathlib alone); `subLeDist_14` (`satMixed_of`: q-limit of the CAT(0) quadrilateral
inequality, `jetDist_of`, `matrixStep_of`); `isAdmissibleEqRange` (`evDense_of`, `densePairs_of`); `subLeDist_5`
(truncation, dominated convergence, sandwich: `truncCont_of`, `truncLim_of`, `integrable_of`, `lower/upperSandwich_of`,
`measurable_of`); `subLeDist_7_of`; `matrixIdentity_709_of`; `finSuper_of`/`finUpper_of` (level-f bounds are level-0
`addBound_8`/`matrixBound_3` rescaled by p^f); and `onePointEqValuationBound_2` by uniqueness (`stab_of`, `unique_of`,
`onePointEqValuationBound_2_of`, `cand_of`).

| statement | release | ours, release leaves plugged in |
|---|---|---|
| `subLeDist_7` | 1,154 | 1,132 (outside cell half 359 → 338) |
| `subLeDist_5` | 1,152 | 1,134 |
| `existsGen` | 827 | 819 |
| `subLeDist_14` / `isAdmissibleEqRange` | 958 / 886 | 956 / 884 |
| `matrixIdentity_709` | 869 | 865 |

**Why the sizes barely drop:** Φ is defined as `(genLeMul s z).choose`, so every statement about Φ carries the 828
theorems behind it (348 beyond vocabulary: `subLeMatrix`, `exists_liftImpl`). The fix is to define Φ by the explicit
McShane formula. The McShane step itself is tiny; the content is the compatibility `subLeGen` (665 own).

Overlap: the Lipschitz pieces have essentially 0 outside the HN trio; this layer is the HN trio's common foundation.

## Corrections to round 6

- Finite-level HN is 143, not ~1,030; `tendstoBound_9` is the Lipschitz calculus. `powBoundInProof_308` is the f = 0
  identification plus a degree bound, not "the section count" (that is the hull equality case `antisymmGeOfTendstoEq`).
- The 828 is not "the Lipschitz-extension theorem": McShane is tiny; the content is the compatibility `subLeGen`.
- `subLeDist_5`'s bulk is finite-level integrability (the sandwich), not truncation plus density.

## Ranked residue after round 7

1. **Redefine Φ by the explicit McShane formula** and prove `subLeGen` (665) ourselves: this removes the ~828 floor
   from every Φ statement.
2. **Level-0 facts**: `addBound_8` 139, `constSubmonoidEndEq` 131, `SaturatedFiltration.subLeDist` 108, `matrixBound_3` 97,
   `tendstoGtAtTop_33`.
3. Density `existsIsAlgebraicEval` 121, `distLeAdd_34` 120, `distLeAdd_24` 21; Frobenius one step `matrixIdentity_252`
   (`valuationBoundEqMul` 369 own); Frobenius stepwise inclusion `famIdentity_21` 40.
4. Gaussian groundwork (other thread); earlier residue (rounds 4–6).

---

# Round 8 (Dec 30): the parabolic weight by its explicit formula, and `subLeGen`

Lean in `own-abc/OwnAbc/S07R8Phi/Phi.lean` (74 theorems, each 0 beyond vocabulary). Memo in `own-abc/step7-memos/round8/`.

## Φ' by the McShane formula

The release's extension (read in `genLeMul`'s proof) is McShane's: Φ_lat(s,z)(x) = inf over (f, 𝔟) of
w_f(𝔟) + |z|·√rd(x, gen_f 𝔟); the cone weight is its integrated degree. Ours: `phiLat_lip` (the Lipschitz bound, no
hypothesis: if the terms are unbounded below Φ' ≡ 0), `phiLat_gen`/`phiLat_genCond` (values on generators and the full
`GenCondition_4`, from an explicit hypothesis `GenCompat`, which is also necessary), `genCond_unique_of` →
`latEq_of`/`coneEq_of` (Φ' = Φ by density of generators, `genBound_4`). All round-7 layers restated for Φ':
`phi_subLeDist_5/7/14`, `phi_isAdmissibleEqRange`, `phi_matrixIdentity_709`.

- **Statement vocabulary: Φ 828 → Φ' 479.** The 479 left is the objects themselves (lattice 317, weights 258, cone 405).
- **Closures with release leaves do not move** (`phi_subLeDist_5/7` 1,132, `_14` 959, `_709` 866): every consumer uses
  the values on generators, and for Φ' those are exactly the compatibility. The 348 are no longer hidden in a `choose`;
  they are one named hypothesis, `GenCompat` = `subLeGen`.

## The compatibility `subLeGen`: q-jet asymptotics

Ours: `subLeGen_of`/`subLeGen_deep_of` = `lifts_of` (`pullAt_of`, `pullWeight_of`; Mathlib-only `up_down_of`,
`coords_up_of`, `coords_ne_of`) + `sameLevel_of` + `famLip_of` (replaces `SaturatedFamily.subLeMatrix`: the
quadrilateral inequality for one-step jet filtrations) with `famQLim_of` (replaces `tendstoGtMatrix_3`: truncation plus
Cauchy, via `jetLip_of`, `pairLip_of`, `arith_lim_of`, `approx_lim_of`) and `pullWeight_of_jets` (replaces `pullEqMul`).
Sizes with release leaves: `subLeGen` 824 → 800 (beyond vocabulary 345 → 321); `subLeMatrix` 661 → 649;
`exists_liftImpl` 705 → 695; `tendstoGtMatrix_3` 635 → 645 (our route uses the jet-rank and pairing leaves).

Lifting and same-level are bookkeeping (≤ 2 outside vocabulary each). The real leaves (outside the 479): jet
stabilisation `SaturatedFamily.matrixIdentity_699` 112; jet rank `ComapEqTruncTheory.mulIdentity_17` 47 (186 own);
pull-jets `pullEqStep` 160 own; truncations converge `tendstoGtDist_2` 25; quadrilateral `matrixLeDist_3` 18.

## Corrections to round 7

- The McShane redefinition removes the ~828 floor from *statements*, not from closures with release leaves.
- `subLeGen`'s content is the q-jet asymptotics, not lifting.

## Ranked residue after round 8

1. q-jet asymptotics: jet stabilisation `matrixIdentity_699`, jet rank `mulIdentity_17`, pull-jets `pullEqStep`.
2. The 479 object vocabulary (would need redefining the lattice instance on `submonoidEnd_2`).
3. Level-0 facts and density (round 7 items 2–3); Gaussian groundwork (other thread); earlier residue.

---

# Round 9 (Dec 30): q-jet asymptotics under Frobenius

Lean in `own-abc/OwnAbc/S07R9Jet/Jet.lean` (38 new theorems, each 0 beyond vocabulary; round 8's `subLeGen` chain copied
in and re-audited). Memo in `own-abc/step7-memos/round9/`.

With release leaves plugged in, `subLeGen` drops to **746 / 267** (closure / beyond the 479 vocabulary; round 8 800 / 321,
release 824 / 345), assembled as `subLeGen_r9_of` from 36 named leaves.

| leaf | before → ours (closure / outside vocabulary) | plain math |
|---|---|---|
| jet stabilisation `matrixIdentity_699` | 440/112 → 410/82 | bookkeeping on two exact sequences of jet modules: the top step adds rk (`truncTop_of`), a zero bottom constraint shifts one order (`truncShift_of`); not Castelnuovo–Mumford regularity |
| jet rank `mulIdentity_17` | 187/47 → 181/41 | the chart translates jets at g to standard jets (`chartFam_of`, `jetRk_of`); standard jets have rank q·r (`stdRk_of`, `slopeQ_of`): Hilbert slope + saturation (divisibility by X) + an exactness count |
| pull-jets `pullEqMatrix` / `pullEqStep` | 458/101 → 439/82; 405/61 → 394/50 | `pullJet_of` ← `pullEqStep_of` ← `pullSum_of` ← `pullFam_of`; `pullEqFam` = inclusion + rank count n·r = Σ_r ⌈(n−r)/p⌉·r |
| truncation `tendstoGtDist_2` | 25 → 24 | dominated convergence (`tendstoTrunc_of`); all cost in `distEqMax` |
| quadrilateral | 162 → 154 | `quadT_of`, `quad4_of`, `quadPair_of` from Mathlib alone, given CN at every t (Reshetnyak / Berg–Nikolaev) |

**Correction to round 8:** the quadrilateral leaf costs 162 as used, not 18, because of the L² CAT(0) instance `iccHaveI`.
The biggest remaining block under `subLeGen` is L² cone geometry, not jets; the jet-specific residue is about 30.

## Ranked residue after round 9

1. **`JetCN`** (154 / 139 own): `measureIntegrableBound` 79, `dense_finiteRange` 23, `completeSpace` 20, `distBound_175` 9.
   The quadrilateral needs only CN at all t, not completeness. Next: prove CN at t for (1−t)x ⊞ t y directly,
   generalising the midpoint bound.
2. GL₂ coordinate change (`ChartSat` 26, `PullJetLe` 35; `comapSubmoduleEqMatrix`, `matrixNeZero_2`).
3. L² step integral (`PairStep`/`JetStepInt` 30 each, 2 own); `DistMax` 24.
4. Earlier residue (rounds 5–8); Gaussian groundwork (other thread).

---

# Round 10 (Dec 30): CAT(0) convexity on the L² filtration cones

Lean in `own-abc/OwnAbc/S07R10CN/CN.lean` (18 new theorems, each 0 beyond vocabulary). Memo in `own-abc/step7-memos/round10/`.

**What the release does.** `iccHaveI` (144 outside vocabulary) proves CN in two parts: the midpoint bound for
finite-range x, y, which needs `measureIntegrableBound` (79): ⟨z,x⟩ + ⟨z,y⟩ ≤ ⟨z, x ⊞ y⟩, from a layer-cake formula
(`prodIdentityIdentity_4`), integrated rank modularity (`prodIdentityBound_2`) and `degBoundInProof_2`, which is Choquet
superadditivity on the grid of two chains (Choquet/Schmeidler, Shapley–Edmonds greedy, Birkhoff distributivity); then
extension to all pairs by density, completeness and Cauchy (`priorityNormedAddCommGroup`) and dyadic t-points
(`distBound_175`).

**Ours (`cn_of`).** CN at every t for the explicit point (1−t)x ⊞ t y, with no completeness and no dyadic step: the
same superadditivity applied to (1−t)x and t y (dilation keeps the range finite), and the limit point is known in
advance, since the apartment identities give (1−t)⟨p,x⟩ + t⟨p,y⟩ = |p|² (`addIdentity_498`, `addIdentity_579`,
`convolution_comm`), forcing the t-points of finite-range approximants to converge to p. One layer down: `superFin_of`
(pointwise `infMod_of` from the lattice class fields alone, then integrated), `denseFin_of` (discretise, then truncate).
`subLeGen_r10_of` = round 9's assembly with `JetCN` replaced.

| measured | before | now |
|---|---|---|
| `JetCN` | 154 | 117 (release density) / 127 (ours) |
| `Quad` | 154 | 127 |
| finite-range superadditivity | 79 | 75 |
| `subLeGen` (closure / beyond 479 vocabulary) | 746 / 267 | **705 / 226** (release 824 / 345) |

**Correction to round 9:** density cannot be bypassed (ranks are real-valued, so filtrations need not have finite
range); completeness and the dyadic step can.

## Ranked residue after round 10

1. `degBoundInProof_2` (58 / 34 own): `stepIdentity_44` 21 (steps of ⊞ at finite range), `framePreIdentity_10` 13 (two
   chains generate a distributive sublattice), `univFilterBound` 13 (Choquet superadditivity via a greedy core vector; next).
2. Apartment identities `MomConv`/`MomConvSq` (~42 shared), from `evalIffEqMeasure`.
3. From round 9: GL₂ coordinate change, `PairStep`/`JetStepInt` 30, `DistMax` 24, new `DiscDist` 16; earlier residue.

---

# Round 11 (Dec 30): the leaves under `subLeGen`, one by one

Lean in `own-abc/OwnAbc/S07R11Leaves/Leaves.lean` (each new theorem 0 beyond vocabulary). Memo in `own-abc/step7-memos/round11/`.

**`subLeGen` with release leaves plugged in: 596 / 117** (closure / beyond the 479 vocabulary; round 10 705 / 226,
release 824 / 345). `subLeGen_r11_of` with all leaves as hypotheses: 492 = its vocabulary.

| leaf | before → now (outside 479) | how |
|---|---|---|
| Choquet superadditivity `degBoundInProof_2` | 58 → 9 (own 0) | Birkhoff two-chain distributivity `twoChain_inf`, greedy core (Shapley–Edmonds) `greedy_core`, `choquet_super`, all from Mathlib alone; only input is rank continuity along chains (inside vocabulary). `SuperFin` 75 → 29 |
| apartment identities `MomConv`/`MomConvSq` | 42/43 → 9/9 (own 0) | quadrant values, uniqueness of the measure on quadrants, inclusion–exclusion via Birkhoff (`quadDiag_of`); `JointConv` 41 → 9, `ConvComm` 11 → 0 |
| functional calculus `DistMaxL` / `DiscDist` / `DistComp` | 24/16/7 → 10/3/1 | truncation and discretisation are monotone reparametrisations; dist(x, φ∘x)² = ∫(a − φa)² dμ_x gives both |
| `PairStep` / `JetStepInt` | 30 → 17 each | what remains is `StepForm` |
| GL₂ step `ChartSat` | 26 → 2 | **no inverse matrices and no det Sym^e g ≠ 0 needed**: only the intertwining Sym^{e+1}g·(αX+β) = (α′X+β′)·Sym^e g |

## Ranked residue after round 11

`PullJetLe` 35/13, `ChartRkPieces` 18/2 (rest of the GL₂ block; same no-inverse route via `matrixIdentity_16`,
`matrixEqOne_3`), `DegForm` 18/3 and `StepForm` 17/1 (layer-cake pair), `OneStepPair` 15/6, `Scale` 13/9, then a tail
of ≤ 7 each. Beyond `subLeGen`: the 479 object vocabulary; level-0 facts and density (round 7); Gaussian groundwork
(other thread); earlier residue.

---

# Round 12 (Dec 30): `subLeGen` down to its definitions

Lean in `own-abc/OwnAbc/S07R12Leaves/Leaves.lean`. Memo in `own-abc/step7-memos/round12/`.

**`subLeGen` with release leaves plugged in: 493 / 14** (closure / beyond the 479 vocabulary; round 11 596 / 117,
release 824 / 345). Composite `subLeGen_r12_deep` (`compat_r12`); after (a)–(c) only: `subLeGen_r12abc_deep` 525 / 46.

- **(a) GL₂ block without inverse matrices**: `PullJetLe` 35 → 0, `ChartRkPieces` 18 → 0, `ToZeroDet` 2 → 0; Sym
  multiplicativity from Mathlib's `homogenize` plus Frobenius residue blocks.
- **(b) layer-cake pair** `DegForm` 18 → 1, `StepForm` 17 → 1 (signed layer cake + Fubini).
- **(c)** `OneStepPair` 15 → 1, `Scale` 13 → 1. The 1 left in (b), (c) is always `measureIdentity_10` (`JointComp`).
- **(d) tail, all 0**: `SatDiv`, `SymInter`, `KerSplit`, `StdMulInto`, `StdTrunc`, `StdMono`, `TruncPi`, `MulRank`,
  `ShiftPi`, `PullSplit`, `GenLattice`, `MeetLe`, `JetMono`, `LenSum` (Hermite's identity).

**Audit caveat.** All (a)–(c) theorems and `satDiv_of`, `symInter_of`, `comap_comap_of`, `lenSum_of` are hypothesis-only
(0 beyond vocabulary, 0 release theorems cited). The other (d) proofs (`truncPi_of`, `shiftPi_of`, `mulRank_of`,
`jetMono_of`, the trunc cluster to `kerSplit_of`, `genLattice_of`, `pullSplit_of`) are 0 outside the 479 but cite release
lemmas inside the vocabulary (`aEqB`, `rank_bot`, `eIdentity_2`, `cofiniteEq`): they are leaf replacements, not
hypothesis-only layers. Converting them is mechanical.

**What is left (14):** `measureIdentity_10` (`JointComp`), a real leaf (route: quadrant comparison via `QuadUnique` +
continuity along directed sups); and 13 well-definedness proofs inside the release definitions of truncate,
discretize and ⊞ (`stepGt_*`, `iioGt`, `LimTendstoAtTopAntiData.add`, `directedGtStep`, `stepEqIio_3`,
`supLeSupLeftSupLeSupRightEq`, `relLeENNReal`). These sit in the *statements* of `DistMaxL`, `DiscDist`, `ConvComm`, so no
proof can remove them; that needs our own definitions of those three operations.

---

# Round 13 (Dec 31): `subLeGen` is ours

Lean in `own-abc/OwnAbc/S07R13Final/Final.lean`. Memo in `own-abc/step7-memos/round13/`.

**`subLeGen_r13_deep` with release leaves plugged in: 479 / 0** — closure equals the statement's vocabulary; nothing
beyond it (round 12 493 / 14, release 824 / 345). Under the stricter `#r13_direct2`, all 80 round-13 declarations and
every round-8–12 lemma `subLeGen_r13_of` walks into cite 0 release theorems. Axioms: propext, Classical.choice, Quot.sound.

- **`measureIdentity_10` (`JointComp`) proved** (`jointComp_of`): compare both measures on quadrants; a quadrant's preimage
  is U×V with U, V upper sets of ℝ, each a countable union of rays (`upper_cover`). Classical: π–λ uniqueness for
  distribution functions on ℝ² (Billingsley Thm 3.3, §12) plus the quantile transform.
- **Our own ⊞, truncation, discretisation**: `trunc13`, `disc13` as `comp` reparametrisations; `conv13` with our
  well-definedness proof `convWD_of` (from `InfSupDir`, and `SupInfDir` now derived from `RankAnti` by `supInfDir_of`).
  Agreement with the release: `trunc13_eq`, `disc13_eq`, `conv13_eq` (`rfl`). The CN chain restated for `conv13`
  (`cn13_of`, `denseFin13_of`) compiled unchanged.
- **Tail hypothesis-only**: `truncPi13_of`, `shiftPi13_of`, `jetMono13_of`, `stdTrunc13_of`, `mulRank13_of`,
  `stdMono13_of`, `stdMulInto13_of`, `kerSplit13_of`, `genLattice13_of`, `pullSplit13_of`, on our own membership API.

**Correction to round 12's audit:** `#r12_direct` skipped names containing `_eq_`, hiding
`rank_eq_rank_map_add_rank_inf_ker`; `mulRank_of`/`kerSplit_of` cited 5 and 7 release theorems, not 4 and 6.

**What remains under `subLeGen`:** 42 imported release leaves, all inside the statement's vocabulary — the release's own
facts on the way to defining the objects (joint measure from `exists_jointRankMeasure`, L² metric as a second moment,
rank-continuity fields). Proving them would cut the leaf count, not the beyond-vocabulary count. Cheapest: `SelRank`,
`RankMapLe`, `TruncNullity` from `RankNull`; `PolyMulComp` from Mathlib. Deepest: `JointQuad`/`QuadUnique` (2-D
Lebesgue–Stieltjes) and `DistJoint`/`MomDist`.

**Step 7 picture after round 13.** Under the lifting model, the compatibility behind the parabolic weight is now ours
down to vocabulary. The remaining step-7 residue lies elsewhere: the 479 object vocabulary itself; level-0 facts and
density (round 7 items 2–3: `addBound_8`, `constSubmonoidEndEq`, `existsIsAlgebraicEval`, …); Gaussian groundwork (other
thread); and the earlier residue of rounds 4–6 (other half of `powBoundInProof_565`, `submonoidEndBound_2`,
`stepLeReal_2`, bundle `sumCongrMatrixBound`, Witt nodes 11–14, box-sum degree estimate, tent lift, rounding).

---

# Round 14 (Dec 31): level-0 facts and density

Lean in `own-abc/OwnAbc/S07R14Level0`, `S07R14Density`. Memos in `own-abc/step7-memos/round14/`. All new layers add 0
beyond vocabulary and cite 0 release theorems under the strict check; axioms propext, Classical.choice, Quot.sound.

## Density: the release's density routes through the whole jet theory; ours doesn't

**Flag:** release `genEqAeval` goes through `exists_liftImpl`, which also lifts the parabolic weight
(`pullIdentity_7`: 687 closure, 513 own), i.e. the pull/jet theory. Density needs only a lattice element and its
degree. Our `lift_of` drops the weight clause and closes in 120, all inside its vocabulary. 66 theorems ours.

| statement | release → ours, release leaves plugged in (closure / beyond vocabulary) |
|---|---|
| `existsIsAlgebraicEval` | 856 / 451 → 488 / 83 |
| `distLeAdd_34` | 858 / 444 → 431 / 17 |
| `distLeAdd_24` | 901 / 487 → 502 / 88 |
| `rangeStrictBound_3` | 866 / 461 → 484 / 79 |
| consumer `isAdmissibleEqRange` | 886 / 472 → 500 / 86 |
| consumers `distBound_134` / HN `distLeAdd_15` | 885 → 500 / 902 → 502 |

Remaining: `avgApprox` 71 and `finApprox` 70 beyond vocabulary (truncation/discretisation of L² steps, L² metric
lemmas, `measureIdentity_10`): plain measure theory, and much of it already ours from round 13.

## Level-0 facts: the content was the jet Gram facts

Ours (19 layers): `filtLim_of`, `filtLayer_of`, `qLim_of`, `satLeft(G)_of`, `satSuper(G)_of`, `jetGeneric_of`,
`satUpper(G)_of`, `famUpper_of`, `constW_of`, `rescale_of`; from Mathlib alone `stepMeas14_of`, `stepInt14_of`,
`intDeg14_of`, `iteSub14_ae`, `qdiv14_of`.

| statement | before → after (closure / beyond vocabulary / outside density half) |
|---|---|
| `tendstoGtAtTop_33` | 665/272/77 → 434/41/22 (a relabelling of `tendstoGtMatrix_2`; content = round 13's family jet limit) |
| `SaturatedFiltration.subLeDist` | 743/460/108 → 512/229/49 |
| `matrixBound_3` | 690/407/97 → 473/190/43 |
| `addBound_8` | 806/362/139 → 742/298/88 |
| `constSubmonoidEndEq` (Φ') | 888/401/132 → 569/82/27 |
| consumers `phi_subLeDist_5/7`, `_14` | 1,132 → 1,115; 959 → 839 |

Corrections to round 7: `constSubmonoidEndEq`'s 131 and half of `matrixBound_3`'s 97 came from `constEqMatrix_2` (657),
now removed by `constW_of`; the identity itself is bookkeeping.

## Ranked residue after round 14

1. **Jet Gram / asymptotic-fibre facts** under all five level-0 pieces (`powEqMul_10` 77 own, `mulLeMatrix_3/_7`,
   `matrixLimUnderEqEq`, `tendstoGtMatrix_5`, `oneMulSqrtSqEq`); route: `MonoMonotoneTopValEqData` from round 8's jet
   rank plus round 12's `DegForm`/`StepForm`. Then `JetUpper` (`matrixBound_138`), constant jets (`constEqMatrix_3` 412,
   `constIdentity` 211).
2. **Lattice properties of Φ' proved directly** for `phiLat`: round 8 transfers seven of them from the release Φ (~845
   each); proving them directly is the next lever for the Lipschitz consumers.
3. Density's `avgApprox`/`finApprox` (plain measure theory).
4. Gaussian groundwork (other thread); 479 object vocabulary; rounds 4–6 residue.

---

# Round 15 (Dec 31): jet Gram facts and the explicit weight's lattice properties

Lean in `own-abc/OwnAbc/S07R15Gram`, `S07R15Lattice`. Memos in `own-abc/step7-memos/round15/`. All new layers cite 0
release theorems under the strict check and add 0 beyond vocabulary; axioms propext, Classical.choice, Quot.sound.

## Jet Gram facts: one theorem, two instantiations

The whole Gram family is one theorem: a monotone f from families to a rank lattice with f(const ⊤) = ⊤ and
val(f 𝔟) = q·rk 𝔟 (`MonoTopVal`, release `MonoMonotoneTopValEqData`), instantiated at the fibre (q = 1) and at the jet
module (round 8's `JetRank` + `JetTop`). From it: two-variable layer cake (`mtvForm2_of`), q·⟨c,c'⟩ ≤ ⟨x,y⟩
(`mtvGramLe_of`), q·⟨c,c⟩ = |x|² (`mtvGramEq_of`), hence `JetNorm` (`powEqMul_10`), `JetGram` (`mulLeMatrix_7`),
`FibreCS` (`matrixLeDist_9`), `ConstGram`, `ConstLim` (`tendstoGtMatrix_21`), `limEq_of`. The step functional
`natDegreeNeEval` is ours from Mathlib alone (7 lemmas); constant jets `constJet_of`/`constJetTB_of`, `jetTop_of`.
Correction to round 14: `DegForm`/`StepForm` are not needed, only the signed layer cake plus ⟨1_S,1_T⟩ = val(S ⊓ T).

| statement (closure / beyond vocab / outside density half) | release | round 14 | round 15 |
|---|---|---|---|
| `SaturatedFiltration.subLeDist` | 743/460/108 | 512/229/49 | 490/207/28 |
| `addBound_8` | 806/362/139 | 742/298/88 | 715/271/61 |
| `tendstoGtAtTop_33` | 665/272/77 | 434/41/22 | 432/39/20 |
| `constSubmonoidEndEq` (Φ') | 888/401/132 | 569/82/27 | 567/80/24 |

## Lattice properties of Φ' proved directly

All seven, from the McShane formula, no transfer from the release Φ: `latZero_of`, `zeroData_of` 845 → 479 (no
hypothesis; round 8's ~845 was the cost of reaching the release `choose`), `top_of`, `bot_of`, `latEval_of` → 556,
`latConst_of` → 562 (the 77 beyond is round 14's `ConstW`), `monoZ_of` 844 → 521. `famZero_of` replaces
`isConstructibleMemAsIdeal`. `pairEq_of`, `cofLim_of` proved, content in `ConePairCof` (720) and `FibLim` (428).
Round 14's density plugs in.

**Consumers (both halves combined, release leaves plugged in):** `phi_subLeDist_5/7` 1,115 → 991;
`phi_isAdmissibleEqRange` 884 → 500; `phi_subLeDist_14` 839 → 830.

**Flag:** the lattice properties were not the expensive part. `phi_subLeDist_7` still has ~512 beyond vocabulary, mainly
the level-0 sandwich `satSuper_r14` 350 / `finUpper_r14` 318, `conePairCof` 249, `satMixed` 134, `satLeft` 128.

## Ranked residue after round 15

1. `MeetRankLim` = `SaturatedFamily.tendstoGt_2` (rank of meets converges cofinitely; 120 beyond): the one arithmetic
   leaf left in the Gram theory.
2. `JetUpper` (`matrixBound_138`) with `JetConstPi` = `constIdentity` (210): trunc/chart coordinate algebra, route written.
3. `JetShiftW` (146 beyond), `JetInc` (40), `ConstW` (143), `ConePairCof` (long), `RadialMetricAction.matrixLeDist`
   (CAT(0) Cauchy–Schwarz on `M.F`).
4. Gaussian groundwork (other thread); 479 object vocabulary; rounds 4–6 residue.

---

# Round 16 (Dec 31): meets, shifts, the jet upper bound and cone pairings

Lean in `own-abc/OwnAbc/S07R16Meet`, `S07R16Upper`. Memos in `own-abc/step7-memos/round16/`. All new layers cite 0
release theorems under the strict check; 0 beyond vocabulary except `cnGen_of` (5, unfolding round-13 own definitions)
and `fibLim_of` (1, an equation lemma). Axioms propext, Classical.choice, Quot.sound.

| leaf (closure / beyond vocabulary) | before → round 16 | plain math |
|---|---|---|
| `MeetRankLim` = `SaturatedFamily.tendstoGt_2` | 190/120 → 109/39 | summability of fibre-meet excess (`drop16_of`), point-by-point interpolation (`interp16_of`), values of a multiple, fibre rank |
| `JetShiftW` (`matrixIdentity_352`) | 404/146 → 344/86 | `L2Filtration.matrixIdentityEq` replaced by `TopPair` + `OneStepPair` (`momOfLat16_of`) |
| `JetInc` (`matrixBound_94`) | 299/40 → 276/17 | modular increment inequality from class fields + step-integral leaves |
| `ConstW` (`constEqMatrix_2`) | 414/143 → 354/83 | only ⊤ and ⊥ are used, both read off the defining supremum |
| `JetUpper` (`matrixBound_138`) | 461/203 → 374/116 | leading-coefficient rank–nullity, iterated and integrated; chart facts from `chart16_of` |
| `ConePairCof` | 720/245 → 515/40 | L² pairing limit: finite range, density, Cauchy–Schwarz (ε/5); pairing/radius iso derived (`pushIso16_of`) |
| `FibLim` | 428/165 → 415/152 | round 15's `fibreLim_of` + `limEq_of` |
| cone Cauchy–Schwarz `RadialMetricAction.matrixLeDist` | 410/175 → 237/2 (on `M.F`) | from round 13's CN (`cnGen_of`, `coneCS_of`) |

Consumers (release leaves plugged in): `SaturatedFiltration.subLeDist` 490 → 446; `addBound_8` 715 → 674;
`constSubmonoidEndEq` 567 → 516; `matrixBound_3` 474 → 403; `phi_subLeDist_5/7` 991 → 977 (Meet half) / 922 (Upper half);
`phi_subLeDist_14` 830 → 612 (Upper half).

**Flags.** (1) `constIdentity` is not needed for `ConstW`; no consumer of ours depends on it now. (2) The arithmetic of
the Gram theory is one exact sequence, not an estimate: everything rests on `EvalSplit` =
`ValCastSuccValSuccTheory.comapSubmoduleEq` (rank–nullity for evaluation at a point, ker ev_p = im ℓ_p); the
"summability" is degree bookkeeping on top. The release's interpolation (vanishing polynomial of degree |T|) is not
needed. (3) `ConePairCof`'s arithmetic input costs 1 beyond vocabulary; the rest of its 720 was generic analysis.

## Ranked residue after round 16

1. `EvalSplit` (`submoduleSystemSub_2`: ker ev = im ℓ for binary forms, 91/24) — would take `MeetRankLim` to ~0.
2. `ConstFilt` (285/124), `FibLim` (415/152), CAT(0) cone leaves `jetSuper`, `jetBox`; density `densePairs_r14`.
3. Small: `comapSym` 4, `jetCoord`/`coordIdentity` 7, one-step integral leaves, `chart_r16` 55.
4. The two round-16 files are parallel branches; merging them into one composite is bookkeeping.
5. Gaussian groundwork (other thread); 479 object vocabulary; rounds 4–6 residue.

---

# Round 17 (Dec 31): the evaluation exact sequence, cone leaves, and the merged composite

Lean in `own-abc/OwnAbc/S07R17Eval`, `S07R17Cone` (the latter merges both round-16 halves). Memos in
`own-abc/step7-memos/round17/`. All new layers cite 0 release theorems under the strict check (except `geoSpec_r17`,
which cites the definition of `geodesicPoint`); 0 beyond vocabulary up to equation lemmas. Axioms propext,
Classical.choice, Quot.sound.

## EvalSplit proved outright; the Gram theory's arithmetic is ours

`EvalSplit` 103/102 → 1/0 (`evalSplit17`), no hypotheses: over K the sequence 0 → K^e → K^{e+1} → K → 0 (multiply by
ℓ_p, evaluate at p) is split exact (`splitMat17_of`: ℓ_p·r + s·ev_p = 1); the splitting carries to W-valued forms, so
ker ev = im ℓ in any submodule system (`kerIm17_of` 91/24 → 1/0) and ℓ is injective (`lmulBot17_of`); rank–nullity from
the structure fields `rel_add`, `rel_inf`, `rel_map`. `RankNull`, `SupVal` now ours. **`MeetRankLim` 70/0** (release
190/120). `ConstFilt` 285 → 282/0 (`constFilt17_of`; only `SymInv` left, free under consumers); `JetConstPi` 210/127 →
99/16; own constant filtration `constF17`; `FibLim` 415/152 → 300/37 (nothing arithmetic left).

## Cone leaves and density

`jetSuper` 424/26 → 398/0; `jetBox` 459/40 → 433/14 (`ShiftPairL`, `PiPair`); `oneStepInt`, `botZero`, `finTail` → 0
beyond; `jetCoord` 103/36 → 79/12 (`SymRow` = `matrixEqDet_17`); `finApprox`/`avgApprox` 475/70 → 422/17; `densePairs`,
`isAdmissibleEqRange` ~500/86 → 447/33; `rangeStrictBound_3` 484 → 429. JetSuper and JetBox are generic CAT(0)-cone
facts from the defining property of geodesic points.

## Consumers (merged, release leaves plugged in; closure / beyond vocabulary)

| consumer | release | round 16 (best half) | round 17 |
|---|---|---|---|
| `phi_subLeDist_5/7` | 1,152 | 922/443 | 861/382 (Cone file); 948 (Eval file) |
| `phi_subLeDist_14` | 959 | 612/125 | 599/112 |
| `matrixBound_3` | 690 | 403/120 | 384/101 |
| `addBound_8` | 806 | 668/224 (merged) | 615/171 (Cone); 656 (Eval) |

The two round-17 files are again parallel; their gains are complementary.

## Flags: what is left is mostly definitions, not proofs

1. **Vocabulary effect.** Of `phi_subLeDist_5/7`'s ~382 beyond vocabulary, ~150–170 is the CAT(0) geodesic theory reached
   through `⊞₂`, which is not in phi's statement; `jetSuper`/`jetBox` are 0 beyond their own vocabulary. No further leaf
   proof can remove it; only widening phi's statement vocabulary (or reporting per leaf) does.
2. **Release definitions.** Most of the remaining names under the consumers sit inside release *definitions*: e.g. the
   release jet filtration `SaturatedFiltration.supportMemIdeal`, whose well-formedness proof alone brings 113 names
   (including the release EvalSplit and `constIdentity` chains). The lever is our own jet filtration (same steps, our
   field proofs), which means restating `JetGeneric`, `JetNorm`, `JetGram`, `FiltLim`, `QLim`: a refactor, not a new leaf.
3. Larger own pieces left: `rescale_r16` (235 own; all of `satMixed`/`subLeDist`'s 163), `qLim_r16` (133), `constW_r16`.

## Ranked residue after round 17

1. Decide the measurement convention for the consumers (flag 1).
2. Own jet filtration refactor (flag 2); `rescale_r16`, `qLim_r16`.
3. Small: `ShiftPairL`, `PiPair`, `SymRow`, `SymInv`, L² pairing facts at `Unit`; merge the two round-17 files.
4. Outside this branch: Gaussian groundwork (other thread); rounds 4–6 residue (other half of `powBoundInProof_565`,
   `submonoidEndBound_2`, `stepLeReal_2`, bundle `sumCongrMatrixBound`, Witt nodes 11–14, box-sum degree estimate, tent
   lift, rounding).

---

# Round 18 (Dec 31): back to the unread blocks — the tail signature's other half and the bundle

Lean in `own-abc/OwnAbc/S07R18Sig`, `S07R18Bundle`. Memos in `own-abc/step7-memos/round18/`. All new layers cite 0
release theorems under the strict check and add 0 beyond vocabulary (except equation lemmas). Deeper pieces are
hypothesis structures whose fields are typed `type_of% @releaseLemma`. Axioms propext, Classical.choice, Quot.sound.

## Tail signature `powBoundInProof_565` and partner existence `algebraMapEqIsUnit`: every layer ours

- (A) near-orthogonality `matrixLeMul_6_of`, `matrixLeMul_5_of` (989 → 987 with release leaves).
- (C) ultrapower with diagonal embedding `existsDiagAct_of` (537 → 536).
- (B) ultralimits of ε_n-signatures are exact signatures `existsLimSig_of` + seven helpers (1,631 → 1,624).
- (E) a fourth piece round 4 never named: `powBoundInProof_176_of`, `lowExtremal_of`, `lowGram_of` — every exact
  signature has |b′|² ≥ S²/2 (2,236 → 2,235).
- (D) `powBoundInProof_565_of` with `powLeNorm_of` (two mutually obtuse vectors in σ's acute region: |u|² + |w|² ≤ |σ|²).
- (F) `algebraMapEqIsUnit_of`, steps P1–P7 (4,235 → 4,234).

Outside the core owned in rounds 5–17 (3,153): `powBoundInProof_565` 788, `algebraMapEqIsUnit` 1,083. Almost all of
the 788 is two constructions: **`FiniteMassSubmoduleSystem.existsSub`** (~500: every filtration acquires an opposite
after a rank-preserving extension, via `ultrafilterLeAtTop_2` 1,136; used by `existsZModFix` and the Gram bound
`powBoundInProof_325`) and ultraproduct existence `existsSubGtCls` (198). With both in the core, 285 and 580 remain.
**No new source needed:** ultraproducts (Łoś, Banach-space ultraproducts), a CAT(0) two-vector inequality, the opposite
construction (every point of a building lies in an apartment with an opposite), and a Gram bound; the duality move
(Φ for X, Ψ for the dual model, pinned against each other) is the framework's own.

## The bundle `sumCongrMatrixBound`: never one obstacle

It packages ten independent theorems; every reader uses 0–3 fields by projection. Fields: bookkeeping 2, 8; window
pigeonholes 1 (1,757), 6 (1,230); box-sum degree estimate 4 (786); classical CAT(0)/lattice inequalities 3 (Busemann
Lipschitz), 5 (degree submodularity), 9 (second-order Busemann), 10 (quadratic AM–GM); CRT bookkeeping 7.

Projection-aware consumers: `fieldIdentity_15` 1,461 → 1,067 (reads fields 9, 10; Lean drop-in
`Cons.fieldIdentity15'` 1,066; with fields as hypotheses 865); `fieldIdentity_11` 1,653 → 1,103 (reads fields 2, 3, 4
through `valuationIdentity_5`; drop-in `valuationIdentity5'`). Round 3's next step done: `subgroupEquiv_16`,
`logBoundLtOfLtOfLe`, `hyHB_3` take only residue-bundle parts 4 and 32 (strict versions 0 cited). Box-sum degree
estimate: `BoxDeg.logBound30_of` 0 beyond; all weight in `scalarColumnImageBound_3` (529: layer cake `stepIdentity_5`
371, submodularity `addBound_86` 144, box lemma `stepBoundInProof_10` 116).

Corrections to round 3: `levelLog` and `logLeLogFinrank` do not reach the bundle; `valuationLeSize`, `smulMonoGe` do not
use the box-sum estimate. Flag: `lawLocSubMass` is a third bundle of the same kind (14 parts).

## Ranked residue after round 18

1. `existsSub` / `ultrafilterLeAtTop_2` (opposite construction, ~500 outside the core). Next: `existsSub_of`.
2. Partner-side constructions: `existsNullCondition_5` 680, `appBound` 646, `existsNullCondition_3` 623, `logBound_8` 255.
3. `fieldIdentity_11`'s `locCastNonneg` 606, `distLeLogFinrank`/`levelLevelCondition` 560; `stepIdentity_5`;
   window pigeonholes (fields 1, 6); `lawLocSubMass`.
4. `existsSubGtCls` 198, `eraseBound_2` 170; Witt nodes 11–14; tent lift, rounding; jet-filtration refactor (round 17).

---

# Round 19 (Dec 31): the opposite construction and the partner-side constructions

Lean in `own-abc/OwnAbc/S07R19Opp`, `S07R19Part`. Memos in `own-abc/step7-memos/round19/`. All layers state the release
statement verbatim (`type_of% @release`), deeper pieces as Facts structures; 0 release theorems cited under the strict
check; 0 beyond vocabulary except well-formedness of constructed objects (`powGt_52_of`/`topGt_4_of` 20,
`existsLimUniv_of`/`subGt_of` 65, `existsSubGtCls_of` 14). Axioms propext, Classical.choice, Quot.sound.

## Opposite construction `existsSub`

Plain math: the transverse space at infinity of a CAT(0) space (Kleiner–Leeb 1997), i.e. degeneration to the associated
graded along V's one-parameter subgroup (Rees construction); the opposite of V is the reversed grading. The real-weight,
infinite-dimensional version of "every point at infinity of a building has an opposite" (Tits; Abramenko–Brown), so it
needs discretisation plus an ultraproduct (Łoś; Heinrich; Ben Yaacov et al.). No new source.

Ours: `existsSub_of`, `existsExistsSubTriv_of`, `existsZModFix_of`; `ultrafilterLeAtTop_2_of`; a 14-theorem limit layer
(`limOpp_of`, `tightOpp_of`, `oppTail_of`, …); `existsLimUniv_of`, `subGt_of`, `existsSubGtCls_of`; `eraseBound_2_of`,
`powBoundInProof_325_of`, `matrixLePow_8_of`. Sizes with release leaves (outside the 3,153 core): `existsSub` 1,161 →
1,140 (501 → 482); `powBoundInProof_565` 3,940 → 3,915 (787 → 762); `algebraMapEqIsUnit` 4,235 → 4,211 (1,082 → 1,058).

## Partner-side constructions P1, P2, P5, P6

Ours: P1 shift extension `logBound_8_of` (limit of conjugations inside the ultrapower); P2 normalisation
`existsNullCondition_5_of` (rank-minimal extension by Zorn `existsChainIsChain_of`, restriction, homomorphism extension
`subIdentity_55_of`); P5 shifted flag `appBound_of` (equality case |b′|² = S²/2 of round 18's bound, flatness from the
Gram equality case); P6 completion `existsNullCondition_3_of` (each hyperplane = total flag sum minus a line, an
ultralimit over coordinate spaces, `existsZModFix` once per n). Release → ours: P1 573 → 572, P2 1,457 → 1,456,
P5 2,715 → 2,709, P6 1,365 → 1,363.

## Flags

1. **The four partner-side constructions are one block**: 554 of their 884 outside the core is the opposite
   construction + ultraproduct; without it they own 178 / 145 / 122 / 28 (union 382). `existsZModFix` is used by P2, P4,
   P6 and round 18's bounds, all through its statement.
2. **Owning a construction removes only its glue** (~20); the weight is in its leaves. Outside the core, the opposite
   construction is two blocks: the associated graded of a chain (209, of which 108 is the definitions `grImpl`,
   `valueNonnegPolynomialLe`, `univTopIdentity`) and the ultraproduct (268, of which `surjectiveEqRel` is 141).
3. **Round 18's "all-ours" sizes are upper bounds**: plugs written `{ x_release with f := ours }` keep the replaced
   release lemmas in the closure (`asmFacts_ours`, `partnerFacts_ours` should be re-measured).

## Ranked residue after round 19

1. `UltrafilterLeNhdsLimTheory.surjectiveEqRel` (141; below it `MeasuredSubmoduleSystem.surjectiveEqRel` 128 own, the
   metric quotient by a congruence: bookkeeping built by hand).
2. Graded block (`isComplInProof_3` 186 own, `stepConditionIdentity_4` 213, private `distGe_3` 195): mostly definitions,
   so the lever is our own graded system (refactor).
3. P6 flag-sum calculus (69: `Top.atTopLow_2` 63, `isomorphicImpl` 34, `distIdentity_6` 20); P2 `subRange` 44,
   `existsGen_2` 29; P5 `univNonpos` 16, `matrixBound_34` 23; ultralimit facts (~130).
4. From round 18: `fieldIdentity_11`'s `locCastNonneg`, `stepIdentity_5`, window pigeonholes, `lawLocSubMass`; Witt
   nodes 11–14; tent lift, rounding; jet-filtration refactor.

---

# Round 20 (Dec 31): Witt nodes 11–14, window pigeonholes, place lemmas, the lift family's pieces

Lean in `own-abc/OwnAbc/S07R20Witt`, `S07R20Pigeon`. Memos in `own-abc/step7-memos/round20/`. Layers state the release
statements verbatim, deeper pieces as Facts structures, every plug lists its fields; 0 release theorems cited under the
strict check; 0 beyond vocabulary up to equation/instance lemmas. Axioms propext, Classical.choice, Quot.sound.

## Headline: the lift family rests on one theorem, the spectral measure = log measure

T3, T4, T5 (tent lift, rounding limit, good-of-lift) share ~1,630 theorems outside the `massSubgroupZMod` core
(6,619); ~1,490 of them belong to one theorem, **`LiftingModel.castGtNeSec : O.Z.m = logMeasure p`**
(EqvOnePoint.lean:160): the lifting model's spectral measure is the log measure dμ/μ on [1, p). T5 is not bookkeeping
(correction to round 2): its mass field goes through the isometry `Lift.eNNRealLeMetric`, which needs it; T3's extra
`existsLimSig` reaches it through `powEqMeasure_2`. Round 5 met the same identity under the Pythagoras identity
(D.m = dμ/μ: rotation by log √2 on ℝ/log p is uniquely ergodic, Weyl; non-classical step the self-similarity
`existsSubalgebraAlgebraicIndependent`). This is where the release identifies the model measure with the log measure.

Ours: `liftGt_of`, `distLePow6_of`, `algebIdentity_of`, `liftEqLab_of`. Drop-ins: T4 8,293 → 8,291, T5 8,144 → 8,143,
T3 8,563 → 8,562; tower existence `strictMonoEqUniv` 8,843 → 8,839.

## Witt nodes 11–14: small once node 8 and 10 are ours

Round 2's +851 / +1,450 / +1,205 counted mostly nodes 8 and 10 (already ours). Ours: node 14 `gamGt_2_of`; node 11
`subringBGtSubmodule_of` in three layers (conjugating elementary matrices inside GL₄ to move between levels: Steinberg
relations); node 12 `TorCondition` transport (`subringConditionFinsupp_3_of`, `_2_of`, `aevalIffGt_2_of`,
`ofForallSubmoduleTor_of`); atom calculus `addGt_32_of`, `valuationBound_35_of`, `mvPolynomialGt_5_of`, `gamGt_3/4_of`.
Outside nodes 8 ∪ 10: node 14 173 → 155, node 11 162 → 150; `existsAtTop` (Witt action under the pinch) 3,199 → 3,183
(706 → 690 outside 8 ∪ 10). Corrections to round 2: the atom calculus uses neither node 11 nor 14; `TorCondition` is a
torus condition, not Tor of Witt modules (no Tor, no Artin–Hasse here). Left: atom reordering `valuationBound_47` (310),
whose core `castMemPow` (144) is Kummer's congruence X^{p^m} ≡ 1 mod (X−1, p)^{m+1} on lattices.

## Window pigeonholes and place lemmas

Field 1 `Window.stepCondition23_of` (with `factorizationBound_of`, `rangeBound34_of`, `stepDefect_of`) and field 6
`stepIdentityDeg_of` (`cutIntegral_of`, `cutConst_of`), 0 beyond vocabulary. Weight: field 1's `rangeBound_34` (1,659),
mainly the Siegel-type bound `logLeDeg` (1,440) and `relLeAdd_3` (671); field 6's layer cake `stepIdentity_5` (893) and
`degEqZero` (710). Place lemmas `locCastNonneg`, `levelLevelCondition`, `distLeLogFinrank` (641, not 560 as round 18
said) have `_of` layers; `fieldIdentity_11` 1,103 → 1,100; weight in `distLevel'` 220, `levelInProof3'` 186 and
place-map geometry (`distBound_99` 242).

## Ranked residue after round 20

1. **`castGtNeSec`** (spectral measure = log measure; ~1,490, shared by the whole lift family).
2. `logLeDeg` with the Arakelov step-lattice calculus; `stepIdentity_5`; `relLeAdd_3`; place leaves.
3. Atom reordering `valuationBound_47` (Kummer's congruence on lattices).
4. Definitions refactors (jet filtration, graded system), `surjectiveEqRel`; Gaussian groundwork (other thread).

---

# Round 21 (Dec 31): what forces the spectral measure to be the log measure

Lean in `own-abc/OwnAbc/S07R21Log/Log.lean`. Memo in `own-abc/step7-memos/round21/` (the answer is at its top). Layers
cite 0 release theorems under the strict check; 0–1 beyond vocabulary (5 for `univBound2_of`; instance/equation lemmas).

**Answer.** `castGtNeSec` chains O.Z.m = (D.B ι).m (`D.m_B`) = D.m = logMeasure p (`PrimeDigitModel.measureIdentity_2`).
The Weyl/self-similarity argument of round 5 enters only through `measureIdentity_2`, which lies entirely inside the
`massSubgroupZMod` core (3,834, 0 outside). What `castGtNeSec` itself proves is **Z.m = D.m, by comparison, not by an
invariance**: domination (Z's star functional ≤ the digit model's at every scale, `univFinsuppBound`), equal total mass
log p (`realEqLog`), and rigidity (`measureRealEq`: the star functional's closed form averages a log-periodic kernel over
ℝ_{>0}/p^ℤ — Fubini + translation invariance — then call-function inversion `constCountableGe`, Breeden–Litzenberger).
Inputs: `LiftingModel.F_one_eq_low`, `H_one_eq_embed`, the isometry of `T.embed`, `D.m_B`; no scaling or Frobenius field;
`D.one`/`D.eqv` unused. The domination step has no classical source we know.

Ours: `castGtNeSec_of`, `measureRealEq_of`, `mIdentity3_of` (averaging, Mathlib only), `univFinsuppBound_of`,
`univBound2_of`; drop-ins `castGtNeSec'`, `castGtNeSecDeep`. Sizes (release → our layers → `castGtNeSec` fully ours):
T3 `liftEqLab` 8,563 → 8,558 → 8,518; T4 `distLePow_6` 8,293 → 8,288 → 6,945; T5 `Lift.algebIdentity` 8,144 → 8,139 →
4,577; `strictMonoEqUniv` 8,843 → 8,838 → 8,799. Correction to round 20: "one theorem deep" holds for T4 and T5 only;
T3 and the tower reach the same block through `Lift.spanUnivGeMatrixCondition`.

**Where it stops:** the domination step (1,544 outside the core): `univBound_2` (1,445) → star calculus
`OnePointMeasurableRealToNNRealTheory.realUniv` (1,105, shared by `castGtNeSec`, T3 and the tower) → `cardIdentity_65`
(883 own) → **`hLMonoFibreGt`** in `SL2Representations` (987 outside the core, 874 own): a weighted star of point
filtrations collapses onto a single point (looks like a weighted median/barycentre in a tree). Then `spanUnivGtAdd` (185
own), `distCardLeAntisymmGt` (70), `constCountableGe` (33, classical).

---

# Round 22 (Dec 31): the domination step — the star collapse

Lean in `own-abc/OwnAbc/S07R22Star/Star.lean`. Memo in `own-abc/step7-memos/round22/` (verdict at its top). Every `*_of`
cites 0 release theorems under the strict check, 0 beyond vocabulary (3 definition equations for `h0SmulApply_of`).

**Verdict on `hLMonoFibreGt`** (987 outside the core): three leaves (915) plus glue.
- **Fibre computation, classical** (`SpecialLinearGroupSubalgebraEndOne.rangeConditionGt`, 597): the collapse point φ(s)
  is the fibre at s of the maximal destabilising sub-line-bundle of a rank-2 parabolic bundle on P¹ (tautological flags
  at the points of C, weights ω), normalised under Frobenius; δ is the normalised slope gap. Sources: Birkhoff–
  Grothendieck splitting, uniqueness of the destabilising sub-line-bundle, Langer's strong HN for the Frobenius limit.
  GIT (Mumford's weighted-points criterion, the weighted median) is only the constant-φ shadow; non-constant φ occurs
  (uniform weights on P¹(F_p) give δ ≥ p − 1: round 3's star-extremality).
- **Realisation, no classical source** (`OnePointFlagTheory.stepEqOnePoint`, 283, 170 own): an atomless top-place family
  is, at scale p^−j, the orbit family of an SL₂-representation with divided powers; integrality from the place
  condition at every Frobenius power. Nearest analogues (Jacobson–Morozov, Deligne's weight filtration, Schmid's
  SL₂-orbit theorem) do not state it.
- **Atom removal, bespoke** (`existsSub_4`, 148): an ultraproduct construction.

Ours: `hLMono_of`, `hLMonoFibreGt_of` (2,854 → 895 closure, 9 Facts fields), `stepEqOnePoint_of`, `cardIdentity65_of`,
`h0SmulApply_of`, `toNNRealGt2_of`, `realUniv_of`, `spanUnivGtAdd_of`, `distCardLeAntisymmGt_of`; outright
`fibreData_mono`, `fibreData_of_approx`, `measurableLtMul'`, `emb_zero/one`, and **`constCountableGe` from Mathlib alone**
(so `mIdentity_3` is fully ours; `measureRealEq`'s only leaf is the star formula `univFinsuppEqReal`).

Consumers (release → drop-ins → with the three hLMono leaves also ours): `castGtNeSec` 8,008 → 7,980 → 7,274;
T3 8,563 → 8,535 → 7,926; T4 8,293 → 8,265 → 7,559; T5 8,144 → 8,116 → 7,410; `strictMonoEqUniv` 8,843 → 8,815 → 8,208.

## Ranked residue after round 22

1. **Realisation** (no classical source): `stepBoundInProof_2` 82, `stepLePow` 68, `existsStab` 44, `subBound_24` 14.
2. Fibre computation `onePointIdentity_19` (313, classical), `existsOnePointZMod_2` (111).
3. `existsSub_4` 148; `IsAsymptotic.zMod_3` 90, `distCard_2` 69; star-calculus RHS lemmas (137).
4. Earlier residue: `valuationBound_47`, `logLeDeg`, `stepIdentity_5`, definitions refactors, Gaussian groundwork.

---

# Round 23 (Dec 31): the SL₂ realisation step is known in kind

Lean in `own-abc/OwnAbc/S07R23Real/Real.lean`. Memo in `own-abc/step7-memos/round23/` (verdict at its top). All layers
state release statements verbatim, cite 0 release theorems under the strict check, ≤ 3 definition equations beyond
vocabulary; 10 Facts structures (64 fields), plugs list every field. Axioms propext, Classical.choice, Quot.sound.

**Verdict: known in kind, not new** (correcting round 22's "no classical source"). `stepEqOnePoint` splits three ways:
- **Integrality** (`stepBoundInProof_2`): the place condition at every Frobenius scale gives transversality for the
  divided-power torus operators C(−i−1, n). Closest source: Katz's theorem (Gieseker 1975, Thm 1.3) — compatibility at
  every Frobenius level = an action of all divided-power differential operators; mechanism Lucas's theorem,
  C(i, p^q n) ≡ C(−H−1, n) on the H-th window. Ours rather than cited: the quantitative defect form at each scale
  (Riemann–Roch defect count, pigeonhole over windows, slab-by-slab comparison).
- **Unipotents** (`existsStab`, `subBound_24`): a filtration with divided-power transversality is u(1)·W_≥ for a G_a-action
  with divided powers (U_m U_l = C(l+m, l) U_{l+m}). Closest: Griffiths/Schmid horizontality (char 0); G_a-actions as
  iterative Hasse–Schmidt derivations (Miyanishi; Jantzen RAGS I.7, II.1). Elementary; the heart `divided_power` is ours.
- **Extension** (`stepLePow`): Steinberg's rank-one presentation of SL₂ (Lectures on Chevalley groups §6). Classical.
- **The combination** — a P¹-family of filtrations whose 3-point fibre reproduces itself at every Frobenius scale is an
  SL₂ orbit family — has no citation found; nearest relative Wakabayashi's dormant opers of higher level (arXiv:2201.11266).

Ours from Mathlib alone: Lucas (`Bin.lucas_nat`, `Bin.lucas_int`), the window identity `Bin.window` (replaces
`powIdentity_320`), `Bin.pascal`, `Bin.vandermonde`; on operator plumbing `hasse_entry`, `divided_power`, `torus_scale`,
`ga_action`. Layers `stepEqOnePoint_of`, `stepBoundGen_of`, `stepBoundTop_of`, `existsStab_of`, `subBound24_of`,
`stepLePowSL_of`, and others. Sizes (closure / outside core): `stepEqOnePoint` 1,508/283 → 1,471/246 (724 / 28 beyond
vocabulary with all 64 leaves ours); `hLMonoFibreGt` 2,854 → 2,819; `castGtNeSec` 8,008 → 7,973.

**Where it stops** (222 outside the core): the Weyl-conjugation block `morGtIdentity_17/_13`/`mulEqTor` (~100 each,
shared; this is `stepLePow`'s real weight), Riemann–Roch defect `scalarColumnImageStrictBound` (31), small leaves.

---

# Round 24 (Dec 31): Weyl conjugation and the definition refactors

Lean in `own-abc/OwnAbc/S07R24Weyl`, `S07R24Defs`. Memos in `own-abc/step7-memos/round24/`. All layers cite 0 release
theorems under the strict check; 0 beyond vocabulary up to equation lemmas (`weylU`/`weylV` 5, `stepLePow_of` 34 from
`idealBound_2`'s statement vocabulary). Axioms propext, Classical.choice, Quot.sound.

## Weyl-conjugation block: closed

`morGtIdentity_17`, `morGtIdentity_13`, `mulEqTor` proved on our side (`weylU`, `weylV`, `torus`) from `GradFacts` (11
statements of the release's grading calculus, none mentioning u, v, n or SL₂). Classical: torus acting on root groups,
rank-one Bruhat relation n(t) = u(t)v(−t⁻¹)u(t), rigidity U⁻ ∩ Stab(W_<) = 1 (Steinberg, Lectures §3, §6). The 2×2
identity n(t)n(1)⁻¹ = diag(t⁻¹, t) (`sl2Torus`) from Mathlib alone. `stepLePow` now needs only Steinberg's presentation
(1 field) plus `GradFacts`: 269/115 → 219/65 (own 0). Riemann–Roch defect `defectBound_of` (window pigeonhole from
Mathlib), `sumMemNotInPrime_of`, `algebraMapMemCardIdentity`/`mulIdentityISupCongrEq` `_of` layers.

Consumers (closure / outside core; release → +round 23 → +round 24): `stepEqOnePoint` 1,508/283 → 1,471/246 →
1,410/185; `hLMonoFibreGt` 2,854 → 2,819 → 2,780; `castGtNeSec` 8,008 → 7,973 → 7,934. Of the 222 outside the core, 147
remain: 74 one shared grading-calculus base, 27 under `existsSpanUniv` (diag(φ) = Σφ(i)π_i) — framework bookkeeping.
Correction to round 23: the ~90 overlap is `mulIff_15/_40` and `existsSpanUniv`, not `stabIff_2`/`existsStepStab`.

## Own jet filtration (closes round 17 items 2–3) and the metric quotient

`jetF` with our own field proofs, `jetF_eq` (= release `supportMemIdeal`, by `rfl`), constructor `IsL2Filtration.lowInt`
as hypothesis `LowInt`; `QLim`, `JetGram`, `JetNorm`, `FiltLim`, `FiltLayer`, `JetGeneric`, `ConstGram`, `ConstJet`
restated (24 layers). Round-17 files merged. Consumers (closure / beyond vocabulary; round 17 → merged → own filtration):
`addBound_8` 615/171 → 597/153 → 554/110; `subLeDist` 446/163 → 438/155 → 382/99; `phi_subLeDist_5/7` 861/382 → 851/372
→ 812/333; `phi_subLeDist_14` 599/112 → 591/104 → 538/51.

Metric quotient `surjectiveEqRel` ours (`surjEqRelJ`, closure 1 given the lattice quotient `LatQuotJ`); it measures 153
beyond vocabulary (not 128), of which 117 is the lattice quotient. Consumers move little (`existsSub` 1,140 → 1,131,
`algebraMapEqIsUnit` 4,211 → 4,206): the weight is the lattice quotient itself. The graded system `grImpl` was not
rebuilt (≤ 65 removable; it sits inside release proofs, so an own version needs those proofs rebuilt).

## Final state of step 7 (Dec 31, paused for the week)

See `own-abc/step7-memos/HANDOFF.md`.
