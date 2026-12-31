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
