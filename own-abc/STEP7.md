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
