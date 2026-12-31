# Step 7 Gaussian groundwork, round G2

Branch `claude/project-thread-fjhcik` (PR 117). Lean: `own-abc/OwnAbc/S07G1/{Lift,FlatCopy,Flats,Assemble3,Assemble4}.lean`.
Counts are release theorems outside the spectral base `measurableSetEqIoc` (5,059).

## Result

1. **The last Gaussian leaf of digit orthogonality is ours.** `CancelSteps` (release `RenamingDisjointCondition.comapBound`,
   the only place the chain law entered digit orthogonality after G1) is now `cancelSteps_of` in `Lift.lean`. Its Gaussian
   step is `pairing_chain` (release `matrixIdentity_249`): at a lift the Gaussian chain law turns the step ranks of
   `x ⊞ x'` into a bivariate Gaussian tail, and the pairing vanishes by a case split on `P(x,x') = 0` or `> 0`.
   `cancel_lift` (= `valuationBound_40`) carries it from lifts to all steps. Digit orthogonality: 635 → 608 (G1) → **506**,
   and its closure no longer contains `HasGaussianChainLaw.algebraMapMapRingHom`.
2. **Both digit flats now go through our chain.** `entropyFlat_of` (release `zModStrictBound`) and `digitFlat_of`
   (release `PrimeDigitModel.flat`) take their orthogonality and polarity inputs from our `orth_block`,
   `pairing_invariant` and `weightPolar_of'`. The flat construction itself is a leaf, stated with those facts as
   hypotheses (`FlatOf`, `ModelFlat`; measured on a copy of the release proof, `FlatCopy.lean`, with the Gaussian lemmas
   replaced by instance fields). Closures of `entropyFlat_g2` (389, was 504) and `digitFlat_g2` (541, was 669) are free of
   the release chain law.
3. **Pythagoras** `pyth_imported6`: 913 (round 5) → 912 (G1) → **910**. Peel: digit orthogonality 506, entropy flat +19,
   digit flat +34, digit opposite +208, digit measure +130, rest 13.

## What is left

The release chain law now enters Pythagoras through two leaves only:
- `DigitOpposite` (release `matrixSpanRange` / `existsIndRangeIdentity`, IsGoodRule.lean): the opposite of the truncated
  entropy sum and its cancellation against digit filtrations. Same pattern as G2 (`comapBound` inside `spanMatrixCondition`),
  but the copy is deeper.
- `DigitMeasureLog` (release `D.m = logMeasure`): the digit measure is the log measure (Weyl + self-similarity).

The totals barely move because the flat constructions, averaging lemma and renaming bookkeeping are shared with
everything else; the gain is structural: the Gaussian law is now ours on every route except those two.

## Audit

All new "ours" theorems: 0 release theorems cited directly, 0 beyond the statement vocabulary
(`pairing_chain`, `cancel_lift`, `cancelSteps_of`, `orthFacts_of`, `digitFacts_of`, `entropyFlat_of`, `digitFlat_of`).
Leaf measurements: ProfCS 27, LiftPath 66, BoxCancel 0, CoordOn 21, CancelFrom 263, FlatOf 166, ModelFlat 273,
DigitsUniform 24, UniformIndep 25, FixedEnt 55.

## Open targets

Moves none of T1 (explicit model). It sharpens the step 7 residue rows (T2/T4 accounting): the Gaussian law at lifts is
now understood and ours on the orthogonality, cancellation and flat routes; the remaining imported Gaussian content is
the opposite pair and the digit measure.
