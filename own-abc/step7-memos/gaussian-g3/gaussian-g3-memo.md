# Step 7 Gaussian groundwork, round G3

Branch `claude/project-thread-fjhcik` (PR 117). Lean: `own-abc/OwnAbc/S07G1/{OppCopy,Opp,MeasCopy,Meas,Assemble5}.lean`.
Counts are release theorems outside the spectral base `measurableSetEqIoc` (5,059).

**Open targets.** Moves none of T1 (explicit model): nothing here constructs a model. It sharpens the step 7 residue
rows (T2 "own the abc proof", T4 "which fields are needed"): the Pythagoras identity no longer reaches the release
Gaussian law at all; every Gaussian input it uses is now one of our lemmas.

## Result

The release Gaussian chain law (`HasGaussianChainLaw.algebraMapMapRingHom`) is applied directly in only three release
lemmas: the zero path (`valueEqZero_25`), centred radius (`normIdentity`) and the pairing on a common chain
(`matrixIdentity_249`). All three were ours after G1/G2. What remained were release proofs *between* the Pythagoras
leaves and those three lemmas. G3 reroutes the last three such leaves:

1. **Opposite pair** (`DigitOpposite`, release `matrixSpanRange`). Ours: `oppFacts_of` packages seven Gaussian facts
   (disjoint pairing, cancellation at lifts, centred coordinate chain, coordinate opposite pair, polarity of path
   filtrations, entropy of constants, entropy of independent pairs), all from earlier rounds; `digitOpposite_of`.
   The box-sum construction is the leaf `OppositeFrom` (277, was 643 for the release leaf).
2. **Digit measure** (`DigitMeasureLog`, release `PrimeDigitModel.measureIdentity_2`). New ours lemma
   `radius_entropy` (release `radius_sq_entropyFiltration_eq_entropy`: radius² of an entropy filtration is the entropy,
   from our `centred_radius` and a non-Gaussian profile identity `ProfEnt`); `measFacts_of`, `digitMeasureLog_of`.
   The measure argument (two embeddings of the model plus Weyl) is the leaf `MeasureFrom` (436, was 800).
3. **Entropy additivity** (`EntropyAdditive`, release `matrixIdentity_74`), which turned out to be the last hidden
   route: `entropyAdditive_of`, leaf `AdditiveFrom` (187, was 374).

**Pythagoras** `pyth_imported7`: 913 (round 5) → 912 (G1) → 910 (G2) → **738**, and its closure no longer contains
the release chain law. Peel: digit orthogonality 506, entropy flat +19, digit flat +34, opposite pair +50,
digit measure +118, entropy additivity +0, rest 11.

## What the 738 is

None of it is Gaussian any more. It is the averaging lemma and renaming bookkeeping (inside digit orthogonality),
the flat and opposite-pair constructions (box sums of opposite pairs over digit blocks), and the digit-measure
argument (two embeddings of the weighted model, self-similarity, Weyl). Each enters as a leaf stated with its Gaussian
inputs as hypotheses, measured on a copy of the release proof (`FlatCopy`, `OppCopy`, `MeasCopy`).

## Audit

New ours theorems, each 0 release theorems cited directly and 0 beyond the statement vocabulary: `oppFacts_of`,
`digitOpposite_of`, `entropyAdditive_of`, `radius_entropy`, `measFacts_of`, `digitMeasureLog_of`. Chain-law check
(`#g1_has`): `digitOpposite_g3`, `digitMeasureLog_g3`, `entropyAdditive_g3`, `pyth_imported7` all false.
Leaf measurements: OppositeFrom 277, AdditiveFrom 187, MeasureFrom 436, ProfEnt 63.

## Next

The Gaussian groundwork is finished as a Gaussian question. What is left under Pythagoras is classical bookkeeping
(averaging, renaming, box sums) and the digit-measure argument; the measure argument (self-similarity + Weyl) is the
only piece with real content.
