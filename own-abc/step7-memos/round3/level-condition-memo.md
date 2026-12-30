# Step 7, round 3: the level-condition calculus (residue item 4)

*Dec 29 2026. Lean: `own-abc/OwnAbc/S07R3Level/`. Written incrementally; a previous agent wrote a first
`Level.lean` and was cut off before compiling it.*

## Status table

(filled in as runs complete)

## Log

- Start: checking the previous agent's `Level.lean` (not yet compiled).
- **Run 1 (`level-run1.txt`, Level.lean, compiled 13 min, no errors; axioms propext/choice/Quot.sound).**
  Confirms the window hypothesis for the two heavy bundle parts:
  `leRfl26_of`, `leRflCast_of` are ours (`#audit_ours`: only 3 instance/`two_le` theorems in closure), per-prime
  residue facts as hypotheses. Drop-ins with the release's own per-prime lemmas: `leRfl26'` **22**, `leRflCast'`
  **20** beyond vocabulary (release `leRfl_26` **1,545**, `leRflCast` 1,545). The rebuilt bundle `leRflHyPrimes'`
  (same type as `DistConditionMConditionCondition`) is **727** (release `leRflHyPrimes` **1,611**) and mentions
  `maxConditionCardCondition` nowhere. So 884 of the bundle's 1,611 was the window `hzErrPartsDep` counted through
  `obtain … := maxConditionCardCondition` in parts 2–3; the rest (727) is the union of the other 31 parts
  (`hcardErr` 598, `hZNonnegLiftSpec` 460, `smulLeOfEq_2` 315, …), none read by `mono`.
- Next: Calc.lean — calculus lemmas with only the parts they read as hypotheses; drop-ins; consumers re-measured.
- Calc sections added to `Level.lean` (Calc.lean merged into it; one file). All theorems compile in 7 s
  (no sorry; axioms propext/choice/Quot.sound); the audit block is what takes long. Run 2 (`level-run2.txt`)
  measures ours, drop-ins vs release, and the consumers as is / (A) bundle rebuilt / (B) (A) + calculus drop-ins.

## Plain math of the calculus (what each lemma reads)

`K.LevelCondition Z a y e i c` := (S) `SupportMonomialCondition_6 c y` (finitely step-generated, integer steps
within `cρ`, `D(y) ≤ cD₀`) ∧ (R) `ExplicitBoundsCondition_2 K.level Z a y e (iπ) (cμ)`: outside a set of at most
`cμ` window primes, at every residue sample `E` within `iπ` of the frame `Z`, the local reduction of `y` is within
`e` of the residue law of weight `a`. (S) is about `y` alone; (R) is the prime-window statement.

1. **mono** (`mono_of`, hyp. part 11 = `explicitBounds_54`, *re-proved* as `part11`, 3 lines): (R) is monotone —
   larger `e`, smaller `p`, larger exceptional budget `m`. Plus (S).mono (release `SupportMonomialCondition_6.mono`).
2. **smul** (`smul_of`, parts 14 `explicitBounds_76`, 10 `lamZMod`): moving `y` by `g` and the frame by `g`
   (`submoduleInProof_91 g Z`) keeps (R) — the residue law is `g`-equivariant (part 14, via `eIdentityHE`), and the
   weight-`a` law is `g`-invariant (part 10).
3. **valEMembership** (`valEMembership_of`, part 15 `submoduleCondition_33`): replacing the frame `Z` by `Z'` within
   `π` costs one level: `(i+1)π − π = iπ`. Proof: triangle inequality for frames (`addBoundAddLeAdd`, `submoduleCondition_13`).
4. **succBoxMem** (`succBoxMem_of`, parts 11, 25 `submoduleCondition_40`): the box sum `y ⊞ y'` of two level-
   conditioned points is level-conditioned with errors added (+ `dimCondition_2 ≤ 1`) and budgets `c + c' + 1`.
5. **levelConditionGeMul** (`levelConditionGeMul_of`, part 26 `submoduleCondition_41`): scaling by `k`.
6. **distLevel** (`distLevel_of`, parts 11, 27, 28, 31 = `submoduleMCondition`, `_3`, `_2`): two level-conditioned
   points on a uniform frame (`(10π, 0)`-good) have distance, cone pairing, radius, first moment equal to the residue
   law's up to the errors — by pigeonhole a window prime outside both exceptional sets exists
   (`c μ + c' μ + rootAck₂ < #window`, field `xLtLevel`), and there the local statement is the Gaussian identity.
7. **levelInProof_3** (frame lemma, `levelInProof3'`): part 1 `oneLePowPos` (equidistribution) + three local
   frame facts (`explicitBounds_70`, `locZMod`, `addBoundAddLeAdd`) used directly, not via `submoduleConditionLocMeasure`.
8. **levelConditionIff_2** (`levelConditionIff_of`, part 23 `hunitFilterPrimes_2`): column operations
   `v_top ↦ v_top + c·v_bot` with `a(top) ≤ a(bot)` coordinatewise do not change (R); induction over the
   columns; the three frame identities are re-proved verbatim (`topBotEqZ'`, `topBotEqBot'`, `topBotIdentity3'`).

## Run 2, first half (calculus leaves; `level-run2.txt`) — release theorems beyond the statement's vocabulary

| lemma | release | drop-in (`*'`, parts from release) | ours with parts as hypotheses (`*_of`) | what is left in `*_of` |
|---|---|---|---|---|
| `LevelCondition.mono` | 1,620 | **9** | 9 | (S) side: `IsIntegerStepWithin.mono` + K-package arithmetic |
| `.smul` | 1,613 | **57** | 23 | (S) side: `SupportMonomialCondition_6.smul` (action preserves steps/degree) |
| `.valEMembership` | 1,612 | **6** | **0** | — |
| `.succBoxMem` | 1,937 | 569 | 503 | (S) side: `SupportMonomialCondition_6.succBoxMem` (degree of a box sum, `logBound_30`) |
| `.levelConditionGeMul` | 1,613 | 281 | 276 | (S) side: `SupportMonomialCondition_5.smulMonoGe` |
| `.distLevel` | 1,628 | **220** | 17 | parts 27/28/31 (`submoduleMCondition*`, ~190 together) |
| `levelInProof_3` (frame, I3) | 1,618 | **186** | — | equidistribution `oneLePowPos` 180 |
| `levelConditionIff_2` | 1,614 | **31** | 2 | part 23 `hunitFilterPrimes_2` 29 |
| part 11 `explicitBounds_54` | 1 | — | **0** (`part11`, re-proved) | — |

**Confirmed: the ~1,610 was window bookkeeping.** Every one of the calculus lemmas drops by ≥ 1,350; what is left is
either 0–31 (mono, valEMembership, levelConditionIff) or a genuine piece of the *other* half (S) of the level
condition (succBoxMem 503, levelConditionGeMul 276: degree bounds for box sums / scalings), or the residue-Gaussian
pigeonhole of `distLevel` (≈200) and equidistribution (180).

## Run 2, second half: (I2) and the consumers (`level-run2.txt`, 60 min, no errors)

(A) = closure with `leRflHyPrimes ↦ leRflHyPrimes'` (bundle rebuilt with `leRfl26'`, `leRflCast'`);
(B) = (A) + `mono, smul, valEMembership, succBoxMem, levelConditionGeMul, distLevel, levelInProof_3,
levelConditionIff_2 ↦` our drop-ins. Substitutions are type-checked (`isDefEq` on the statements).

| consumer | release | (A) | (B) | window `hzErrPartsDep` in (B)? |
|---|---|---|---|---|
| (I2) level condition `levelCond_*` | 1,630 | — | **77** (`levelCond'`, redone); **39** with parts as hyps (`levelCond_of`) | no |
| `levelLog` (column operation) | 1,787 | 926 | **864** | no |
| `depInProof_89` (base data R) | 1,632 | 748 | **748** | no |
| `logLeLogFinrank` ((move) of Liouville) | 1,980 | 1,120 | **852** | no |
| `fieldIdentity_11` | 2,398 | 2,395 | 2,391 | **yes**, via `lawLocSubMass … maxConditionCardCondition …` |
| `fieldIdentity_15` | 2,270 | 1,525 | **1,523** | no |
| `levelLevelCondition` | 1,744 | 879 | **560** | no |

`fieldIdentity_11` (and `levelFieldIdentity`, which it calls) apply the 14-part renaming bundle
`DependsOnRenamingTheory.lawLocSubMass` to `maxConditionCardCondition`: same mechanism one level up. Its parts 8
(`leRflZMod`) and 13 (`submoduleCondition_9`) read only the bundle's mono/and2 fields. Run 3: drop-in
`lawLocSubMass'` (same type, ignores `hW`) and an attribution of what is left.

### What is left inside our `*_of` lemmas (read from `level-run2.txt`)

- `valEMembership_of` **0**; `levelConditionIff_of` 2 (`ExplicitBoundsCondition_2.congr_simp`, `submoduleInProof_131.eq_1`:
  auto-generated equation lemmas — ours in substance); `part11` 0.
- `mono_of` 9: `IsIntegerStepWithin.mono` (integer steps within `R` ⇒ within `R' ≥ R`) and seven K-package
  arithmetic lemmas (`powBoundInProof_51`, `valuePos_12`, … : positivity of `Q^i`, `D₀`, `μ`).
- `smul_of` 23: the action of `g` preserves finite step generation and integrality of steps (`mapTopMapBot`,
  `IsFiniteStepGenerated.valuationStrictBound`, `ElimCondition.*`, `SubmoduleSystem.Hom.app*`) — framework basics.
- `distLevel_of` 17: K-package arithmetic + `IsIntegerStepWithin.mono`.
- `levelCond_of` ((I2)'s level condition) 39 = smul's 23 + mono's 9 + `imageIdentity_2`-side bookkeeping.
- `succBoxMem_of` 503: the (S)-side lemma `SupportMonomialCondition_6.succBoxMem`, i.e. the degree bound
  `D(y ⊞ y') ≤ D(y) + D(y') + C·R·log(2R)` for a box sum (`ArakelovDegree.logBound_30`, via the box lemma
  `stepBoundInProof_10` — the same 116-theorem box lemma as in round 2's piece 5). Not window, not bundle: a genuine
  step-6-type estimate.
- `levelConditionGeMul_of` 276: (S)-side `SupportMonomialCondition_5.smulMonoGe` (scaling by `k` keeps the step
  and degree bounds; `StepCondition_6.smul`, `IsFiniteStepGenerated.smul`, `natAbsEqMul_2`).

## Run 3 (`level-run3.txt`, 40 min): the renaming bundle, and an attribution of what is left

(C) = (B) + `lawLocSubMass ↦ lawLocSubMass'` (same type, ignores its `hW` argument; parts 8/13 re-proved from
`ps_mono`, `ps_and2`) **and** `maxConditionCardCondition` blocked. The block is justified: in the (C) closure of
`fieldIdentity_11` the only constants naming `maxConditionCardCondition` are `fieldIdentity_11` and
`levelFieldIdentity`, and both only pass it as the `hW` argument of `lawLocSubMass` (source checked:
FieldIdentity.lean:38, RelativeInequalityAtGtInl.lean:37), which the drop-in ignores. `lawLocSubMass` itself is 750
(`lawLocSubMass'` 747): its weight is not the window but its other parts.

| consumer | release | (B) | (C) | biggest constituents left (theorems of the (C) remainder each reaches) |
|---|---|---|---|---|
| `levelLog` | 1,787 | 864 | 864 | `levelConditionGeMul` 281 (S-side scaling), private `distBound_98` 220, `distLevel` 220, `GeometryPlace.integralIdentityIdentity` 213, `levelInProof_3` 186, `smul` 57, `placeEq` 53, `hZAddBound` 38 |
| `depInProof_89` | 1,632 | 748 | 748 | `LevelCondition.renameToRingHom` **728** (bundle again, via part 22) |
| `logLeLogFinrank` | 1,980 | 852 | 852 | `succBoxMem` 569 (S-side box-sum degree), `GeometryPlace.distBound_26` 221, `distLevel` 220, `levelInProof_3` 186, `smul` 57, `placeEq` 53, `levelConditionIff_2` 31 |
| `fieldIdentity_11` | 2,398 | 2,391 | **1,653** | `valuationIdentity_5` 1,472, `levelFieldIdentity` 1,213, `lawLocSubMass` 747, `leRflHyPrimes'` 727 (read through `lawLocSubMass`'s `hR`), `locCastNonneg` 606, `hnPolynomialLog` 378 |
| `fieldIdentity_15` | 2,270 | 1,523 | 1,523 | `PrimesStepTheory.sumCongrMatrixBound` 1,196, `LevelCondition.valuationLeSize` **738** (bundle again), `distLevel` 220 |
| `levelLevelCondition` | 1,744 | 560 | 560 | `distLevel` 220, `levelInProof_3` 186, `GeometryPlace.distIdentity_5` 139 |

(Constituent counts overlap; they are not additive.) Run 4: drop-ins for the three remaining bundle readers found
here — `renameToRingHom` (part 22), `valuationLeSize` (parts 26, 11), `LevelCondition.levelInProof` (renaming part 9,
bundle part 10) — and (D) = (C) + those for `depInProof_89`, `fieldIdentity_15`, `fieldIdentity_11`.

## Run 4 (`level-run4.txt`, ~30 min): the last three bundle readers of the calculus

| lemma | release | drop-in | `*_of` |
|---|---|---|---|
| `LevelCondition.renameToRingHom` | 1,612 | **22** (part 22 `dsimpLam`) | **0** |
| `LevelCondition.valuationLeSize` | 1,621 | 289 | 284 (S-side `SupportMonomialCondition_6.valuationLeSize`, scaling by `N`) |
| `LevelCondition.levelInProof` | 2,040 | 181 (`hBCard_3 submoduleConditionLocMeasure`, 179) | **0** |

(D) = (C) + these three drop-ins:

| consumer | release | (C) | **(D)** | left |
|---|---|---|---|---|
| `depInProof_89` (base data R) | 1,632 | 748 | **89** | `disjointCondition` 38, `submoduleFinrankCondition` 36, `renameToRingHom'` 22 |
| `fieldIdentity_15` | 2,270 | 1,523 | **1,461** | `PrimesStepTheory.sumCongrMatrixBound` 1,196 (a 10-part *structure* bundle), `valuationLeSize'` 289, `distLevel'` 220, `integralIdentityIdentity` 213 |
| `fieldIdentity_11` | 2,398 | 1,653 | 1,653 | `valuationIdentity_5` 1,472 (reads `sumCongrMatrixBound`), `levelFieldIdentity` 1,213, `lawLocSubMass` 747 + `leRflHyPrimes'` 727 (read through `lawLocSubMass`'s `hR`: its parts 4, 5, 10 = `subgroupEquiv_16 hR`, `logBoundLtOfLtOfLe hR`, `hyHB_3 hR` project bundle parts 4 `hyPrimes` and 32 `explicitBounds_78`), `locCastNonneg` 606 |

In (D) the only constants naming `leRflHyPrimes`/`maxConditionCardCondition` in `fieldIdentity_11`'s closure are
`fieldIdentity_11` and `levelFieldIdentity` (both pass them to `lawLocSubMass`). Run 5: projection-aware
attribution (a structure projection `S.fᵢ b` of a constant bundle `b := ⟨…⟩` walks only the field `fᵢ`) for the
`sumCongrMatrixBound` readers.

## Summary status table (piece | before | now | Lean | size)

All Lean in `own-abc/OwnAbc/S07R3Level/Level.lean` (one file; theorems compile in ~10 s, no sorry, axioms
propext/Classical.choice/Quot.sound; the audits take 30–60 min per run). Sizes are release theorems beyond the
statement's vocabulary. "Drop-in" = release statement, bundle parts discharged by the release part theorems directly.

| piece | before (round 2) | now | Lean | size now |
|---|---|---|---|---|
| bundle part `leRfl_26` (shear keeps frame uniform) | 1,545 | ours given per-prime fact | `leRfl26_of` / `leRfl26'` | 0 / 22 |
| bundle part `leRflCast` (integer-matrix image) | 1,545 | ours given per-prime fact | `leRflCast_of` / `leRflCast'` | 0 / 20 |
| residue bundle `leRflHyPrimes` | 1,611 | rebuilt, no window | `leRflHyPrimes'` | 727 |
| `LevelCondition.mono` | 1,620 | ours (parts as hyps) | `mono_of` / `mono'` | 9 / 9 |
| `.smul` | 1,613 | ours | `smul_of` / `smul'` | 23 / 57 |
| `.valEMembership` | 1,612 | **ours, 0** | `valEMembership_of` / `'` | 0 / 6 |
| `.distLevel` | 1,628 | ours | `distLevel_of` / `'` | 17 / 220 |
| `.succBoxMem` | 1,937 | ours over S-side | `succBoxMem_of` / `'` | 503 / 569 |
| `.levelConditionGeMul` | 1,613 | ours over S-side | `_of` / `'` | 276 / 281 |
| `.valuationLeSize` | 1,621 | ours over S-side | `_of` / `'` | 284 / 289 |
| `.renameToRingHom` | 1,612 | **ours, 0** | `_of` / `'` | 0 / 22 |
| `.levelInProof` | 2,040 | **ours, 0** | `_of` / `'` | 0 / 181 |
| `levelInProof_3` (frame, I3) | 1,618 | drop-in | `levelInProof3'` | 186 (equidistribution 180) |
| `levelConditionIff_2` | 1,614 | ours (+2 eq-lemmas) | `levelConditionIff_of` / `'` | 2 / 31 |
| renaming bundle `lawLocSubMass` | 750 | drop-in ignoring window arg | `lawLocSubMass'` | 747 |
| (I2) level condition | 1,630 | redone | `levelCond_of` / `levelCond'` | **39 / 77** |
| `depInProof_89` | 1,632 | re-measured (D) | substitution | **89** |
| `levelLevelCondition` | 1,744 | (B) | substitution | **560** |
| `levelLog` | 1,787 | (B) | substitution | **864** |
| `logLeLogFinrank` | 1,980 | (B) | substitution | **852** |
| `fieldIdentity_15` | 2,270 | (D) | substitution | **1,461** |
| `fieldIdentity_11` | 2,398 | (D) + window block (justified) | substitution | **1,653** |

Consumer numbers are counterfactual closures (substitutions are type-checked; the one block is justified by a
reader check), not new proofs — except (I2), which is redone in Lean. The consumers themselves use private release
helpers, so they were not rewritten.

## Corrections to round 2

1. The guess "≲200 each" for the calculus was right for mono/smul/valEMembership/distLevel/levelConditionIff/
   renameToRingHom/levelInProof (0–220) but not for succBoxMem (569), levelConditionGeMul (281), valuationLeSize
   (289): those carry a genuine estimate on the *other* half (S) of the level condition (degree of a box sum /
   scaling — `logBound_30` and the box lemma `stepBoundInProof_10`, the same as piece 5's box lemma).
2. The window was not removed by fixing `leRflHyPrimes` alone: `fieldIdentity_11` and `levelFieldIdentity` pass
   `maxConditionCardCondition` into the renaming bundle `lawLocSubMass` (second instance of the same mechanism).
3. The bundle `leRflHyPrimes` minus the window is still 727: its weight is the union of 31 other parts, of which
   the calculus reads 0–190 each.
4. Round 2's "(I2)'s level condition 1,630" is really 39 (with the parts it reads as hypotheses).

## What still resists (ranked, smallest sub-lemma first in each)

1. **`fieldIdentity_11`** (1,653): `valuationIdentity_5` (1,472) and `locCastNonneg` (606) read the 10-part
   structure bundle `PrimesStepTheory.sumCongrMatrixBound` (1,196: Liouville leaves L1/L2/L3 of round 2 —
   `finSummableHSClosed`, `hnPolynomialLog`, `degLogAct` — and others), and `lawLocSubMass`'s `hR` reads
   `leRflHyPrimes'` (727) through `subgroupEquiv_16`, `logBoundLtOfLtOfLe`, `hyHB_3` (parts 4 `hyPrimes` 171 and 32
   `explicitBounds_78` 23). Smallest next step: re-prove those three with parts 4/32 as hypotheses.
2. **`fieldIdentity_15`** (1,461): `sumCongrMatrixBound` 1,196 (structure projection; see run 5 below) +
   `valuationLeSize'` 289.
3. **`levelLog`** (864) / **`logLeLogFinrank`** (852): S-side `levelConditionGeMul` 281 / `succBoxMem` 569,
   `distLevel'` 220 (parts 27/28/31 pigeonhole, ~190), place geometry `integralIdentityIdentity` 213 /
   `distBound_26` 221, equidistribution 180.
4. **S-side lemmas** `SupportMonomialCondition_6.succBoxMem` (503), `.valuationLeSize` (284),
   `SupportMonomialCondition_5.smulMonoGe` (276): degree of box sums / scalings; classical-looking
   (Hadamard-type degree bound + box lemma), framework-specific.
5. **`distLevel`'s parts 27/28/31** (`submoduleMCondition*`, ~190): pigeonhole over the window + local Gaussian
   identity at one good prime. Plain math understood; Lean not ported.

## Run 5: not completed

The projection-aware attribution (`#audit_topP`, a closure that follows a structure projection of a constant
bundle into the one field) was killed after 45 min at 7.7 GB RSS: `usedP` walks expressions without memoizing
shared subterms. So we did not get a split of `sumCongrMatrixBound`'s 1,196 by field for `fieldIdentity_15/11`. The
commands are left commented in `Level.lean`. To fix it: cache visited `Expr` pointers, or measure the 10 field
theorems (`stepCondition_23`, `degLogAct`, `hnPolynomialLog`, `logLogNatCastNonneg_3`, `finSummableHSClosed`, …)
directly with `#audit_p`. Final check: `Level.lean` with audits commented recompiles cleanly (no errors, no sorry).

## Files

`own-abc/OwnAbc/S07R3Level/Level.lean`; raw runs `level-run1.txt` … `level-run4.txt` (`level-run5.txt` = note);
summary `audit-output.txt`. Line numbers in runs 2–4 refer to the file as it was at each run.
