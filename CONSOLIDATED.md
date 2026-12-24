# One proof, three forms: the consolidated map

Dec 23 2026. How the shtuka extract, our Lean theorems and the human proof fit together.
Plain-math companion doc: "abc from Alpöge's Lean: one consolidated account"
(https://claude.ai/artifact/NzgJLBBD8v6s2u7sgTbxuq). Human proof v2:
https://claude.ai/artifact/8bYMc9e8xgaHNR492Wpv8D.

All three follow the release's archive edition (github.com/AndrewVSutherland/alpoge-anon-claude @ 91ea0fd,
project 11). Every Lean result below reports only `[propext, Classical.choice, Quot.sound]` and has no `sorry`.

## The chain

Read bottom up: crossing bound ⇒ flat ⇒ geometry ⇒ good prime ⇒ no small radical ⇒ abc.
**All eleven rows now compile in this repo**, one module per row in `src/AbsoluteShtuka/Chain/` (`S01Reduce` …
`S11Existence`), composed in `src/AbsoluteShtuka/Chain.lean`:

```lean
theorem AbsoluteShtuka.Chain.existence : Existence :=          -- steps 8 → 9 → 10 → 11
  step11_existence_of_flat (step10_flat_of_lowerBound (step9_lowerBound_of step8_dualNumber))
theorem AbsoluteShtuka.Chain.abc : AbcInequality               -- no hypothesis
theorem AbsoluteShtuka.Chain.abc_release : AbcInequalityRationals.Statement
theorem AbsoluteShtuka.Chain.abc_every_eps (ε : ℝ) (hε : 0 < ε) :         -- every ε > 0, constant tower 3 (12⌈1/ε⌉ + 78)
    AbcStatement.NaturalInequalityAt ε (AbcStatement.tower 3 (12 * ⌈1 / ε⌉₊ + 78) : ℕ)
-- all: [propext, Classical.choice, Quot.sound]
```

Proof of `Chain.abc`: 134,294 constants (47,712 outside Mathlib/core) in 2,273 modules. The release's own
`dualNumber_3`, `dyadicCycleLowerBound`, `nonempty_binaryGaussianModel` and `maxIdentity_39` are **not in the
environment**; the release's parity lemmas (`accAcc`, `cardLeRank_2`, `oneLeDet`) and `midCells` are not in the
proof; our `Compression.dualNumber_3` and `DualNumber3.two_mul_card_le_rank_mul_log` are
(`src/AbsoluteShtuka/Chain/Check.lean`, output `reports/chain-check-output.txt`). The abc-only theorem
`abc_of_shtuka` is unchanged and its environment still has no existence constants (`AbsoluteShtuka/Check.lean`).

| # | Step | Human § | Step module (`AbsoluteShtuka.Chain`) | Release name | Compiled where |
|---|---|---|---|---|---|
| 1 | radical bound ⇒ abc | §1 | `Chain.step1_radicalBounds_give_abc` | `abc_of_logRadicalBoundAbove` | this repo |
| 2 | small radical ⇒ high-multiplicity encoding | §2 | `Chain.step2_smallRadicalEncoding` | `group_prime_powers_with_radical_bound` | this repo |
| 3 | Witt translation derivative, elimination | §3 | `Chain.step3_wittElimination`, `Proof.ShiftDerivation` | `WittCoordinateVanishing.elim`, `sIdentity_4` | this repo (PR 3) |
| 4 | interface: uniform good-prime budget | §4 | `Chain.Interface` (= `Proof.CriterionBudget`) | `UniformCriterionBudget IntegerPrimeVanishingCriterion` | this repo |
| 5 | count, eliminate, certificate ⇒ radical bound | §5 | `Chain.step5_radicalBound_of_budget` | `logRadicalBound_of_vanishing_and_certificate` | this repo |
| 6 | the geometry (34 fields) | §6 | `Chain.Shtuka`, `step6_arakelovDegree` | `ArithmeticGaussianGeometry` | this repo (definition) |
| 7 | geometry ⇒ good prime (only use of the geometry) | §7 | `Chain.step7_goodPrimeSelection`, `step7_interface` | `cardCondition_9` (`budget_of_geometry` is this repo's name for the composite, not a release name) | this repo |
| 8 | `dualNumber_3`: cheap crossing + cheap routing impossible | §8 | `Chain.step8_dualNumber` | `DyadicCycleBound.dualNumber_3` | `compression/` + `dualnumber3/`, nothing assumed, our parity endgame (PRs 10, 16) |
| 9 | `dualNumber_3` ⇒ LB | §8 | `Chain.step9_lowerBound_of` | release `dyadicCycleLowerBound` (not used) with `permCondition`, `hspanCond_2` | this repo (restored files) |
| 10 | LB ⇔ flat ⇔ 4-point non-tree valuation; LB ⇒ Liouville flat certificate | §8 | `Chain.step10_lowerBound_iff_flat`, `step10_flat_of_lowerBound` | `DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate`; TFAE ours | this repo (`AbsoluteShtuka/Existence/Equivalence.lean`, from PR 4) |
| 11 | flat ⇒ the 34 fields | §8 | `Chain.step11_existence_of_flat` | `nonempty_binaryGaussianModel_of_liouvilleFlat`, `nonempty_arithmeticGaussianGeometry_of_binaryModel` | this repo (restored files) |

Any object supplying a `PrimeRanking` (§10) replaces rows 6–11: `PrimeRanking.abc` compiles for that interface.

## Second edition and the Definition candidate

`definition/` builds on Sernau's refactor (lsernau/abc-lean @ 6b1a33c, Lean 4.36.0): Schmidt datum + Gaussian
layer ≃ `LocalLogVolumeFamily K` (by `rfl`) ⇒ `AdelicModel K` (15 fields, any number field). Sernau's
`Theorems.abc` touches existence only through that structure. No Lean bridge yet from `AdelicModel` to the
archive's `ArithmeticGaussianGeometry`.

## Packages, filed by where they belong

| Belongs to | Location | Result | PR |
|---|---|---|---|
| row 1 | `src/AbsoluteShtuka/Bridges.lean` | internal abc ⇔ release abc; Mathlib radical; polynomial Mason–Stothers counterpart | 1 |
| row 3 | `src/AbsoluteShtuka/WittDerivative.lean` | Witt translation derivative; cannot choose the prime | 3 |
| row 3 | `reports/witt-vs-jets/` (unmerged) | the step that needs Witt carries, not jets | 2 (open) |
| row 4 | `CriterionBasics`, `BadPrimeCriterion`, `BadPrimeEleven` | criterion unfolded; bad prime p = 11 | 1 |
| row 7 | `FrobeniusLine`, `PrimeSelectionCounting`, `Report` | Frobenius limit on μ·p^ℤ; selection as counting; closure checks | 1 |
| §10 | `PrimeRanking`, `PrimeRankingPiece3` | prime-ranking object; faithful reduction iff unranked | 5, 6 |
| §6 | `GaussianLaw.lean`, `explicit-cone/` | exact Gaussian law not needed; no atomic laws; tropical product formula | 11, 14 |
| row 8 | `dualnumber3/`, `compression/` | `dualNumber_3` unconditional | 10, 16 |
| row 10 | `existence-equivalence/` | LB ⇔ flat; Crofton is not a flat | 4 |
| §8 | `src/P/Framework/TensorValuations/SpectralPoint.lean`, `spectral-point/` | tensor valuations are Strassen spectral points | 13 |
| §10 | `crossing-point/`, `certificate-barrier/`, `cat0-crossing/`, `integer-points/`, `tensor-networks/`, `PadicSpectralPoints.lean` + `padic-spectral-points/`, `fritz-derivation/` | no-gos for an explicit curved point; single-network barrier; ℤ-points; Fritz derivations miss the radical | 15, 17, 18, 20–23 |
| §10 | `definition/` | non-constructive Definition ⇒ `AdelicModel K` | 19 |
| outside abc | `bsd/`, `fold/`, `s-unit/` | OpenAI BSD square; square ↔ geometry dictionary; effective S-unit equations | 8, 9, 12 |

## How rows 9 and 11 were brought in

- Module import closure of the release's existence statements (`HspanCond2`, `NonemptyLiouvilleFlatCertificate`,
  `ExistsPrimeFunctionalsOfFlatRealization`, `SurjectiveIffValuation`): 849 modules, of which 497 (62k lines) were
  missing from the extract. They are copied **unchanged** from the release (91ea0fd, project 11). The release's
  `DualNumber.lean` and `DyadicCycleLowerBound.lean` are not in that closure. `DyadicCycleLowerBound.lean` is not
  copied. `DualNumber.lean` is in the tree, byte-identical to the release, but no module imports it, so its
  `dualNumber_3` is not in the environment of the chain.
- Against the release as a whole: `Q` is identical; in `P`, 2,320 files are identical and 79 differ (3 with
  release theorems deleted, 1 private rename, 1 with 80 lines appended (`ValFrameCellsData.lean`), the rest import
  rewires and comments). Counted by a byte-for-byte comparison on Dec 23 2026.
- Step 8 is the release's universality argument with our own parity endgame: 618 of the 33,786 lines in its import
  closure are ours; the replaced release part is 9 declarations, 122 lines.
- `src/P/Framework/TensorValuations/SpectralPoint.lean` (PR 13) and `definition/` (PR 19) are not compiled by
  `lake build AbsoluteShtuka`; their results rest on their own check outputs.
- `Chain/Check.lean` only logs. Compare a build's output with `reports/chain-check-output.txt` by hand.
- The `compression/` slice (227 further release files, plus the one marked addition to `ValFrameCellsData.lean`),
  `src/Compression/*.lean` and `src/DualNumber3/*.lean` are copied in as libraries `Compression` and `DualNumber3`.
- In 12 extract files the prune had commented out an existence-side import (`-- removed (existence chain)`).
  Those imports are restored, because restored files relied on what they re-export.
- `PrimeRanking.lean` gained one import (`MapDegreeDefects.AddBound`); it no longer built on `main` after the
  stage 2 prune.
- Build: 11,439 jobs, no errors, no `sorry`. Tree: 2,519 Lean files under `src/`, about 325k lines.

## Not yet in this repo

- A Lean bridge between Sernau's `AdelicModel` and the archive geometry.
