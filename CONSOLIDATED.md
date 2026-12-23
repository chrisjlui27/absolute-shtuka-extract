# One proof, three forms: the consolidated map

Dec 23 2026. How the shtuka extract, our Lean theorems and the human proof fit together.
Plain-math companion doc: "abc from Alpöge's Lean: one consolidated account"
(https://claude.ai/artifact/NzgJLBBD8v6s2u7sgTbxuq). Human proof v2:
https://claude.ai/artifact/8bYMc9e8xgaHNR492Wpv8D.

All three follow the release's archive edition (github.com/AndrewVSutherland/alpoge-anon-claude @ 91ea0fd,
project 11). Every Lean result below reports only `[propext, Classical.choice, Quot.sound]` and has no `sorry`.

## The chain

Read bottom up: crossing bound ⇒ flat ⇒ geometry ⇒ good prime ⇒ no small radical ⇒ abc.
Rows 1–7 compose in this repo as `AbsoluteShtuka.Proof.abc : Existence → AbcInequality`
(`Existence := Nonempty ArithmeticGaussianGeometry`). Rows 8–11 discharge `Existence`.

| # | Step | Human § | Readable Lean (`AbsoluteShtuka.Proof`) | Release name | Compiled where |
|---|---|---|---|---|---|
| 1 | radical bound ⇒ abc | §1 | `Statement.radicalBounds_give_abc` | `abc_of_logRadicalBoundAbove` | this repo |
| 2 | small radical ⇒ high-multiplicity encoding | §2 | `Encoding.smallRadicalEncoding` | `group_prime_powers_with_radical_bound` | this repo |
| 3 | Witt translation derivative, elimination | §3 | `WittDerivative.wittElimination`, `ShiftDerivation` | `WittCoordinateVanishing.elim`, `sIdentity_4` | this repo (PR 3) |
| 4 | interface: uniform good-prime budget | §4 | `Criterion.CriterionBudget` | `UniformCriterionBudget IntegerPrimeVanishingCriterion` | this repo |
| 5 | count, eliminate, certificate ⇒ radical bound | §5 | `Certificate.radicalBound_of_budget` | `logRadicalBound_of_vanishing_and_certificate` | this repo |
| 6 | the geometry (34 fields) | §6 | `Geometry` | `ArithmeticGaussianGeometry` | this repo (definition) |
| 7 | geometry ⇒ good prime (only use of the geometry) | §7 | `PrimeSelection.goodPrimeSelection_of_geometry`, `criterionBudget_of_geometry` | `budget_of_geometry`, `cardCondition_9` | this repo |
| 8 | `dualNumber_3`: cheap crossing + cheap routing impossible | §8 | — | `DyadicCycleBound.dualNumber_3` | `compression/` + `dualnumber3/`, nothing assumed, our parity endgame (PRs 10, 16) |
| 9 | `dualNumber_3` ⇒ LB | §8 | — | `dyadicCycleLowerBound` (~960 decls beyond row 8) | **release only** |
| 10 | LB ⇔ flat ⇔ 4-point non-tree valuation | §8 | `Existence.flat_val_lt_crofton` (no-go) | — (ours) | `existence-equivalence/`, against the release (PR 4) |
| 11 | flat ⇒ the 34 fields | §8 | — | `nonempty_liouvilleFlatCertificate` … `nonempty_arithmeticGaussianGeometry_of_powerInvariantModel` (~6,200 decls) | **release only** |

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

## Not yet in this repo

- Rows 9 and 11 (compiled in the release only). Next step: copy their declaration closure wired to
  `Compression.dualNumber_3` and prove `abc : AbcInequality` with no hypothesis.
- A Lean bridge between Sernau's `AdelicModel` and the archive geometry.
