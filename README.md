# absolute-shtuka-extract

The "shtuka" part of Levent Alpöge's released rational-abc proof as its own Lean project.

**Dec 23: abc now compiles here with no hypothesis**: `AbsoluteShtuka.Chain.abc : AbcInequality`, standard
axioms, existence included and built on our own `dualNumber_3` (the release's is not in the environment). The proof
is chunked into eleven step modules, `src/AbsoluteShtuka/Chain/S01Reduce.lean` … `S11Existence.lean`.

**Start with [`CONSOLIDATED.md`](CONSOLIDATED.md)**: the whole proof as one chain, each step with its human-proof
section, readable Lean name, release name and where it is compiled, and every package filed by where it belongs.

The word "shtuka" does not occur in the release. The object playing that role is
`ArithmeticProofFramework.ArithmeticGaussianGeometry`, aliased here as `AbsoluteShtuka.Shtuka`.
This project keeps the definition and the proof that **one such object gives rational abc**. Since PR 24 the
existence proof is here too (`AbsoluteShtuka.Chain.existence`, see `CONSOLIDATED.md`).

## Main results (Lean-checked, `src/AbsoluteShtuka/Check.lean`)

```lean
theorem AbsoluteShtuka.abc_of_shtuka (h : Nonempty AbsoluteShtuka.Shtuka) : AbcStatement.AbcInequality
-- axioms: [propext, Classical.choice, Quot.sound]

theorem AbsoluteShtuka.abc_release_of_shtuka (h : Nonempty AbsoluteShtuka.Shtuka) : AbcInequalityRationals.Statement
theorem AbsoluteShtuka.logRadical_of_shtuka (h : Nonempty AbsoluteShtuka.Shtuka) : AbcStatement.LogarithmicRadicalBound
-- (src/AbsoluteShtuka/Bridges.lean; same axioms)

theorem ShtukaCore.seam_proved : ShtukaCore.Seam   -- Existence → PrimeSelection
-- axioms: [propext, Classical.choice, Quot.sound]
```

- `nonempty_binaryGaussianModel`, `nonempty_arithmeticGaussianGeometry_of_binaryModel`, `maxIdentity_39` and the
  release's `abcInequalityRationals` are **absent from the environment**, not merely unused.
- Proof closure of `abc_of_shtuka`: 111,759 constants, of which 29,778 are from this project, in 1,481 modules.
- `abc_of_shtuka` concludes the internal copy `AbcStatement.AbcInequality`
  (`P/AbcPolynomialMethod/TowerConstants/AbcInequality.lean`). The release's statement
  `AbcInequalityRationals.Statement` is a separate but identical constant; `Bridges.lean` proves the two equivalent
  and states the result with Mathlib's `UniqueFactorizationMonoid.radical`.
- These are **in** the proof: `frobeniusLimit`, `frobeniusLimitFp`, `PrimeDigitModel`, `LiftingModel`,
  `SubfieldSubringFlatModulesData.zMod_43`, `PointHyperplaneModel.IsStarExtremal`, `DepCardCondition`,
  `primeConditionDepCoeff`.
- These are **not**: no constant from `Ultralimits/DataAt` (the multi-prime product), `CAT0Ultralimits`,
  `DyadicCycleBound`, `TensorValuations`, `FlatPrimeFunctionals` or `GaussianGeometryExistence`.
  Full output: `reports/check-output.txt`.
- `frobeniusLimit` here is a strong Harder–Narasimhan (Langer) limit on P¹ read in one fibre, not a Drinfeld
  shtuka: there is no isomorphism E ≅ F*E. `IsStarExtremal` enters only through the lifting input
  (`arithmeticInProof_60`): the closure of `primeConditionDepCoeff` does not contain it (checked in `Report.lean`).
- The multi-prime product `Ultralimits/DataAt` is not used, but a multi-prime mechanism is: the window primes
  `[J¹⁰, 2J¹⁰]` of `MultiPrimeLifting` (`primesInProof_5`, `filterLeMul_7`, `filterPrimes_4`, `zModMembership_8`,
  all in the proof).
- `uniformPrimeVanishing_of_lifting_inputs` was emptied (its file is kept, the declaration is absent);
  `budget_of_geometry` in `AbcFromShtuka.lean` replaces it.

## Dec 19 additions: the latest research round, Lean-checked

All files below compile with no `sorry`, no new axioms and no warnings; headline theorems report
`[propext, Classical.choice, Quot.sound]` (`Round2Check.lean`, output in `reports/round2-check-output.txt`).

| File | What is proved |
|---|---|
| `FrobeniusLine.lean` | Tracks 37/39/40. Pointwise: the integrand of `measureLogbPrime` is ≤ (p−1)²t²/2, with equality iff t ∈ μ·p^ℤ (`grid_gap_eq_iff`). Integrated: `isStarExtremal_iff_ae_grid`, i.e. `(B.ofWeight γ).IsStarExtremal ↔` γ is a.e. 0 or on the grid μ·p^ℤ. This is the release's `limIcc` plus its converse. Gap-2 instance p = 3 (integrand 2 vs bound 8). `frobeniusLimitFp_eq_onePointData`: for integer-step data the Frobenius limit on P¹(F_p) is already reached at f = 0. Track 40's depth-1 formula as plain arithmetic. |
| `CriterionBasics.lean` | `IntegerPrimeVanishingCriterion` unfolded: `criterion_iff_forall_exists_goodAt` (by `Iff.rfl`) with the per-prime clause `GoodAt`; the criterion is free with zero stages (`criterion_zero_stages`), so all content sits in s ≥ 1. |
| `BadPrimeCriterion.lean` | Bad-prime memo, as a theorem about the extract's own criterion. For one variable, factors u₁ = x³−x²−x−1, u₂ = x²+x−1, k = 8, z = 10⁶, J = 72 log 10: the data satisfy every hypothesis (`admissible`), yet `GoodAt` fails at p = 11 (`not_goodAt_eleven`; witness lcm(u₁², u₂²) mod 11). So any prime the criterion supplies here is ≠ 11 (`criterion_prime_ne_eleven`): the choice of prime matters. |
| `BadPrimeEleven.lean` | Why 11: the Bézout certificate (2X²+X−6)u₂ − (2X+5)u₁ = 11, so a common root mod p forces p = 11; the common root 7 mod 11; values at 10⁶. |
| `PrimeSelectionCounting.lean` | Track 47's reading of prime selection as elementary counting, geometry-free: Markov (`card_filter_lt_mul_le`), union bound + pigeonhole (`exists_prime_good`), the window [J¹⁰, 2J¹⁰] (`windowPrimes`, equal by `rfl` to the release's `primesInProof_5`). It states facts about the window only and does not bound the criterion's prime. |
| `Bridges.lean` | Internal abc ⇔ release abc; `naturalRadical = UniqueFactorizationMonoid.radical`; the log-radical bound from one shtuka; and the function-field counterpart `PolyNaturalInequality` (deg c + 1 ≤ deg rad(abc) unless all derivatives vanish) from Mathlib's Mason–Stothers `Polynomial.abc`. |
| `Report.lean` | Closure checks on `abc_of_shtuka`. Results: the Wronskian / Mason-type count on P¹ with marked points (`wronskianLeMul`, `vAddLeCard`, `polynomialNeZero`, `mulEqPow_11` in `SL2Representations/`) **is in the proof**, as are the per-prime defect `hULogBound`, `relLeAdd`, the selection lemmas and the radical lemmas `group_prime_powers_with_radical_bound`, `smallRadicalEncoding_of_primePowerGrouping`, `primeFactorsBound`. Twelve project constants in the closure mention `naturalRadical`, `Nat.primeFactors` or `Nat.factorization` in their type (listed). |
| `Round2Check.lean` | `rfl` links between the copies and the release, and `#print axioms` for the headline theorems. |
| `PrimeRanking.lean` | The global prime-ranking object (candidate definition `PrimeRankingDegree`: a degree ≤ 0 with saturated supermodularity whose slack is the log-weighted join-defect divisor). Budget, Markov and selection (`exists_good_prime`) from the definition alone; `ofArakelovDegree`: every release `ArakelovDegree` is an instance (`jd = localJoinDefect`, `C = 4·#ι`); on the p = 11 data the Sylvester determinant is 11, so 11 is the only prime the classical divisor marks (`bad_prime_is_ranked`), and any prime the criterion supplies is unmarked (`criterion_prime_unranked`). Axioms in `reports/prime-ranking/check-output.txt`; memo and stress test in `reports/prime-ranking/`. |
| `PrimeRankingPiece3.lean` | Piece 3a (faithful reduction) on the p = 11 Sylvester pair: reduced rows span `(ZMod p)⁵` iff `p ≠ 11` (`reduction_faithful_iff`), i.e. iff the prime is unranked (`faithful_iff_unranked`). Classical theorem, numerics and literature verdict (good/lucky reduction + spreading out) in `reports/prime-ranking/piece3/`. |

Not formalized: the Langer/HN identification of `frobeniusLimit` itself (only read off the code), the Witt-length-2
cascade of the bad-prime memo, and the bound p ≤ 2(4 log c)¹⁰ for the prime actually used (the J re-encoding in
`constantHInProof` is untraced).

## The readable layer (`src/AbsoluteShtuka/Proof/`)

One module per section of the readable proof ("The abc proof in Alpöge's Lean, told as mathematics", v2). Each
module gives the release's concepts readable names (abbrevs and one-line re-proofs, no new mathematics hidden) and a
docstring with the section it belongs to and a readable-name ↔ release-name table. Top file: `src/AbsoluteShtuka/Proof.lean`.

| § | module | main exports |
|---|---|---|
| 1 | `Statement` | `AbcInequality`, `abcInequality_iff`, `RadicalBoundAbove`, `radicalBounds_give_abc` |
| 2 | `Encoding` | `primePowerGrouping`, `smallRadicalEncoding` |
| 3 | `WittDerivative` | `wittInterpolation`, `wittElimination`, `eliminantDegree`, `ShiftDerivation` |
| 4 | `Criterion` | `PrimeVanishingCriterion`, `CriterionBudget`, `criterionBudget_of_coprime` |
| 5 | `Certificate` | `auxiliaryForm`, `stageSpaceNonzero`, `certificate_mem_nullSpace`, `criterion_gives_radicalBound`, `radicalBound_of_budget` |
| 6 | `Geometry` | `Geometry` |
| 7 | `Degree`, `Lifts`, `DigitModels`, `PrimeSelection` | `arakelovDegree_exists`, `degree_bound`, `liftFamily`, `digitModelPinch`, `goodPrimeSelection_of_geometry` (the only step that uses the geometry), `criterionBudget_of_geometry` |
| 8 | `Existence` | `Existence`, `flat_val_lt_crofton` (first compile of PR #4's Crofton no-go inside the extract) |
| 9 | `Constants` | `wittDepth`, `radicalCutoff`, `geometryBudget`, `cutoff_le_tower` |
| 10 | `Definition` | `budget_of_goodPrimeSelection`, `abc_of_budget`, `cutoff_le_of_growth`, `PrimeRanking`, `PrimeRanking.abc` |

The main theorem, as the proof's outline:

```lean
theorem AbsoluteShtuka.Proof.abc_of_geometry (A : Geometry) : AbcInequality :=
  abcStatementNaturalInequalityAt (radicalBound_of_geometry A) cutoff_le_tower radicalBounds_give_abc
-- radicalBound_of_geometry A = radicalBound_of_budget geometryBudget (criterionBudget_of_geometry A)
theorem AbsoluteShtuka.Proof.abc (h : Existence) : AbcInequality
```

New general statements (§10): **any** good-prime rule `L` (`GoodPrimeSelection L`, the `rule` input of
`cardCondition_9`) gives a criterion budget, and any criterion budget whose cutoffs are below `tower 2 x` gives
effective abc with constant `tower 3 (x + 1)`. So a candidate Definition only has to supply a `PrimeRanking`.
`Proof/Check.lean` checks the agreement with `ShtukaCore.{Existence, PrimeSelection, Seam}` by `rfl` and prints
axioms (`[propext, Classical.choice, Quot.sound]` for all headline theorems; `reports/proof-layer-check-output.txt`).

## Dec 22: a tensor valuation is a family of Strassen spectral points (track 50)

`src/P/Framework/TensorValuations/SpectralPoint.lean` (357 lines, no `sorry`, no warnings; check in
`spectral-point/Check.lean`, output `spectral-point/check-output.txt`, axioms `[propext, Classical.choice, Quot.sound]`).

`TensorValuation.isStrassenSpectralPoint`: for every `F : TensorValuation P` and every placement `y : V → P` of a
nonempty leg set with `0 < F.g y`, the normalized value `F.spec T y = exp (val (T, y) / F.g y)` (and `0` on `0`) is
monotone under `IsRationalTensorRestriction`, multiplicative under `tensorKroneckerProduct`, additive under the
block direct sum `tensorDirectSum`, and sends the unit tensor on `Fin n` to `n`: Strassen's axioms for a point of the
asymptotic spectrum of `V`-party tensors over ℚ.

- Normalization and subadditivity come from the release (`mvPolynomialIdentity`, `expBound_30`).
- Superadditivity is new: `block_restriction` shows `⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n-k)}` is a restriction of
  `(S ⊕ T)^{⊗n}`, and `le_spec_directSum` sums the binomial blocks.
- So the release's max-plus axiom `add` is equivalent, given the other axioms, to additivity on direct sums, and a
  `TensorValuation` is what OpenAI's *Euclidean geometry in the asymptotic spectrum of tensors* calls a spectral
  space. Memo: `research/track50-strassen-spectrum-point/` in the project files.

## Dec 22: `dualNumber_3` with no assumed input (`compression/`)

`dualnumber3/` (PR #10) proved `dualNumber_3`, the hard step of the AGG existence chain, from the compression
hypothesis. `compression/` discharges it: 255 release files (33k lines, the whole declaration closure of the
release's `dualNumber_3`) plus the release's proof cut one line before its parity step. Result
`Compression.dualNumber_3 : PermCondition_2 → SubmoduleSpanCondition_8 → False`, axioms
`[propext, Classical.choice, Quot.sound]`, with the release's parity lemmas absent from the proof and
`DualNumber3`'s Mathlib-only endgame in their place. See `compression/README.md`.

## Dec 22: explicit pieces of the cone X, and no atomic X (`explicit-cone/`)

Standalone package (Mathlib d13f23b only; does not import the root extract). Check in `explicit-cone/Check.lean`,
output `explicit-cone/check-output.txt`, axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`.

- `ExplicitCone/AtomicLaw.lean`: rotations exclude atomic laws. If the atoms `S` of a law are countable and, for
  uncountably many rotations `(c t, t)` with `c t² + t² = 1`, every atom has a partner atom `b` with `c t · a + t · b`
  again an atom (what a coupling of the law with itself, whose rotated law is the same law, gives), then `S ⊆ {0}`
  (`atoms_eq_zero`, `atomic_law_of_all_rotations`; finite version `atoms_eq_zero_of_finite`). With the
  normalisation `‖F(fair coin)‖² = log 2` of a Gaussian model this rules out every finite-dimensional or
  countable-dimension-range model.
- `ExplicitCone/TropicalLogVolume.lean`: the labels-free log volumes of Sernau's step 3, `J = max_I Σ_I β` and
  `Δ_p = max_I (Σ_I β − ord_p det v_I)`, satisfy `0 ≤ Σ_p log p · (J − Δ_p) ≤ log |det v_I|`
  (`tropical_product_formula`), also after averaging over random labels (`averaged_product_formula`).

Memo: `research/explicit-cone/explicit-cone-memo.md` in the project files.

## Stage 2 prune (Dec 20)

The existence re-route imports are gone where they were not needed (`reports/prune-stage2.md`). The extract is now
1,772 Lean files (about 231k lines), down from 2,202 (286k). The 430 deleted modules are almost all existence-side:
`DyadicCycleBound` (206), `FlatPrimeFunctionals` (87), `GaussianModelRealization` (47), `TensorValuationMetrics`
(31), `GaussianModels` (30), `TensorValuations` (26). The proof closure is unchanged (111,759 constants, 1,481
modules, standard axioms), and `lake build` completes in 10,696 jobs.

## Layout

| Path | What |
|---|---|
| `src/AbsoluteShtuka/Definition.lean` | the object; imports 338 modules (40k lines) |
| `src/AbsoluteShtuka/Core.lean` | definition + `ArakelovDegree` + `frobeniusLimitFp` + `IntegerPrimeVanishingCriterion`; the seams `Existence`, `PrimeSelection`, `Seam` as `Prop`s |
| `src/AbsoluteShtuka/AbcFromShtuka.lean` | `budget_of_geometry`, `abc_of_nonempty` (the release's assembly with the geometry as a hypothesis) |
| `src/AbsoluteShtuka/Check.lean` | `#print axioms`, absence check, proof-closure report |
| `src/AbsoluteShtuka/{FrobeniusLine,CriterionBasics,BadPrimeCriterion,BadPrimeEleven,PrimeSelectionCounting,Bridges,Report,Round2Check}.lean` | Dec 19 additions (section above) |
| `src/P/Framework/TensorValuations/SpectralPoint.lean`, `spectral-point/` | Dec 22: tensor valuation ⇒ Strassen spectral point (section above) |
| `explicit-cone/` | Dec 22: atomic-law no-go and tropical log volumes (section above) |
| `src/AbsoluteShtuka/ToyCurvedModel.lean` | sanity test of the finite curved digit model: for R = F_p[t]/tⁿ, R-submodules of R² as F_p-subspaces of F_p^(2n) (faithful lattice map, modular dimension law) |
| `src/P`, `src/Q`, `src/Statements` | pruned copy of the release's project 11 |
| `tools/` | the scripts that made the prune; `restored-files.json` lists files put back because compilation needed them |

Size: 2,519 Lean files under `src/` and about 325k lines (Dec 23, existence restored; 1,778 / 232k after the stage 2 prune). The release's project 11 has 3,434 files (483k lines), and its
rational-abc import closure has 2,509 modules (324k lines). Only 1,481 modules appear in the proof term. The other
kept files are needed to *compile*: tactics, `simp` sets, and names that the release's declaration graph does not
record. Some of them sit in existence-side folders, but no constant from those folders reaches the proof.

## Build

Lean v4.34.1 and Mathlib `d13f23b` (see `lean-toolchain` and `lake-manifest.json`).
`lake build AbsoluteShtuka` builds 11,108 jobs, of which about 8,900 are Mathlib. Where the Mathlib cache host is
unreachable, Mathlib builds from source (about 5 hours on 4 cores).

## How the prune was made

1. Start from the declaration graph in the release's explorer
   (`explorer/data/views/AbcInequalityRationals/graph.json.gz`). Keep the modules holding declarations in the
   closure of rational abc with the edge `maxIdentity_39 → existence` cut. That gives 1,479 modules.
2. Drop every other file. Re-route import lines through the *public* imports of dropped files.
3. Rebuild in a loop. Restore a dropped file only when a missing name traces to it. The files holding the two
   existence theorems were never allowed back.
4. Remove the release's assembly theorems that ran through `maxIdentity_39`, and add `AbsoluteShtuka`.

License: Apache 2.0, as for the source. See `NOTICE` for attribution and the list of changes.
