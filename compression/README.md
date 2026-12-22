# compression: `dualNumber_3` with no assumed input

Standalone Lean package (Lean 4.34.1, Mathlib `d13f23b`). It requires `../dualnumber3` by path and does not
import the root extract.

PR #10 (`dualnumber3/`) proved `dualNumber_3` (reading edition: `SignedSumProduct.off_lines_criterion`) from
one explicit hypothesis, the **compression** half: cheap crossing (`H1`) and cheap Cayley routing (`H2`) give a
low-rank matrix close to ½·I modulo ℤ. This package discharges that hypothesis with the release's own proof,
so `dualNumber_3` stands unconditionally, with its arithmetic step coming from `DualNumber3` (Mathlib only)
rather than from the release.

## Main results (`Check.lean`, output in `check-output.txt`)

```lean
theorem Compression.compression (h₁ : PermCondition_2) (h₂ : SubmoduleSpanCondition_8) :
    ∃ n h r s R Δ : ℕ, 64 * r * 2 ^ n ≤ 2 ^ s ∧ R * (h + r + n + 9) < 2 ^ Δ ∧
      DualNumber3.HalfIdentityCompressed n h r s R Δ
theorem Compression.dualNumber_3 (h₁ : PermCondition_2) (h₂ : SubmoduleSpanCondition_8) : False
  := DualNumber3.dualNumber3_of_compression compression h₁ h₂
-- both: [propext, Classical.choice, Quot.sound]
```

`H1 = PermCondition_2` and `H2 = SubmoduleSpanCondition_8` are the release's own definitions
(`P/Framework/TensorValuations/DyadicCycleApproximation/SubmoduleSpanCondition.lean`), unchanged.

Closure check (proof term of `Compression.dualNumber_3`, 48,384 constants, 3,755 outside Mathlib and core):

| constant | role | in the proof? |
|---|---|---|
| release `accAcc` (`no_low_rank_half_identity_approx`) | release parity endgame | **no** |
| release `cardLeRank_2`, `AbsProdMapDomainRingHomTheory.oneLeDet` | release parity rank lemma | **no** |
| release `midCells`, `dualNumber_3` | release assembly | **no** |
| `compressionRelease`, `midCellsCompressed` | release proof cut one line early | yes |
| `DualNumber3.not_halfIdentityCompressed`, `two_mul_card_le_rank_mul_log` | our parity endgame | yes |

So the combinatorics is the release's and the arithmetic is ours. `Compression.compression` itself does not use
any parity lemma (neither ours nor the release's).

## How the release proof was cut

The release's `dualNumber_3` ends with `midCells` (`false_of_approximation_and_cells`), whose last line applies
`accAcc` to one matrix `A`. Three declarations stop it there:

- `ReleaseCompressed`: the hypotheses of `accAcc` as a proposition (∃ a finite type of size 2ⁿ and a matrix over ℚ …).
- `releaseCompressed_of`: `accAcc`'s signature with conclusion `ReleaseCompressed` instead of `False`.
- `midCellsCompressed`: a verbatim copy of `midCells` with `accAcc` replaced by `releaseCompressed_of`.

These are **appended** to the release file `P/Framework/DyadicCycleBound/SumProductFormulas/ValFrameCellsData.lean`
(marked "Added for the absolute-shtuka-extract `compression` package"), because `midCells` uses the private
lemma `ValFrameCellsData.valEqSubmodule`. Nothing above the marker is changed. `src/Compression/ReleaseCompressed.lean`
then has `compressionRelease`, a verbatim copy of the release's `dualNumber_3` with `midCells` replaced by
`midCellsCompressed`. `src/Compression/Main.lean` translates `ReleaseCompressed` into
`DualNumber3.HalfIdentityCompressed` (reindex to `Fin (2^n)`, cast ℚ → ℝ; the one new lemma is
`rank_map_le`: rank does not grow under a ring map between fields) and closes `dualNumber_3`.

## The slice

`slice_modules.py` lists the release modules (`modules.txt`) from the explorer's declaration graph
(`explorer/data/views/AbcInequalityRationals/graph.json.gz`) of github.com/AndrewVSutherland/alpoge-anon-claude
at `d4095ece0`, project 11:

- declaration closure of `dualNumber_3`: 3,194 declarations (23k lines of declarations); of these only 9
  (122 lines) are reached solely through `accAcc`, i.e. the release's parity step is 0.3% of the closure;
- 255 files, copied whole, 33,139 lines: `P/Framework/DyadicCycleBound` 29,153 lines (sum-product formulas,
  equality gadgets, sparse compaction, sorting by keys, parameter choices, matching transfer),
  `Q/WittVectorsAndTensors/TensorValuationMetrics` 3,614, `P/Framework/TensorValuations` 372.

Files are copied whole, so the slice compiled on the first try (no restore loop). The only build fixes were in
the new files.

## Build

```
cd compression
lake build            # 9,184 jobs; Mathlib from source where no cache is reachable
lake env lean Check.lean
```

One release file (`DyadicFourCycleTable.lean`) has `public import Mathlib`, so the build compiles all of Mathlib:
about 2.5 hours on 4 cores without the cache, of which the 255 release files and the new files take about
20 minutes. Narrowing that one import would cut the Mathlib part substantially.
