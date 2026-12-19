# absolute-shtuka-extract

The "shtuka" part of Levent Alpöge's released rational-abc proof as its own Lean project.

The word "shtuka" does not occur in the release. The object playing that role is
`ArithmeticProofFramework.ArithmeticGaussianGeometry`, aliased here as `AbsoluteShtuka.Shtuka`.
This project keeps the definition and the proof that **one such object gives rational abc**. The existence
proof is not here.

## Main results (Lean-checked, `src/AbsoluteShtuka/Check.lean`)

```lean
theorem AbsoluteShtuka.abc_of_shtuka (h : Nonempty AbsoluteShtuka.Shtuka) : AbcStatement.AbcInequality
-- axioms: [propext, Classical.choice, Quot.sound]

theorem ShtukaCore.seam_proved : ShtukaCore.Seam   -- Existence → PrimeSelection
-- axioms: [propext, Classical.choice, Quot.sound]
```

- `nonempty_binaryGaussianModel`, `nonempty_arithmeticGaussianGeometry_of_binaryModel`, `maxIdentity_39` and the
  release's `abcInequalityRationals` are **absent from the environment**, not merely unused.
- Proof closure of `abc_of_shtuka`: 111,759 constants, of which 29,778 are from this project, in 1,481 modules.
- These are **in** the proof: `frobeniusLimit`, `frobeniusLimitFp`, `PrimeDigitModel`, `LiftingModel`,
  `SubfieldSubringFlatModulesData.zMod_43`, `PointHyperplaneModel.IsStarExtremal`, `DepCardCondition`,
  `primeConditionDepCoeff`.
- These are **not**: no constant from `Ultralimits/DataAt` (the multi-prime product), `CAT0Ultralimits`,
  `DyadicCycleBound`, `TensorValuations`, `FlatPrimeFunctionals` or `GaussianGeometryExistence`.
  Full output: `reports/check-output.txt`.

## Layout

| Path | What |
|---|---|
| `src/AbsoluteShtuka/Definition.lean` | the object; imports 338 modules (40k lines) |
| `src/AbsoluteShtuka/Core.lean` | definition + `ArakelovDegree` + `frobeniusLimitFp` + `IntegerPrimeVanishingCriterion`; the seams `Existence`, `PrimeSelection`, `Seam` as `Prop`s |
| `src/AbsoluteShtuka/AbcFromShtuka.lean` | `budget_of_geometry`, `abc_of_nonempty` (the release's assembly with the geometry as a hypothesis) |
| `src/AbsoluteShtuka/Check.lean` | `#print axioms`, absence check, proof-closure report |
| `src/AbsoluteShtuka/ToyCurvedModel.lean` | sanity test of the finite curved digit model: for R = F_p[t]/tⁿ, R-submodules of R² as F_p-subspaces of F_p^(2n) (faithful lattice map, modular dimension law) |
| `src/P`, `src/Q`, `src/Statements` | pruned copy of the release's project 11 |
| `tools/` | the scripts that made the prune; `restored-files.json` lists files put back because compilation needed them |

Size: 2,176 Lean files and about 284k lines. The release's project 11 has 3,434 files (483k lines), and its
rational-abc import closure has 2,509 modules (324k lines). Only 1,481 modules appear in the proof term. The other
kept files are needed to *compile*: tactics, `simp` sets, and names that the release's declaration graph does not
record. Some of them sit in existence-side folders, but no constant from those folders reaches the proof.

## Build

Lean v4.34.1 and Mathlib `d13f23b` (see `lean-toolchain` and `lake-manifest.json`).
`lake build AbsoluteShtuka` builds 11,100 jobs, of which about 8,900 are Mathlib.

## How the prune was made

1. Start from the declaration graph in the release's explorer
   (`explorer/data/views/AbcInequalityRationals/graph.json.gz`). Keep the modules holding declarations in the
   closure of rational abc with the edge `maxIdentity_39 → existence` cut. That gives 1,479 modules.
2. Drop every other file. Re-route import lines through the *public* imports of dropped files.
3. Rebuild in a loop. Restore a dropped file only when a missing name traces to it. The files holding the two
   existence theorems were never allowed back.
4. Remove the release's assembly theorems that ran through `maxIdentity_39`, and add `AbsoluteShtuka`.

License: Apache 2.0, as for the source. See `NOTICE` for attribution and the list of changes.
