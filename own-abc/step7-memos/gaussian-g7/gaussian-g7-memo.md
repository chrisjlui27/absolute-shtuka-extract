# Step 7 Gaussian groundwork, round G7: the leaves proved from scratch

Lean: `own-abc/OwnAbc/S07G1/{LeafOwn,CylOwn,HomogOwn,SmallOwn,UnifOwn,ProbOwn,PathOwn,DigitOwn,ModelOwn,FlatOwn,PPathOwn,Assemble9..12}.lean`
(PR 117). Counts are release theorems outside the spectral base `measurableSetEqIoc` (5,059). "Ours" means the
proof cites 0 release theorems and adds 0 beyond its statement's vocabulary (`#g1_direct`, `#g1_proof`).

## 1. What is now ours, from Mathlib only

* **Block law** (`CylOwn.cyl`): under the product uniform measure, the probability that the restriction to a finite
  block lies in a set S is |S| / |cube|. This comes from `Measure.infinitePi_map_restrict`. Every probability leaf
  below rests on it.
* **Homogeneity** (`HomogOwn`): two variables with the same law on a block cube are carried into each other by a
  renaming of that block (fibrewise `Equiv.ofFiberEquiv` plus `ren K σ`). Variants cover keyed variables
  (`homogIs_own`) and gluing and splitting of cubes.
* **Uniformity and independence** (`UnifOwn`, `ProbOwn`): pair uniform ⇔ uniform and independent, uniform digits,
  digit vectors, digit blocks, coordinate digits, entropy of a uniform digit (= log p), and moving local sets.
* **Renaming tools** (`PathOwn`, `SmallOwn`): lift-zero, fresh disjoint copies of a local variable, independence
  after renaming, disjoint and moved local sets, digit extension, and the coordinate and negative step filtrations.
* **Linear forms** (`DigitOwn`): a surjective linear map has equal fibres, so independent linear forms of
  full row rank in uniform digits are uniform. This is proved directly, with no GL action.
* **Digit-model operations** (`ModelOwn`): every uniform digit's weighted filtration is the model filtration at the
  first basis vector, moved by a renaming (`model_at`). From that come add, scale, zero, the pairing integral
  ∫γγ′ dm and the mass ∫γ dm. Each costs ~25 against 112 for the release `PrimeDigitModel.add`.
* **Model flat** (`FlatOwn`): the release flat construction re-run with our operations and our uniform/independent
  split (`flatG7`). The leaves `ModelFlat`, `ModelAdd`, `ModelPairing`, `LowInt` and `EntInt` are all ours.
* **Partition-path calculus** (`PPathOwn`):
  * The sum of filtrations on disjoint blocks is a filtration on the union (`addOn_own`). Its only real step is a
    splice argument on X_I × X_I′ × X_rest.
  * Filtrations move along sample-space permutations (`move_gen`; the move preserves sup through an order-iso
    argument).
  * A filtration spreads over infinitely many pairwise disjoint blocks (`spread_own`). Each block is a swap of I
    with a shifted copy, using the index permutation `swp` (shift the column by (i+1)M).

## 2. Pythagoras count: 727 → 700

| step | count |
|---|---|
| start of G7 | 727 |
| probability, homogeneity, renaming leaves | 709 |
| model flat, model add/pairing, pairing integrals | 702 |
| filtration sum, spreading | 700 |

## 3. Finding: the residue is a shared core, so leaf-by-leaf replacement is nearly exhausted

For each release theorem that our files still cite directly (235 entry points), we computed its closure outside the
base. The union is the 700. **410 of the 700 are reached from two or more entry points.** Only about 290 are private
to a single entry point, and almost all of those are 1–10 per entry point. The largest exclusive pieces are:

| entry point (leaf) | exclusive / total |
|---|---|
| `mulBoundInProof_63` (rootN, √N law) | 35 / 80 |
| `spanIdentity_40` (two-embedding leaf `EL`) | 23 / 40 |
| `unionEqAdd_3` (entropy-profile additivity) | 17 / 72 |
| `mEqMeasure_2` (Weyl uniqueness) | 15 / 19 |
| `valueEqZero_301` (genZero) | 12 / 31 |

This explains why replacing spreading (68) and filtration sum (30) dropped the count by only 2. Their subtrees are
shared with about 20 other leaves.

What the shared core is, by most-shared theorem:

* **Renaming-group vocabulary** (~20 theorems, reached from ~108 entry points): `Renaming.mul`, `IsRenaming.mul`,
  `restrictEqA`, and so on. These are the subgroup proofs of `mixedRenamingGroup`. They are a floor whenever a leaf
  speaks of renamings, so they will not leave.
* **Filtration calculus of partition paths** (~25 theorems, ~23 entry points): `DisjointUnusedSectionVarsTheory`
  (`AntiAntitoneLowAntiData.*`, `iocMemNhdsLE`, `valuationBound_49`), `ElimCondition.*` and `restrict`.
* By module (shared/exclusive): ProductSubmodules 34/3, BlockCopies 21/7, IocMemNhdsLEFinite 25/2, ElimInr 18/1,
  Restrict 16/1, EquivPerm 15/1, ArithmeticAction 15/0 (×2), IsUniformLocalComp 15/5. Only a few modules are
  mostly exclusive: ProjectionToBaseCongr 12/26, SubPower 11/18, WeightedProjectiveModel 6/16 and ExpAddCircle 0/14.

So the next real drop needs a module-sized move: own the partition-path filtration calculus as a unit (one
structure lemma for `IsFiltrationOn` with our own `restrict`/step-function API). Then every leaf that uses it can be
re-proved on that API, and the ~250 shared PartitionPaths theorems leave together. Proving leaves one at a time
from now on gives 0–3 each.

## 4. Open targets

T2 (own the abc proof) moves: 27 → 35 more leaves ours, and the step-7 Gaussian residue is now located as a shared
partition-path and renaming core, not Gaussian content. T1 and T3–T7 do not move.
