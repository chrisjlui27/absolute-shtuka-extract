# Step 7 Gaussian groundwork, round G8: the partition-path filtration toolkit, ours as one unit

Lean: `own-abc/OwnAbc/S07G1/{FiltOwn,ProfOwn,EntOwn,AddOwn,Assemble13}.lean` (PR 117). Counts are release theorems
outside the spectral base `measurableSetEqIoc` (5,059). Every theorem below audits 0 release theorems cited and
0 beyond its statement's vocabulary.

## 1. What is now ours

**Filtration calculus (`FiltOwn`, low in the import chain, swapped into every copied release proof).**
* The basic toolkit:
  * coordinate and outside partitions;
  * moving a filtration along a sample-space permutation (the move keeps sup, by an order-isomorphism argument);
  * enlarging the support of a filtration.
* Renamings: a renaming of K fixes the coordinate and outside partitions of every J ⊇ K. So finitely supported
  filtrations stay finitely supported after renaming.
* The step paths `F Y`, `zero` and `negativeStep Y I`, the identities `move_F`, `x + 0 = x` and commutativity.
* Sums: the sum of filtrations on disjoint blocks (by a splice on X_I × X_I′ × X_rest), and finite disjoint sums.

**Entropy profiles (`ProfOwn`, `EntOwn`, `AddOwn`).**
* *Profile of a filtration.* For a filtration x on I, t ↦ H_I(x.restrict I t) is antitone, left-constant, equal to
  E = H_I(coord I) far left and 0 far right. Its quantile is bounded and antitone, so profile pairings are honest
  integrals.
* *Cauchy–Schwarz.* It is the discriminant of ∫(c·q − q′)².
* *Coordinate and negative step paths.* Their quantiles are 1 and −1, which gives the lift-path leaf.
* *One-step path.* The self-pairing of `F Y` is H_I(Y), and the partition entropy of `ker Z` on a support of Z is
  Shannon's Σ −P log P (by regrouping cube points by fibre and applying the block law `cyl`).
* *Additivity over disjoint blocks.* Two steps:
  * Entropy adds for relations supported on each block. The cube of I ∪ I′ is the product of the two cubes, so
    classes split, densities multiply and −log adds. The restriction of `x.add x′` is the meet of the two
    restrictions, by a splice at t ≤ 0.
  * Self-pairings add when profiles add. Push Lebesgue measure on (0, E] forward by the quantile. The resulting law
    gives [a, b) the mass e(a) − e(b), so the laws add, and ∫ q² is the law's second moment. This replaces the
    release's Stieltjes-measure argument.

## 2. Pythagoras count: 700 → 613

| step | count |
|---|---|
| start of G8 | 700 |
| toolkit swapped into copies | 698 |
| profile Cauchy–Schwarz, lift path | 678 |
| one-step profile, kernel entropy | 659 |
| profile additivity | 613 |

The partition-path modules' share of the residue fell from 309 to 222. The rest is not filtration calculus. It is:
* renaming-group vocabulary (~19 per leaf, a floor);
* the keyed-variable machinery `FamElimInrDepNilData`;
* independence and range lemmas (`Indep.rangeIdentity`, `pairwiseGtDisjoint`, `IsUniformLocal.rangeIdentity`),
  reached from copied flat/opposite proofs;
* the two-embedding leaf `EL` (`allGt_2`, `coordGt`).

## 3. Next

The largest remaining blocks are the independence/range lemmas behind the copied flat and opposite proofs (~75–84
each, mostly shared) and the fixed-vector leaves `fixF`/`fixH`/`polarH` (~55–75 each). These can be done as a
second unit: own `Indep.rangeIdentity` and `IsUniformLocal.rangeIdentity` once and re-route those copies.

## 4. Open targets

T2 (own the abc proof) moves: the partition-path filtration and entropy-profile calculus under step 7's
Pythagoras identity is now ours. T1 and T3–T7 do not move.
