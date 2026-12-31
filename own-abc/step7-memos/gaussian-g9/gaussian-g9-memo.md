# Step 7 Gaussian groundwork, round G9: the independence and range lemmas, ours as one unit

**Open targets.** T2 (own the abc proof) moves, in the *Proved* column: four more renaming facts under step 7's
Pythagoras identity are ours. T1 and T3–T7 do not move (this is ownership of existing proof text, not a new model or
a new bridge).

Lean: `own-abc/OwnAbc/S07G1/RangeOwn.lean`, `Assemble14.lean`, with edits to `Orth`, `FlatCopy`, `OppCopy`,
`Opp`, `Flats`, `FlatOwn`, `Digit`, `Assemble10–13` (PR 117). Counts are release theorems outside the spectral
base `measurableSetEqIoc` (5,059). The new theorems cite 0 release theorems; all but `partner_own` add 0 beyond
their statement's vocabulary (`partner_own` adds the 18-theorem renaming-group vocabulary, the known floor).

## 1. What is now ours

The copied release proofs of the flat construction (`FlatCopy`) and the opposite pair (`OppCopy`) called four
release lemmas directly. They are now leaves, read from the `OrthFacts` instance (or passed explicitly), and the
leaves are proved by us:

| leaf | release lemma | our proof |
|---|---|---|
| `IndepRenaming` | `Indep.rangeIdentity` | `PathOwn.indepRenaming_own` (G7) |
| `UniRange` | `IsUniformLocal.rangeIdentity` | `SplitOwn.rangeRep_of` (G6) with the G7 leaves |
| `Partner` | `isRatLeSqrt` | `SplitOwn.partner_of` (G6) with the G7 leaves |
| `PairDisj` | `MutuallyIndependent.pairwiseGtDisjoint` | new, `RangeOwn.pairDisj_own` |

**`PairDisj` (new).** Mutually independent local variables Z_α sit on pairwise disjoint blocks after one renaming.
1. Put every Z_α on one block U, and let L exceed every column index in U.
2. Make copies k_α that read Z_α off U shifted by L·e(α) columns (e an enumeration of the index type). The shifted
   blocks are pairwise disjoint (divide the column by L), and each copy has the law of Z_α (block law `cyl`).
3. Variables on pairwise disjoint blocks are mutually independent (`prod_law`, induction over the index set using
   `disjIndep_own`). So the tuple (k_α) has the same joint law as (Z_α): both are the product of the marginals.
4. Two tuples with the same law on a common finite block are carried one onto the other by a renaming of that
   block's cube (`transport`, G7). That renaming moves every Z_α onto its own disjoint block.

## 2. Pythagoras count: 613 → 590

| step | count |
|---|---|
| start of G9 | 613 |
| four facts routed through the copies as leaves (release leaves) | 608 |
| our leaves plugged in (`Assemble14.pyth_imported16`) | 590 |

## 3. What is left (frontier probe, `frontier-after-g9.txt`)

590 = 346 shared by two or more entry points + 244 exclusive. The shared part is mostly the renaming-group
vocabulary (19 theorems reached by ~100 entry points each, a floor) and the keyed-variable machinery. The exclusive
part by leaf: two-embedding leaf `el_imp` 37, averaging leaves (`rootN`, `genZero`, `sumBound`, `avgCopies`, …) ~55,
opposite-pair layer leaf `ol_imp` 21, Weyl uniqueness `unique_imp` 15, fixed-vector/transport leaves ~20.

## 4. Next

The averaging leaves as one unit (the √N bound and its supporting sums in `AvgOwn`), then the two-embedding leaf.
