# Step 7 Gaussian groundwork, round G6: the opposite pair and the two-embedding existence, rebuilt

Lean: `own-abc/OwnAbc/S07G1/{SplitOwn,OppOwn,EmbOwn,Assemble8}.lean` (PR 117). Counts are release theorems outside
the spectral base `measurableSetEqIoc` (5,059).

## 1. What is now ours (each audits 0 release theorems cited, 0 beyond the statement's vocabulary)

* **Digit splitting** (`SplitOwn`): a uniform independent partner (`partner_of`, release `isRatLeSqrt`). Every uniform
  local variable is a renamed coordinate block (`indRange_of`, `rangeRep_of`). A uniform pair splits its block into
  two disjoint renamed sub-blocks (`splitPair_of`, release `fEqCoeff`). The digits of a uniform residue mod p^j
  split that way (`zModSplit_of`). The top filtrations are fixed off their block (`subringTop_of`). Fixed vectors of
  one half of a split are integrable for the other half (`crossInt_of`, `halfInt_of`).
* **Box-sum opposite pair** (`OppOwn.oppositeFrom_of`): the whole release argument (`matrixSpanRange`) is re-derived.
  That covers the density step against coordinate pairs, the digit pair (low digits against the rest), box sums of
  mutually cancelling opposite pairs, and digit filtrations fixed by their stabilisers.
* **Two-embedding existence** (`EmbOwn.embed_of`): `existsSub_3` is re-derived (weight extension from realisable
  families to all bounded weights), along with the charts and `existsSubalgebraAlgebraicIndependent`, and the radius
  identity is read off. It sits on the G5 closure and power-law steps.

The remaining release citations are explicit leaves. `OL`/`EL` are classes whose fields are the cited release
lemmas with their types copied verbatim (`type_of%`); `SL`/`SubL` are the named leaves of `SplitOwn`/`SubOwn`.

## 2. Pythagoras count: 735 → 727, still free of the chain law

The count barely moves, and this changes the picture. Rebuilding wiring does not remove release theorems, because
the leaves are still discharged by the release and reach the same subtrees. Peel of the 727:

| leaf bundle | first reached |
|---|---|
| `EL` (two-embedding: realisability of digit functionals, weight extension, charts) | 247 |
| `SubL` (abstract embedding, renaming bookkeeping, box-sum normalisation) | 39 |
| `SL` (fresh coordinates, homogeneity, fixed-vector integrability, transport) | 79 |
| `OL` (CAT(0) box algebra, partition paths, digit independence) | 51 |
| other G1–G4 leaves (model flat, root N, lifts, …) | 311 |

Two observations:
* About 20 theorems recur in almost every renaming leaf: the subgroup proofs inside the definition of
  `mixedRenamingGroup`. These are vocabulary and cannot be removed by any proof of ours.
* The leaves with real content are finite combinatorics or approximation, not Gaussian content:
  * **homogeneity**: two local variables with the same law differ by a permutation of a finite cube (43/88);
  * **fresh coordinates** (45);
  * **integrability of fixed vectors**: invariance under renamings off a block implies approximation by steps on
    the block (79);
  * **transport of integrability** (66);
  * **realisability and weight extension** inside `EL` (allGt 56 + 56, spanIdentity_40 33, xMembership_7 15).

So the count now falls only when these leaves are proved from scratch. Further layering will not move it.

## 3. Open targets

* T1 (explicit model): none.
* T2 (own the abc proof): the opposite pair and the two-embedding existence are ours down to named leaves. The
  remaining residue is classified: vocabulary, finite combinatorics, or approximation.
* T4 (model fields needed): unchanged from G5. `power` is the only model field the two-embedding existence reads.
  The opposite pair reads none beyond `OppFacts`/`OrthFacts`.
* T3, T5, T6, T7: none.
