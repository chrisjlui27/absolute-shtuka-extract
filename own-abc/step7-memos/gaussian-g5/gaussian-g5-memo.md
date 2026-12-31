# Step 7 Gaussian groundwork, round G5: the shared constructions

Lean: `own-abc/OwnAbc/S07G1/SubOwn.lean` (PR 117, branch `claude/project-thread-fjhcik`). Counts are release theorems
outside the spectral base `measurableSetEqIoc` (5,059), as in G1–G4.

## 1. Two-embedding existence (the `Embed` leaf, 286)

What it says: one finite system M₀ with two rank-preserving maps φ, ψ into the geometry such that every realisable
block family y has a common preimage x with φ x = y(block) and ψ x = q^{-1/2}·(y(copy 1) ⊞ … ⊞ y(copy q)).
This is the statement "one block and the normalised sum of q disjoint copies of it look the same to every rank
statistic", turned into two embeddings of one system.

How the release proves it, now split into four pieces:

| piece | what it is | size |
|---|---|---|
| abstract embedding theorem (`AbsEmbed`, release `existsSub_2`) | pairs on which all rank statistics agree come from two rank-preserving maps of one system | 2 (rest in base) |
| power law (`PowerPairs`, release `equivFinCardGt`) | rank statistics of a block family = those of its normalised copies | 79 |
| realisability (`RangeImage`, `SupportMove`) | realisable families come from block paths; a support-matching renaming moves block to copy | 85 + 57 |
| weight extension (release `existsSub_3`) | from the unit weight to all bounded weights, by density | ~110 (allGt 56+56, spanIdentity_40 33, xMembership_7 15) |

**Ours (audited: 0 release theorems cited, 0 beyond the statement's vocabulary):**
* `existsSub7_of`: the closure step. Take R = eventually-realisable pairs; check every rank statistic agrees on R using
  the power law and the renaming bookkeeping; apply the abstract embedding theorem.
* `powerPairs_of`: the power law for pairs. Rewrite each pair as one family of block paths and its copy construction
  (`BlockCopies.pow`), then apply the geometry's own `power` field. Leaves: `ZeroPow` 33, `ZeroOn` 22, `SumUpdate` 8,
  `UpdatePow` 78.

**Finding.** The power law is not a theorem of the release at all: it is the geometry's `power` axiom
(`GaussianGeometry.power`). The 79 is only the normalisation `UpdatePow` (78): one block's copies sum to
q^{-1/2}·(g₁·F x ⊞ … ⊞ g_q·F x). So the Gaussian content of the two-embedding existence is exactly one model axiom
("block copies normalised by 1/√q have the same joint rank statistics"), plus an abstract embedding theorem, plus
renaming bookkeeping. Nothing else in the 286 is Gaussian.

## 2. Box-sum opposite pair (`OppositeFrom`, 141 beyond the rest; 277 on its own)

Frontier (release theorems our copies still cite), peeled:

| piece | what it is | first reached |
|---|---|---|
| `existsIndRangeIdentity` | a uniform local variable has a block-renaming representation | 76 |
| `existsZModRange` | the digits of a uniform residue mod p^j split into independent groups (s and its complement) | 36 |
| `subringIffSubmoduleMatrix` | fixed vectors of one digit group transport through the split | 68 |
| `subringTop` | the top filtrations are fixed by the renaming | 25 |
| ~40 small lemmas | renaming, moves, filtrations | 72 |

All of it is the classical fact that a uniform residue mod p^j has i.i.d. uniform digits, written as renaming
representations. No Gaussian input, no model choice. Writing our own layer means a second instance-class copy of the
OppCopy chain with these four as fields: grinding, not understanding. Not done this round.

## 3. Pythagoras count

Unchanged at 735. The new ours layers sit beside the `Embed` leaf; its release discharge still reaches the same
theorems, so the count only moves once `Embed` is rebuilt from our layers and the weight-extension leaf.

## 4. Open targets

* T1 (explicit model): none. But it sharpens what a model must supply for this step: the `power` axiom (block-copy
  invariance of rank statistics) is the only Gaussian requirement in the two-embedding existence.
* T2 (own the abc proof): closure step and power-law step of the two-embedding existence now ours.
* T4 (which model fields are needed): `power` is now pinned as the field the two-embedding existence uses.
* T3, T5, T6, T7: none.
