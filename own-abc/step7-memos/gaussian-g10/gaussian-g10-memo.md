# Gaussian groundwork G10: the averaging leaves (√N bound, disjoint copies, renamings off a block)

Dec 31. Files `own-abc/OwnAbc/S07G1/RootOwn.lean`, `CopyOwn.lean`, `Assemble15.lean` (branch claude/project-thread-fjhcik, PR 117).

## Result

Pythagoras identity (`pyth_imported17`): **590 → 547** release theorems outside the spectral base.

| leaf | release | before | now (ours) | what is left |
|---|---|---|---|---|
| RootN (√N bound) | `mulBoundInProof_63` | 87 | 26 | two release instances: renamings act isometrically on the Gaussian model, and commute with scaling |
| AvgCopies (disjoint copies) | `actEqS` + `integralEqSum` | 57 | 23 | renaming-group vocabulary only |
| MoveDisj (renamings off a block fix its filtrations) | `moveIdentity_13` | 41 | 23 | two axioms of the geometry `W` (action on `F x`), vocabulary |

All proofs: 0 release theorems cited directly, 0 beyond the statement's vocabulary (`rootN_of`, `star_le`, `avgCopies_of`), except `moveDisj_own`, which cites exactly the two geometry axioms `W.arithmeticActionLeftMulMatrix`, `W.moveIdentity`.

## The mathematics (RootN)

The release proves the √N bound through a projection onto the closure of a directed union (`projIdentity_10`). Ours:

1. **Cone geometry.** In a complete CAT(0) cone, `|a ⊞ b|² ≤ |a|² + |b|² + 2⟨a,b⟩` (CN inequality at 0). Renamings act by isometries fixing 0 and commuting with scaling, so they preserve `⊞`, radius and pairing.
2. **Fixed-vector cones.** `K(J) = {y : every renaming off a block disjoint from J fixes y}` is closed, convex, nonempty, contains 0 and is closed under `⊞`; `K` is monotone in `J`.
3. **Limit projection.** Exhaust the complement of a block `A` by finite blocks `E_k`. The projections `p_k` of `y` onto `K(E_k)` form a Cauchy sequence (Pythagoras on nested closed convex sets: `a_l + d(p_l,p_k)² ≤ a_k`, `a_k` decreasing and bounded), with limit `q` satisfying Pythagoras against every point of every `K(E_k)`.
4. **Invariance by swapping.** For any renaming `g` (on `I'`), swap `E_k` with its shift past everything in sight. The swapped projection `u_k` has the same distance to `y` (y is fixed off `A`), is fixed by `g` (conjugating `g` by the swap), and lies in a later `K(E_m)`; so `d(q,u_k)² ≤ d(y,p_k)² − d(y,q)² → 0`, `u_k → q`, and `g q = q`.
5. **Polar vectors pair ≤ 0 off their block** (`star_le`). If `y` is polar to invariants and fixed off `A`, then `q` is invariant, so `⟨y,q⟩ ≤ 0`; Pythagoras with `u = 0` forces `q = 0`; Pythagoras with any `u ∈ K(L)`, `L` disjoint from `A`, gives `⟨y,u⟩ ≤ 0`.
6. **√N.** Copies `z_i = σ_i x` on pairwise disjoint blocks are polar and fixed off `J_i`; the partial sums lie in `K(J_0 ∪ … ∪ J_{n-1})`; `|S_{n+1}|² ≤ |S_n|² + |x|² + 2⟨z_n,S_n⟩ ≤ |S_n|² + |x|²`.

AvgCopies: the release's row-permutation normal form (`equivPerm_7`) of our block swap (`rowτ`), one fresh copy by shifting past every index in sight, infinitely many by iteration, and the generated-subspace induction. MoveDisj: a renaming off the block preserves both the coordinate partition (positive times) and the outside partition (negative times) of the block, so it fixes every filtration on the block; the inverse of a renaming is a renaming (`ren_symm`).

## Picture

The drop (43) is smaller than the leaves' own sizes (87+57+41) because the renaming vocabulary (~23) is shared by every leaf that mentions `mixedRenamingGroup`. Remaining averaging leaves (ActInv 22, SumBound 25, StepBound 21, GenZero 31) are rank-lattice facts of the finite-mass submodule system (modular law, rank of map + kernel, `stepSub` as an L² pairing); they share that theory, so owning one moves little until the rank calculus is owned as a unit.

## Open targets

Moves **T2 (own the abc proof)** only: step 7's Gaussian groundwork shrinks 590 → 547. Moves none of T1 (explicit model), T3–T7. The √N bound is the one place in the groundwork where polarity (the Gaussian "orthogonality") is used; it is now a theorem of CAT(0) geometry plus renaming symmetry, with no Gaussian law. That is consistent with T1's framing (the Gaussian layer is not produced by this machinery; it is assumed through polarity) and gives T1 nothing new.

## G11 addendum (same day): the `stepSub` rank calculus as one unit

File `SubCopy.lean`, `Assemble16.lean`. The release's `SubPower` calculus (28 theorems: one-copy rescaling, superadditivity of `stepSub` under `⊞`, the modular inequality, map/comap inequalities, the generated-lattice induction) transcribed and owned, with the release definitions `stepSub`/`stepSub_3` kept as vocabulary and unfolded only through our `rfl` lemmas. Leaves SumBound 25 → 10, StepBound 21 → 10, GenZero 31 → 11 (the rest are release rank axioms/lemmas of the finite-mass submodule system: `relEqCard`, `relGt_*`, `rank_sup_add_rank_inf`).

Pythagoras **547 → 529**. Moves T2 only.

## G11b, G11c (same day): weight extension and digit-measure uniqueness

* `SpanCopy.lean` (+ `Assemble17`): the weight extension by disjoint blocks (release `spanIdentity_40`, leaf `span40` of the two-embedding construction, and `subgroupEquivEqApp`), transcribed with its block machinery (`OrderDualCondition`, `MeasureFin`, `ToFunInvFun`: the block homomorphism of `GL`, block models orthogonal across blocks, box sums of compatible models, a spectral representation from a weight family). Leaf 40 → 16. Pythagoras **529 → 509**.
* `WeylCopy.lean` (+ `Assemble18`): uniqueness of the digit measure (release `mEqMeasure_2`): push to the circle `ℝ/(log p)ℤ`, the map becomes rotation by `log √2`, irrational for `p ≥ 3`; dense rotations force Haar. Leaf 19 → 4. Pythagoras **509 → 495**.

Running total this round: **590 → 495**. Moves T2 only.

## G12 (same day): centred step indicators, orthogonal cones as a product

* `NatCopy.lean` (+ `Assemble19`): the calculus of `ν(U) = 1_U − rank U` (leaf `NatAbs`), over our `SubCopy` rank calculus. Leaf 51 → 35. Pythagoras **495 → 479**.
* `BoxCopy.lean`, plugged into `FlatCopy`: orthogonal cones add like a product (release `distIdentity_39`: `d(x⊞y, x'⊞y')² = d(x,x')² + d(y,y')²`, via the CN bound one way and the midpoint parallelogram lemma the other). Pythagoras **479 → 469**.

Running total this round: **590 → 469**. Remaining frontier pieces are ≤ 10 each, and about 315 of the 469 are shared vocabulary (renaming group, submodule-system rank axioms, model definitions). Moves T2 only.
