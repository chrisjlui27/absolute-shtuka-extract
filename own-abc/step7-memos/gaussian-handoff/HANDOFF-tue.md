# Handoff: step 7 Gaussian groundwork (thread "Own step 7's Gaussian groundwork"), for Tuesday

Paused Dec 31 at a clean point (Lui: pause for the week). Everything below is on `main` (PR 117 merged Dec 31).

## Where it stands

* **Measure.** Pythagoras identity of step 7 (`OwnAbc.S07G1.Assemble19.pyth_imported21`): **469** release theorems
  outside the spectral base `measurableSetEqIoc` (round 5 start: 913; this week's round: 590 → 469).
* **Ours** (0 release theorems cited, 0 beyond statement vocabulary, or transcribed and owned as a unit): the whole
  orthogonality chain, chain law, opposite pair, digit measure = log measure, averaging lemma incl. the √N bound
  (pure CAT(0) + renaming symmetry: polar vectors pair ≤ 0 off their block), partition-path toolkit, disjoint
  copies, renamings fixing filtrations off a block, `stepSub` rank calculus, weight extension by disjoint blocks,
  Weyl uniqueness, centred step indicators, orthogonal cones as a product.
* **Not Gaussian.** None of the residue is Gaussian-specific. The only Gaussian input is polarity, used once (√N).

## What is open (the 469)

* ~315 are **shared vocabulary**: the `mixedRenamingGroup` vocabulary (~23, hit by every renaming leaf),
  finite-mass submodule-system rank axioms (`relEqCard`, `relGt_*`), and definitions of the weighted projective model.
  No single unit removes them; they go only if the definitions themselves are owned (a refactor).
* Remaining single pieces, each ≤ 10 exclusive: `conj'` (same-law local variables are conjugate by a renaming; 10),
  `coneAckMembershipNe` (8), `indepZMod` and the opposite-pair digit lemmas (~6 + small), `indicatorBaseIdentity` (6).

## Next step (if resumed)

1. `conj'`: both variables depend on a common finite block; equal laws on the uniform cube give equal fibre sizes;
   a fibrewise bijection (`Equiv.ofFiberEquiv`, as in `HomogOwn`) plus `HomogOwn.ren K σ` gives the renaming.
2. Then decide (Lui): stop grinding at ~450, or own the vocabulary definitions (renaming group, rank axioms) as a
   refactor, which is the only way the ~315 shared part moves.

## How to work

* Files `own-abc/OwnAbc/S07G1/`; newest assembly `Assemble19.lean`; audit `#g1_direct`, `#g1_proof`, `#g1_table`
  (`Cmds.lean`). Each file ~2–5 min; editing `FlatCopy`/`Orth` rebuilds the chain (~45 min).
* Fast transcription (G11): copy a release module body, suffix names with `C`, and unfold release definitions only
  through our own `rfl` lemmas (else `X.eq_1` counts as release). `norm_num`/`linarith` on terms containing
  `geodesicPoint a b (1/2)` creates `congr_simp`: `generalize` first.
* Memos: `own-abc/step7-memos/gaussian-g1/` … `gaussian-g10/` (G10–G12 addenda); ledger `own-abc/STEP7.md`.

## Open targets

Moves **T2** only (Gaussian residue 913 → 469). T1 (explicit model), T3–T7: nothing.
