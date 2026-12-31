# Step 7, Gaussian groundwork round G1: what the "Gaussian" residue under Pythagoras really is

*30 Dec 2026. Lean: `own-abc/OwnAbc/S07G1/` (Const, Pair, Gauss, Orth, Digit, Weight; measurement in Measure,
Assemble, Assemble2). Audit output: `audit-output.txt` next to this memo. Standard as in STEP7.md: a theorem is ours
when it cites 0 release theorems and adds 0 beyond its statement vocabulary; leaves are Prop hypotheses, discharged
by the release (`*_imp`) only to measure; cost = closure outside the spectral base `measurableSetEqIoc` (5,059).*

**Open targets.** T2 (own the abc proof): rows move from imported to ours (17 release theorems re-proved, list below);
the count under the Pythagoras identity does **not** drop (913 → 912), for the reason in §3. T4 (which fields are
needed): Requirements sharpen slightly. Under the digit-orthogonality branch the Gaussian chain law is now read at one
place only, the leaf (CancelSteps) = `GaussianGeometry.valuationBound_40` (chain law at lifted paths); `F 0 = 0`
comes from the axiom `scale` and the opposite pair from the axiom `lift`. "Read" is not "needed", so T4 does not
move until CancelSteps is proved without the law. T1: none.

## 1. Plain math of what is now ours

The geometry gives, for each finitely supported partition path x, a vector F x in a CAT(0) cone with an exact
Gaussian law for pairs (the chain law), a box sum ⊞ with F(x + x') = F x ⊞ F x' on disjoint blocks (axiom `add`),
and a renaming action.

1. **Constant and independence layers** (Const, Pair). F 0 = 0 from scaling alone (F 0 = F(2·0) = 2·F 0).
   Ent of independent variables adds: rename one onto a block disjoint from the other, apply `add`, rename back.
2. **Gaussian kernel** (Gauss). From the chain law at (x, x) with p = q = √P, r = 0: F x is centred and
   radius² = entropy-profile pairing. On disjoint blocks the pairing is 0, and zero correlation makes the step ranks
   factor: rank(F x ≥ a ∧ F x' ≥ b) = rank(F x ≥ a)·rank(F x' ≥ b).
3. **Disjoint blocks ⇒ orthogonal** (Orth, 8 theorems). F x is polar to the renaming invariants: put countably many
   renamed copies of x on disjoint blocks; each new copy is orthogonal to the box sum of the earlier ones (2.), and a
   vector with mutually orthogonal copies has nonpositive pairing with every invariant (√N law of large numbers,
   leaf (Root)). The same for the centred step indicators 1{F x ≥ a} − rank. Then the averaging lemma (leaf (Avg):
   polar, fixed off I, orthogonal to the generators off I ⇒ orthogonal to their generated algebra) gives
   rank(S ∧ step) = rank S · rank step for generated S, and density extends it to every S integrable off I. So a
   polar vector fixed off I is orthogonal to everything integrable off I (`orth_off`), and independent ⇒ orthogonal
   (`indep_orth`).
4. **Distinct digits are orthogonal** (Digit): `indep_orth` applied to two digits of a uniform Z/p^j variable.
5. **Weighted digit filtrations are polar** (Weight). A weighted filtration is a renamed copy of the weighted
   projective model's F γ e₀. It is polar once every renaming invariant y satisfies the model's successor condition,
   and that holds once y is orthogonal to the model's generators F 1 d and H 1 φ. Each generator is an entropy
   filtration (or a box of one with the negative coordinate filtration), so it is polar by 3. and fixed off a finite
   block, hence orthogonal to every invariant by `orth_off`.

Release theorems re-proved: `valueEqZero_20`, `GaussianGeometry.normIdentity`, `matrixEqZero_14`, `stepIdentity_84`,
`matrixCondition_32`, `matrixEqZero_87`, `matrixIdentity_660`, `matrixConditionNatAbs`, `stepWord`, `matrixEqZero_36`,
`matrixEqZero_8`, `matrixEqZero_3`, `matrixEqZero_6` (invariant case), `matrixCondition`, `matrixCondition_11`,
`valuationBound_30`, `PrimeDigitModel.eqvRefl` (polar part), plus the digit-orthogonality and entropy-independence
leaves of round 5.

## 2. Measurements

| piece | release, outside base | ours + release leaves |
|---|---|---|
| digit orthogonality (`digitOrth`) | 635 | 608 |
| of which the chain law (`algebraMapMapRingHom`) | 177, through the kernel and the orthogonality chain | 177, through one leaf only (CancelSteps, 146 own) |
| Pythagoras identity, all round-5 leaves | 913 | 912 |

Budget of ours-with-leaves for digit orthogonality (608): averaging lemma (Ort/Avg) 155; renaming bookkeeping
(Ext 39, IndepRenaming 39, FixExt 16, Spread 6, FixOn 6, Clos 11, NatAbs 9, Root 4) 130; CancelSteps 146;
digit model (Transport 37, ConeAck 23, FixF 18, FixH 10, PairIndep 29) 117; rest ~60.

## 3. Why the count does not drop, and what that says

The "~690 Gaussian-model foundations" of round 5 were labelled by where they sit, not by what they use. Re-proving the
orthogonality chain leaves almost the whole count in place because the bulk was never Gaussian: it is the averaging
lemma (a generated-algebra density argument) and renaming-group bookkeeping (blocks, stabilisers, extension off a
block). The Gaussian law itself is used, under this branch, in one place: CancelSteps, the step-by-step cancellation
of pairings against the coordinate pair (coord filtration, negative coord filtration) for a vector fixed off I.

The other round-5 leaves (digit flats `digitFlat` 38 and `entropyFlat` 41, `digitOpposite` 89, digit measure
`digitMeasureLog` 118) independently pass through the release orthogonality chain and the chain law again, so they
keep the Pythagoras total at 912 until they are rerouted through `Orth` the same way.

## 4. Next

1. CancelSteps from the chain law at lifts, in the style of `centred_radius` (the one Gaussian computation left).
2. Reroute `entropyFlat` (`matrixConditionMembership`: mutually independent, centred, fixed ⇒ a flat) and
   `digitOpposite` through `Orth`; then the total should drop by the chain-law block (~177) plus `matrixEqZero_6`'s
   232.
3. The averaging lemma (Avg, 155) is the largest non-Gaussian piece; it is a density argument and should be ours by
   the same method as `ranks_mul_off`.
