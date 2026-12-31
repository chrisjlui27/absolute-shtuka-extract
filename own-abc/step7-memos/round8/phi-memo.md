# Step 7 round 8: an explicit parabolic weight Φ' (McShane formula) and the compatibility `subLeGen`

*Dec 30 2026. Lean: `own-abc/OwnAbc/S07R8Phi/` in /home/user/absolute-shtuka-extract (not committed).
Status: COMPLETE for this round. `Phi.lean` compiles (`lake env lean`, 0 errors, ~15 min with measurements), no sorry;
74 ours-theorems, each 0 release theorems beyond its statement's vocabulary (only `latEq_of` cites a release theorem,
`genLeMul`, which is in its vocabulary); axioms propext / Classical.choice / Quot.sound. Output: `S07R8Phi/audit-output.txt`.*

## Status table (closures w/o projections; vocab = repository theorems reached by the statement's constants)

| piece | before (round 7) | now | Lean (ours) | size |
|---|---|---|---|---|
| Φ itself | `(genLeMul s z).choose`, vocab 828 | **explicit** `phiLat` (McShane inf) / `phiCone`, vocab **479** | `phiLat`, `phiCone` | −349 from every Φ' statement |
| lattice Lipschitz | clause of `choose_spec` (829) | `phiLat_lip`, **no hypothesis** | `phiLat_lip`, `phiBdd_move` | 479 |
| generator values / spec | `choose_spec` (829) | from `GenCompat` | `phiBdd_of`, `phiLat_gen`, `phiLat_genCond` | 479 |
| Φ' = Φ | — | uniqueness from density | `genCond_le_of`, `genCond_unique_of`, `latEq_of`, `coneEq_of` | 828 (names Φ); 834 plugged |
| `subLeDist_5` / `_7` | 1,152 / 1,154; r7 1,134 / 1,132 | Φ' version, deepest release leaves | `subLeDist_5_of`, `subLeDist_7_of` (+ round-7 layers, copied) | `_of` 496 / 487; plugged 1,132 / 1,132 |
| `subLeDist_14` | 958 | Φ' | `subLeDist_14_of` | 489; plugged 959 |
| `matrixIdentity_709` | 869; r7 865 | Φ' | `matrixIdentity_709_of` | 495; plugged 866 |
| `isAdmissibleEqRange` | 886; r7 884 | unchanged (no Φ in statement) | `isAdmissibleEqRange_of` | 414; plugged 884 |
| `subLeGen` (665 own) | leaf 824 (r7 split 819) | **ours down to the jet layer** | `subLeGen_of`, `subLeGen_deep_of`, `lifts_of`, `pullAt_of`, `pullWeight_of`, `pullWeight_of_jets`, `famLip_of`, `famQLim_of`, `jetLip_of`, `pairLip_of`, `arith_lim_of`, `approx_lim_of`, `up_down_of`, `coords_up_of`, `coords_ne_of` | 824 → **800** (beyond the 479 vocab: 345 → **321**) |
| `SaturatedFamily.subLeMatrix` | inside | ours | `famLip_of` (262) | 661 → 649 |
| `SaturatedFamily.tendstoGtMatrix_3` (q-limit) | inside | ours | `famQLim_of` (268), `jetLip_of` (= `matrixDist`, 259) | 635 → 645 (see 3.3) |
| `exists_liftImpl` | inside | ours | `lifts_of` (311) | 705 → 695 |

## 0. Reading (done)

* Release: `submonoidEnd_2.isIntegralToSubring s z := (genLeMul s z).choose` (OnePointDrop.lean), `genLeMul` =
  `BiSupAddNonemptyIoiTheory.existsSubmonoidEndGenCondition` (GenCondition.lean) = McShane `subBound_37` applied to
  ρ(x,y) = |z|·√rd(x,y), generators gen_f(𝔟), values 𝔟.submonoidEndSupportMonomial f s z, compatibility `subLeGen`.
  The cone weight is `submonoidEnd.isIntegralToSubring s z ξ := L2Filtration.integratedDegree (lattice weight) ξ`.
* So the extension *is* McShane's inf-convolution: c(x) = inf_{(f,𝔟)} [ w_f(𝔟) + |z|·√rd(x, gen_f 𝔟) ].
* Plan: Φ' := that formula, literally (`phiLat`), Φ'_cone := integratedDegree of it (`phiCone`).

## 1. Plain math (numbered; Lean names in brackets; ours in `S07R8Phi/Phi.lean`)

Notation as round 7: L = `submonoidEnd_2 Λ M` (perfected subsheaves, modular valuation val = rank, valuation metric
rd), generators g_i = gen_f(𝔟) for i = (f, 𝔟), 𝔟 a finite-degree saturated family, values
w_i = 𝔟.submonoidEndSupportMonomial f s z = Φ^{sat}_𝔟(down_f s, p^f z)/p^f, ρ_z(x,y) = |z|·√rd(x,y).

**1.1 Definition** [ours `phiLat`, `phiCone`]. Φ'_s(z, x) := inf_i ( w_i + ρ_z(x, g_i) ) (real `sInf`, so 0 if
unbounded below or if there is no generator); Φ'_cone(z, ξ) := ∫ (Φ'_s(z, ξ_a) − [a ≤ 0]Φ'_s(z, ⊤)) da
(`L2Filtration.integratedDegree`, exactly as the release builds its cone weight from its lattice weight).
This is literally the function the release's `choose` picks (the McShane witness of `subBound_37`), but written out,
so no theorem is needed to state it.

**1.2 Lipschitz, with no hypothesis** [ours `phiLat_lip`, `phiBdd_move`]. Φ'(x) − Φ'(y) ≤ ρ_z(x,y) for all x, y.
Proof: by the triangle inequality for √rd (Birkhoff's valuation-metric triangle + √(a+b) ≤ √a+√b, round 7's
`rank_tri_of`, `sqrt_tri_of`), w_i + ρ(x,g_i) ≤ w_i + ρ(x,y) + ρ(y,g_i). If the terms at y are bounded below, so are
those at x (shift by ρ(x,y)), and taking inf over i gives the claim. If not, they are unbounded below at every point
and Φ' ≡ 0 ≥ … trivially (`Real.iInf_of_not_bddBelow`); same if the index set is empty (`Real.iInf_of_isEmpty`).
So **the second clause of `genLeMul` is free for Φ'**: the compatibility is not needed for it.

**1.3 Values on generators, from the compatibility** [ours `phiBdd_of`, `phiLat_gen`, `phiLat_genCond`].
Hypothesis `GenCompat s z` (= the statement of `subLeGen`): w_i − w_j ≤ ρ_z(g_i, g_j) for all i, j. Then the terms are
bounded below (by w_j − ρ(g_j, x)), Φ'(g_j) ≤ w_j + ρ(g_j,g_j) = w_j, and Φ'(g_j) ≥ w_j because every term
w_i + ρ(g_j, g_i) ≥ w_j. Hence Φ' satisfies `GenCondition_4 s z` — the full specification of `genLeMul`.
(Compatibility is also *necessary*: any function with both clauses forces it. So clause (i) cannot be had cheaper.)

**1.4 Uniqueness, Φ' = Φ** [ours `genCond_le_of`, `genCond_unique_of`, `latEq_of`, `coneEq_of`]. If c, c' both satisfy
`GenCondition_4 s z` and generators are dense in L (hypothesis `LatDense`, release `submonoidEnd_2.genBound_4`), then for
any generator g: c(x) − c'(x) = (c(x) − c(g)) + (c'(g) − c'(x)) ≤ 2|z|√rd(x,g) → 0. So Φ' = (genLeMul s z).choose
as functions on L for every (s, z), and hence Φ'_cone = `submonoidEnd.isIntegralToSubring` (`ConeEq`). Every release
statement about Φ transfers to Φ' by `rw` along this equation (pattern in `rescale_tr`, `truncCont_tr`, …).

**1.5 Round-7 statements for Φ'** [ours `phi_subLeDist_5`, `phi_subLeDist_7`, `phi_subLeDist_14`,
`phi_isAdmissibleEqRange`, `phi_matrixIdentity_709`; the `_of` layers are round 7's, copied with Φ replaced by Φ']:
every `_of` theorem is restated with `phiCone`/`phiLat`, with the same hypotheses (now about Φ'), and proved by the same
argument (0 beyond vocabulary). Where a round-7 hypothesis is about the weight, the release leaf is transferred along
1.4 (`*_tr`); where it is generic (the integral form `L2Filtration.stepIdentity_30`), it is used directly for Φ'.
`isAdmissibleEqRange`'s statement does not mention the weight at all.

## 2. The compatibility `subLeGen` (plain math; release proof in GenCondition.lean)

Statement: for generators at levels f, g, w_f(𝔞) − w_g(𝔟) ≤ |z|·√rd(gen_f 𝔞, gen_g 𝔟).

**2.1 Lift to a common level** [`exists_liftImpl`; ours `lifts_of`]. Induction on g − f, one Frobenius pullback
𝔟 ↦ F*𝔟 = `𝔟.pull Λ` per step:
 (a) F*𝔟 has finite degree [`SaturatedFamily.pullIdentity_2`, hypothesis `PullFin`];
 (b) gen_{f+1}(F*𝔟) = gen_f(𝔟) [`submonoidEnd_2.subfieldEqAlgebraMap` ← `CofiniteLatticeTheory.pullIdentity_14`; ours
     `pullAt_of`]: the fibre of F*𝔟 at a point p is the fibre of 𝔟 at (φ p₁, φ p₂) [`SaturatedFamily.pullIdentity_3`,
     hypothesis `PullFib`], homogeneous coordinates commute with Frobenius, hc(up₁ s) = φ(hc s) [`supportMonomialEq_2`;
     ours `coords_up_of`, Mathlib only], and up₁ ∘ down_{f+1} = down_f [`Frobenius.addIdentity_84`; ours `up_down_of`];
 (c) w_{f+1}(F*𝔟) = w_f(𝔟) [`pullIdentity_7`; ours `pullWeight_of`]: Φ_{F*𝔟}(s, p·z) = p·Φ_𝔟(up₁ s, z)
     [`SaturatedFamily.pullEqMul`, hypothesis `PullWeight`] and Q_{f+1} = p·Q_f.
**2.2 Same level** [round 7's `sameLevel_of`]: rd(gen_F 𝔞, gen_F 𝔟) = rk 𝔞 + rk 𝔟 − 2 rk(𝔞∧𝔟) [`genIdentity_7`,
`genIdentity_2`, hypothesis `GenLattice`], so the claim is the level-0 bound for p^F z at down_F s, divided by p^F.
**2.3 Level 0: the family weight is |z|·√(rank distance)-Lipschitz** [`SaturatedFamily.subLeMatrix`; ours `famLip_of`]:
 (a) Φ_𝔟(g, z) = lim_q m_q(𝔟, z)/q, m_q = ⟨Z_q z, 1_{S_q 𝔟}⟩ − ⟨Z_q 0, 1_{S_q 𝔟}⟩, with Z_q z the diagonal q-jet of z and
     S_q 𝔟 = `𝔟.supportMemIdeal g q` the q-jet module [`SaturatedFamily.tendstoGtMatrix_3`, hypothesis `FamQLim`];
 (b) one-step filtrations pair by the rank of the meet, ⟨1_S, 1_T⟩ = val(S ⊓ T) [`L2Filtration.matrixIdentity_29`,
     hypothesis `OneStepPair`], so |1_S|² = val S and d(1_S, 1_T)² = val S + val T − 2 val(S ⊓ T);
 (c) val S_q 𝔟 = q·rk 𝔟 and 𝔟 ↦ S_q 𝔟 is monotone [`constIdentityMulIdentityGt` (`mulIdentity_17`,
     `iSupMonoSubmoduleSystemLe_2`), hypothesis `JetRank`]; 𝔞∧𝔟 ≤ 𝔞, 𝔟 [`infLeLeftInfLeRightLe`, hypothesis `MeetLe`];
     so val(S_q 𝔞 ⊓ S_q 𝔟) ≥ q·rk(𝔞∧𝔟) and d(1_{S_q 𝔞}, 1_{S_q 𝔟}) ≤ √q·√(rk 𝔞 + rk 𝔟 − 2 rk(𝔞∧𝔟));
 (d) CAT(0) quadrilateral inequality [`matrixLeDist_3`, hypothesis `Quad`] for (Z_q z, Z_q 0; 1_{S_q 𝔞}, 1_{S_q 𝔟}),
     d(Z_q z, Z_q 0) = √q·|z| [`distIdentity_40`, `Scale`]: m_q(𝔞) − m_q(𝔟) ≤ q·|z|·√(…); divide by q, q → ∞.
 Classical source: this is the same Reshetnyak quadrilateral / q-jet asymptotics argument as round 7's level-0 mixed
 bound (1.2 there), applied to one-step filtrations; the Lipschitz extension is McShane (1934).
**2.4 Whole** [ours `subLeGen_of` = `genCompat_of` ∘ (`lifts_of`, `sameLevel_of` ∘ `satFamLip_of` ∘ `famLip_of`)].

**What is under the leaves (reading, not Lean).**
* `tendstoGtMatrix_3` (existence of the q-limit, = the *definition* `SaturatedFamily.isIntegralToSubring := limUnder`
  being a genuine limit): for data with steps in [−R, R] the jet sequence is eventually arithmetic,
  m_{q+1} = m_q + ∫_{R−1}^{R}(…) for q ≥ 2R [`matrixIdentity_699` ← `addIdentity_177/150/246`: the jet module of a
  saturated family stabilises — adding one jet order adds exactly one copy of rk 𝔟 in the top range and shifts the
  bottom range], so m_q/q converges [`tendstoGtMatrix_19`]; general z by truncation, with
  |m_q(z)/q − m_q(z')/q| ≤ √rk·d(z,z') [`matrixDist`] and a Cauchy argument [`existsTendstoAtTop_2`].
* `JetRank` (val S_q 𝔟 = q·rk 𝔟) is the chart computation `ComapEqTruncTheory.mulIdentity_17` (`elimIdentity_2`,
  `mulIdentity_670`, `chartIdentity_4`): in the affine chart, q-jets of a saturated family of rank r are a free
  module of rank q·r.
* `PullWeight` (`pullEqMul`) is (a) for F*𝔟 at q = p·m: the jets of the pullback at order pm are the p-fold
  interleaving of the jets of 𝔟 at order m [`pullEqMatrix` ← `pullEqStep`, a change of variables a ↦ a/p in the
  step integral], plus uniqueness of limits.

## 3. Measurements (closures w/o projections; `#r8_rows` = closure; statement vocabulary; beyond vocabulary)

**3.1 The floor.** Vocabulary anchors (`voc_*`, `rfl` statements): lattice L with rd 317; generators 68; weights
w_f(𝔟) 258; cone 405; **Φ' (lattice or cone) 479**; **release Φ (lattice or cone) 828**. So 349 of the 828
(= `existsSubmonoidEndGenCondition`'s 348 beyond its own vocabulary, + `genLeMul`) leave every statement about Φ'.
The remaining 479 is the vocabulary of the objects themselves (the CompleteRankLattice instance on perfected
subsheaves, the L² cone, the saturated-family weight `limUnder`): no further drop is possible without redefining those.

| statement | release (vocab) | Φ' statement, `_of` (= vocab) | Φ' with release leaves (vocab / beyond) |
|---|---|---|---|
| lattice Lipschitz `submonoidEnd_2.subLeMatrix` | 829 (828) | `phiLat_lip` **479**, no hypothesis | — (free) |
| generator values `genIdentity_4` | 829 (828) | `phiLat_gen` 479 (hyp. `GenCompat`) | via `compat_own` 808 |
| spec `existsSubmonoidEndGenCondition` | 827 (479; 348 beyond) | `phiLat_genCond` 479 | — |
| `subLeDist_5` | 1,152 (828) | `subLeDist_5_of` 496 | `phi_subLeDist_5` 1,132 (479 / 653) |
| `submonoidEnd.subLeDist_7` | 1,154 (828) | `subLeDist_7_of` 487 | `phi_subLeDist_7` 1,132 (479 / 653) |
| `subLeDist_14` | 958 (836) | `subLeDist_14_of` 489 | `phi_subLeDist_14` 959 (487 / 472) |
| `isAdmissibleEqRange` (no Φ in statement) | 886 (414) | `isAdmissibleEqRange_of` 414 | 884 (414 / 470) |
| `matrixIdentity_709` | 869 (842) | `matrixIdentity_709_of` 495 | `phi_matrixIdentity_709` 866 (495 / 371) |
| transfer Φ' = Φ (`latEq_of`) | — | 828 (its statement names Φ) | `latEq_own` 834 |
| direct transfer `phi_subLeDist_5_tr` / `_7_tr` | — | — | 1,152 / 1,154 |

**Answer to (1): the floor disappears from the statements (828 → 479, −349), but not from the closures with release
leaves (1,152 → 1,132, the same as round 7's rewiring).** Reason: every Φ consumer needs clause (i), the values on
generators (`Rescale` = `constSubmonoidEndEq`, the sandwich, the integral …), and for Φ' clause (i) *is* the
compatibility (1.3: necessary and sufficient). So the 348 are no longer hidden in the vocabulary: they sit in one
explicit, named hypothesis `GenCompat` (= `subLeGen`) plus density `LatDense` (`genBound_4`, 6 outside the Φ'
vocabulary), and every theorem about Φ' that does not need generator values (e.g. `phiLat_lip`) is now 479 instead of
828. Outside ∪(`compat_own`, `latDense_imported`): `phi_subLeDist_5` 318 (release `subLeDist_5` 338),
`phi_subLeDist_7` 318 (release 340), `phi_subLeDist_14` 145, `phi_matrixIdentity_709` 52.

**3.2 The compatibility.** `subLeGen` 824 (479 vocab, 345 beyond) → round-7 split `subLeGen_r7` 819 → ours
`subLeGen_own` 808 (329 beyond). Leaves of `subLeGen_own` (closure; outside the 479 vocabulary; own outside vocabulary
and the other leaves): `SaturatedFamily.tendstoGtMatrix_3` 635 / 299 / 0, `SaturatedFamily.pullEqMul` 683 / 317 / 17,
`constIdentityMulIdentityGt` 215 / 54 / 7, `matrixLeDist_3` 18 / 18 / 0, `L2Filtration.matrixIdentity_29` 193 / 15,
`distIdentity_40` 270 / 13, `pullIdentity_2` 178 / 0, `pullIdentity_3` 175 / 0, `genIdentity_7` 318 / 1,
`genIdentity_2` 313 / 1, `infLe…` 72 / 1, `matrixNeZero_4` 2 / 2. **So the 329 is the q-jet limit `tendstoGtMatrix_3`
(299) + the jet rank (54, overlapping) + pull-jets (17)**; lifting and same level are bookkeeping (0–1 each).
`SaturatedFamily.subLeMatrix` 661 → `famLip_own` 656; `exists_liftImpl` 705 → `lifts_own` 695.
Under `tendstoGtMatrix_3` (direct citations; own): `matrixDist` 568 (167), `tendstoGtMatrix_19` 441 (50),
`tendstoGtDist_2` 167 (15). Under `pullEqMul`: `tendstoGtMatrix_3` (224 own), `pullEqMatrix` 458 (46).
Under `constIdentityMulIdentityGt`: `constIdentity` 210 (21), `mulIdentity_17` 187.

**3.3 One layer deeper** (`famQLim_of`, `pullWeight_of_jets`, `subLeGen_deep_of`). Plugged: `subLeGen_deep` **800**
(321 beyond the 479 vocabulary), `famLip_deep` 649 (release `subLeMatrix` 661), `famQLim_deep` 645 (release
`tendstoGtMatrix_3` 635: +10, because our route goes through the full `JetRank`/`OneStepPair` leaves where the release
used `mulIdentity_17` and `powIdentity_5` directly — the size is unchanged, the leaves are now named and small).
`phi_subLeDist_7_deep` 1,132. Leaves of `subLeGen_deep` (closure; outside the 479 vocabulary; own outside vocabulary and
the other leaves): **`SaturatedFamily.matrixIdentity_699` 440 / 112 / 27** (jet stabilisation), **`constIdentityMulIdentityGt`
215 / 54 / 7** (jet rank, ← `ComapEqTruncTheory.mulIdentity_17` 186 own), **`SaturatedFamily.pullEqMatrix` 458 / 101**
(pull-jets, ← `pullEqStep` 160 own; overlaps `matrixIdentity_699`), `tendstoGtDist_2` 167 / 25 / 15 (truncations converge),
`matrixLeDist_3` 18 / 18 / 17 (CAT(0) quadrilateral), `distIdentity_40` 270 / 13 / 8, `matrixIdentity_29` 193 / 15,
`lowIteEqLeft` 40 / 11, `genIdentity_7/2`, `infLe…`, `matrixNeZero_4`, `pullIdentity_2/3` ≤ 2 each.
Under `matrixIdentity_699` (direct citations, own part outside the others): `integrableEqStep_2` 6, `stepEqMul` 4,
`stepIdentity_72/78`, `integrableGtStep_11` 1 each — its 112 outside the vocabulary are *shared* among these (the
stabilisation lemmas `addIdentity_177/150/246` of the jet module below `stepIdentity_78/72`, `stepEqMul`), not owned by one.

## 4. Corrections to round 7

* Round 7 said "define Φ by the explicit McShane formula … this removes the ~828 floor from every Φ statement". Half
  right: it removes 349 from every Φ' *statement* (828 → 479), and the Lipschitz clause becomes free, but the closures with
  release leaves do not move (1,132), because clause (i) of the specification is *equivalent* to the compatibility
  `subLeGen`, and every consumer uses clause (i). The floor is now an explicit hypothesis, not a hidden `choose`.
* The 479 that remains is not Φ: it is the vocabulary of the lattice of perfected subsheaves (317, the
  `CompleteRankLattice` instance proofs), the saturated-family weight (258) and the cone (405).
* `subLeGen`'s content is not "the Lipschitz extension" nor "lifting": lifting and same level are ≤ 2 theorems each
  outside vocabulary; the content is the **q-jet asymptotics of a saturated family** (`matrixIdentity_699`, jet rank
  `mulIdentity_17`, pull-jets `pullEqStep`).

## 5. Ranked residue (what still resists, smallest sub-lemmas)

1. **Jet stabilisation** `SaturatedFamily.matrixIdentity_699` (112 outside the Φ' vocabulary, 27 own): for data with steps
   in [−R, R] and q ≥ 2R, adding one jet order adds a fixed amount (the jet module of a saturated family is "periodic"
   from order 2R: `addIdentity_177`, `addIdentity_150`, `addIdentity_246`). Classical reading (ours, not checked against the Lean): Hilbert-polynomial linearity of
   h⁰ of a saturated subsheaf in high degree (Castelnuovo–Mumford regularity of a sub-bundle of O^n on P¹). Next layer:
   write `matrixIdentity_699_of` from those three as hypotheses (pure integral bookkeeping: `integralIdentity_26`).
2. **Jet rank** `ComapEqTruncTheory.mulIdentity_17` (186 own, 47 outside the vocabulary): rk S_q 𝔟 = q·rk 𝔟, the chart
   computation (`elimIdentity_2`, `mulIdentity_670`, `chartIdentity_4`). Classical: the q-jets of a rank-r sub-bundle at a
   point form a free rank-qr module (local triviality).
3. **Pull-jets** `SaturatedFamily.pullEqStep` (160 own): the jets of F*𝔟 at order pm are the p-fold interleaving of the
   jets of 𝔟 at order m (Frobenius on binary forms in x^p, y^p). Bookkeeping + a change of variables.
4. Density of generators `genBound_4` (6 outside vocabulary) — needed only for the transfer Φ' = Φ, i.e. only to reuse
   release leaves; a fully-ours chain would not need it.
5. To move the 479: the `CompleteRankLattice` instance on `submonoidEnd_2` (`CofiniteLatticeTheory`: `existsIsLUB`,
   `addIdentity_152`, …) is in every statement's vocabulary; only a new definition of the lattice would remove it.

## 6. Files

`own-abc/OwnAbc/S07R8Phi/Phi.lean` (1,905 lines: macros copied from `S07R7Lip/Lip.lean` as `#r8_*` + cached `#r8_rows`,
`#r8_out`; Φ' and uniqueness; round-7 layers copied for Φ'; part 2 layers; imported versions; audit; sizes) and
`audit-output.txt`. Scratch pieces in /tmp/r8-phi/. Not committed.
