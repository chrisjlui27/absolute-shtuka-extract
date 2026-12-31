# Step 7 round 14: the level-0 saturated-filtration facts under the parabolic Lipschitz calculus

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R14Level0/` in /home/user/absolute-shtuka-extract (not committed):
`Measure.lean` (release-only measurements, `measure-output.txt`), `Level0.lean` (7.1k lines: round 13's `Final.lean` and
round 8's Φ' consumer layers copied in, then the round-14 part, audit, sizes; output `audit-output.txt`).
Status: COMPLETE for this round (`Level0.lean` compiles with `lake env lean`, 0 errors, no sorry, 14 min incl. audit). Every round-14 layer: 0 beyond vocabulary (2 show one `.eq_1` unfolding lemma, which the
audit convention counts as definition), 0 release theorems cited under the strict `#r14_direct2`; axioms propext,
Classical.choice, Quot.sound.*

Scope (round 7 residue item 2): `SaturatedFiltration.addBound_8`, `SaturatedFiltration.constSubmonoidEndEq`,
`SaturatedFiltration.subLeDist`, `SaturatedFiltration.matrixBound_3`, `SaturatedFiltration.tendstoGtAtTop_33`.
Not written here (other agent): density `existsIsAlgebraicEval`, `distLeAdd_34`, `distLeAdd_24` (overlap measured, §5).

## 0. Status table (closures without projections; "outside" = outside cell evaluation ∪ saturated families, 1,113)

`_r14` = our layers with release leaves; `_r14d` = our layers with round 13's family leaves (its family jet limit
`famQLim13_of` and its `Quad`/`Scale`/`OneStepPair`/`JetRank`, all with round 13's release leaves).

| piece | release: closure / beyond vocab. / outside | now (`_r14d`): closure / beyond / outside | Lean (ours) |
|---|---|---|---|
| `tendstoGtAtTop_33` | 665 / 272 / 77 | **434 / 41 / 22** (`_r14`: 665) | `qLim_of` ← `filtLim_of` ← `filtLayer_of`; Mathlib-only `stepInt14_of`, `iteSub14_ae` |
| `SaturatedFiltration.subLeDist` | 743 / 460 / 108 | **512 / 229 / 49** (`_r14`: 737) | `satLeftG_of`, `satLeft_of` |
| `addBound_8` | 806 / 362 / 139 | **742 / 298 / 88** (`_r14`: 800) | `satSuperG_of`, `satSuper_of`, `jetGeneric_of` |
| `SaturatedFiltration.matrixBound_3` | 690 / 407 / 97 | **473 / 190 / 43** (`_r14`: 680) | `satUpperG_of`, `satUpper_of`, `famUpper_of`, `constW_of` |
| `constSubmonoidEndEq` (release Φ statement) | 882 / 46 / 131 | 852 / 16 / 111 | `rescale_of` + transfer Φ' = Φ |
| `constSubmonoidEndEq` for Φ' (round 8's `Rescale`) | 888 / 401 / 132 (by transfer) | **569 / 82 / 27** | `rescale_of`, `intDeg14_of` |
| (sub-leaf) `tendstoGtMatrix_2` | 664 / 271 / 76 | 434 / 41 | `filtLim_of` |
| (sub-leaf) `mulLeMatrix_5` | 683 / 291 / 60 | 682 / 290 / 59 (no drop) | `jetGeneric_of` |
| (sub-leaf) `constEqMatrix_2` at ⊤, ⊥ | 657 / 386 / 75 | 414 / 143 / 16 | `constW_of` |

Effect on the round-7 consumers (Φ' statements from round 8; release level-0 leaves = round 8's chain; round 13's
compatibility used for the transfer in both baseline and round 14):

| consumer | round 8 (release level 0) | round-13 compat baseline | round 14 | outside other half |
|---|---|---|---|---|
| `phi_subLeDist_5` | 1,132 | 1,132 | **1,115** | 338 → 322 |
| `phi_subLeDist_7` | 1,132 | 1,132 | **1,115** | 338 → 322 |
| `phi_subLeDist_14` | 959 | 959 | **839** | 196 → 121 |
(release `subLeDist_5` 1,152; `submonoidEnd.subLeDist_7` 1,154 / outside 359; `subLeDist_14` 958 / outside 198.)

## 1. Plain math (numbered; Lean names in brackets)

Notation (as round 7): c a saturated filtration (finitely many steps c_a, saturated families, c_a = const ⊤ for a ≪ 0,
= const ⊥ for a ≫ 0); g a 2×2 matrix with det g ≠ 0; S_q c ∈ L²(M^q) the q-jet module of c at g
[`c.supportMemIdeal g hg q`, steps (S_q c)_a = S_q(c_a)]; Z_q z = (z, z[1], …, z[q−1]) [`subInProof_25`]; C_q z = (z, …, z)
the constant jet [`subInProof_42 fun _ => z`]; J_q(𝔟, z) = ⟨Z_q z, 1_{S_q 𝔟}⟩ − ⟨Z_q 0, 1_{S_q 𝔟}⟩ [`matrixInProof_209`];
Φ_𝔟(g, z) = lim J_q(𝔟, z)/q (family weight) and Φ_c(g, z) = ∫ (Φ_{c_a}(g, z) − [a < 0] m(z)) da (filtration weight,
*definition*), m = first moment; ⟨c, c'⟩_∞ = lim_s ⟨c(s), c'(s)⟩ over the fibres (`limUnderCofinite` = `valEq`).

**1.1 The filtration jet limit** [`tendstoGtMatrix_2`; ours `filtLim_of`]: (⟨Z_q z, S_q c⟩ − ⟨Z_q 0, S_q c⟩)/q → Φ_c(g, z).
  (a) Layer cake per q [`integrableEqStep_2`; ours `filtLayer_of`]: the numerator is ∫ (J_q(c_a, z) − [a ≤ 0] q·m(z)) da —
      the signed layer cake ⟨x, y⟩ = ∫ (⟨1_{x_a}, y⟩ − [a ≤ 0] m(y)) da on the jet cone [`L2Filtration.integrableEqStep`,
      hypothesis `LayerCake`], with (S_q c)_a = S_q(c_a) (definitional), and m(Z_q z) − m(Z_q 0) = q·m(z) from the constant
      family ⊤ (J_q(const ⊤, z) = q·m(z) [`constEqMatrix_3`, `ConstJetTB`], S_q(const ⊤) = ⊤ [`JetTop`], ⟨1_⊤, x⟩ = m(x)
      [`TopPair`]).
  (b) Dominated convergence in a (Lebesgue): for each a, J_q(c_a, z)/q → Φ_{c_a}(g, z) (the family jet limit, round 8–13's
      `FamQLim`, ours `famQLim13_of`); |J_q(𝔟, z)/q| ≤ √rk 𝔟 · |z| uniformly in q (Cauchy–Schwarz on the jet cone, round 9's
      `jetLip_of`) and rk 𝔟 ≤ mass [`monotoneLeTopLe`]; outside [min(lo, 0), max(hi, 1)] the integrand is 0 because
      c_a = const ⊤ (a < lo, a ≤ 0) or const ⊥ (a > hi, a > 0) [`ConstBounds`, `ConstJetTB`]. [a ≤ 0] vs [a < 0]: a.e.
      (`iteSub14_ae`).
**1.2** [`tendstoGtAtTop_33`; ours `qLim_of`] is 1.1 for z' minus 1.1 for z (a relabelling: the release proof is one line).
**1.3 One-sided Lipschitz** [`SaturatedFiltration.subLeDist`; ours `satLeftG_of`]: Φ_c(z) − Φ_c(z') = lim (⟨S_q c, Z_q z⟩ −
  ⟨S_q c, Z_q z'⟩)/q ≤ lim |S_q c|·d(Z_q z, Z_q z')/q = √⟨c,c⟩_∞·d(z, z'), by Cauchy–Schwarz in the cone (round 9's
  `pairLip_of`: the quadrilateral inequality with x' = 0), d(Z_q z, Z_q z') = √q d(z, z') [`distIdentity_40`, `Scale`] and
  |S_q c|² = q⟨c, c⟩_∞ [`powEqMul_10`, hypothesis `JetNorm`].
**1.4 Superadditivity against the generic fibre** [`addBound_8`; ours `satSuperG_of`]: if r = lim_s ⟨z', c(s)⟩, then
  Φ_c(z) + r ≤ Φ_c(z ⊞ z'). q-level: Z_q(z ⊞ z') = Z_q z ⊞ C_q z' [`distDistIdentityGt`, `JetBox`]; CAT(0) superadditivity
  ⟨S, x⟩ + ⟨S, y⟩ ≤ ⟨S, x ⊞ y⟩ in the Euclidean cone [`RadialMetricAction.matrixBound`, `JetSuper`]; and
  **q·r ≤ ⟨S_q c, C_q z'⟩** [`mulLeMatrix_5`; ours `jetGeneric_of`]: approximate z' by a finite-range y (d < δ; density of
  finite-range filtrations, round 13's `denseFin13_of`); for the constant filtration of y, lim_s ⟨y, c(s)⟩ = ⟨y, c⟩_∞
  [`tendstoGtMatrix_21`, `ConstLim`] and its jet module is C_q y [`stepConstIdentity`], so the jet Gram inequality
  q⟨y, c⟩_∞ ≤ ⟨C_q y, S_q c⟩ [`mulLeMatrix_3`, `ConstGram`] gives the bound for y; errors q√⟨c,c⟩_∞ δ (fibres,
  [`matrixLeDist_9`, `FibreCS`]) and |S_q c|√q δ (jets, [`distIdentity_61`, `ConstJetDist`]); δ → 0.
  Classical: superadditivity is convexity of the Euclidean cone (Berg–Nikolaev); the Gram inequality is
  "rank(S_q 𝔞 ∩ S_q 𝔟) ≥ rank S_q(𝔞 ∧ 𝔟) = q·rank(𝔞 ∧ 𝔟)" integrated over two filtrations (layer cake in both variables).
**1.5 Special-fibre bound** [`SaturatedFiltration.matrixBound_3`; ours `satUpperG_of`]: Φ_c(g, z) ≤ ⟨z, c(p)⟩, p = the point of
  g. Integrate the family bound Φ_𝔟(g, z) ≤ ⟨1_{𝔟(p)}, z⟩ [`SaturatedFamily.matrixBound_3`; ours `famUpper_of` = q-limit of
  the jet bound J_q(𝔟, z) ≤ q⟨1_{𝔟(p)}, z⟩, `matrixBound_138`, hypothesis `JetUpper`] over the steps; the right side is the
  same integral by the layer cake (steps of c(p) are the fibres c_a(p), definitional). Integrability: our Mathlib-only
  `stepInt14_of` (antitone finite-range step map: measurable since each fibre is an interval, bounded, compact support)
  with Φ_{const ⊥} = 0 and Φ_{const ⊤} = m [ours `constW_of`: the q-limits of J_q(const ⊤) = q·m(z), J_q(const ⊥) = 0 —
  replaces `constEqMatrix_2`, 657].
**1.6 Finite level = rescaled level 0** [`constSubmonoidEndEq`; ours `rescale_of`, for Φ' = round 8's McShane weight]:
  Φ'(z, c_f) = ∫ (Φ'_lat(z, gen_f c_a) − [a ≤ 0] Φ'_lat(z, ⊤)) da [`intDeg14_of`, the definition of the integrated degree
  split at 0]; on generators Φ'_lat(z, gen_f 𝔟) = Φ_𝔟(down_f s, Q z)/Q (`phiLat_gen`, from the compatibility, ours since
  round 13), ⊤ = gen_f(const ⊤) [`submonoidEndIdentity_8` + `subEqTop_4`, `GenTop`], Φ_{const ⊤}(Q z) = m(Q z)
  (`constW_of`); this is Φ_c(down_f s, Q z)/Q up to [a ≤ 0] vs [a < 0]. Pure bookkeeping: no analysis beyond integrability.
  For the release Φ, the same statement follows by the transfer Φ' = Φ (`latEq_of compat_r13`).

## 2. What the measurements say

* **`tendstoGtAtTop_33` was the family jet limit in disguise.** Its 272 beyond vocabulary were `SaturatedFamily.tendstoGtMatrix_3`
  (635); with round 13's `famQLim13_of` the filtration limit is 434 / 41 (41 = layer cake 9, constant jets 8 + 25 shared,
  `ConstBounds` 4, …). The dominated-convergence step itself is free (ours, Mathlib).
* **`subLeDist`** drops to 512 / 229: what is left is `JetNorm` (|S_q c|² = q⟨c,c⟩_∞, `powEqMul_10`, 495, 218 beyond, 77 own).
* **`matrixBound_3`** drops to 473 / 190: left `JetUpper` (`matrixBound_138`, 461, 40 own) + constant jets.
* **`addBound_8`** only 806 → 742: `jetGeneric_of` is a real layer but its leaves recover the whole closure of
  `mulLeMatrix_5` (682 vs 683): the asymptotic fibre theory `ConstLim` (`tendstoGtMatrix_21` ← `tendstoGtMatrix_5`, 439),
  `FibreCS` (`matrixLeDist_9` ← `oneMulSqrtSqEq`, |c(s)| = √⟨c,c⟩_∞, 524), `ConstGram` (`mulLeMatrix_3`, 461). Same family of
  facts as `JetNorm` and round 7's `JetGram`.
* **`constSubmonoidEndEq`** is bookkeeping: for Φ' 888 → 569 (82 beyond its 487 vocabulary, of which 75 are the constant
  jets `constEqMatrix_3`); for the release statement 882 → 852 (beyond 46 → 16), the floor being the Φ vocabulary 836.

## 3. Flags (things that change the picture)

1. **The level-0 facts are no longer what holds up the round-7 consumers.** `phi_subLeDist_5/7` drop only 1,132 → 1,115.
   Measured under them (`#r14_beyond`): the *transfer leaves* `monoZ_tr`, `latZero_tr`, `latEval_tr`, `top_tr`, `bot_tr`,
   `latConst_tr`, `zeroData_tr` and `latEq_r13` (each ≈ 845 = the release Φ's `choose` closure, because round 8 proves the
   lattice properties of Φ' — monotonicity in z, values at ⊥/⊤/constants, zero data — by transfer from the release Φ),
   density (`densePairs_chain` 884, other agent), and `pairEq`/`cofLim` (`matrixIdentity_123` 755 / `tendstoGtMatrix` 733:
   finite-level pairings are asymptotic fibre pairings). Next lever for the consumers: prove those seven lattice properties
   directly for the McShane weight `phiLat` (they are statements about generators + Lipschitz extension), which removes the
   transfer, then `pairEq`.
2. **One family of facts sits under all five**: the jet Gram / asymptotic-fibre theory — |S_q c|² = q⟨c,c⟩_∞ (`powEqMul_10`),
   q⟨c,c'⟩_∞ ≤ ⟨S_q c, S_q c'⟩ (`mulLeMatrix_3/_7`), ⟨c, c'⟩_∞ = lim_s ⟨c(s), c'(s)⟩ = `valEq` (`matrixLimUnderEqEq`,
   `tendstoGtMatrix_5`), |c(s)| = √⟨c,c⟩_∞ (`oneMulSqrtSqEq`). All are integrated forms of "jet modules have rank q·rk and
   meet-rank ≥ q·rk(meet)" (`MonoMonotoneTopValEqData`: monotone, ⊤ ↦ ⊤, val = q·rank), i.e. round 8's `JetRank` (ours since
   round 13) + the two-variable layer cake (round 12's `DegForm`/`StepForm`, ours). That is the next `_of` to write.
3. Round 13's family jet limit is now reusable on its own (`famLeaves13_of`, 0 beyond vocabulary): `famQLim_r13` 326 / 68
   (release `tendstoGtMatrix_3` 635 / 377).

## 4. Corrections to round 7

* `tendstoGtAtTop_33` is not a separate q-limit argument: it is `tendstoGtMatrix_2` relabelled, whose content is the family jet
  limit (rounds 8–13) plus dominated convergence over the step variable.
* `addBound_8`'s 139 outside are mostly `mulLeMatrix_5` (the constant jet against the jet module, 683 / 60 outside), not the
  superadditivity (`matrixBound`, 36) or the q-limit.
* `constSubmonoidEndEq`'s 131 outside were the constant-family weight `constEqMatrix_2` (657) and the Φ vocabulary; the identity
  itself is bookkeeping.
* `matrixBound_3`'s 97 outside: half was `constEqMatrix_2` again (removed by `constW_of`).

## 5. Overlap with the density lemmas (other agent)

Release: union of the five 981; density ∪ (`existsIsAlgebraicEval`, `distLeAdd_34`, `distLeAdd_24`) 908. The density lemmas have
44 / 36 / 75 outside the five; the five have 15–106 outside the density union (release). After round 14 (`_r14d`) outside the
density union: `tendstoGtAtTop_33` 11, `subLeDist` 37, `addBound_8` 98, `matrixBound_3` 21, `constSubmonoidEndEq` (Φ') 8.
So the two pieces share the saturated-family vocabulary, not their content; `addBound_8`'s remaining content (asymptotic fibre
theory) is disjoint from density. The consumers need both (`densePairs_chain` 884 is the density side).

## 6. Ranked residue (smallest sub-lemmas)

1. **Jet Gram / asymptotic fibre theory** (flag 2): `JetNorm` (`powEqMul_10`, 77 own under `subLeDist`), `ConstGram`/`JetGram`
   (`mulLeMatrix_3`, `mulLeMatrix_7`), `ConstLim` (`tendstoGtMatrix_21` ← `tendstoGtMatrix_5`, 43 own), `FibreCS`
   (`oneMulSqrtSqEq`). Route: `MonoMonotoneTopValEqData` from `JetRank` + `DegForm`/`StepForm` + `matrixLimUnderEqEq`.
2. **`JetUpper`** (`matrixBound_138`, 40 own): the jet module ∩ jets of z is bounded coordinatewise by the special fibre
   (`sumBound_128`, `sumIdentity_382`) — not yet read.
3. **Constant jets** `ConstJetTB` (`constEqMatrix_3`, 412 / 141 beyond) and `JetTop` (`constIdentity`, 211): the jet module of a
   constant family is the constant product (definitional up to saturation); `RankLeMass` (`monotoneLeTopLe`, 129, rank of the
   fibre at (1, 0) ≤ mass).
4. `JetBox` (`distDistIdentityGt`, 29 own), `JetSuper` (`matrixBound`, 18 own; round 13's `tPoint13_super_of` gives it for our
   `⊞` at t = ½ after dilation), `LayerCake` (9 own; round 12's `DegForm` + moments), `ConstBounds` (4).
5. Consumers (flag 1): the seven Φ-transfer leaves, `pairEq`/`cofLim`, density.
