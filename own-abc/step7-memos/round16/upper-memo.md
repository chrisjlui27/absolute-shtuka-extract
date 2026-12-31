# Step 7 round 16: `JetUpper` + `JetConstPi` (trunc/chart algebra), `ConePairCof` + `FibLim`, cone CS

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R16Upper/Upper.lean` in /home/user/absolute-shtuka-extract (9990 lines;
namespace `OwnAbc.S07R16Upper`, built on copies of round 15's Gram file and of the `S07R14Level0` part of the Lattice
file, bases verified identical by diff). Audit: `own-abc/OwnAbc/S07R16Upper/audit-output.txt`. `lake env lean`
compiles in 8 min 22 s, 0 errors, no `sorry`, no new axiom; every `_of` layer depends only on propext,
Classical.choice, Quot.sound. Not committed or pushed.*

**Status (final for this round).** (a) JetUpper and JetConstPi done as `_of` layers; (b) ConePairCof (with its iso
derived, not imported) and FibLim done; (c) cone Cauchy–Schwarz (`RadialMetricAction.matrixLeDist`) done from round 13's
CN inequality. Every `_of` layer: 0 release theorems cited under strict `#r14_direct2`, 0 beyond vocabulary, except
`cnGen_of` (5 beyond, unfoldings of round-13 own definitions) and `fibLim_of` (1, an equation lemma
`natDegreeNeEval.eq_1`). `MeetRankLim` (`submonoidEnd_2.tendstoGt_2`) is taken as a hypothesis.

## Status table

Figures: closure / vocabulary / beyond (`#r14_rows`). "r16i" = round-16 layer fed release leaves; "r16" = our leaves
wherever we have them.

| piece | before (release leaf) | now | Lean | layer size |
|---|---|---|---|---|
| JetUpper (`matrixBound_138`) | 461 / 258 / 203 | r16i 450/192; **r16 374 / 116** | `jetUpper_of`, `jetUpper_r16` | 0 cited, 0 beyond |
| JetConstPi (`constIdentity`) | 210 / 83 / 127 | r16i 202/119; r16 351/268 (note 2.5) | `jetConstPi_of`, `jetConstPi_r16i/_r16` | 0 / 0 |
| ConePairCof (`submonoidEnd.tendstoGtMatrix`) | 720 / 475 / 245 | r16i 699/224; **r16 515 / 40** | `conePairCof_of`, `conePairCof_r16` | 0 / 0 |
| ConeIso (`matrixBound_5`/`matrixIdentityMatrixEq` type) | 521 / 46 | 512 / 37 | `coneIso_of`, `pushIso16_of`, `coneIso_r16` | 0 / 0 |
| FibLim (`tendstoGtMatrix_7`) | 428 / 263 / 165 | 415 / 152 | `fibLim_of`, `fibLim_r16` | 0 / 1 (eq lemma) |
| cone CS on `M.F` (`RadialMetricAction.matrixLeDist`) | 410 / 235 / 175 | **237 / 2** | `coneCS_of`, `coneCSU_r16` | 0 / 0 |
| cone CS on submonoidEnd | 635 / 467 / 168 | **469 / 2** | `coneCSL_r16` | 0 / 0 |
| finite-range density (`rangeStrictBound`) | 184 / 70 | 422 / 17, 0 outside vocab under consumers | `finDense_of`, `finDenseL_r16` | 0 / 0 |
| generic CN | — | 169 / 2 | `cnGen_of`, `cnGen_r16` | 0 cited, 5 beyond |
| **consumer** `matrixBound_3` | release 664/406; r15 474/191 | **403 / 120** | `matrixBound_3_r16` | — |
| **consumer** `phi_subLeDist_5`, `_7` | r15 991/512 (Gram r15 1106) | **922 / 443** | `phi_subLeDist_5_r16`, `_7_r16` | — |
| **consumer** `phi_subLeDist_14` | r15 830/343 | **612 / 125** | `phi_subLeDist_14_r16` | — |

`*_r15c` rows (round 15 assembly recomputed in this file: 474 / 980 / 834) show the merged copy reproduces round 15
before the new leaves are plugged in; the small drops (991→980, 839→834) come from sharing helpers after merging.

## 1. JetUpper (`SaturatedFamily.matrixBound_138`, 43 own under `matrixBound_3`)

Setting: 𝔟 = family of submodules b e ⊆ Sym^e, g invertible, S_q(𝔟) = `𝔟.supportMemIdeal g q`
= ⨆_e ((b e).comap Sym^e g).map(trunc q e) (order-q jets), `truncInProof g q X` = rk(S_q ⊓ piSubspace X).

Statement: rk(S_q ⊓ Π X) ≤ Σ_{j<q} fibre_j(X), with equality at the zero datum; integrated against the jet
form this is the `matrixBound_138` upper bound by the constant family's jets.

1.1 (`truncLead_of`) Leading-coefficient peel. c = `coordImpl (q+1) 0`. Rank–nullity (release vocabulary
   `rank_eq_rank_map_add_rank_inf_ker`): rk(S_{q+1} ⊓ ΠX) = rk c(S_{q+1} ⊓ ΠX) + rk(S_{q+1} ⊓ ΠX ⊓ ker c).
1.2 (`fibreRk_of`) Image = fibre. c ∘ trunc_{q+1} = coord ∘ trunc_1 (hypothesis `JetCoord`, release
   `coordIdentity`), so the image is the order-1 fibre at X₀.
1.3 (`piKerCoord_of`, `piLeCoord_of`, `coordTrunc_of`, `coordRow_of`, `rankMono16_of`) The kernel lies in the
   product subspace with 0-th factor ⊥; by `TruncShift` that is the order-q jet module of the shifted datum; rank is
   monotone.
1.4 (`sumBound_of`) Induction on q.
1.5 (`sumEq_of`) At X = 0 each step is an equality (`TruncZero`).
1.6 (`jetUpper_of`) Integrate (`JetIntForm`, `JetIntegrable`) and compare with the constant family (§2).
Classical: rank–nullity + leading-term filtration of jet spaces (Hilbert-function counting for symmetric powers;
Eisenbud, *Commutative Algebra* §15.10; jet counting in Faltings' product theorem).

Hypotheses of `jetUpper_of`: `intF integ jcp pol pp sp pr tb rk tr co mm cn mle sh zero`.
Ours now: `JetRk, JetTrunc, TruncShift, TruncZero, JetIntForm, JetIntegrable` via `chart16_of`/`chart_r16` (generic
round-13 `famLeaves13_of`; 326/68).
Release leaves left: `jetCoord_imported` ← `coordIdentity` (103/36; 7 own under jetUpper_r16),
`coordNullity_imported` (68/1), `mapLeIffU_imported` ← `SubmoduleSystem.Sub.comapSubmoduleIff` (69/2),
`mapMulU_imported` ← `SubmoduleSystem.Sub.hIdentity` (2/2), `comapSym_imported` ←
`ComapEqTruncTheory.comapSubmoduleEqMatrix` (30/30; 4 own), `piMapLe_imported` ← `ComapEqTruncTheory.truncLe` (72/5).

## 2. JetConstPi (`constIdentity`, 52 own)

Statement: for the constant family b e = S, S_q = S^q (full product in order-q jets); rank q·rk S.
2.1 (`ComapSym`) comap by invertible Sym^e g = map by the inverse.
2.2 (`PiMapLe`) any matrix maps S^n into S^m; so every graded piece lies in S^q, hence S_q ⊆ S^q.
2.3 (`constRank_of`) rk S_q ≥ q·rk S (from `JetRk`).
2.4 (`jetConstPi_of`) inclusion + equal finite rank ⇒ equality (`eqOfLeRank`, round 14).
2.5 Note: `jetConstPi_r16` alone (351/268) is *larger* than the release leaf because `JetRk` comes via the round-13
   chart chain; under the consumers it is 0 own (shared with JetUpper). Standalone figure: `jetConstPi_r16i` 202/119.

## 3. ConePairCof (`submonoidEnd.tendstoGtMatrix`, via `tendstoGtMatrix_8`, `tendstoGt_2`)

Statement: f_i monotone, rank-preserving, meet ranks converge (`ConeMeetLim` = `submonoidEnd_2.tendstoGt_2`,
hypothesis). Then ⟨f_i x, f_i y⟩ → ⟨x, y⟩ in the L² cone.
3.1 (`finIntLim16_of`, `oneStepLim16_of`, `finPairLim16_of`) Finite-range x, y: the pairing is a finite sum of
   meet ranks (layer cake), which converge termwise.
3.2 (`pushMom16_of`, `pushOneStep16_of`, `pushOneStepEq16_of`, `pushIso16_of`, `coneIso_of`) Push-forward preserves
   pairing and radius: layer cake reduces to one-step comparisons, with equality because one element's steps are
   comparable. The iso is *derived* (monotonicity `fun s _ _ h => h s`), not imported.
3.3 (`finDense_of`) Finite-range elements are dense (round 13 `DenseFin`, `denseFin13_of`).
3.4 (`coneLim16_of`, `conePairCof_of`) ε/5: approximate by finite-range, bound errors by Cauchy–Schwarz (§4) and
   the iso, finish by 3.1.
Classical: continuity of inner products under isometries + density of simple functions (Rudin, *RCA* 3.13).

## 4. Cone Cauchy–Schwarz (`RadialMetricAction.matrixLeDist`, task (c))

4.1 (`cnGen_of`) Round 13's CN (Bruhat–Tits) inequality, re-proved generically for `L2Filtration L` (17 per-lattice
   hypotheses). 5 beyond vocabulary (`L2Filtration.botGt_2`, `cellGt`, `LeIInfLeISupTheory.botGt_2/cellGt/
   iioConditionGtStep`), all from unfolding round-13 own definitions; none cited, none under the consumers.
4.2 (`coneCS_of`) CN at the vertex x' = 0 (`quadPair_of`) gives |⟨x,y⟩| ≤ ‖x‖‖y‖ and the radius–distance bound.
Classical: CN ⇒ CAT(0) ⇒ Cauchy–Schwarz for the Busemann pairing (Bridson–Haefliger II.1).
Result: on `M.F` 410/175 → 237/2; on submonoidEnd 635/168 → 469/2.

## 5. FibLim (`tendstoGtMatrix_7`, 428)

`fibLim_of` = round 15's `fibreLim_of` + `limEq_of` (`tendstoGtMatrix_7 = matrixLimUnderEqEq ▸ tendstoGtMatrix_5`).
428/165 → 415/152. Dominated by `meetRankLim_imported` (190; 105 outside vocabulary, 55 own) — MeetRankLim,
the other agent's piece.

## Flags (what changes the picture)

- F1. ConePairCof (720) is generic L² bookkeeping + CAT(0) CS + density. Its arithmetic input (cofinite meet-rank
  limit) costs **1 beyond vocabulary** (`coneMeetLim_imported` 318/1): the submonoidEnd_2 vocabulary already holds it.
  With our layers: 515/40.
- F2. The iso (pairing/radius preservation) is derivable by a round-15 MonoTopVal-type one-step argument.
- F3. Cone CS needs no new geometry: round 13's CN gives it (beyond 175 → 2).
- F4. FibLim needed no new work; its residue is MeetRankLim.
- F5. JetConstPi standalone gets bigger with our chart, consumer totals get smaller; quote both.
- F6. `phi_subLeDist_14` drops most (343 → 125 beyond); `_5/_7` only 512 → 443, because their big shared items
  (`jetSuper`, `jetBox`, `jetShiftW`, `densePairs_r14`) are outside this task.

## Corrections

- None to round 15 statements. Recomputed r15 figures differ slightly (991→980, 839→834) from sharing helpers.
- `rankNonneg16_of` first had 66 beyond vocabulary (instance search); now `ENNReal.toReal_nonneg`: 0.

## Ranked residue (smallest first)

Under `matrixBound_3_r16` (403/120) and `phi_subLeDist_14_r16` (612/125):
1. `comapSym_imported` (4 own): comap by invertible Sym^e g = map by inverse; Mathlib `Submodule.comap_equiv_eq_map_symm`.
2. `jetCoord_imported` (`coordIdentity`, 7 own): row form r0(p_g) = 0, r1(p_g) = det, so
   monomialRow(p_g)·Sym^e g = det^{e−1}·coord∘trunc (release `matrixEqDet_17`). Needs hypotheses MapSup,
   MapComapInv, SmulMap, SymRow.
3. `botZero_imported` (1 own), `finTail_imported` (1), `oneStepInt_imported` (212/34, 6 own): one-step integrals,
   reuse round 15 MonoTopVal.
4. `constBounds_imported` (4 own), `layerCake`/`topPair` (7–11 own).
5. `chart_r16` (55 own outside vocabulary): round-13 chart chain; shrink by inlining `famLeaves13_of` pieces.
6. `meetRankLim_imported` (55 own; other agent).
Under `phi_subLeDist_5/7_r16` (922/443), outside this task: `jetSuper`/`jetBox` (~180–193 outside, 19/29 own),
`constLim_r15` (103, 10 own), `jetShiftW_imported` (78), `densePairs_r14` (64, 22 own), `jetInc_imported` (37),
`evLip` (51).
