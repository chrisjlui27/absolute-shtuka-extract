# Step 7 round 15: the jet Gram / asymptotic-fibre facts under the five level-0 pieces

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R15Gram/Gram.lean` in /home/user/absolute-shtuka-extract (not committed) —
round 14's `S07R14Level0/Level0.lean` (audit section dropped) copied in, then the round-15 part, then the audit and
sizes (`audit-output.txt`). Status: the round-15 layers compile (`lake env lean`, 0 errors, no sorry); measurements in
§0 below. Every round-15 layer: 0 release theorems cited under the strict `#r14_direct2`, 0 beyond its statement's
vocabulary (only `natDegreeNeEval.eq_1`, `valEq.eq_1` unfolding lemmas, which the round-14 convention counts as
definitions); axioms propext, Classical.choice, Quot.sound.*

Scope (round-14 residue items 1 and 3): the Gram theory `powEqMul_10` (`JetNorm`), `mulLeMatrix_3`/`_7`,
`tendstoGtMatrix_21`/`_5` (`ConstLim`), `matrixLeDist_9`/`oneMulSqrtSqEq` (`FibreCS`), `matrixLimUnderEqEq`, the jet
Gram inequality for constant filtrations (`ConstGram`), and constant jets (`constEqMatrix_3`, `constIdentity`).
Not touched (other agent): the lattice properties of Φ'.

## 0. Status table (closure / beyond the statement's vocabulary / outside the other half = cell evaluation ∪ saturated
families, 1,113). `_r14d` = round 14 with round 13's family leaves; `_r15` = the same with the round-15 Gram leaves.

| piece | release | round 14 (`_r14d`) | **round 15 (`_r15`)** | Lean (ours) |
|---|---|---|---|---|
| `SaturatedFiltration.subLeDist` | 743 / 460 / 108 | 512 / 229 / 49 | **490 / 207 / 28** | `jetNorm_of` ← `mtvGramEq_of`, `limEq_of` |
| `addBound_8` | 806 / 362 / 139 | 742 / 298 / 88 | **715 / 271 / 61** | + `constLim_of`, `constGram_of`, `fibreCS_of` |
| `tendstoGtAtTop_33` | 665 / 272 / 77 | 434 / 41 / 22 | **432 / 39 / 20** | + `constJetTB_of` |
| `matrixBound_3` | 690 / 407 / 97 | 473 / 190 / 43 | 474 / 191 / 43 | `JetUpper` untouched (see §2.2); +1 because the constant-jet route now goes through `constIdentity` |
| `constSubmonoidEndEq` (Φ') | 888 / 401 / 132 | 569 / 82 / 27 | **567 / 80 / 24** | `constJetTB_of` |

| leaf | release | **ours (round 15)** |
|---|---|---|
| `JetNorm` (`powEqMul_10`) | 495 / 109 | **478 / 92** (`jetNorm_of`) |
| `JetGram` (`powEqMul_10` + `mulLeMatrix_7`) | 501 / 115 | **478 / 92** (`jetGram_of`) |
| `ConstGram` (`mulLeMatrix_3` at jets) | 461 / 61 | **452 / 52** (`constGram_of`) |
| `FibreCS` (`matrixLeDist_9` ← `oneMulSqrtSqEq`) | 524 / 259 | **517 / 252** (`fibreCS_of`) |
| `JetGeneric` (`mulLeMatrix_5`) | 683 (r14 682 / 290) | **660 / 268** (`jetGeneric_of` on round-15 leaves) |
| `ConstJetTB` (`constEqMatrix_3`, 412 / 141) | 412 / 141 | **410 / 139** (`constJetTB_of`) |
| `ConstW` (`constEqMatrix_2`) | 657 (r14 414 / 143) | **412 / 141** (`constW_of` + `constJetTB_of`) |
| `ConstLim` (`tendstoGtMatrix_21`) | 439 / 108 | 488 / 157 (`constLim_of`) — *bigger*: our route buys the same fact through the layer cake, so the L²-pairing vocabulary is added; the gain shows up only in `addBound_8`, where that vocabulary is already present |
| `JetTop` (`constIdentity` + `subEqTop`) | 211 / 128 | 379 / 296 (`jetTop_of`) — *bigger* for the same reason; used only inside `filtLayer_of` |

Consumers (Φ', with round 13's compatibility): `phi_subLeDist_5` 1,132 → 1,115 (r14) → **1,106**; `_7` the same;
`phi_subLeDist_14` 959 → 839 (r14) → **830** (outside the other half 121 → 112).

New release leaves introduced this round (closure / beyond their own vocabulary): `MeetRankLim`
(`SaturatedFamily.tendstoGt_2`) 190 / 120, `JetConstPi` (`constIdentity`) 210 / 127, `csL` (`matrixLeDist`) 410 / 175,
`FibreRank` (`tendstoNhdsUniqueEq`) 128 / 61, `BotRank` 141 / 58, `PiPair` 262 / 8, `ShiftPair` 248 / 11, `PiOfLat`
146 / 2, `PiTopBot` 241 / 4, `MeetLat` 75 / 4, `FibreMono` 72 / 0, `ConstFibre` 88 / 0, `ConstFilt` 285 / 3.
Under `subLeDist_r15` the own parts (outside the vocabulary and the other leaves) are: `JetConstPi` 52, `MeetRankLim`
41, `BotRank`/`FibreRank`/`RankLeMass` ≤ 1 each, everything else ≤ 6; under `matrixBound_3_r15`, `JetUpper` 43.

## 1. Plain math (numbered; Lean names in brackets; ours in `own-abc/OwnAbc/S07R15Gram/Gram.lean`)

Notation as in round 14. Write c, c′ for saturated filtrations with steps c_a (families), 𝔟 for a family, p ≠ 0 for a
point of the affine cone over ℙ¹, S_q 𝔟 = `𝔟.supportMemIdeal g q` for the q-jet module and 𝔟(p) = `𝔟.fiber p` for the
fibre; rk for `SaturatedFamily.rank` and val for the rank of a submodule-system element.

For a filtration c, `natDegreeNeEval χ` = ∫ (χ(c_a) − [a ≤ 0]·χ(const ⊤)) da is **the** step functional: c_a is an
antitone finite-range step map, constant `const ⊤` far left and `const ⊥` far right, so the integrand is a bounded
compactly supported step function whenever χ(const ⊥) = 0. Two instances carry the whole theory:
⟨c, c′⟩ := `c.valEq c'` = natDegreeNeEval_c (𝔞 ↦ natDegreeNeEval_{c′} (𝔟 ↦ rk(𝔞 ∧ 𝔟))) — the **double step integral of
the meet ranks** — and ⟨c, c′⟩_∞ = `c.limUnderCofinite c'` = lim_{s → ∞} ⟨c(s), c′(s)⟩, the asymptotic fibre pairing.

**1.0 The step functional, ours from Mathlib alone** [`integrableGtStep_14`, `lEqZero`, `lowEq`, `integralMonoTopLe`,
`mulIdentity_280`, `finIdentity_7`, `tendstoGt_27`; ours `natDegInt_of`, `natDegZero_of`, `natDegCongr_of`,
`natDegMono_of`, `natDegMul_of`, `natDegFin_of`, `natDegLim_of`]: integrability (round 14's Mathlib-only `stepInt14_of`),
vanishing, dependence only on the values on the steps, monotonicity, scalars, the **finite decomposition**
natDegreeNeEval χ = Σ_{S ∈ range c} χ(S)·natDegreeNeEval(1_{·=S}) and hence **limits pass through** the functional for an
arbitrary filter (a finite sum of products). Nothing here is special to saturated families.

**1.1 The structure that proves everything** [`MonoMonotoneTopValEqData`; ours `MonoTopVal f q`]: a monotone map f from
families to a complete rank lattice with f(const ⊤) = ⊤ and val(f 𝔟) = q·rk 𝔟. Two instances: f = (·)(p) with q = 1
[`oneMulGt`], and f = S_q(·) with q = q [`constIdentityMulIdentityGt`] — for the second, exactly round 8's `JetRank`
(ours since round 13) plus `JetTop`.
  (a) f(const ⊥) = ⊥ [ours `mtvBot_of`], because val f(const ⊥) = q·rk(const ⊥) = 0 and a rank-lattice element of
      value ≤ 0 is ⊥ (ours from Mathlib: `strict` + `val_bot`, `botOfVal_of`).
  (b) **Meet comparison** [ours `mtvMeetLe_of`, `mtvMeetEq_of`]: q·rk(𝔞 ∧ 𝔟) = val f(𝔞 ∧ 𝔟) ≤ val(f𝔞 ⊓ f𝔟), with
      equality when 𝔞, 𝔟 are comparable (then 𝔞 ∧ 𝔟 is the smaller one and f𝔞 ⊓ f𝔟 = f of the smaller). This
      inequality — "the jets of the meet sit inside the meet of the jets, and the meet of the jets can be bigger" — is
      the one geometric input, and it is already contained in val(f ·) = q·rk and monotonicity.
  (c) **Two-variable layer cake** [`matrixIdentity_270`, `matrixIdentity_770`; ours `mtvForm1_of`, `mtvForm2_of`]:
      if x_a = f(c_a) and y_a = f(c′_a) then ⟨x, y⟩ = natDegreeNeEval_c (𝔞 ↦ ⟨1_{f𝔞}, y⟩)
      = natDegreeNeEval_c (𝔞 ↦ natDegreeNeEval_{c′} (𝔟 ↦ val(f𝔞 ⊓ f𝔟))), from the signed layer cake on L² filtrations
      (round 14's `LayerCake`), ⟨1_⊤, y⟩ = m(y) (`TopPair`) and ⟨1_S, 1_T⟩ = val(S ⊓ T) (round 8's `OneStepPair`).
  (d) Hence [`mulLeMatrix_3`, `mulEqPow_7`; ours `mtvGramLe_of`, `mtvGramEq_of`]
      **q·⟨c, c′⟩ ≤ ⟨x, y⟩** by (b)+(c) and monotonicity of the step functional in both variables, and
      **q·⟨c, c⟩ = |x|²** because on the diagonal every pair of steps is comparable, so (b) is an equality.
      Classical content: this is Cauchy–Schwarz/Gram for the Euclidean cone of L² filtrations, with the "Gram matrix"
      of a filtration computed by a two-variable layer cake — Birkhoff's rank-of-meet computation, nothing deeper.

**1.2 The asymptotic fibre pairing** [`tendstoGtMatrix_5`; ours `fibreLim_of`]: ⟨c(p_s), c′(p_s)⟩ → ⟨c, c′⟩ cofinitely
in s ∈ ℙ¹(K). By 1.1(c) at f = (·)(p_s) each side is the double step integral of s ↦ rk(𝔞(p_s) ∧ 𝔟(p_s)), and limits
pass through the step functional twice (1.0); what is left is **the one genuinely arithmetic leaf**, that for two
families of finite degree rk(𝔞(p_s) ⊓ 𝔟(p_s)) → rk(𝔞 ∧ 𝔟) cofinitely [`SaturatedFamily.tendstoGt_2`, hypothesis
`MeetRankLim`] — the degree/saturation estimate (a Siegel-type summability over points: Σ_{s ∈ T} (rk of the meet of
fibres − rk of the meet) ≤ deg 𝔞 + deg 𝔟 for every finite T, so the excess is summable, hence → 0).
  Consequently [`matrixLimUnderEqEq`; ours `limEq_of`] ⟨c, c′⟩_∞ = ⟨c, c′⟩: the `limUnder` in the definition is the
  limit of a convergent net, restricted along K ↪ ℙ¹.

**1.3 The five facts** (all ours, with the leaves of 1.1–1.2):
  * `JetNorm` [`powEqMul_10`; ours `jetNorm_of`]: |S_q c|² = q·⟨c, c⟩_∞ = 1.1(d) diagonal + 1.2.
  * `JetGram` [`mulLeMatrix_7`; ours `jetGram_of`]: q·⟨c, c′⟩_∞ ≤ ⟨S_q c, S_q c′⟩ = 1.1(d) + 1.2.
  * `FibreCS` [`matrixLeDist_9` ← `oneMulSqrtSqEq`; ours `fibreRad_of`, `fibreCS_of`]: |c(p)| = √⟨c, c⟩ is 1.1(d) with
    q = 1; the Cauchy–Schwarz step itself is the cone inequality ⟨x, y⟩ − ⟨x, y′⟩ ≤ |x|·d(y, y′)
    [`RadialMetricAction.matrixLeDist`, still a leaf: it is the CAT(0) fact, available for the jet cones from round 9's
    `Quad` but not yet for M.F].
  * `ConstLim` [`tendstoGtMatrix_21`; ours `constLim_of`]: 1.2 for the constant filtration of a finite-range y, whose
    fibres are y.
  * `ConstGram` [`mulLeMatrix_3` at `constIdentityMulIdentityGt`; ours `constGram_of`]: 1.1(d) for the constant
    filtration, whose jet module is the constant jet C_q y.

**1.4 Constant jets** [`constEqMatrix_3`; ours `constJet_of`, `constJetTB_of`, `jetTop_of`]:
J_q(const S, z) = q·⟨1_S, z⟩. The jet module of const S is the q-fold product of S [`constIdentity`, hypothesis
`JetConstPi`], whose one-step filtration is the product of the one-step filtrations [`stepExactsGt`], pairings of
products add coordinatewise [`matrixIdentity_142`], and the i-th coordinate contributes ⟨z[i], 1_S⟩ = ⟨z, 1_S⟩ + i·m(1_S)
[`L2Filtration.matrixIdentity_33`], whose shift term cancels against Z_q 0. Pure bookkeeping; at S = ⊤, ⊥ this is round
14's `ConstJetTB` (⊤ ↦ q·m(z), ⊥ ↦ 0) and `JetTop` follows from `JetConstPi` + `piSubspace ⊤ = ⊤`.

## 2. What is left (ranked, smallest sub-lemmas)

1. **`MeetRankLim`** (`SaturatedFamily.tendstoGt_2`): the only genuinely arithmetic input of the Gram theory. Its
   release proof is the chain `drop` → `tendstoCofinite` (summability) → `addSubCancelRightSubmoduleSystem`,
   `leInfInfLeLeftLe_2`, `genBound_3` (the degree of a generated family). Classical analogue: for two coherent sheaves
   on ℙ¹ the ranks of the fibres of 𝔞 ∩ 𝔟 agree with the generic rank off a finite set, quantified by degrees.
2. **`JetUpper`** (`matrixBound_138`, 40 own; not read this round): the jet-level special-fibre bound. Route seen in
   the release: peel the leading coefficient (`addBound_426`: the image of S_{q+1}𝔟 under the 0-th coordinate is the
   special fibre 𝔟(p_g), and the kernel part is S_q of the shifted datum, by rank splitting
   `rank_eq_rank_map_add_rank_inf_ker`), induct (`sumBound_128`), and note that for the zero datum the inequality is an
   equality (`sumIdentity_382`). Two leaves to state: the leading-coefficient map and the shift/kernel identity.
3. **`JetConstPi`** (`constIdentity`, 211) is now the only constant-jet leaf; `RankLeMass` (`monotoneLeTopLe`, 129).
4. The CAT(0) Cauchy–Schwarz on M.F (`RadialMetricAction.matrixLeDist`) — a general cone fact, derivable from a
   quadrilateral inequality at `Unit` (round 9's `Quad` is only stated for the jet lattices `Fin q`).
5. Unchanged from round 14: the Φ'-transfer leaves and `pairEq`/`cofLim` under the consumers (other agent), density's
   `avgApprox`/`finApprox`, the 479 object vocabulary.

## 3. Corrections and flags

1. **Correction to round 14, flag 2.** Round 14 guessed that the Gram family would come from
   `MonoMonotoneTopValEqData` "plus round 12's `DegForm`/`StepForm`". It does come from `MonoMonotoneTopValEqData`, but
   the two-variable layer cake needed is *not* `DegForm`/`StepForm` (which are about `mixedMoment` and the joint rank
   measure): it is the plain signed layer cake on L² filtrations (round 14's `LayerCake`) applied twice, plus
   `⟨1_S, 1_T⟩ = val(S ⊓ T)` (round 8's `OneStepPair`). No measure theory beyond round 14's is used.
2. **The whole Gram family is one theorem.** `powEqMul_10`, `mulLeMatrix_3`, `mulLeMatrix_7`, `oneMulSqrtSqEq`,
   `matrixLeDist_9`, `tendstoGtMatrix_5`, `tendstoGtMatrix_21`, `matrixLimUnderEqEq` are all instances of 1.1(d) for
   the two `MonoTopVal` data (fibre, jet module) plus the limit 1.2 — one proof, two instantiations. The L² pairing of
   two filtrations *is* the double step integral of the meet ranks; that is the content.
3. **The arithmetic sits in exactly one leaf.** After this round the only non-formal input to the Gram theory is
   `MeetRankLim` = `SaturatedFamily.tendstoGt_2` (120 beyond its own vocabulary, 41 own under `subLeDist`). Everything
   else is lattice bookkeeping, the layer cake, and Mathlib.
4. **Measurement caveat.** Two of our layers (`constLim_of`, `jetTop_of`) have *larger* closures than the release
   leaves they replace, because they route a cheap statement through the layer-cake vocabulary. They still pay off
   inside the targets, where that vocabulary is present anyway (`addBound_8` 298 → 271). Where a target does not need
   it, the release leaf is cheaper: `matrixBound_3` went 190 → 191 by switching its constant-jet leaf.
5. **`ConstJetTB` is now `constIdentity`.** Proving `constEqMatrix_3` (412) left `JetConstPi` = `constIdentity` (210)
   as the single constant-jet leaf, and it is the biggest own contributor (52) under `subLeDist_r15`. It says the jet
   module of a constant family is the q-fold product — a statement about the chart `supportMemIdeal`, i.e. the same
   trunc/chart algebra as `JetUpper`. Those two are now the natural next piece, together.
