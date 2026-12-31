# Step 7 round 16: the arithmetic meet-rank limit, the jet shift and increment, the constant weights

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R16Meet/Meet.lean` in /home/user/absolute-shtuka-extract (not committed).
Written incrementally; the status line is the latest. Scope: round-15 residue items 1 (`MeetRankLim`),
`JetShiftW`, `JetInc`, `ConstW`. Not touched (other agent): `JetUpper`, `constIdentity` = `JetConstPi`, `ConePairCof`.*

**Status (done for this round).** All four pieces are proved from explicit hypotheses (`Meet.lean`, 9,815 lines =
round 15's `S07R15Lattice/Lattice.lean` + round 15's jet-Gram part + the round-16 part; compiles with
`lake env lean`, 0 errors, only deprecation warnings in copied code). Every new layer: 0 release theorems cited under
the strict `#r16_direct2`, 0 beyond its statement's vocabulary; axioms `propext`, `Classical.choice`, `Quot.sound`.
Sizes: `MeetRankLim` 190/120 → **109/39**, `JetShiftW` 404/146 → **344/86**, `JetInc` 299/40 → **276/17**,
`ConstW` 414/143 → **354/83**; `SaturatedFiltration.subLeDist` 490 → **446**, `addBound_8` 715 → **674**,
`phi_subLeDist_5/7` 991 → **977**, `phi_subLeDist_14` 830 → **828**. The file also combines round 15's two halves
(lattice properties of Φ' and the jet-Gram theory) so the consumers are measured with both halves at once.

## 1. Plain math (numbered; Lean names; ours in `S07R16Meet/Meet.lean`, namespace `OwnAbc.S07R16Gram`)

Notation as in rounds 14–15. For a saturated family 𝔟 over the submodule system M: `𝔟.b e` is its degree-e graded
piece (a subobject of M^{Fin e}, i.e. of the binary forms of degree e−1), `ev_p = monomialRow p e : Fin e → Unit` the
evaluation of a degree-(e−1) form at the point p ∈ K², `𝔟.fiber p = ⨆_e (𝔟.b e).map(ev_p)` its fibre, rk 𝔟 =
⨆_e (rk b_{e+1} − rk b_e) its rank, deg 𝔟 = ⨆_e (e·rk 𝔟 − rk b_e) its degree, and `𝔞 ∧ 𝔟 = 𝔞.degreeOfLeN 𝔟` the
pieceswise meet. `S_q 𝔟 = 𝔟.supportMemIdeal g q` is the q-jet module at the chart g, `J_q(𝔟, z) =
𝔟.matrixInProof_209 g z q = ⟨Z_q z, 1_{S_q 𝔟}⟩ − ⟨Z_q 0, 1_{S_q 𝔟}⟩` the q-jet pairing with the data z ∈ M.F, and
Φ_𝔟(g, z) = `𝔟.isIntegralToSubring g z` = lim_q J_q(𝔟, z)/q the family weight (`FamQLim`, ours since round 13).

### 1.(a) `MeetRankLim` = `SaturatedFamily.tendstoGt_2` (120 beyond vocabulary)

**Statement.** For families of finite degree, rk(𝔞(p_s) ⊓ 𝔟(p_s)) → rk(𝔞 ∧ 𝔟) cofinitely in s ∈ ℙ¹(K)
[`MeetRankLim`, ours `meetRankLim_of`]. This is the only non-formal input of the whole Gram theory (round 15, flag 3).

1. **The meet of the fibres dominates** [`meetFibre16_le`; release `leInfInfLeLeftLe_2`]: (𝔞∧𝔟)(p) ⊆ 𝔞(p) ⊓ 𝔟(p)
   because `(𝔞 ∧ 𝔟).b e = 𝔞.b e ⊓ 𝔟.b e` maps into each fibre; with rk of a fibre = rk of the family (step 4) this
   gives rk(𝔞 ∧ 𝔟) ≤ rk(𝔞(p) ⊓ 𝔟(p)) for every p ≠ 0. So the excess ε(s) = rk(𝔞(p_s) ⊓ 𝔟(p_s)) − rk(𝔞 ∧ 𝔟) ≥ 0.
2. **The excess is summable** [`drop16_of`; release `SaturatedFamily.drop`]: for every finite T ⊆ ℙ¹(K),
   Σ_{s ∈ T} ε(s) ≤ deg 𝔞 + deg 𝔟. Proof at order t = |T|, writing A = 𝔞.b t, B = 𝔟.b t:
   * interpolation (step 3) for A ⊔ B: rk(A ⊔ B) ≤ Σ_{s ∈ T} rk((A ⊔ B).map ev_{p_s}), and each value space sits in
     𝔞(p_s) ⊔ 𝔟(p_s), whose rank is rk 𝔞 + rk 𝔟 − rk(𝔞(p_s) ⊓ 𝔟(p_s)) by modularity and step 4;
   * interpolation for A ⊓ B, whose values at p_s sit in (𝔞 ∧ 𝔟)(p_s), of rank rk(𝔞 ∧ 𝔟):
     rk(A ⊓ B) ≤ |T|·rk(𝔞 ∧ 𝔟);
   * modularity rk(A ⊔ B) + rk(A ⊓ B) = rk A + rk B and the degree bounds rk A ≥ t·rk 𝔞 − deg 𝔞, rk B ≥ t·rk 𝔟 − deg 𝔟
     (`rank16_ge`, definition of the degree) close the estimate by `linarith`.
   Summable + nonnegative ⇒ ε → 0 cofinitely (`cof16_of`, Mathlib's `summable_of_sum_le`), which is the claim.
3. **Interpolation** [`Interp0`, ours `interp16_of`; release `ValCastSuccValSuccTheory.rangeBound_14` ← `cardIdentity_10`]:
   for A a subobject of the forms of degree |T|−1, rk A ≤ Σ_{s ∈ T} rk(A.map ev_{p_s}). **Correction to the release
   route**: no auxiliary vanishing polynomial q_T (`ConsDirectedCases`, `polyMulMatrix`, `eIdentity_2`) is needed.
   Induct on |T|: evaluation at one point s splits the rank, rk A = rk(A.map ev_{p_s}) + rk(A : ℓ_s) (`EvalSplit`,
   release `comapSubmoduleEq` — rank–nullity for ev_{p_s}, whose kernel is ℓ_s times the forms of one degree less),
   apply the inductive hypothesis to the quotient-by-ℓ_s piece at T \ {s}, and compare values: at s' ≠ s, ℓ_s(p_{s'}) ≠ 0
   (`addNe16_of`, Mathlib only), so the values of (A : ℓ_s) at p_{s'} lie in those of A (step 3'). At |T| = 0 the forms
   of degree −1 are 0 (`rank16_zero`).
3'. **Values of a multiple** [`EvalMul`, ours `evalMul16_of`; release `comapSubmoduleLeAdd`]: if ℓ(p) ≠ 0 then
   (A : ℓ).map ev_p ⊆ A.map ev_p, from the matrix identity ev_p^{e+1} · ℓ = ℓ(p) · ev_p^e (`evRow16_of`, Mathlib only:
   a two-term convolution and index arithmetic) plus `A.map(c • t) ≤ A.map t` and the Galois connection.
4. **Fibre rank** [`FibreRank`, ours `fibreRank16_of`; release `tendstoNhdsUniqueEq`]: rk 𝔟(p) = rk 𝔟 for every p ≠ 0.
   The increments rk b_{e+1} − rk b_e equal rk of the values of b_{e+1} at p (`incr16_of`: `EvalSplit` plus saturation
   `(b_{e+1} : ℓ) = b_e`); these value spaces increase with e (`valMono16_of`: multiply by a linear form that does not
   vanish at p, then saturation) to their union 𝔟(p), so the increments converge to rk 𝔟(p) by continuity of the rank
   along increasing sequences (`SupValU`, release `CompleteRankLattice.tendstoGtAtTop_7` at `Unit` — round 9's `SupVal`
   is the same statement at `Fin q`), and they are monotone, so they also converge to their supremum rk 𝔟.

**Where it stops.** `EvalSplit` (release `comapSubmoduleEq`, 103/102) is the remaining leaf: rank–nullity for
evaluation at a point, i.e. the exactness of 0 → (forms of degree e−1) —·ℓ_p→ (forms of degree e) —ev_p→ (values) → 0
inside the submodule system. That is genuinely a fact about the system's comap/map calculus (`comapSubmoduleEqBot_3`,
`submoduleSystemSub_2`: ker ev_p = im ℓ_p), not bookkeeping; it is the natural next layer.

### 1.(b) `JetShiftW` = `SaturatedFamily.matrixIdentity_352` (146 beyond)

J_q(𝔟, z.shift a) = J_q(𝔟, z) + a·rk 𝔟·q [ours `jetShiftW16_of`].
1. The q-jet of a shifted datum is the shift of the q-jet [`jetShiftStep16_of`; release `natAbsIdentity_11`]: both have
   step a' ↦ ⊓_{i<q} z.step(a' − a − i); only `sub_right_comm` and the structure-ext lemma for filtrations
   (`lext16_of`, ours: the other fields are proofs) are used.
2. Shifting one argument of the L² pairing adds c·m(y) [`ShiftPairL`, release `L2Filtration.matrixIdentity_33`, 11
   beyond its vocabulary]: a hypothesis, stated for an arbitrary rank lattice (round 15's `ShiftPair` was the case
   `M.Sub Unit`; the jets need `M.Sub (Fin q)`).
3. The first moment of a one-step filtration is the value [`momOfLat16_of`; release `L2Filtration.matrixIdentityEq`,
   208/150]: m(1_S) = ⟨1_⊤, 1_S⟩ = val(⊤ ⊓ S) = val S — i.e. `TopPair` + `OneStepPair`, both already in the Gram
   vocabulary, so this 150-beyond release leaf disappears.
4. val(S_q 𝔟) = q·rk 𝔟 [`JetRank`, ours since round 13]. Then J_q(𝔟, z.shift a) − J_q(𝔟, z) = a·val(S_q 𝔟) = a·q·rk 𝔟,
   the `Z_q 0` term being untouched.

### 1.(c) `JetInc` = `SaturatedFamily.matrixBound_94` (40 beyond)

For 𝔞 ≤ 𝔟 and data z ≤ z' (stepwise), J_q(𝔞, z') − J_q(𝔞, z) ≤ J_q(𝔟, z') − J_q(𝔟, z) [ours `jetInc16_of`].
1. Both sides are step integrals: J_q(𝔠, z') − J_q(𝔠, z) = ∫ (step_q(𝔠, z') − step_q(𝔠, z)) — the `Z_q 0` terms cancel
   (`JetIntForm`, `JetIntegrable`, ours since rounds 11/13).
2. Pointwise, with A = S_q 𝔞 ≤ S_q 𝔟 = B (jet monotonicity `JetMono`, ours since round 12) and P = P_q(z) ≤ P_q(z') = P'
   (`piStep16_mono`, Mathlib: `iInf_mono` through the Galois connection), the integrand inequality is the **modular
   increment inequality** [`modInc16_of`, class fields only]: val(A ⊓ P') − val(A ⊓ P) ≤ val(B ⊓ P') − val(B ⊓ P).
   Proof: put X = A ⊓ P', Y = B ⊓ P; then X ⊓ Y = A ⊓ P and X ⊔ Y ≤ B ⊓ P', so modularity val X + val Y =
   val(X ⊔ Y) + val(X ⊓ Y) and monotonicity give it. (The release goes through `RealValuedLattice.relBound_3` and
   `inf_right_comm`; this is the same two lines of lattice algebra.)
3. Monotone integrands integrate monotonically.

### 1.(d) `ConstW` = `SaturatedFamily.constEqMatrix_2` (143 beyond): the weights of the constant families ⊤, ⊥

Φ_{const ⊤}(g, z) = m(z) and Φ_{const ⊥}(g, z) = 0 [ours `constW16_of`, via `constJetTB16_of`]. Round 15 reduced this
to the constant-jet identity `JetConstPi` = `constIdentity` (210/127, S_q(const S) = S^q — the other agent's chart
algebra). **This round removes that leaf for the two cases that `ConstW` needs:**
1. **⊤** [`jetTop16_of`]: only the term e = q of the defining supremum S_q(const ⊤) = ⨆_e ((const ⊤).b e ∘ chart).map(trunc)
   is needed. The graded piece is `piSubspace ⊤ = ⊤` (`piTop16_of`, ours from the membership description of products),
   its preimage under the chart is ⊤ (`comapTop16_of`, Mathlib), and `trunc K q q = 1` (`truncSelf16_of`, Mathlib) acts
   trivially (`map_one_of`, ours since round 12). So S_q(const ⊤) = ⊤ with no chart identity at all.
   Then `constJetTop16_of` repeats round 15's `constJet_of` computation with ⊤ = piSubspace ⊤: the one-step filtration
   of the product is the product of the one-step filtrations (`PiOfLat`), pairings of products add coordinatewise
   (`PiPair`), and the i-th coordinate contributes ⟨z, 1_⊤⟩ + i·m(1_⊤), whose shift term cancels against `Z_q 0`,
   leaving q·m(z) (`TopPair`).
2. **⊥** [`constJetBot16_of`]: val(S_q(const ⊥)) = q·rk(const ⊥) = 0 (`JetRank` + `BotRank`), and a rank-lattice element
   of value ≤ 0 is ⊥ (`botOfVal_of`, round 15), so the jet module is ⊥, whose one-step filtration is 0 and whose
   pairings vanish. `BotRank` itself is ours (`botRank16_of` + `piBot16_of`: every graded piece of const ⊥ is
   `piSubspace ⊥ = ⊥`, so all increments are 0; release `constEqZero_6`, 141/58).
3. The weights are the q → ∞ limits of q·m(z)/q and 0 (`FamQLim`, ours since round 13).

## 2. Hypotheses left (all explicit; Lean names; `_imported` = release leaf plugged in)

| hypothesis | release leaf | closure / beyond | what it is |
|---|---|---|---|
| `EvalSplit` | `ValCastSuccValSuccTheory.comapSubmoduleEq` | 103 / 102 | rank–nullity for evaluation at a point (ker ev_p = im ℓ_p in the system) — **the one real leaf left under (a)** |
| `SupValU` | `CompleteRankLattice.tendstoGtAtTop_7` | 70 / 3 | rank is continuous along increasing sequences (class-level; round 9's `SupVal` at `Fin q`) |
| `ShiftPairL L` | `L2Filtration.matrixIdentity_33` | 189 / 11 | shifting one argument of the L² pairing |
| `TopPair`, `OneStepPair`, `PiOfLat`, `PiPair` | `topIdentity_3`, `matrixIdentity_29`, `stepExactsGt`, `matrixIdentity_142` | ≤ 262 / ≤ 20 | the L² pairing dictionary (ours for `OneStepPair` since round 13) |
| `JetRank`, `FamQLim`, `JetMono`, `JetIntForm`, `JetIntegrable` | — | — | ours since rounds 11–13 |

## 3. Status table (closure / beyond the statement's vocabulary; release leaves plugged in for what is still open)

| piece | release | round 15 | **round 16** | Lean (ours) |
|---|---|---|---|---|
| `MeetRankLim` (`SaturatedFamily.tendstoGt_2`) | 190 / 120 | imported | **109 / 39** | `meetRankLim_of` ∘ `interp16_of` ∘ `fibreRank16_of` |
| … with release interpolation only | | | 133 / 63 (`_r16a`) | |
| … with release fibre rank only | | | 130 / 60 (`_r16b`) | |
| `Interp0` (`rangeBound_14`) | 128 / 127 | — | **103 / 102** (= `EvalSplit`) | `interp16_of` |
| `FibreRank` (`tendstoNhdsUniqueEq`) | 128 / 61 | imported | **106 / 39** | `fibreRank16_of` |
| `EvalMul` (`comapSubmoduleLeAdd`) | 80 / 13 | — | **67 / 0** | `evalMul16_of` |
| `JetShiftW` (`matrixIdentity_352`) | 404 / 146 | imported | **344 / 86** | `jetShiftW16_of` |
| `JetInc` (`matrixBound_94`) | 299 / 40 | imported | **276 / 17** | `jetInc16_of` |
| `ConstW` (`constEqMatrix_2`) | 655 / 384 | 414 / 143 | **354 / 83** | `constW16_of` ∘ `constJetTB16_of` |
| `ConstJetTB` (`constEqMatrix_3`) | — | 412 / 141 | **354 / 83** | `constJetTB16_of` (no `JetConstPi`) |
| `JetConstPi` (`constIdentity`) | 210 / 127 | leaf of `ConstW` | **not used** | `jetTop16_of`, `piTop16_of` |
| `JetNorm`, `JetGram` | 495 / 109 | 478 / 92 | **439 / 53** | `jetNorm_r16`, `jetGram_r16` |
| `FibreCS` | 524 / 259 | 517 / 252 | **500 / 235** | `fibreCS_r16` |
| `ConstLim` | 439 / 108 | 488 / 157 | **448 / 117** | `constLim_r16` |
| `ConstGram` | 461 / 61 | 452 / 52 | **449 / 49** | `constGram_r16` |
| `SaturatedFiltration.subLeDist` | 743 / 460 | 490 / 207 | **446 / 163** | `subLeDist_r16` |
| `SaturatedFiltration.addBound_8` | 806 / 362 | 715 / 271 | **674 / 230** | `addBound_8_r16` |
| `SaturatedFiltration.tendstoGtAtTop_33` | 665 / 272 | 432 / 39 | 432 / 39 | unchanged (no Gram leaf below it) |
| `SaturatedFiltration.matrixBound_3` | 690 / 407 | 474 / 191 | 474 / 191 | unchanged (`JetUpper`: other agent) |
| `constSubmonoidEndEq` (Φ') | 888 / 401 | 567 / 80 | **516 / 29** | `constSubmonoidEndEq_r16` |
| **`phi_subLeDist_5` / `_7`** | 1,152 / 1,154 | 991 (lattice half) ∥ 1,106 (Gram half) | **977 / 498** | `phi_subLeDist_5_r16`, `_7_r16` |
| **`phi_subLeDist_14`** | 958 | 839 ∥ 830 | **828 / 341** | `phi_subLeDist_14_r16` |

Axioms everywhere: `propext`, `Classical.choice`, `Quot.sound`. Audit: `own-abc/OwnAbc/S07R16Meet/audit-output.txt`
(`#r16_direct2` lists 0 cited release theorems for all 39 new layers; `#r16_proof` 0 beyond vocabulary).

## 4. Corrections and flags

1. **Correction to the release route for interpolation.** `rangeBound_14` is proved in the release through
   `cardIdentity_10`, which builds a vanishing polynomial q_T of degree |T| and uses the whole `ConsDirectedCases` /
   `polyMulMatrix` machinery (127 beyond vocabulary). Only the point-by-point induction is needed; the residual space
   after peeling all |T| points has order 0 and hence rank 0. The same remark removes the auxiliary polynomial from
   `drop`.
2. **The arithmetic of `MeetRankLim` is one exact sequence.** After this round, (a) rests on `EvalSplit` alone
   (plus class-level rank continuity): everything else — summability of the excess, the degree bookkeeping, the
   interpolation induction, the fibre rank — is ours. So the "genuinely arithmetic leaf" of the Gram theory is now
   precisely *rank–nullity for evaluation at a point of ℙ¹* inside the submodule system. That is a statement about the
   system's map/comap calculus (ker ev_p = im ℓ_p), a Riemann–Roch-flavoured exactness, not a Siegel-type estimate:
   the summability that looked arithmetic in round 15 is pure degree bookkeeping on top of it.
3. **`JetConstPi` = `constIdentity` is not needed for `ConstW`.** Round 15 listed it as `ConstW`'s remaining leaf
   (143 beyond). The two cases `ConstW` uses are ⊤ and ⊥, and both can be read off the defining supremum directly
   (⊤: the term e = q with `trunc K q q = 1`; ⊥: value 0 forces ⊥). `JetConstPi` is still needed for the general
   constant jet `constEqMatrix_3` at an arbitrary `S` (the other agent's `constIdentity`), but no consumer of ours
   depends on it any more: `constW_r16`, `jetTop_r16`, `constJetTB_r16` are all free of it.
4. **The two halves combine.** Measuring the Φ' consumers with the round-15 lattice properties *and* the round-15/16
   Gram leaves at once gives 977 (round 15 had 991 in one half, 1,106 in the other). `phi_subLeDist_14` barely moves
   (830 → 828): it is `pairEq` + `rescale` + `satMixed`, and `pairEq` still carries `ConePairCof` (720 / 249).
5. **What now dominates `phi_subLeDist_7_r16` (498 beyond).** Own parts outside the vocabulary and the other leaves:
   `satSuper_r16` 43 (its `constFilt_imported` 66 / `jetBox` 29 / `jetSuper` 18 sit under it), `fibLim_imported` 20,
   `finUpper_r16` 8 (= `JetUpper`, other agent), `conePairCof_imported` 6, `densePairs_r14` 6, rest ≤ 3.
   `jetInc_r16`, `jetShiftW_r16`, `constW_r16`, `meetRankLim_r16`, `compat_r13`, `famQLim_r13` now contribute **0** own.
   The remaining big blocks are therefore: `ConePairCof` (generic cone pairing limit), `FibLim`, `JetUpper`,
   `ConstFilt`, and the CAT(0) leaves `jetSuper`/`jetBox`/`csL`.

## 5. Ranked residue after round 16 (smallest sub-lemmas first)

1. **`EvalSplit` = `ValCastSuccValSuccTheory.comapSubmoduleEq` (103 / 102)**: rank A = rk(A·ev_p) + rk(A : ℓ_p).
   Sub-lemmas in the release: `comapSubmoduleEqBot_3` (ℓ_p is injective on forms, 78 / 11), `submoduleSystemSub_2`
   (ker ev_p^{e+1} = im ℓ_p, 91 / 24) and the generic rank-splitting `ComapEqTruncTheory.comapSubmoduleInfCommEq`
   (70 / 3). The last is nearly free; the middle one is the real content (a two-term Koszul exactness for binary forms,
   provable from `matrixIdentity_30` + `xIdentity_61`). Expected to take (a) to ~0 beyond.
2. **`ConstFilt` (285 / 124, own 66 under `addBound_8_r16`)** and `FibLim` (428 / 57): the constant filtration's fibres
   and jets, and the asymptotic fibre pairing as a cofinite limit — both now bigger contributors than anything in (a)–(d).
3. **`ConePairCof` (720 / 249)**: unchanged; the only leaf under `pairEq`/`phi_subLeDist_14`.
4. **`JetUpper` (`matrixBound_138`) and `JetConstPi` (`constIdentity`)**: the chart/trunc algebra — the other agent.
5. The CAT(0) cone leaves on `M.F` (`RadialMetricAction.matrixLeDist` = `csL`, `jetSuper`, `jetBox`), the 479-theorem
   object vocabulary, and rounds 4–6 residue: unchanged.
