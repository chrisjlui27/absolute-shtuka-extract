# Step 7 round 5: the Pythagoras identity `IsGoodRule.injectiveNotMemRange` (932) and the digit-filtration calculus

*Dec 30 2026. Lean: `own-abc/OwnAbc/S07R5Pyth/Pyth.lean` in /home/user/absolute-shtuka-extract (not committed),
audit in `S07R5Pyth/audit-output.txt`. The file compiles with `lake env lean` (no errors, no warnings, no sorry, no new
axiom; `#print axioms` not run). Every "ours" theorem cites 0 release theorems (`#r5_direct`) and adds 0 beyond its statement's vocabulary
(`#r5_proof`). Sizes: repository theorems in the closure without projections; "out spec" = outside the closure of the
spectral theorem `ResidueGeometry.measurableSetEqIoc` (5,059), as in round 4.*

## Status table

| piece | before (round 4) | now | Lean | size (closure; out spec) |
|---|---|---|---|---|
| `IsGoodRule.injectiveNotMemRange` | one leaf, 932 out spec; plain math only | **ours** `injectiveNotMemRange_of` (memo r4 §4 steps 1–4) from 9 leaves; `pyth_of` (step 4) | `Pyth.lean` | release 3,967; 932 → `pyth_imported` 3,959; 924, residue 0 |
| `IsGoodRule.powEqFinrank` | leaf, 842; 129 own | **ours** `powEqFinrank_of`, `windowRadius_of` from (Span), (WinMass), (AsymRad) | `Pyth.lean` | its 129 own = (WinMass) `D.m = logMeasure p`, below |
| equivariance of digit filtrations (`spanRange_5`, 677) | leaf | **ours** `digitEqv_of` from model field `D.eqv` + (SmulBox) 27, (SmulZero) 27, (DigUnif) 23; centred half not needed | `Pyth.lean` | 677 → ≤ 50, all inside the shared core |
| chain rule `spanRangeIdentity_2` | 565, not read | **read** (§3); **ours** `digitChain_of`, `ent_block`, `ent_insert`, `ent_allDigits`, `ent_det` | `Pyth.lean` | own 7; rests on (EntIndep) 291, (EntConst) 211, (EntFlat) 504, (BlockIndep) 40, (DigitsDet) 4 |
| `spanRangeIdentity` | 697, not read | **read** (§4); **ours** `digitSpan_of`, `boxSum_box`, `pairing_boxSum`, `boxSum_mem`, `zero_box_zero` | `Pyth.lean` | own 8; rests on (DFlat) 669, (DigitOrth) 635, (DAdd) 112, (DLow) 111 |
| window mass (`PrimeDigitModel.measureIdentity_2` + window integral) | inside `powEqFinrank` | **ours** `windowMass_of`; read (§5): D.m is Haar measure of the circle ℝ/log p | `Pyth.lean` | (MeasLog) 800 out spec, 118 own; (WinInt) 6 |
| `matrixSpanRange` (Opp) | 636, 37 own | read (§6), kept as leaf (DigitOpposite) | `Pyth.lean` | 643; 44 own |
| second-layer assembly | — | **ours** `injectiveNotMemRange_of_deep` from 21 leaves | `Pyth.lean` | `pyth_imported2` 3,948; 913, residue 0 |

**Headline.** The 932 is not "the digit-filtration calculus": the calculus itself (additivity, pairing formula, chain
rule, equivariance) is ours now and owns ~15 theorems. Of the 913 that remain with release leaves plugged in, the
budget (peeled in this order, `#r5_peel`) is:

| block | marginal | what it is |
|---|---|---|
| Gaussian realization of partitions (reached already by `Ent(const) = 0`) | 211 | `PartitionPaths` foundations: entropy filtration of a partition |
| independent ⇒ Ent(pair) = Ent ⊞ Ent | 82 | (EntIndep) |
| independent ⇒ orthogonal for fixed centred elements (`matrixEqZero_3`) | 211 | renaming independent variables into disjoint coordinate blocks |
| flats through mutually independent elements (`matrixConditionMembership`, (EntFlat)) | 50 | |
| centredness of weighted filtrations (`PrimeDigitModel.eqvRefl`) | 117 | |
| digit orthogonality, model add/pairing, digit flat | 49 | (DigitOrth) 15, (DAdd) 3, (DLow) 2, (DFlat) 29 |
| opposite pair of the truncated entropy sum | 61 | `existsIndRangeIdentity` 4, (Opp) 57 |
| window mass: D.m = dμ/μ | 124 | rescaling identity `existsSubalgebraAlgebraicIndependent` 89, irrational rotation `mEqMeasure` 17, mass `isFiniteMeasureEqReal` 6, assembly 7, window integral 5 |
| rest (Lip 3, AsymRad 2, EntAdd 2, FlatShift 1) | 8 | |
| **total** | **913** | |

So ~690 of the 913 are **Gaussian-model foundations** (partitions → filtrations, independence ⇒ additivity and
orthogonality, flats, centredness), ~120 are the **identification of the digit measure** (Weyl: an invariant finite
measure under an irrational rotation is Haar), ~60 are the **opposite pair** of the truncated entropy sum. None of it
is specific to the good-rule calculus.

## 1. Plain math of `injectiveNotMemRange` (Lean names in brackets; ours = `S07R5Pyth/Pyth.lean`)

Setting. W a dense residue Gaussian geometry, D a prime digit model (weighted filtrations `D.weightedFiltration γ e` of
Z/p-variables e, weights γ : ℝ → ℝ≥0 bounded on [1, p)), (η, l) an admissible window with indicator w = 1_window,
G a good rule at level j, E : Ω → Z/p^j uniform. Digit filtration with weight family γ_i:
Dig_γ(E) = ⊞_{i<j} D.wF(γ_i)(digit_i E) [`digitFiltration`]. Win = Dig_{w}, Off = Dig_{1−w}, Ent = entropy filtration.

Theorem [`IsGoodRule.injectiveNotMemRange`; ours `injectiveNotMemRange_of`]. G(E) ⊞ Off(E) = Ent(E), ⟨G(E), Off(E)⟩ = 0.

1. *(Digit calculus.)* From (Span) [`DigitSpan` = parts 1, 3 of release `spanRangeIdentity`]: Dig_{γ+γ'} = Dig_γ ⊞ Dig_γ'
   and ⟨Dig_γ, Dig_γ'⟩ = Σ_{i<j} ∫ γ_i γ'_i dD.m; and (Chain) [`DigitChain` = `spanRangeIdentity_2`]: Dig_1 = Ent.
   Since w ∈ {0,1} pointwise [ours `window_zero_or_one`], w + (1−w) = 1, w(1−w) = 0, (1−w)² = 1·(1−w):
   (a) Win ⊞ Off = Ent; (b) ⟨Win, Off⟩ = 0; (c) ⟨Ent, Off⟩ = |Off|²; (d) |Win|² = j·∫w dD.m = j·m_W [(WinMass)].
   The bounded-weight facts for w, 1−w, 1 are ours (`window_bounded`, `offWindow_bounded`, `one_bounded`).
2. *(Lipschitz step.)* (Opp) [`DigitOpposite` = `existsIndRangeIdentity` + parts 1, 4 of `matrixSpanRange`]: the truncated
   entropy sum Ξ = ⊞_{i<j} Ent(E mod p^i) has an opposite Ξ' against which every Dig_γ(E) cancels pairings on steps.
   (Lip) [`PairingLipschitz` = `matrixBound_28`]: then ⟨x, u⟩ ≤ ⟨y, u⟩ + δ_Ξ(x, y)·|u| for cancelling y, u. With x = G,
   y = Win, u = Off and δ_Ξ(G, Win) = 0 (good-rule axiom `isAsymptotic_digitFiltration`): ⟨G, Off⟩ ≤ ⟨Win, Off⟩ = 0.
3. *(Norm of G.)* (AsymRad) [part 2 of `IsAsymptotic.castGtNeSec`]: δ_Ξ(x, y) = 0 ⇒ |x| = |y|. So |G|² = |Win|² = j·m_W
   [ours `powEqFinrank_of`, release `IsGoodRule.powEqFinrank`]. Axiom `mass`: ⟨Ent, G⟩ = j·m_W.
4. *(Pythagoras.)* [ours `pyth_of`; uses (BoxNorm) = `powEqMatrix`: |x ⊞ y|² = |x|² + |y|² + 2⟨x, y⟩, and (EntAdd) =
   `matrixIdentity_74`: ⟨Ent, ·⟩ is additive on G ⊞ Off since both are fixed by the stabiliser of E — G by the axiom
   `isCenteredEquivariant.eqv`, Off by (DEqv)]. From (a), (b): |Ent|² = j m_W + |Off|². Then
   d(Ent, G ⊞ Off)² = |Ent|² + |G ⊞ Off|² − 2⟨Ent, G⟩ − 2⟨Ent, Off⟩ = (j m_W + |Off|²) + (j m_W + |Off|² + 2⟨G,Off⟩)
   − 2 j m_W − 2|Off|² = 2⟨G, Off⟩ ≤ 0. Hence G ⊞ Off = Ent and ⟨G, Off⟩ = 0. ∎

Under (DEqv) [ours `digitEqv_of`]: g·(⊞_i D.wF(γ_i)(digit_i E)) = ⊞_i g·D.wF(γ_i)(digit_i E) (the action commutes with ⊞ and fixes 0:
(SmulBox) `isometrySmulLipschitzWithEq`, (SmulZero) `valueEqZero_4`; the list induction over `boxSum` is ours) and each
term is moved by the model's own axiom `D.eqv` (vocabulary) applied to the uniform digit (DigUnif) `zMod_17`.
**Finding:** the proof uses only the equivariance half of `spanRange_5`; its centredness half (the flat of
`PrimeDigitModel.flat`) is not needed here.


## 3. Plain math of the chain rule `spanRangeIdentity_2` (Dig_1(E) = Ent(E)); ours `digitChain_of`, `ent_block`

Classical source: for a uniform variable E on Z/p^j, its base-p digits E_0, …, E_{j−1} are independent and uniform
(Z/p^j ≅ (Z/p)^j as sets, digit map a bijection), so H(E) = Σ_i H(E_i) (chain rule of Shannon entropy, with all
conditional entropies unconditional by independence). The framework's version replaces entropy by the entropy
filtration and the sum by the box sum ⊞.

1. *(E is its digits.)* Ent(E) = Ent((E_i)_{i<j}) [ours `ent_allDigits`]: E and the digit tuple `zMod_30 p (range j) E`
   determine each other [(DigitsDet) `xEqY_10`: base-p expansion], and Ent(Z) depends only on the partition ker Z
   [ours `ent_det`: `entropyFiltration W Z` is by definition `W.F (PartitionPath.F (Setoid.ker Z))`].
2. *(Peel one digit.)* For a ∉ s, insert a s ⊆ [0, j): Ent(E_{insert a s}) = Ent(E_a) ⊞ Ent(E_s) [ours `ent_insert`,
   release `zModIdentity_75`]: the block over insert a s and the pair (E_a, E_s) determine each other (bookkeeping),
   E_a is independent of E_s [(BlockIndep) `indepZMod` + `zMod_134`], and independent ⇒ Ent(pair) = Ent ⊞ Ent
   [(EntIndep) `entropyFiltration_pair_and_orthogonal_of_indep`, part 1: the framework's form of H(X,Y) = H(X)+H(Y)].
3. *(Empty block.)* Ent(E_∅) = Ent(const) = 0 [ours `ent_emptyBlock`, from (EntConst) `valueEqZero_20`].
4. *(Box sums in a flat.)* The Ent(E_i) lie in one flat 𝒦 [(EntFlat) `zModStrictBound`: mutually independent, centred,
   fixed ⇒ a common flat, `matrixConditionMembership`], and in a flat a box sum can be peeled at any index
   [(FlatInsert) `spanIdentity_4`]. Induction on s gives Ent(E_s) = ⊞_{i∈s} Ent(E_i) [ours `ent_block`, release
   `zModEqSpan_2`].
5. *(Weight 1.)* The model axiom `D.one` (vocabulary: a structure field) says D.wF(1)(e) = Ent(e) for uniform e; the
   digits are uniform [(DigUnif) `zMod_17`]. So Dig_1(E) = ⊞_i D.wF(1)(E_i) = ⊞_i Ent(E_i) = Ent(E) [ours `digitChain_of`]. ∎

Where it stops: (EntIndep) is the framework's "independence ⇒ orthogonal additivity" for entropy filtrations
(Gaussian-model realization of partitions); (EntFlat) is the existence of a flat through mutually independent centred
elements. Both are general facts about the Gaussian model, not about digits. (BlockIndep), (DigitsDet) are classical
and small.

## 4. Plain math of `spanRangeIdentity` (additivity in the weight, pairing formula); ours `digitSpan_of`

1. *(One flat.)* For uniform E, all D.wF(γ)(E_i) (γ bounded, i < j) lie in one flat 𝒦 [(DFlat) `PrimeDigitModel.flat`
   applied to the digit tuple, uniform by `zModGt`]. A flat (`SmulBoxMatrixInfixlData`) contains 0, is closed under
   scaling and ⊞, and pairing is additive on it (structure fields).
2. *(Flat calculus, ours.)* In a flat: 0 ⊞ 0 = 0 [ours `zero_box_zero`, from the `add` field: |0⊞0|² = ⟨0⊞0, 0⊞0⟩ = 0];
   box sums stay in 𝒦 [ours `boxSum_mem`]; ⊞_i (u_i ⊞ v_i) = (⊞ u) ⊞ (⊞ v) [ours `boxSum_box`, release `spanIdentity_5`,
   from (FlatInsert) and the middle-four exchange (FlatShift) `shiftElimEq`]; ⟨z, ⊞_i u_i⟩ = Σ_i ⟨z, u_i⟩ [ours
   `pairing_boxSum`, release `matrixIdentity_40`].
3. *(Additivity.)* D.wF(γ+γ')(e) = D.wF(γ)(e) ⊞ D.wF(γ')(e) [(DAdd) `PrimeDigitModel.add`], termwise, then 2.
4. *(Pairing.)* ⟨Dig_γ, Dig_γ'⟩ = Σ_k Σ_i ⟨D.wF(γ'_k)(E_k), D.wF(γ_i)(E_i)⟩; for i ≠ k the digits are independent, so
   the term is 0 [(DigitOrth) `matrixEqZero_3` + `indepZMod_2` + centredness `PrimeDigitModel.eqvRefl`]; for i = k it is
   ∫ γ_k γ'_k dD.m [(DLow) `PrimeDigitModel.lowIdentity`]. [ours `digitSpan_of`] ∎

Classical shadow: L²-orthogonality of functions of independent variables (Pythagoras for independent summands), and
the weighted filtration as a "spectral measure" γ ↦ D.wF(γ) — additive in γ, with ⟨D.wF γ, D.wF γ'⟩ = ∫γγ' dm,
i.e. an isometric embedding of L²(m) ∩ {γ ≥ 0} into the cone (the model's `SpectralRepresentation` `B.B`).

## 5. The window mass: D.m = logMeasure p (`PrimeDigitModel.measureIdentity_2`); ours `windowMass_of`

(WinMass) ∫ 1_window dD.m = m_W splits as (MeasLog) D.m = dμ/μ on [1, p) [`PrimeDigitModel.measureIdentity_2`] and
(WinInt) ∫_window dμ/μ = log((1+η/2)/(1−η/4)) = m_W [`IsAdmissibleWindow.indicatorBaseIdentity`, 6 theorems: calculus].
Plain math of (MeasLog), read from `MeasureIdentity.lean` / `ExpAddCircle.lean`:
1. D.m is finite, supported on [1, p), of total mass log p [`isFiniteMeasureEqReal`: ⟨Ent(e), D.wF(1)(e)⟩ = |Ent(e)|² =
   H(e) = log p for a uniform e on Z/p, via `D.one` and `D.lowIdentity`].
2. *(Rescaling identity.)* For a bounded weight γ, ∫γ² dD.m = ∫ (γ∘r)² dD.m with r(μ) = √2·μ / p^{⌊log_p(√2μ)⌋}
   [`aevalIdentity_12 p √2`], from comparing one digit with the normalised box sum (1/√2)·(two independent digits with
   weight γ∘r) through two embeddings of one model system [`existsSubalgebraAlgebraicIndependent`, 89 of its own:
   the "central-limit" self-similarity of the Gaussian model]. With γ = 1_A this says D.m is r-invariant.
3. In log coordinates r is the rotation by log √2 on the circle ℝ/(log p)ℤ; log √2 / log p is irrational, so the
   orbit is dense [`denseRangeGt`] and the only finite invariant measure with mass log p is Lebesgue [`mEqMeasure_2`,
   `volumeIdentity_7`; classical: unique ergodicity of irrational rotations, Weyl/Kronecker], i.e. dμ/μ. ∎
Classical source: Weyl equidistribution / unique ergodicity. Not classical: step 2 (the model's self-similarity).

## 6. The opposite pair (Opp) = `matrixSpanRange` parts 1, 4 (kept as a leaf; read)

For uniform E with partition data B [`existsIndRangeIdentity`: E's partition is, after renaming, a block of
coordinates; 76 theorems], and each i < j: n_i = Ent(E mod p^i) = Ent(digits < i) and n'_i = Ent(digits ≥ i) ⊞ c_B,
where c_B is the opposite of Ent(E) = B.top, satisfy n_i ⊞ n'_i = 0, and every element fixed by the stabiliser of one
digit cancels pairings on steps against (n_i, n'_i) [`matrixConditionSubmoduleMatrix_4`, 446 out spec]. Box sums of
opposite pairs with mutually cancelling members are opposite, and cancellation is inherited
[`spanMatrixCondition`, 413 out spec]. So Ξ = ⊞_i Ent(E mod p^i) and Ξ' = ⊞_i (Ent(E div p^i) ⊞ c_B) are opposite and
every Dig_γ(E) cancels against them. Additive shadow: Ent(high_i) − Ent(E) = −Ent(low_i) since Ent(E) = Ent(low_i) ⊞
Ent(high_i) (chain rule). Own part 44 (`matrixSpanRange` itself 38); the rest is the shared independence core.

## 7. Corrections to round 4

1. Round 4 (§4, §7.1) put the 932 "in the digit-filtration calculus (`spanRangeIdentity` 697, `spanRange_5` 677,
   `matrixSpanRange` 636, `spanRangeIdentity_2` 565, …)". These closures overlap almost entirely; their own parts are
   8, 0 (equivariance half; the centred half is unused), 38, 7. The calculus is bookkeeping (now ours); the weight is
   the Gaussian-model independence core (~690) and the digit-measure identification (124).
2. `IsGoodRule.powEqFinrank`'s "129 own" is not about G: it is (WinMass), i.e. `D.m = logMeasure p` (118 own), proved by
   an irrational-rotation argument (§5).
3. `spanRange_5` (677) need not be imported for this identity: only equivariance is used, and it follows from the
   model axiom `D.eqv` plus three small leaves (≤ 50, inside the shared core).

## 8. What still resists (ranked; smallest sub-lemma, and why)

1. **Independence ⇒ orthogonality / additivity in the Gaussian model** (~500: `matrixEqZero_3` 471 out spec, of which
   211 marginal over the partition realization; (EntIndep) `entropyFiltration_pair_and_orthogonal_of_indep` 291;
   flats `matrixConditionMembership` 474 / `matrixConditionEqDist` 498). Classical shadow: L²-orthogonality and
   additivity of entropy for independent variables. Framework-specific: realised through renaming into disjoint
   coordinate blocks (`Indep.rangeIdentity`, `FamElimInrDepNilData`). Next: read `matrixEqZero_3` →
   `matrixEqZero_8` and `Indep.rangeIdentity`.
2. **Gaussian realization of partitions** (211, reached already by `valueEqZero_20`: Ent(const) = 0). Foundations
   (`GaussianModelRealization.PartitionPaths`), shared with everything.
3. **Digit measure = dμ/μ** (124): the self-similarity `existsSubalgebraAlgebraicIndependent` (89 own) is the
   non-classical step; the rotation step is Weyl (17).
4. **Centredness of weighted filtrations** `PrimeDigitModel.eqvRefl` (117 marginal): through the weighted projective
   model's `SuccCondition`.
5. (Opp) `matrixSpanRange` (44 own, 57 marginal): writable as an `_of` layer from `matrixConditionSubmoduleMatrix_4`
   and `spanMatrixCondition` (§6).

## 9. Lean (`Pyth.lean`; all "ours" are 0 beyond vocabulary)

| layer | ours | replaces | leaves (release name; closure / out spec / own) |
|---|---|---|---|
| P0 | `injectiveNotMemRange_of`, `pyth_of`, `window_*`, `pairing_self`, `dist_sq`, `fixed_of_eqv` | `injectiveNotMemRange` | (Span) `spanRangeIdentity` 3,651 / 697 / 8; (Chain) `spanRangeIdentity_2` 1,286 / 565 / 7; (DEqv) → P1c; (Opp) `existsIndRangeIdentity`+`matrixSpanRange` 1,464 / 643 / 38; (Lip) `matrixBound_28` 1,174 / 4 / 2; (EntAdd) `matrixIdentity_74` 1,051 / 374 / 2; (BoxNorm) `powEqMatrix` 427 / 0; (AsymRad) `castGtNeSec` 1,167 / 3 / 2; (WinMass) → P1d |
| P0' | `powEqFinrank_of`, `windowRadius_of` | `IsGoodRule.powEqFinrank`, `powEqMul_24` | (Span), (WinMass), (AsymRad) |
| P1a | `digitChain_of`, `ent_block`, `ent_insert`, `ent_emptyBlock`, `ent_allDigits`, `ent_det`, `boxSum_empty` | `spanRangeIdentity_2`, `zModEqSpan_2`, `zModIdentity_75`, `zModEqZero_4`, `zModIdentity_38`, `leAntisymmSetoidBoundEq` | (EntIndep) 792 / 291 / 0; (EntConst) `valueEqZero_20` 681 / 211 / 0; (BlockIndep) `indepZMod` 40 / 40 / 0; (DigitsDet) `xEqY_10` 4 / 4; (EntFlat) `zModStrictBound` 1,222 / 504 / 3; (FlatInsert) `spanIdentity_4` 57 / 5 / 0; (DigUnif) `zMod_17` 23 / 23 |
| P1b | `digitSpan_of`, `boxSum_box`, `boxSum_mem`, `pairing_boxSum`, `zero_box_zero`, `pairing_zero`, `pairing_symm` | `spanRangeIdentity`, `spanIdentity_5`, `matrixIdentity_40` | (DFlat) `PrimeDigitModel.flat` 3,622 / 669 / 0; (FlatShift) `shiftElimEq` 54 / 3 / 1; (DAdd) `PrimeDigitModel.add` 754 / 112 / 0; (DLow) `PrimeDigitModel.lowIdentity` 706 / 111 / 0; (DigitOrth) `matrixEqZero_3`+`indepZMod_2`+`eqvRefl` 3,088 / 635 / 2 |
| P1c | `digitEqv_of`, `smul_boxSum`, `boxSum_congr` | `spanRange_5` (eqv half) | (SmulBox) `isometrySmulLipschitzWithEq` 446 / 27; (SmulZero) `valueEqZero_4` 429 / 27; (DigUnif) |
| P1d | `windowMass_of` | `measureIdentity_2` + `indicatorBaseIdentity` | (MeasLog) 3,834 / 800 / 118; (WinInt) 6 / 6 / 5 |
| all | `injectiveNotMemRange_of_leaves` (P0+P1c), `injectiveNotMemRange_of_deep` (21 leaves) | | `pyth_imported` 3,959 / 924 / residue 0; `pyth_imported2` 3,948 / 913 / residue 0 |
