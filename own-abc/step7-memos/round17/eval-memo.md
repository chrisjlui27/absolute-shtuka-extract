# Step 7 round 17: `EvalSplit` outright, `ConstFilt`, `FibLim`

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R17Eval/Eval.lean` in /home/user/absolute-shtuka-extract (10,599 lines = round 16's
`S07R16Meet/Meet.lean` without its audit, namespaces renamed `S07R17Eval`/`S07R17Gram`/`S07R17Density`, commands
`#r17_*`, plus the round-17 part at the end). `lake env lean` compiles in 8 min 40 s, 0 errors, no `sorry`, no new
axiom. Audit: `own-abc/OwnAbc/S07R17Eval/audit-output.txt`. Not committed. Written incrementally; the status line is
the latest.*

**Status (final for this round).** (a) `EvalSplit` is **proved outright** — no hypothesis — from the structure fields
of the submodule system (`rel_add`, `rel_inf`, `rel_map`, `fin`) and Mathlib: 103/102 → **1/0**. With it
`MeetRankLim` = `SaturatedFamily.tendstoGt_2` is **70/0** (round 16: 109/39; release 190/120). Side results: round 13's
`RankNull` and round 9's `SupVal`/`SupValU` ours (0 beyond). (b) `ConstFilt` 285/3 → **282/0**; its constant-jet leaf
`JetConstPi` = `constIdentity` 210/127 → **99/16** (left: `SymInv`, left-invertibility of Sym^e g, 0 beyond under every
consumer). (b') The release constant filtration `stepConst_2` itself re-built with our proofs (`constF17`): its
finite-degree field `constEqZero` 151/68 → `constDeg17_of` 83/0, its left-constancy field `iocEqStep_2` 56/56 →
`leftConst17_of` 0/0; `ConstLim` 448/117 → **300/35**, `ConstGram` 449/49 → **425/34**. (c) `FibLim` 415/152 (round 16)
→ **300/37**; left: the generic L² pairing dictionary at `Unit` (`LayerCake`, `TopPair`, one-step pairing) and 5
definitional/equation lemmas. Every new layer: 0 release theorems cited under the strict `#r17_direct2` (40 layers),
0 beyond its statement's vocabulary except equation lemmas (`fibLim17_of`, `constLim17_of`: `natDegreeNeEval.eq_1`;
`constGram17_of`: also `valEq.eq_1`); axioms `propext`, `Classical.choice`, `Quot.sound`.
Consumers (release leaves plugged in for what is still open): `subLeDist` 446 → **438**, `addBound_8` 674 → **656**,
`phi_subLeDist_5/7` 977 → **948**, `phi_subLeDist_14` 828 → **800**, `matrixBound_3` 474 → 470. `lake env lean`
8 min 40 s, 0 errors.

## 1. Plain math (numbered; Lean names; ours in `S07R17Eval/Eval.lean`, namespace `OwnAbc.S07R17Gram`)

Notation as in round 16. M is a finite-mass submodule system over the field K: for each finite ι a lattice `M.Sub ι` of
K-submodules of W^ι (W a K-module), closed under ⊓, ⊔, images and preimages under K-matrices, with a relative length
`rel(A, B) ∈ [0, ∞]` satisfying `rel_add` (additivity along C ≤ B ≤ A), `rel_inf` (rel(A, A ⊓ B) = rel(A, B)), `rel_map`
(rel(tA ⊔ B, B) = rel(A, t⁻¹B)) and `fin` (rel(⊤_Unit, ⊥) < ∞); rk A = rel(A, ⊥) as a real number. For p ∈ K² \ 0,
ev_p = `monomialRow p (e+1)` : K^{e+1} → K evaluates a binary form of degree e at p, and ℓ_p = `linearMulMatrix p.2 (-p.1) e`
: K^e → K^{e+1} multiplies by the linear form p.2·X − p.1·Y vanishing at p.

### 1.(a) `EvalSplit` = `ValCastSuccValSuccTheory.comapSubmoduleEq` (release 103/102): **proved, 1/0**

**Statement** [`EvalSplit`, ours `evalSplit17`]: for A ⊆ W^{e+1} in the system, rk A = rk ev_p(A) + rk ℓ_p⁻¹(A).
This is rank–nullity for ev_p, whose kernel is ℓ_p·(forms of one degree less). Classical source: the exact sequence
0 → O(−1) → O → O_p → 0 on ℙ¹, i.e. Hartshorne II.6.18/Example 6.18.1 in degree e; for binary forms it is division
with remainder by a linear form (any commutative-algebra text, e.g. Lang, *Algebra* IV §1).

1. **Scalar facts** (K-matrices only, Mathlib):
   * ℓ_p is injective, even on W-valued forms for any K-module W [`lmulInj17_of`; release `comapSubmoduleEqBot_3` ←
     `matrixEqOne_15`]: (ℓy)_i = α·y_{i−1} + β·y_i with (α, β) = (p.2, −p.1) ≠ 0; if β ≠ 0 induct upwards on i, if
     β = 0 read y_j off (ℓy)_{j+1} = α·y_j.
   * ev_p ∘ ℓ_p = 0 [`evLin17_of`, from round 16's `evRow16_of`: ev_p^{e+1}·ℓ = ℓ(p)·ev_p^e and ℓ_p(p) = 0].
   * ev_p ≠ 0: a column s with ev_p·s = 1 [`evSec17_of`]: p.2 ≠ 0 gives the coefficient of Y^e, else p.1 ≠ 0 that of X^e.
   * Scalar exactness ker ev_p = im ℓ_p on K^{e+1} [`scalarExact17_of`]: im ℓ_p ⊆ ker ev_p, dim im ℓ_p = e (injective),
     dim ker ev_p = e + 1 − 1 (rank–nullity, ev_p onto K); equal dimensions.
   * **Splitting** [`splitMat17_of`]: matrices r, s with ℓ_p·r + s·ev_p = 1. (Columns of 1 − s·ev_p lie in ker ev_p =
     im ℓ_p; choose preimages column by column.) This is the only place choice is used.
2. **ker ev_p = im ℓ_p in the system** [`kerIm17_of`; release `submoduleSystemSub_2`, 91/24]: for W-valued x with
   ev_p x = 0, x = (ℓ r + s ev) x = ℓ(r x). So the exactness passes from K to any W by the splitting — no polynomial
   division (`matrixIdentity_30`, `xIdentity_61`, `ValInjValAddNatTheory`) is needed. ℓ_p⁻¹(0) = 0 [`lmulBot17_of`].
3. **Rank–nullity from the axioms** [`relSplit17_of`; release `rank_eq_rank_map_add_rank_inf_ker`, used via
   `comapSubmoduleInfCommEq`]: rel(A, ⊥) = rel(tA, ⊥) + rel(A ⊓ t⁻¹0, ⊥) in [0, ∞] — `rel_add` along ⊥ ≤ A ⊓ t⁻¹0 ≤ A,
   `rel_inf`, then `rel_map` with B = ⊥. Injective t preserve rel(·, ⊥) (`relInj17_of`, `rel_map`); A ⊓ im t =
   t(t⁻¹A) (`infIm17_of`, Mathlib `Submodule.map_comap_eq`).
4. **The ENNReal splitting** [`relEval17_of`]: rel(A, ⊥) = rel(ev_p A, ⊥) + rel(ℓ_p⁻¹A, ⊥) (3 with t = ev_p, then 2 and
   A ⊓ im ℓ = ℓ(ℓ⁻¹A), then injectivity of ℓ).
5. **Finiteness by the same sequence** [`relFin17_of`; release `RelAddEdistTheory.relDistinct`]: rel(A, ⊥) < ∞ for
   A ⊆ W^n, by induction on n along 4 at p = (0, 1): the value part is ≤ rel(⊤_Unit, ⊥) < ∞ (`fin`, monotonicity
   `relMono17_of` from `rel_add`), the rest lives in W^{n−1}; W^0 = 0. For any finite ι reindex to Fin n
   (`relFinAll17_of`).
6. `EvalSplit` = 4 + 5 + `ENNReal.toReal_add` [`evalSplit17`]. The same 3 + 5 give round 13's `RankNull`
   (rank–nullity for every matrix, [`rankNull17`]).

Technical note: inside these lemmas the `CompleteRankLattice` instance of `M.Sub ι` is switched off
(`attribute [-instance]`), so ⊥, ⊓, ≤ are the plain submodule ones; otherwise every closure picks up the instance's
66 release fields (`existsIsLUB_3`, `strictMono_rank`, …) although nothing about them is used. With it switched off
`evalSplit17` is 1/0 instead of 67/66.

7. **Continuity of the rank along increasing sequences** [`supValGen17_of`, any complete rank lattice; release
   `CompleteRankLattice.tendstoGtAtTop_7`]: the class field `up` gives b ≥ every a_n with val a_n → val b; then
   val(⨆ a_n) ≤ val b ≤ lim val a_n ≤ val(⨆ a_n). Instances: `SupValU` (round 16, at `Unit`, [`supValU17`]) and round 9's
   `SupVal` (at `Fin q`, [`supVal17`]).

**Consequence.** `MeetRankLim` = `meetRankLim_of (interp16_of evalSplit17 evalMul16_of) (fibreRank16_of evalSplit17
supValU17)` is **70/0**: summability of the meet excess, interpolation, fibre rank, evaluation splitting and rank
continuity are all ours; nothing beyond the vocabulary of the statement is used.

### 1.(b) `ConstFilt` = `SaturatedFiltration.stepConstEqY` + `stepConstIdentity` (285/3; own 66 under `addBound_8_r16`)

**Statement** [`ConstFilt`]: the constant filtration 𝔠_y of a finite-range datum y (`stepConst_2 y hy`, step a ↦ the
constant family y(a)) has fibres y and q-jets the constant jet C_q y = (y, …, y) [ours `constFilt17_of`: both are
stepwise statements, closed by round 16's structure-ext lemma `lext16_of`].
1. **Fibre of a constant family** [`constFibre17`; release `constEqS`]: (const S)(p) = ⨆_e ev_p(S^e) = S. ⊆: ev_p maps
   S^e into S (S is a K-submodule; `Submodule.sum_mem`); ⊇: at e = 1, ev_p is the identity (p.1⁰·p.2⁰ = 1).
2. **Powers are matrix-stable** [`piMapLe17_of`; release `ComapEqTruncTheory.truncLe`]: every K-matrix maps S^n into S^m.
3. **Constant jets** [`jetConstPi17_of`; release `SaturatedFamily.constIdentity`, 210/127]: S_q(const S) =
   ⨆_e trunc_q(Sym^e(g)⁻¹(S^e)) = S^q. ⊇: the term e = q (S^q ⊆ Sym^q(g)⁻¹S^q by 2; trunc_q,q = 1). ⊆: if N·Sym^e g = 1
   then Sym^e(g)⁻¹(S^e) ⊆ N(S^e) ⊆ S^e by 2, and trunc maps S^e into S^q by 2. **No rank count, no chart identity, no
   `JetRk`** (round 16's `jetConstPi_of` in `S07R16Upper` used `JetRk` + `PiRank` + `EqOfLeRank`; standalone it was
   351/268 there).
   Hypothesis left: **`SymInv`** — Sym^e g is left-invertible for det g ≠ 0 [release `matrixNeZero_2`; 16 beyond].
   Classically Sym^e is a functor (Sym^e(gh) = Sym^e h·Sym^e g, Sym^e 1 = 1), so Sym^e(g⁻¹) is the inverse; in the
   release this is `matrixIdentity_16`/`matrixEqOne_3` (`ValInjValAddNatTheory`, the substitution identity for binary
   forms). Under `ConstFilt` and all consumers `SymInv` costs **0** beyond vocabulary: the same lemmas are already inside
   the release *definition* of the jet filtration (`SaturatedFiltration.stepGt_21` proves well-formedness with
   `constIdentity`).
4. `ConstFilt` = 1 + 3 stepwise [`constFilt17_of`]: 282/0 (`constFilt_r17`), the same with release leaves 282/0
   (`constFilt_r17i`).

**Flag (where `ConstFilt`'s remaining cost under `addBound_8` sits).** Under `addBound_8_r17` the leaf `constFilt_r17`
still has **51 own** names outside the consumer's vocabulary (round 16: 66). None comes from our proof: they come from
the *statement*, i.e. from the release **definition** `SaturatedFiltration.stepConst_2`, whose well-formedness fields
are proved with release lemmas — `deg := (SaturatedFamily.constEqZero _).1` (finite degree of a constant family, via
the release `comapSubmoduleEq`/`tendstoNhdsUniqueEq` chain — exactly the `EvalSplit` chain we replaced),
`left := rangeStep_10.iocEqStep_2` (finite-range filtrations are locally constant on the left), `low/high :=
L2Filtration.stepInProof_2` (finite range ⇒ ⊤ and ⊥ are attained). `#r17_list` against the vocabulary of
`addBound_8`: `stepConst_2` alone brings 56 names. The consumers only use *some* constant filtration with fibres y and
constant jets, so we re-built it with our own field proofs — (b') below.

### 1.(b') Our constant filtration `constF17` (the release `stepConst_2` with our field proofs)

`constF17 y hy` has the same step function a ↦ const(y(a)) as `stepConst_2`; only the proofs of the structure fields
differ:
1. **finite degree of a constant family** [`constDeg17_of`; release `SaturatedFamily.constEqZero`, 151/68]: rk S^{e+1} =
   rk S^e + rk S [`piSucc17_of`: rank–nullity `rankNull17` for the last-coordinate projection t; t(S^{e+1}) = S, and
   S^{e+1} ∩ ker t is the injective image of S^e], so rk S^e = e·rk S, every increment is rk S, rk(const S) = rk S and
   e·rk(const S) − rk S^e = 0.
2. **left constancy of a finite-range filtration** [`leftConst17_of`; release `rangeStep_10.iocEqStep_2`, 56/56]: by the
   structure field `left`, y(a) = ⨅_{b<a} y(b); the values {y(b) : b < a} form a finite chain, so the infimum is
   attained at some a₁ < a (Mathlib `Set.Finite.exists_minimalFor'`), and y is constant on (a₁, a].
3. ⊤ and ⊥ attained: round 14's `support_of`; antitone: powers are monotone [`piMono17_of`].
4. `ConstLim`/`ConstGram`/`JetGeneric` restated over `constF17` [`ConstLim17`, `ConstGram17`; `constLim17_of`,
   `constGram17_of`, `jetGeneric17_of` = round 15's `constLim_of`/`constGram_of` and round 14's `jetGeneric_of` with
   `constF17` in place of `stepConst_2`; fibres and jets of `constF17` are y and C_q y stepwise by `ConstFibre`,
   `JetConstPi`]. `JetGeneric`'s statement does not mention the constant filtration, so the consumers are unchanged.

Effect: `ConstLim` 438/107 → 300/35, `ConstGram` 439/39 → 425/34, `JetGeneric` 609/217 → 601/209, `addBound_8`
664/220 → **656/212**, `phi_subLeDist_5/7` 951 → **948**.

**Flag (what this shows about the rest).** The gain under the consumers (8) is much smaller than `stepConst_2`'s 56,
because the same release names are still reached through another release **definition**:
`SaturatedFiltration.supportMemIdeal` (the jet filtration q ↦ S_q(c)), whose well-formedness proof `stepGt_21` uses
`SaturatedFamily.constIdentity` and `iSupMonoSubmoduleSystemLe_2`. Against `addBound_8`'s statement vocabulary this
definition alone brings **113** release names, among them the whole release `EvalSplit` chain (`comapSubmoduleEq`,
`submoduleSystemSub_2`, `comapSubmoduleEqBot_3`, `tendstoNhdsUniqueEq`), the `constIdentity` chain
(`ComapEqTruncTheory.constIdentity`, `ValInjValAddNatTheory.*`) and the chart algebra. None of it is used *by* our
proofs; it is the price of *naming* the release jet filtration. The same move as (b') — our own jet filtration
(same step function a ↦ S_q(c(a)); fields from `JetMono`, `JetTop`, the ⊥ jets, and the generic step-function
constructor `IsL2Filtration.lowInt` as an L² dictionary hypothesis) — would cut it, but the jet filtration is named in
`JetGeneric`, `JetNorm`, `JetGram`, `FiltLim`, `QLim` and the round-14 sandwich layers, so this is a refactor of those
statements, not a new leaf.

### 1.(c) `FibLim` = `SaturatedFiltration.tendstoGtMatrix_7` (release 428/165; round 16 415/152)

**Statement** [`FibLim`]: ⟨c(s), c'(s)⟩ → ⟨c, c'⟩_∞ cofinitely in s ∈ ℙ¹(K) for saturated filtrations c, c'.
1. `fibLim17_of` = round 15's `fibreLim_of` (the fibre pairing is a double step-integral of fibre-meet ranks, which
   converge by `MeetRankLim`) + `limEq_of` (the `limUnder` defining ⟨c, c'⟩_∞ is that limit) — round 16's `fibLim_of`
   (`S07R16Upper`), copied.
2. Family leaves, now ours (each 0 beyond; release figures in brackets):
   * `MeetLat` [`meetLat17`; `infLeLeftInfLeRightLe` …, 75/4]: the meet is piecewise, ≤ both, = the smaller one
     (structure ext by `cases`, `sfext17_of`).
   * `FibreMono` [`fibreMono17`; `iSupMonoSubmoduleSystemLe`, 72/4]: `iSup_mono` of `map_mono`.
   * `ConstFibre` [`constFibre17`; `constEqS`, 88/5]: (b)1.
   * `ConstBounds` [`constBounds17`; `MonotoneOnToRealTheory.constBound(_2)`, 90/6]: graded pieces of const ⊤/⊥ are
     ⊤/⊥ (round 16's `piTop16_of`, `piBot16_of`).
   * `FibreRank`, `MeetRankLim`: (a).
3. **Where it stops.** `fibLim_r17` is 300/37. The 37 beyond: ~30 are the generic L² pairing dictionary at
   L = `M.Sub Unit` — `LayerCake` (`L2Filtration.integrableGtStep_2`, `integrableEqStep`; 195/17), `TopPair`
   (`topIdentity_3`; 198/20), one-step pairing ⟨1_S, 1_T⟩ = rk(S ⊓ T) (`matrixIdentity_29`; 252/15) — plus
   `GradedFamily.IsSaturated.degreeOfLeN`/`comapSubmoduleIdentity_3` (inside the *definition* of the meet of two
   families) and the equation lemmas `conePairing.eq_1`, `radius.eq_1`, `natDegreeNeEval.eq_1`. Nothing arithmetic is
   left in `FibLim`. (Round 13 proved the one-step pairing at `Fin q` from `MomDist`/`MomZero`/`StepForm`; the same
   `oneStepPair_of` at `Unit` would only move it to those release leaves.)

## 2. Status table (closure / beyond the statement's vocabulary; `#r17_rows`)

| piece | release | round 16 | **round 17** | Lean (ours) |
|---|---|---|---|---|
| `EvalSplit` (`comapSubmoduleEq`) | 103 / 102 | leaf | **1 / 0** | `evalSplit17` (no hypotheses) |
| … ker ev = im ℓ (`submoduleSystemSub_2`) | 91 / 24 | — | **1 / 0** | `kerIm17_of` |
| … ℓ injective (`comapSubmoduleEqBot_3`) | 78 / 11 | — | **1 / 0** | `lmulBot17_of` |
| … rank–nullity (`rank_eq_rank_map_add_rank_inf_ker` / `RankNull`) | 68 / 1 | leaf | **67 / 0** | `rankNull17` |
| `SupValU` / `SupVal` (`tendstoGtAtTop_7`) | 70 / 3 | leaf | **67 / 0** | `supValU17`, `supVal17` |
| **`MeetRankLim`** (`SaturatedFamily.tendstoGt_2`) | 190 / 120 | 109 / 39 | **70 / 0** | `meetRankLim_r17` |
| `FibreRank` (`tendstoNhdsUniqueEq`) | 128 / 61 | 106 / 39 | **67 / 0** | `fibreRank_r17` |
| `Interp0` (`rangeBound_14`) | 128 / 127 | 103 / 102 | 67 / 66 (statement vocabulary 1; the 66 are the rank-lattice instance, inside `MeetRankLim`'s vocabulary) | `interp0_r17` |
| `ConstFilt` (`stepConstEqY`, `stepConstIdentity`) | 285 / 3 | leaf | **282 / 0** | `constFilt_r17` |
| `JetConstPi` (`constIdentity`) | 210 / 127 | (Upper: 351/268 standalone) | **99 / 16** (`SymInv`) | `jetConstPi_r17` |
| `ConstFibre` (`constEqS`) | 88 / 5 | leaf | **83 / 0** | `constFibre17` |
| finite degree of const S (`constEqZero`) | 151 / 68 | (inside `stepConst_2`) | **83 / 0** | `constDeg17_of` |
| finite-range left constancy (`rangeStep_10.iocEqStep_2`) | 56 / 56 | (inside `stepConst_2`) | **0 / 0** | `leftConst17_of` |
| `ConstLim` (`tendstoGtMatrix_21`) | — | 448 / 117 | **300 / 35** (on `constF17`; 438/107 on `stepConst_2`) | `constLim_r17` (`_r17s`) |
| `ConstGram` | — | 449 / 49 | **425 / 34** (439/39 on `stepConst_2`) | `constGram_r17` (`_r17s`) |
| `JetGeneric` (`matrixBound_7`-type) | — | 619 / 227 | **601 / 209** (609/217 on `stepConst_2`) | `jetGeneric_r17` (`_r17s`) |
| **`FibLim`** (`tendstoGtMatrix_7`) | 428 / 165 | 415 / 152 (recomputed here: 341 / 78) | **300 / 37** | `fibLim_r17` |
| `MeetLat`, `FibreMono`, `ConstBounds` | 75/4, 72/4, 90/6 | leaves | **71/0, 68/0, 84/0** | `meetLat17`, `fibreMono17`, `constBounds17` |
| `PairEq` (`matrixIdentity_123`) | — | 755 / 278 (r15) | **730 / 253** | `pairEq_r17` |
| `SaturatedFiltration.subLeDist` | 743 / 460 | 446 / 163 | **438 / 155** | `subLeDist_r17` |
| `SaturatedFiltration.addBound_8` | 806 / 362 | 674 / 230 | **656 / 212** | `addBound_8_r17` |
| `SaturatedFiltration.matrixBound_3` | 690 / 407 | 474 / 191 | **470 / 187** | `matrixBound_3_r17` |
| `tendstoGtAtTop_33` | 665 / 272 | 432 / 39 | **428 / 35** | `tendstoGtAtTop_33_r17` |
| `constSubmonoidEndEq` (Φ') | 888 / 401 | 516 / 29 | **512 / 25** | `constSubmonoidEndEq_r17` |
| **`phi_subLeDist_5` / `_7`** | 1,152 | 977 / 498 | **948 / 469** | `phi_subLeDist_5_r17`, `_7_r17` |
| **`phi_subLeDist_14`** | 958 | 828 / 341 | **800 / 313** | `phi_subLeDist_14_r17` |

("round 16" = round 16's Meet-half composites, recomputed in this file; `fibLim_r16x` = round 16's `fibLim_of` on
round 16's leaves, 341/78 — the STEP7 figure 415/152 was with `meetRankLim_imported`.) Round 13's family leaves with
`RankNull`/`SupVal` ours (`famQLim_r17`, `compat_r17`) have the same size as before (326, 479): those two leaves were
already inside the vocabulary there.

## 3. Hypotheses left in the round-17 layers (all explicit)

| hypothesis | release leaf | closure / beyond | what it is |
|---|---|---|---|
| `SymInv` | `BinaryForms.matrixNeZero_2` (+ Mathlib `nonsing_inv_mul`) | 16 / 16 (0 under every consumer) | Sym^e g left-invertible for det g ≠ 0 (functoriality of Sym^e) |
| `LayerCake`, `TopPair` at `Unit` | `L2Filtration.integrableGtStep_2`/`integrableEqStep`, `topIdentity_3` | 195/17, 198/20 | generic L² pairing dictionary |
| one-step pairing at `Unit` (`ospU`) | `L2Filtration.matrixIdentity_29` | 252 / 15 | ⟨1_S, 1_T⟩ = rk(S ⊓ T) |
| `ConePairCof`, `JetUpper`, `csL`, `jetSuper`, `jetBox`, density | (other pieces) | unchanged | not touched |

## 4. Corrections and flags

1. **`EvalSplit` is not a deep leaf.** Round 16 called it "the one real leaf left under (a)", "genuinely a fact about
   the system's comap/map calculus". It is: the scalar exact sequence 0 → K^e → K^{e+1} → K → 0 *splits* (linear algebra
   over a field), and a split exact sequence of K-matrices stays exact after ⊗W for every K-module W — so ker ev = im ℓ
   holds in every submodule system with no property of the system used at all; the rank statement is then the axiom
   `rel_map` (+ `rel_add`, `rel_inf`). The release proof's polynomial machinery (`matrixIdentity_30`, `xIdentity_61`,
   `ValInjValAddNatTheory`, 24 beyond) and the separate finiteness theory (`RelAddEdistTheory.relDistinct`) are not
   needed: finiteness of rel(·, ⊥) on W^n follows by induction along the same split sequence from `fin` alone.
2. **The arithmetic of the Gram theory is now 0 beyond vocabulary.** `MeetRankLim` 70/0: every name in its closure is
   reached by its statement (saturated families, fibres, ranks, degrees). Round 15's "only non-formal input of the Gram
   theory" is entirely ours.
3. **What is left under the consumers is mostly definitions, not proofs.** `constFilt_r17` (proof 0 beyond) still showed
   51 own names under `addBound_8` before (b'); they were in the release definition `stepConst_2`. After (b') the
   residue of that kind is concentrated in `SaturatedFiltration.supportMemIdeal` (113 names outside `addBound_8`'s
   vocabulary, (b') flag). Measuring "ours" by closures counts the well-formedness proofs inside every release
   definition a layer names; replacing a definition by an own one with the same data is the lever from here on.
4. `RankNull` (round 13) and `SupVal` (round 9) ours changes nothing in `famQLim`/`compat` (326, 479): those leaves were
   already inside the vocabulary there.
5. `Interp0` (interpolation, round 16's `interp16_of`) measures 67/66 standalone: its statement's vocabulary is 1 and
   the 66 are the rank-lattice instance's fields used by `rank16_mono`; under `MeetRankLim` they are vocabulary. (The
   `attribute [-instance]` trick of 1.(a) would remove them standalone too.)
6. Round 16's FibLim figure 415/152 was with `meetRankLim_imported`; on round 16's own leaves it is 341/78
   (`fibLim_r16x`).

## 5. Ranked residue after round 17 (smallest sub-lemmas first)

1. **`SymInv`** (16, 0 under consumers): functoriality of Sym^e (Sym^e(gh) = Sym^e h·Sym^e g) — the substitution
   identity for binary forms, or directly: Σ x_j (ax+b)^j (cx+d)^{e−1−j} = 0 ⇒ x = 0 for ad − bc ≠ 0 (evaluate at the
   root of one linear form, divide, induct). ~80 lines of Mathlib polynomial work; only worth it standalone.
2. **The L² pairing dictionary at `Unit`** (`LayerCake`, `TopPair`, one-step pairing; ~30 beyond, the whole residue of
   `FibLim`): generic step-function/L² facts about `conePairing`; round 13 proved the one-step pairing at `Fin q` from
   `MomDist`/`MomZero`/`StepForm` (themselves release) — same status.
3. **Own jet filtration** (the (b') flag): replace `SaturatedFiltration.supportMemIdeal` by a filtration with the same
   step function and our field proofs; 113 names outside `addBound_8`'s vocabulary sit in that definition. Needs the
   generic constructor `IsL2Filtration.lowInt` as a hypothesis and restating `JetGeneric`/`JetNorm`/`JetGram`/`FiltLim`.
4. Unchanged, other pieces: `ConePairCof` (720/249 outside `phi_7`'s vocabulary), `csL` (166), `JetUpper` (123),
   `jetSuper`/`jetBox` (18/29 own), density `densePairs_r14` (8 own), `finUpper` (8 own).

Under `phi_subLeDist_7_r17` (948/469) the own contributions of `fibLim_r17`, `meetRankLim_r17`, `famQLim_r17`,
`compat_r17` are now **0**, `satSuper_r17` 1 (round 16: 43).
