# Step 7, round 23: the realisation step `OnePointFlagTheory.stepEqOnePoint`

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R23Real/Real.lean` (1,291 lines, of which 412 are copied tools; compiles in
21 s; axioms of `Plug.stepEqOnePoint'`: propext, Classical.choice, Quot.sound). Audit: `S07R23Real/audit-output.txt`.*

## Verdict (answer first)

**Known in kind. It is not new as mathematics. Each of its three parts has a classical counterpart, and what is new is
how the parts are put together and the setting.** Read completely, the realisation splits into three statements, and
I can name the closest classical source for each:

| part | Lean | what it says | closest classical source | what differs |
|---|---|---|---|---|
| **(I) integrality** | `OnePointTopPlaceData.stepBoundInProof_2` | the place condition (the 3-point fibre at 1 reproduces L(1)) **at every Frobenius scale p^e** ⇒ the divided-power torus operators D_n = Σ_i C(−i−1,n)·π_i lower L(1) by n/p^j | **Katz's theorem** (Gieseker 1975, *Flat vector bundles and the fundamental group in non-zero characteristics*, Ann. SNS Pisa 2, Thm 1.3): compatibility with every Frobenius descent ⇔ a stratification (action of all divided-power differential operators). Mechanism = **Lucas's theorem**: ∂^{[p^q n]}(F(t^{p^q})) = (∂^{[n]}F)(t^{p^q}) | Katz and Gieseker work with sheaves on a smooth variety. Here the "variety" is the torus orbit t ↦ λ(t)·L(1), and the data are a family of continuous-rank filtrations seen through a 3-point modification of the trivial bundle on P¹. The Frobenius-descent data is an **inequality** at each scale (radius defect ≤ E·Λ), not an isomorphism. So the estimate (Riemann–Roch defect + pigeonhole + Lucas window) is our own |
| **(U) unipotents** | `existsStab` (via `IdemStabTheory.appBound`), `subBound_24` | a filtration P opposite to W_< (the weight filtration), on which **all** D_n act by transversality (D_n P(j) ⊂ P(j−n)), is P = u(1)·W_≥ with u(α) = Σ α^l U_l, **U_m U_l = C(l+m,l) U_{l+m}** (a G_a-action normalised by the torus = a B-module) | char 0: **Griffiths transversality for a nilpotent orbit** (Schmid 1973; Cattani–Kaplan–Schmid): a torus-orbit of filtrations is horizontal iff F = exp(N)·F₀ with N of pure degree 1. Char p: **G_a-actions ⇔ locally finite iterative higher (Hasse–Schmidt) derivations** (Miyanishi; Jantzen *RAGS* I.7.8: Dist(G_a) has basis X^{(n)}, X^{(m)}X^{(n)} = C(m+n,n)X^{(m+n)}); B-modules = graded modules + divided-power raising operators (Jantzen II.1, Cline–Parshall–Scott) | none of these sources states "divided-power transversality of one filtration under the torus ⇒ the filtration is a divided-power unipotent translate". The proof is short and elementary (`divided_power`, below). I found no citation for it as stated |
| **(E) extension** | `SubalgebraEndUZeroStabData.stepLePow` | (B-data u, B⁻-data v, torus, with the Weyl relation `join`) ⇒ an SL₂(K)-representation | **Steinberg's presentation of SL₂ over a field** (Steinberg, *Lectures on Chevalley groups*, 1967, §6, rank-one case: relations x(s)x(t)=x(s+t), w(t)x_α(u)w(t)⁻¹ = x_{−α}(−t⁻²u), h(s)h(t)=h(st)), which is exactly `existsSpecialLinearGroup` | **classical**. The Weyl-conjugation relations `morGtIdentity_17/13` are proved from `join` and the rigidity of unipotents that fix both flags (`submonoidInProof_5.cEqOne`) |

Round 22 said "no classical source". **Correction: the three ingredients are classical in kind (Katz–Gieseker
plus Lucas, Hasse–Schmidt/G_a-actions plus Griffiths transversality, Steinberg's presentation). I found no source for
their combination: "a P¹-family of opposite filtrations whose 3-point fibre reproduces itself at every Frobenius scale
is (at scale p^{−j}) the orbit family of an SL₂-representation".** The search that came closest without matching it:
dormant opers of higher level (Wakabayashi, arXiv:2201.11266: dormant PGL₂-opers on the 3-pointed P¹ via
D^{(N)}-modules, i.e. divided-power differential operators of level N). That paper has the same three features
(divided powers, all Frobenius levels, 3 points on P¹), but its objects are opers (one flag on a bundle with a
connection), not P¹-families of filtrations, and it states no realisation theorem. Other searches checked and not
matching: Weyl modules / Sym^n vs Γ^n (Carter–Cline, Doty), the Steinberg tensor product theorem, Kempf vanishing,
Mehta–Ramanathan, Fontaine–Laffaille, Jacobson–Morozov over Z_(p). Those concern representations, not the
characterisation of a filtration family. Frobenius pull-back of parabolic bundles (arXiv:2408.12267) is the right
neighbourhood (round 22's fibre computation) but not this statement.

**Lean.** Every layer of the realisation is now ours down to named, vocabulary-level or classical leaves. `stepEqOnePoint_of`
(10 Facts structures, 64 fields) cites **0 release theorems under the strict check** and is **0 beyond vocabulary**
apart from 3 definition equations. The Lucas window identity, Pascal and Vandermonde are proved **from Mathlib
alone**. The divided-power heart of (U) (`divided_power`, `ga_action`) is ours on top of operator plumbing.

## Status

Closure = repository theorems in the closure. "Outside core" = outside closure(`massSubgroupZMod`) = 6,619.

| piece | before (closure / outside core / own) | now: `*_of` closure / beyond vocabulary (strict: cited) | drop-in (closure / outside core) | Facts |
|---|---|---|---|---|
| `OnePointFlagTheory.stepEqOnePoint` | 1,508 / 283 / — | `stepEqOnePoint_of` 766 / 3 eq-lemmas (0) | `stepEqOnePoint'` 1,471 / **246** | `RealFacts` (10 structures) |
| `OnePointTopPlaceData.stepBoundInProof_2` (I) | 1,317 / 131 / 82 | `stepBoundTop_of` 734 / 2 eq-lemmas (0) | `stepBoundTop'` 1,365 / 143 (bundle effect: `FlagFacts` carries `existsStepStab`) | `FlagFacts` 6 |
| ↳ `SubringGenEvalCanData.stepBoundInProof_2` | 771 / 124 / 120 | `stepBoundGen_of` 596 / 2 (0) | `stepBoundGen'` 762 | `SmallFacts` 3 |
| ↳ `relLeNotInPrime` | 762 / 118 / 116 | `relLeNotInPrime_of` 596 / 2 (0) | `relLeNotInPrime'` | `ScaleFacts` 1 |
| ↳ `relLeLab` | 728 / 113 / 108 | `relLeLab_of` 596 / 2 (0) | `relLeLab'` 721 | `DefectFacts` 10 |
| ↳ `valLeNotInPrime` | 223 / 74 / 68 | `valLeNotInPrime_of` 164 / 1 eq-lemma (0) | `valLeNotInPrime'` 217 | `WindowFacts` 4 |
| ↳ `powIdentity_320` (+ `_115`, `_128`, `_219`, `_88`) | 6 / 6 / 6 | **`Bin.window` Mathlib only**: 1 / 1 (`stabInProof_2.eq_1`) (0) | `powIdentity320'` | — |
| `SubalgebraEndUZeroStabData.stepLePow` (E) | 269 / 115 / 68 | `stepLePowSL_of`, `idealBound2_of` 196 / **0** (0) | `stepLePowSL'` 267 / 113 | `ExtendFacts` 8 |
| `existsStab` (U) | 280 / 113 / 44 | `existsStab_of` 165 / 1 eq-lemma (0) | `existsStab'` 271 / 104 | `RevFacts` 4 |
| ↳ `IdemStabTheory.appBound` | 274 / 107 / 74 | `appBound_of` 164 / 1 (0); **`divided_power`, `ga_action`, `torus_scale`, `hasse_entry` ours** | `appBound'` 266 | `CalcFacts` 13, `GraphFacts` 11 |
| `subBound_24` | 189 / 48 / 14 | `subBound24_of` 163 / **0** (0); Pascal, Vandermonde Mathlib only | `subBound24'` 176 / **35** | `DiagFacts` 4 |

"Beyond vocabulary" entries are definition equations only (`homogeneousComponentMemV.eq_1`, `stabInProof_2.eq_1`,
`SubringGenEvalCanData.idealMvPolynomial_2.eq_1`).

**Consumers** (closure; run M2; "plugged" = the 12 drop-ins substituted with release leaves in the Facts; "leaves
blocked" = the 64 Facts fields treated as ours):

| consumer | release | plugged | leaves blocked |
|---|---|---|---|
| `stepEqOnePoint` | 1,508 | 1,471 | 724 (beyond vocabulary **28**) |
| `hLMonoFibreGt` | 2,854 | 2,819 | 2,630 |
| `castGtNeSec` | 8,008 | 7,973 | 7,804 |

With every leaf blocked, `stepEqOnePoint`'s closure is its vocabulary plus 28, so all its weight now sits in named leaves.

## Plain math (numbered; self-contained; Lean names)

**Setting.** K algebraically closed of characteristic p. V = a finite-mass module (`FiniteMassSubmoduleSystem`; think
of a finite-dimensional K-space with ranks in ℝ). A *filtration* L is a decreasing ℝ-indexed family of subspaces
L_β (`OneCoordFiltration`, `.step β`). A family L : P¹(K) → filtrations is **top-place** (`OnePointTopPlaceData p L`)
if (top) L(s), L(s′) are opposite (L_β(s) ⊕ L_{−β}(s′) = V at continuity points) for s ≠ s′ in P¹(F_p), and (place)
for every s ∈ P¹(F_p), L(s) is the Frobenius-limit fibre at s of the trivial bundle V ⊗ O_{P¹} modified at 0, 1, ∞
by L(0), L(1), L(∞) (`frobeniusLimit`). The family is **atomless** at 0, 1 (`OnePointCondition_2`): the jump
measures of L(0), L(1) have no atoms. A *grading* G = (π_i)_{i∈ℤ} is a complete family of orthogonal idempotents
(`SubalgebraEndIdemSupportIdentityData_2`), with W_{≥i} = ⊕_{l≥i}V_l (`oneLeFinrank`) and W_{<i} = ⊕_{l<i}V_l
(`valuationStrictBound_2`). For f : ℤ → K, diag(f) = Σ f(i)π_i (`instMulIdentityCard`). The **divided-power torus
weights** are c_{a,b,n}(i) = C(a·i + b, n) (`stabInProof_2 K a b n`). Note that C(−i−1, n) is the coefficient of
(t−1)^n in t^{−i−1}, so diag(C(−i−1,n)) is the n-th Hasse derivative at t = 1 of the cocharacter t ↦ Σ t^{−i−1}π_i.

**Theorem (realisation, `stepEqOnePoint`).** If L is atomless and top-place, then for every j there is an SL₂(K)-representation ρ
(`SpecialLinearGroupSubalgebraEndOne`) with torus t ↦ diag(t^{−2i−1}), upper unipotent u(α), lower unipotent v(β), such that
L(0)_{i/p^j} = W_{≥i}, L(1)_{i/p^j} = u(1)·W_{≥i}, L(∞)_{−i/p^j} = W_{<i}, and every ∞-admissible y is ρ-stable.

**R0 (apartment, `existsStepStab`).** L(0), L(∞) are opposite, so there is a grading G with W_{≥i} = L(0)_{i/p^j} and
W_{<i} = L(∞)_{−i/p^j}. Atomlessness makes the rounding to p^{−j}ℤ exact. Set P(i) := L(1)_{i/p^j}. Opposition of L(1)
with L(∞) and with L(0) gives P(i) ⊕ W_{<i} = V and P(i) ⊕ W_{≥−i} = V (`isComplLinearMap`).

**I. Integrality (`stepBoundTop_of` → `stepBoundGen_of` → `relLeNotInPrime_of` → `relLeLab_of` → `valLeNotInPrime_of`).**
Claim: diag(C(−i−1, n))·P(j) ⊂ P(j − n) for all n, j.
- I1 (sections). At an integer scale Λ, truncate ΛL(0), ΛL(∞) (shifted by 1), ΛL(1) at ±R (`SubringGenEvalCanData.lab`).
  A section of degree e of the 3-point modification is a binary form Σ f_i x^i y^{e−1−i} with f_i ∈ (order at 0)
  A_i ∩ (order at ∞) A′_{e−1−i}, whose Hasse coefficients at t = 1, co_j(f) = Σ_i C(i, j) f_i, lie in P(l − j)
  (`mvPowerSeries_2`, `subIff_18`). Val(e, l) = {Σ f_i} is the subspace of its values at (1:1) (`Val`, `valBound`:
  Val ⊂ P(l)).
- I2 (Riemann–Roch defect, leaf `ComplIsComplStepRevData.scalarColumnImageStrictBound`). ‖x₁‖² − ‖fibre at 1‖² =
  2Σ_e logDet(e+1) (`rangeEqPow_3`). Every logDet is ≥ 0 and dominates Σ_s (rank P − rank Val) on a diagonal
  (`rangeLeLogDet`). By pigeonhole there is a window (s₀ + a, u + 1), with a, u < W, where
  W²·(rank P − rank Val) ≤ defect/2.
- I3 (Lucas window, **ours: `Bin.window`**). If R = p^q·p^J·k and n < p^J, then for i in the H-th window
  [p^q(p^J k − H − 1), p^q(p^J k − H)) we have C(i, p^q n) ≡ C(−H−1, n) mod p. Proof: Lucas, C(i, p^q n) ≡ C(⌊i/p^q⌋, n),
  and ⌊i/p^q⌋ ≡ −H−1 mod p^J (`lucas_nat`, `lucas_int`, `choose_add_pow_mul`).
- I4 (slab comparison, leaf `sumMemNotInPrime`). For y = Σ f_i ∈ Val: on each slab H ∈ [−N, N), every term f_i is in
  the upper part W_{≥H+1}, or in the L′-part, or its coefficient C(i, p^q n) equals C(−H−1, n) (I3). Hence
  diag(C(−i−1,n))·y − co_{p^q n}(f) lies in the small space notInPrime (`valLeNotInPrime_of`), and so
  diag(C(−i−1,n))·Val(·, l) ⊂ P(l − p^q n) + notInPrime.
- I5 (scale, `relLeLab_of`, `relLeNotInPrime_of`). Take Λ = p^{j+a+b}, W = p^b, and the window from I2. Then
  rel(D_n P_β, P_{β−nh−p^{−(j+a)}}) ≤ E·Λ/W² + rank notInPrime = E·p^{j+a}/p^b + rank notInPrime. The place
  condition **at scale Λ = p^{j+a+b}** gives defect ≤ E·Λ (leaf `labLeMul`). Let b → ∞.
- I6 (limits, `stepBoundGen_of`). Atomlessness of L(0) makes rank notInPrime ≤ ε for small θ (leaf
  `notInPrimeBound_2`). Let θ = p^{−(j+a)} → 0 and ε → 0. Left-continuity of L(1) finishes the proof. The place
  condition enters as the 3-point fibre bound (leaf `distBound_21`).

**S. The two other families (`subBound24_of`, ours).** Pascal C(−i, n+1) = C(−i−1, n) + C(−i−1, n+1) (`Bin.pascal`) and
Vandermonde at 0, C(i+1, n+1) = −Σ_{a≤n} C(i+1, a)·C(−i−1, n+1−a) (`Bin.vandermonde`), with diag a ring map (`DiagFacts`).
Together they turn the I-transversality into transversality for C(−i, n) and C(i+1, n).

**U. Divided-power unipotents (`existsStab_of` → `appBound_of`; heart ours).**
- U1 (regrading, leaf `algebraMapMemCardIdentity`). P(i) ⊕ W_{<i} = V gives a second grading G′ with W′_{≥i} = P(i)
  and W′_{<i} = W_{<i}. Then u := Σ π′_i π_i is unipotent upper triangular (u_{ab} := π_a u π_b = 0 for b < a,
  u_{aa} = π_a), with u·W_{≥i} = P(i) and inverse w.
- U2 (**`hasse_entry`**). D_n(u) := Σ_{p+q=n} diag(C(−i,p))·u·diag(C(i,q)) has entries
  π_a D_n(u) π_b = C(b−a, n)·u_{ab}. This is the n-th Hasse derivative at t = 1 of t ↦ λ(t)⁻¹ u λ(t).
- U3 (**`divided_power`**). By S, D_n(u)·W_{≥j} ⊂ P(j−n), so w·D_n(u) lowers W by n. Comparing entries gives
  **u_{a,b−n}·u_{b−n,b} = C(b−a, n)·u_{ab}**.
- U4 (**`torus_scale`, `ga_action`**). u(α) with entries α^{b−a}u_{ab} (= λ-conjugate of u) satisfies
  u(α+β) = u(α)u(β) by U3 and the binomial theorem. So U_l := Σ_j u_{j−l,j} satisfies U_mU_l = C(l+m,l)U_{l+m}
  (release `StabOff.mul`), and α ↦ u(α) is a G_a-action normalised by the torus.
- U5 (`existsStab_of`). The same construction for P against W_{≥−·}, done in the reversed grading π′_i = π_{−i−1}
  (`RevFacts`), gives v(β). The `join` u(1)·W_{≥i} = v(1)·W_{<−i} holds by construction.

**E. Extension (`stepLePowSL_of` → `idealBound2_of`).** n(t) := u(t)v(−t⁻¹)u(t) satisfies n(t)u(a)n(t)⁻¹ = v(−a/t²) and
n(t)v(b)n(t)⁻¹ = u(−t²b) (leaves `morGtIdentity_17/13`: both sides fix both flags and are unipotent, so they are
equal), and h(t) = n(t)n(1)⁻¹ = diag(t^{−2i−1}) (leaf `mulEqTor`), so h is multiplicative. Steinberg's presentation
(leaf `existsSpecialLinearGroup`) then gives ρ : SL₂(K) → GL(V).

**R1 (`stepEqOnePoint_of`).** Assemble R0, I, S, U, E. ∞-admissible y are stable under π_i, U_l, V_l
(`sEqStep_2`, `PairingsCancelAt.symm`, `existsStepStab`'s stability clause). ∎

## Corrections to round 22

1. **"No classical source" → "known in kind".** (E) is Steinberg's presentation (classical). (U) is the char-p,
   divided-power form of horizontality of a nilpotent orbit (Griffiths–Schmid), with G_a-actions given as iterative
   Hasse–Schmidt derivations (Miyanishi; Jantzen I.7). (I) is a Katz–Gieseker-type "all Frobenius levels ⇒ all
   divided powers" argument, run through Lucas's theorem. What has no source is the combined characterisation and
   the quantitative form (a defect inequality at each scale instead of an isomorphism of descents).
2. Round 22's sizes are confirmed (283 outside core; leaves 82/68/44/14 own). But round 22 treated `stepLePow` as
   an SL₂-extension leaf. Read completely, it is the classical Steinberg step. Its 115 outside core sit in the
   Weyl-conjugation identities (`morGtIdentity_17/13`, `mulEqTor`, 102–105 each, sharing 92–102), not in the
   presentation (`existsSpecialLinearGroup` 3).
3. The integrality leaf's weight (82 own) is not "binomial integrality". It is the **Riemann–Roch defect + window
   pigeonhole** (`scalarColumnImageStrictBound` 31 own) and the **slab comparison** (`sumMemNotInPrime` 13 own). The
   binomial/Lucas part (6) is now Mathlib-only.

## Ranked residue (smallest sub-lemmas still imported; outside core / own among these 13, run M1)

1. **Weyl conjugation** `SubalgebraEndUZeroStabData.morGtIdentity_17` / `_13` / `mulEqTor` (102 / 105 / 96 outside
   core; 0 / 3 / 4 own). These are rigidity of unipotents fixing two opposite flags, plus torus bookkeeping. Classical
   in content; the shared ~90 is the grading calculus (`stabIff_2` 62, `existsStepStab` 70).
2. **Riemann–Roch defect** `ComplIsComplStepRevData.scalarColumnImageStrictBound` (36 / 31 own). The sum of section
   defects equals half the radius drop; pigeonhole on a W-window.
3. **Slab comparison** `sumMemNotInPrime` (63 / 13 own), and **regrading** `IdemStabTheory.algebraMapMemCardIdentity`
   (68 / 11 own), `mulIdentityISupCongrEq` (57 / 8).
4. Small: `labLeMul` 6, `notInPrimeBound_2` 6, `distBound_21` 5, `existsStepStab` 3, `existsSpecialLinearGroup` 2.
   The union of the residual leaves outside core is 222.

Next (if wanted): prove the Weyl-conjugation block (item 1) on our side. It is a finite computation in the
`SubalgebraEndUZeroStabData` vocabulary and would remove ~100 from every SL₂ consumer.

## Log
- M0 (2.5 min): `#r23_deps` of `stepEqOnePoint` and every leaf down to `valLeNotInPrime`, `idealBound_2`, `appBound`.
- Lean drafts in /tmp/r23 (each 7–20 s): Lucas/binomials (first try); `subBound24_of`; `divided_power` + `ga_action`
  + `appBound_of` + `existsStab_of` (two universe fixes, `LowOrbitRangeActionData` namespace); `idealBound2_of`
  (`open Matrix`); the integrality chain (one coercion fix); `stepEqOnePoint_of`; plugs.
- M1: strict check found `Stab.mul` cited directly, which is now the field `GraphFacts.stabMul`. The tools' `add`
  keyword clashed with field names, so I renamed the `DiagFacts` fields to `dAdd`/`dMul`/`dOne`/`dSmul` and
  `Lowers.add` to `Lowers.plus`.
- M2/M3 (2.5 min each): strict 0 for every `*_of`; closures; consumers; `#r23_block` of drop-ins.
- Final `Real.lean` compiles (`lake env lean`, 21 s, no warnings); constant names checked by `#check`.
