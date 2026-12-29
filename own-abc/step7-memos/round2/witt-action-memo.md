# Step 7, round 2, piece 2: the approximate Witt action under the pinch

*Dec 29 2026. Piece 2 of `own-abc/STEP7.md`: `CardSubMembershipCondition.existsAtTop` (raw 3,211 / +2,190).
Lean: `own-abc/OwnAbc/S07R2Witt/` in /home/user/absolute-shtuka-extract (`WittAction.lean`, `FunCalc.lean`,
`audit-output.txt`). Written incrementally; a section marked (in progress) is not final.*

Node numbers are those of `human-proof-6-11/resists/step7-pinches.md` §5 (the 21-node path).

## 0. Status table

Sizes: raw = release theorems in the closure; +proof = added beyond the statement's vocabulary, both measured in one
run of `WittAction.lean` / `FunCalc.lean` / `Sizes.lean` (see the caveat in §11: +proof of a release theorem depends on
the file's imports; round 1 measured `existsAtTop` at 3,211 / +2,190, the same theorem measures 3,211 / +1,805 with the
imports of these files; raw is stable). "ours" = our proof adds **0** release theorems beyond its vocabulary
(`#audit_proof`), deeper facts are explicit hypotheses, and a `Check.*_imported` theorem applies it to the release
statements (so every hypothesis is exactly a release statement).

| node / part | release name | before (raw / +proof) | now | Lean (ours) |
|---|---|---|---|---|
| 20 product over blocks | `CardSubMembershipCondition.existsAtTop` | 3,211 / 1,805, imported leaf | **ours** | `WittAction: existsAtTop_of` |
| 19 one block | `existsAtTop_2` | 2,986 / 2,375* | **ours** | `existsAtTop_2_of` |
| 18 cocycle / integer points | `wittVectorSubfield_3`, `neZeroPowNeZero` | 2,943 / 2,098*, 2,945 / 2,100* | **ours** | `wittVectorSubfield_3_of`, `neZeroPowNeZero_of` |
| 16 congruence mod I^{m+1} | `submoduleSubfield_15` | 2,936 / 2,043* | **ours** | `submoduleSubfield_15_of` |
| 15 climbing the digit levels | `matrixSubmoduleSubfield` | 2,932 / 1,704 | **ours (new)** | `matrixSubmoduleSubfield_of` (`Climb.*`) |
| 14 additive cocycle trivial | `gamGt_2` | 2,669 / 1,450 | imported (read, §13) | — |
| 11 node 10 at all levels | `subringBGtSubmodule` | 2,660 / 1,441 | imported (read, §13) | — |
| 11a node 10 packaged | `ofForallSubmoduleTor` | 2,470 / 1,258 | (one line from node 10) | — |
| 10 freshman's dream | `submoduleTor` | 2,469 / 1,257 | **ours (new)** | `FunCalc: node10_of` |
| 9 `ceil(t^{p^D}) ≈ tor_D(t)⁻¹y` | `subfieldTor` | 1,621 / 644 | **ours (new)** | `node9_of`, `node9_deep` |
| 9a, part (a): FL of integer-step datum = torus translate | `mvPolynomialIdentity_81` | 1,323 / 641 | **ours** down to `powMemLab` + FL facts | `WittAction: frobeniusLimit_torus_of` |
| 8 Tor condition for the line lattice | `polynomialInProof_29` | 1,942 / 774 | **ours (new)** from `outPrime_12` | `node8_of` |
| 7 digit indicators move a fixed point ≤ i/p^j | `PrimePowerModules.stepBoundInProof_2` | 1,489 / 532 | **ours (new)** | `node7_of` |
| 6 shear symmetry of ceil | `subIdentity_77` | 2,044 / 974 | **ours (new)** from node 5 | `node6_of` |
| 4 fixed point ceil(1) = L₁ | `polynomialIdentity_27` | 1,634 / 591 | **ours (new)** from node 3 | `node4_of` |
| part (b): comparisons through the FL | `stepBoundInProof_16` | 1,145 / 598 | **ours (new)**, from FL monotone + FL shift | `flShift_of` |
| part (c): binomial functional calculus | `SubringGenEvalCanData.stepBoundInProof_2` | 792 / 188 | **ours (new)** down to the Lucas/Hasse core | `funCalc_of` |
| comparison calculus | `CondSuccCondition.*`, `AtTopCondition.*`, `LocSubmoduleCondition_2.*` | inside all of these | **ours** | `Cmp.*`, `AtTop.*`, `Op.*`, `TorCmp.*` |

\* measured by the previous agent with fewer imports (Dec 27 probe); not re-measured in this run.

**Main line now ours from node 20 down to node 15** (`existsAtTop_deeper`, +0; `Check.existsAtTop_imported5`
applies it to the release leaves). **Side line ours from node 10 down to nodes 3/5 (the geometry axioms), the
Frobenius-limit facts and the Lucas/Hasse core** (`Check.node10_imported`). The gap between them is nodes 11–14
(node 11 +1,441, node 14 +1,450, against node 10's +1,257; §11, §13).

## 1. What the previous (cut-off) agent left, and what was kept

`Scratch.lean` (layers 1–4, part (a), the comparison calculus) compiled as is (7 min) with all four audited
theorems at proof-added 0. Kept as `WittAction.lean`, unchanged except the name. `StageA.lean` was a near-copy of
the release proof of `existsAtTop` that cites release theorems directly (superseded by layer 1); `Probe.lean` and
`Scratch2.lean` were size probes. All three deleted. Their size measurements (in /tmp/w/sizes1.out, audit1.out) are
used below where marked "(probe, Dec 27)".

## 2. The comparison calculus (part (b) in its first, elementary form) — ours

`x ≈_c y` (`CondSuccCondition x y c`) means `x_a ≤ y_{a−c}` and `y_a ≤ x_{a−c}` for all `a`. It is reflexive (c ≥ 0),
symmetric, additive under composition (triangle: `c + c'`), monotone in `c`, preserved by the rank-preserving
automorphisms that act, and additive under the box sum `⊞`. Only the last needs a fact about the vocabulary, the
step formula of the box sum `(x ⊞ y)_c = ⨅_{c'<c} ⨆_a x_a ⊓ y_{c'−a}` (`L2Filtration.stepEqIcc`, 363 / +11).
Cancelling an opposite summand needs `x ⊞ n ⊞ n' = x` in the apartment of `(n, n')` (`IsOpposite.xIdentity_4`,
445 / +92). `AtTopCondition` (≈ with constant `c/p^D` for all large `D`) inherits all of it; a finite partition of
the index set costs the largest constant. One-sided versions through an operator `φ`
(`LocSubmoduleCondition_2 φ x y c`: `φ(x_a) ≤ y_{a−c}`) compose additively, given the image calculus
(`(φψ)A = φ(ψA)`, images monotone, `1·A = A`, images commute with sups). Lean: `WittAction.lean` §Calculus,
`Cmp.*`, `AtTop.*`, `Op.*`; `FunCalc.lean` `TorCmp.*`. **Round 1's smallest sub-lemma for (b)** ("if `f(N)` moves `y`
by ≤ c and `g(N)` by ≤ c' then `(fg)(N)` moves it by ≤ c + c'") is `Op.mul`, ours.

## 3. Layers 1–4 (nodes 20, 19, 18, 16) — ours (previous agent, verified)

Plain math is in the docstrings of `WittAction.lean`; summary:
- **Node 20** (`existsAtTop_of`): the product over blocks `U(ξ) = ∏_β U_β(ξ_β)` of the per-block actions; different
  blocks commute (`prodIdentity_15` + `topStabIff`); `U(0) = 1`; polynomiality on boxes; commutes with the cell
  idempotents; cocycle error `|σ|·C/p^D` (own factor `C/p^D`, others 0); integer points by induction over the block
  list. Bookkeeping over a finite product.
- **Node 19** (`existsAtTop_2_of`): the per-block action is the Teichmüller product `ofFnTorUnits`, transported along
  the cell morphism; its two error bounds are the two node-18 statements, constant `max(c₁, c₂)`.
- **Node 18** (`wittVectorSubfield_3_of`, `neZeroPowNeZero_of`): with `c(ξ) = Σ_{j≤m} p^j h([ξ_j^{p^{m−j}}] −
  [−ξ_j^{p^{m−j}}])` in `ℤ[A]`, `A = k̄^ι` perfect, `2h ≡ 1 mod p^{m+1}`: `U(ξ+ε)L₀ ≈ c(ξ+ε)L₀ ≈ (c(ξ)+c(ε))L₀ ≈
  U(ξ)U(ε)L₀` (node 16 applied to node 17, Cuntz–Deninger `ℤ[A]/I^n ≅ W_n(A)`); uniform in `(ξ, ε)` by evaluating at
  the generic pair over `A = k̄^{W×W}`; integer points uniform because `U(ẑ)` depends on `z mod p^{m+1}` only.
- **Node 16** (`submoduleSubfield_15_of`): elements negligible over `N` form an additive group (translation
  `mvPolynomialGt_5` + the shear fixing `ζ(N)`); the products of additivity defects (node 15) generate `I^{m+1}`
  (`addEqMatrix_3`); closure induction.

## 4. Part (a): Frobenius limit of an integer-step datum is a torus translate (node 9a) — ours down to two leaves

`frobeniusLimit_torus_of` (`WittAction.lean`). Plain math in the docstring (truncate to `[−R, R]`; the explicit
section `f(X) = Σ_H (X−1)^m X^{R−H} G_H v`; pass to the limit with `le_step_of_tendsto` (ours); equal degrees turn
inclusion into equality). Leaves: `powMemLab` (the explicit section, 713 / +50) and `subfieldOnePointEq` (FL of a
split truncated configuration = fibre of its saturated filtration, 1,103 / +550), plus `distBound_141` (FL is
1-Lipschitz, +545), `sumIdentity_12` (degree additivity, +543), and small truncation/mass lemmas. The +5xx of
these four are **one shared core**, see §12.

## 5. Part (b) proper: step comparisons through the Frobenius limit — ours (`FunCalc.lean: flShift_of`)

**Claim** (`stepBoundInProof_16`). If `a_r ≤ a'_{r−α}`, `b_r ≤ b'_{r−β}`, `c_r ≤ c'_{r−γ}` for all `r`, then at every
point `s`, `FL(a,b,c)(s)_r ≤ FL(a',b',c')(s)_{r−(α+β+γ)}`.
**Proof.** Put `k(0)=α, k(1)=β, k(∞)=γ`. Shifting the three inputs by `k` shifts the limit by `Σ_v k(v) = α+β+γ`
(`natAbsIdentity_7`). The hypotheses say `(a,b,c) ≤ (a',b',c')` shifted by `k` stepwise, and the Frobenius limit is
monotone stepwise in its inputs (`stepBoundInProof_9`). ∎
Leaves: FL monotone (1,125 / +578), FL shift-equivariant (1,100 / +553), and four one-line evaluation lemmas.
**So (b) is understood completely, modulo two properties of Langer's limit** (track 37: the strong HN limit is
monotone and commutes with shifts), which both come from the representation of FL as a limit of saturated fibres.

## 6. Part (c): the functional calculus `f ↦ f(N)` — ours down to the Lucas/Hasse core

The functional calculus is *defined* by the grading: `f(N) = Σ_H f(H)·G_H` (`instMulIdentityCard`). What the proof
needs is how the **binomial step functions** `f_n(H) = binom(−H−1, n)` move a fixed point, and that these span the
periodic step functions.

**6.1 (`funCalc_of`, ours; release `SubringGenEvalCanData.stepBoundInProof_2`, 792 / +188).** Data: opposite
filtrations `L₀, L'` with `ℤ`-grading `G` at mesh `h = 1/p^j` (`G_{≥i} = L₀_{ih}`, `G_{<i} = L'_{−ih}`), `L₀` without
atoms, and `L₁` a fixed point at every Frobenius power `Λ = p^e`: the fibre at `v ≠ 0` of every split truncated
configuration is at least as close to `Λ L₁` as the inputs are to `(Λ L₀, Λ L₁, Λ L')` (`DistCondition`). Then
`f_n(N)(L₁_β) ≤ L₁_{β−nh}`.
1. (leaf `relLeLab`, 748 / +127) for `Λ = p^{j+a+b}` and radius `R = p^{a+b}(p^n k)`:
   `rel(f_n(N)L₁_β, L₁_{β−nh−θ}) ≤ (|x₁|² − |fibre|²)/2W² + rank(boundary(θ, N))`, `θ = p^{−(j+a)}`, `W = p^b`.
2. (leaf `labLeMul`, 596 / +36) the fixed-point condition bounds `(|x₁|² − |fibre|²)/2 ≤ EΛ` for one `E`.
3. (ours, `relLeBoundary`) hence `rel ≤ E p^{j+a}/p^b + rank(boundary)`; let `b → ∞`.
4. (leaf `notInPrimeBound_2`, 163 / +19) `rank(boundary) ≤ ε` for small `θ` and suitable `N` (no atoms).
5. (ours) left-continuity of `L₁`: `rel ≤ ε` for all `ε > 0` and all `γ < β−nh` gives the inclusion.

**6.2 What `relLeLab` is (read, not yet in our Lean).** The truncated configuration's saturated filtration has fibre
sections that are vector polynomials `Σ_i X^i y_i` of degree `≤ 2R + d`; their coefficient extraction
`co(p^q n)` is the `p^q n`-th Hasse derivative. On the box `H` the binomial `binom(i, p^q n)` with
`p^q(p^J k − H − 1) ≤ i < p^q(p^J k − H)` equals `binom(−H−1, n)` in `F_p` (`powIdentity_320`, **Lucas's theorem**).
So `f_n(N)` acts on the fibre as a Hasse derivative, which lowers the step by exactly `p^q n` (`valLeNotInPrime`,
236 / +57), except on the boundary boxes; `scalarColumnImageStrictBound` (599 / +74) produces the column `u`
realising the fibre. Plain math understood; smallest sub-lemmas: `powIdentity_320` (Lucas, +5),
`valLeNotInPrime` (+57), `scalarColumnImageStrictBound` (+74).

**6.3 The span step (`outPrime_12`, 757 / +38, imported, read).** For `f` measurable and `1/p^D`-periodic in the digit
sense, `f(N)` moves `y` by ≤ `1/p^D` (`TorCondition p D 1`). Proof: `f` lies in the closure (under the measurable
generation `measurableGenerateFrom_2`, `submoduleSpanInProof_10`) of the functions `g∘digit_{D+k}` with `g`
`p^k`-periodic; such `g` is a linear combination of `binom(−H−1, i)`, `i < p^k` (`rangeIdentity_71`, Lucas again:
the binomials mod `p` are a basis of the `p^k`-periodic functions `ℤ → F_p`); each moves `y` by
`≤ i/p^{D+k} ≤ 1/p^D` (node 7 at level `D+k`), and "moves `y` by ≤ c" is closed under linear combinations
(`submoduleSpanInduction_5`). This is **round 1's smallest sub-lemma for (c)** ("for `f` constant on
`[k/p^D,(k+1)/p^D)`, `f(N)` shifts `y` by at most `1/p^D`"); it is now understood.

## 7. Node 7 — ours (`node7_of`; release `PrimePowerModules.stepBoundInProof_2`, 1,489 / +532)

`N` a cell structure with opposite filtrations `N.up`, `N.down` (no atoms), `y` with `FL(N.up, y, N.down)(1) = y`
(node 4). At digit level `j` the cells give a grading `G` (`existsStepStab`: `G_{≥i} = N.up_{i/p^j}`,
`G_{<i} = ⨆_{b > −i/p^j} N.down_b`, and `f(G) = (f∘digit_j)(N)`). The `<`-side equals `N.down_{−i/p^j}` since `N.down`
has no atoms (inclusion plus equal ranks, `aEqB_4`, `addIdentity_64`, `isComplLinearMap`). So §6.1 applies with
`h = 1/p^j`. The fixed-point condition at `Λ = p^e`: FL is 1-Lipschitz (`distBound_141`), equals the split fibre
(`subfieldOnePointEq`), and `FL(p^e·data)(t) = p^e·FL(data)(t^{p^e})` (`powEqSubfield`), and `1^{p^e} = 1`. ∎

## 8. Node 9 — ours (`node9_of`, `node9_deep`; release `subfieldTor`, 1,621 / +644)

**Claim.** `ceil(t^{p^D}) ≈ tor_D(t)⁻¹·y` within `3/p^D`, where `ceil(s) = FL(N.up, y, N.down)(s)`.
1. `t = 1`: both sides are `y` (node 4).
2. Dilate by `p^D` and discretise: `b = ⌈p^D y⌉` (steps at integers). `b` is *low* in the level-`D` grading: node 7
   with `j = D`, `i = n` says `binom(−N−1, n)` maps `b_l` into `b_{l−n}`.
3. Part (a) (node 9a): `FL(G_≥, b, G_<)(t) = t^{−N}·b = tor_D(t)⁻¹ b` exactly.
4. Part (b) twice: `p^D N.up` vs `G_≥` differ by rounding ≤ 1, `p^D y` vs `b` by ≤ 1, `p^D N.down` vs `G_<` by ≤ 1 on
   the other side; so `FL(p^D·data)(t)` and `tor_D(t)⁻¹ b` agree within 2 (dilated units), and `b` vs `p^D y` costs 1
   more on one side.
5. `FL(p^D·data)(t) = p^D·ceil(t^{p^D})` (`powEqSubfield`). Undo the dilation: `2/p^D + 1/p^D = 3/p^D`. ∎
`node9_deep` composes: (b) ours, (c) ours, node 7 ours, node 9 ours; node 9a enters as a hypothesis (ours separately
in `WittAction.lean`).

## 9. Nodes 4, 6, 8, 10 — ours (`node4_of`, `node6_of`, `node8_of`, `node10_of`)

- **Node 4** (`polynomialIdentity_27`, fixed point `ceil(1) = L₁`): `rel(s) = ceil(s) ⊞ m.up` (`matrixIdentity_215`),
  node 3 = axiom `zMod_43` at `s = 1` gives `rel(1) = L₁ ⊞ m.up`; cancel `m.up` (`IsOpposite.equivEqZero`).
- **Node 6** (`subIdentity_77`): the shear fixes the opposite pair `m`; node 5 = axiom `base` gives
  `a·rel(s) = rel(1−s)`; cancel: `a·ceil(s) = ceil(1−s)`.
- **Node 8** (`polynomialInProof_29`): `outPrime_12` (§6.3) applied to node 7.
- **Node 10** (`submoduleTor`, the freshman's dream): `1 − σ^{p^D} = τ^{p^D}` for `σ+τ = 1` (`add_pow_char_pow`,
  Mathlib); node 9 for `σ`, acted on by the shear, rewritten by node 6 and `torEqSubmodule`, against node 9 for `τ`:
  `3 + 3 = 6`.
`Check.node10_imported` composes nodes 4, 6, 9 (with (b), (c), node 7) ours.

## 10. Node 15 — ours (`WittAction.lean: matrixSubmoduleSubfield_of`, namespace `Climb`; release 2,932 / +1,704)

**Claim.** For `s_j, t_j : ι → k̄` with `s_j + t_j ≠ 0` (`j ≤ m`), the element `∏_j ([s_j] + [t_j] − [s_j+t_j])·e₁`
is negligible over `⊥`: `P_D(·) ⊞ ζ(⊥) ≈ P_D(0) ⊞ ζ(⊥)` within `O(1/p^D)` for all large `D`.
**Proof.** Use scratch coordinates `e_2, …, e_{m+2}` and the lattice `Λ = ⨁_{2≤l≤m+2} p^{l−2} e_l` (`lat57`); level
`i` lives on `e_{d(i)}`, `d(i) = i+2` (`i ≤ m`), `d(m+1) = 1`.
1. (`start`) `[1]·e_2` is negligible over `Λ`: `P([1]e_2) ≈ ζ(e_0 + e_2)` (base point), and `e_2 ∈ Λ`.
2. (`step`, `level`, `defect_move`) Let `γ = gam(d(i), e_{d(i+1)})` (the shear conjugated by the torus) and
   `δ = γ(t)⁻¹γ(s+t)γ(s)⁻¹` its additivity defect. Node 14 says `δ` fixes `ζ` of the plane `(d(i), d(i+1))` at level
   `i` within `O(1/p^D)`; it fixes the other summands of `Λ` exactly (`gamIdentity_10`), and `Λ` splits as the plane
   ⊕ the rest (`aevalIdentityIdentity_11`). Acting by `δ` on `P(χ e_{d(i)})` gives `P(χ e_{d(i)} − χ·defect·e_{d(i+1)})`
   (three atom shifts `gamGt_3/4`). So `χ e_{d(i)} − χ·defect·e_{d(i+1)}` is negligible, and since negligible elements
   form a group (layer 4), `χ·defect·e_{d(i+1)}` is negligible.
3. (`climb`) Induction over `i ≤ m+1`; at the end the product sits on `e_{d(m+1)} = e_1`.
4. (`drop`) Remove the scratch summand coordinate by coordinate (`inductionOnEmpty`, `overInProof_11`): negligible
   over `⊥`. ∎
Leaves (`Climb.Leaves`): node 14 `gamGt_2`, atom shifts `gamGt_3`/`gamGt_4`, `gamIdentity_10`, `overInProof_11`,
`inductionOnEmpty`, `Over.zeta`, `subfieldGtMvPolynomial`, `aevalIdentityIdentity_11`, `colIdentityEqFinsupp`,
`subgroupZModIff`, `filterUpwardsEventuallyNeAtTop`, and the negligibility calculus `Ring.Base` (layer 4, which was
restructured: `Ring.Leaves4` now `extends Ring.Base`, so node 15 no longer sits among its own hypotheses).

## 11. Where the weight sits (measured)

Joint +proof of a group of leaves = release theorems in the union of their closures that are not in the union of
the closures of their statements (`#audit_union_added`, `Sizes.lean` run 3):

| group | raw | joint +proof |
|---|---|---|
| Langer convergence `tendstoAtTop_5` (the Frobenius-twisted fibres converge) | 1,085 | **538** |
| the six FL facts used (monotone, shift, Lipschitz, split fibre, dilation, degree) | 1,179 | 626 |
| the six FL facts + `tendstoAtTop_5` | 1,180 | 627 |
| Lucas/Hasse core (`relLeLab`, `labLeMul`, `notInPrimeBound_2`) | 790 | **168** |
| explicit section `powMemLab` | 713 | **50** |
| FL facts + Lucas core + `powMemLab` | 1,391 | 707 |
| node 9a (release) | 1,323 | 641 |
| node 9 (release) | 1,621 | 644 |
| node 10 (release) | 2,469 | 1,257 |
| node 12 `subringConditionFinsupp_3` (Tor condition transported by `GL`) | 2,024 | 851 |
| node 11 `subringBGtSubmodule` | 2,660 | 1,441 |
| node 14 `gamGt_2` | 2,669 | 1,450 |
| atom calculus (`addGt_32`, `gamGt_3/4`, `subfieldGtMvPolynomial`, `mvPolynomialGt_5`) | 2,422 | 1,205 |
| node 14 + atom calculus (the leaves of our node 15, essentially) | 2,920 | 1,686 |
| torus multiplicativity `torInProof` + `powBoundGt` | 1,193 | 41 |
| node 15 (release) | 2,932 | 1,704 |
| `existsAtTop` (release) | 3,211 | 1,805 |

Readings.
1. **Below node 9 everything is accounted for.** Node 9's +644 is covered by: Langer convergence (538, of which the
   six FL facts add only 89 more), the Lucas/Hasse core (168) and the explicit section (50); joint 707. The FL facts
   are one-line consequences of `RangeCondition_3.rangeConditionGt` (+49), which rewrites FL as the explicit limit,
   plus `tendstoAtTop_5`. So the FL side **stops at one classical theorem**: Langer's strong HN limit exists for a
   Frobenius-twisted family on P¹ (project memory track 37). *(Memory, track 37: frobeniusLimit = Langer strong HN of
   a parabolic bundle on P¹.)*
2. Our ours-layers do not shrink the raw union much (`Check.existsAtTop_imported5` 3,189 / +1,783 vs release 3,211 /
   +1,805): the weight is in shared cores far below, reached by every leaf. What the layers do is *locate* it.
3. Above node 10 the new weight is the `TorCondition` transport calculus (node 12, +851: `.map` along `GL`, `.add`,
   `.proj`, measurability of countably-valued functions) and the four-coordinate climbing trick of node 11.
4. The atom calculus (+1,205) and node 14 (+1,450) overlap in 969 (1,205 + 1,450 − 1,686): both rest on node 11/12.
5. Caveat on the numbers: the "+proof" of the same release theorem changes with the file's imports (`existsAtTop`
   +2,190 in round 1, +1,805 here; raw 3,211 in both). With Lean's module system some definition bodies are visible
   only when their module is imported directly, which enlarges the statement's vocabulary closure. Numbers are
   compared within one run only.

## 12. Corrections to round 1

1. Round 1 placed the step-function calculus inside `existsAtTop` as one block. It is three separate things with
   separate weights: (b) is two properties of Langer's limit (monotone, shift-equivariant) and nothing else; (c) is
   Lucas's theorem acting through Hasse derivatives on fibre sections (`relLeLab`, +127) plus a span argument
   (`outPrime_12`, +38); (a)'s remaining content is the explicit section `powMemLab` (+50) plus the FL facts.
2. Round 1's (a) "stops at `powMemLab`/`subfieldOnePointEq`". `subfieldOnePointEq` (+550) is not an obstacle of its
   own: its weight is Langer convergence `tendstoAtTop_5` (+538) shared with every FL fact. The real residue of (a) is
   `powMemLab` (+50) and Langer.
3. Round 1's sub-lemma for (b) ("`(fg)(N)` moves `y` by ≤ c + c'") is `Op.mul`, elementary; for (c) ("`f` constant on
   `1/p^D`-intervals moves `y` by ≤ `1/p^D`") is `outPrime_12`, a span argument over the binomial basis — both now
   understood.
4. The 21-node table (pinches §5) has node 8 = `outPrime_12 → polynomialInProof_29`; node 7's own proof is the
   functional-calculus lemma `SubringGenEvalCanData.stepBoundInProof_2` (part (c)), not a separate calculus.
5. Round 1's sizes for the nodes were computed with a different import set; raw counts agree, +proof differs (§11.5).

## 13. What still resists, ranked (smallest sub-lemmas)

1. **Nodes 11–14 (+1,441 / +1,450): the climb of node 10 to all levels and the cocycle.** Read, not in our Lean.
   - Node 14 (`gamGt_2`): rescale `s + t = r` to `s/r + t/r = 1`, apply node 11, conjugate by the torus
     (`gam(tr) = tor(r)⁻¹ gam(t) tor(r)`, `torEqGam`), plus the cases `s = 0` or `t = 0` (finite partition).
     Pure bookkeeping given node 11; private helpers `gamGt_5`, `gamIdentity_35`, `mulEqTor_2`.
   - Node 11 (`subringBGtSubmodule`, `TorEraseNe.lean`): embed the plane `(a, b)` at level `i` into four coordinates
     `(a, b, c, d)`, apply node 10 on the auxiliary plane `(c, d)` at level 0 (`ofForallSubmoduleTor`), move it by the
     `GL₄` element `subgroupZMod_16 (p^i) a b c d`, compare torus factors (`aevalIffGt_2`, +944, which is node 12's
     transport), and cancel the auxiliary summands (`AtTopCondition.equivEqZero`, `inductionOnEmpty`). Understood as
     a strategy; the bookkeeping lemmas `aevalIffIdentity_9`, `submoduleInProof_409`, `leInfInProof` not re-read.
   - Node 12 (`subringConditionFinsupp_3`, +851): `TorCondition` transported along `GL` (`.map`), sums (`.add`) and
     projections (`.proj`). Smallest sub-lemma: `SubringCondition_6.map` — "if every 1/p^D-periodic `f(N)` moves `y` by
     ≤ c, then every 1/p^D-periodic `f(gN)` moves `gy` by ≤ c". Not re-read; needs measurability of countably-valued
     step functions.
2. **Langer convergence `tendstoAtTop_5` (+538).** Classical: Langer's theorem on strong HN filtrations (track 37).
   Cite; not a proof gap. Everything on the FL side reduces to it plus `rangeConditionGt` (+49).
3. **The Lucas/Hasse core `relLeLab` (+127)**, with `valLeNotInPrime` (+57: Hasse derivative lowers the fibre step by
   `p^q n`), `powIdentity_320` (+5, Lucas), `scalarColumnImageStrictBound` (+74: a column of the saturated
   filtration realising the fibre). Plain math in §6.2. Next to make ours: `relLeLab` from these three.
4. **The explicit section `powMemLab` (+50)** (part (a) step 2). Plain math in `WittAction.lean` §Part (a); the
   Taylor expansion at 1 uses lowness of `b`. Next to make ours.
5. **The atom calculus `addGt_32` and corollaries (+1,205)**: the filtration of a list of atoms moves under the
   product of `gam` operators; rests on node 11/12 (overlap 969 with node 14).
6. Small leaves, all read: `outPrime_12` (+38, §6.3), `labLeMul` (+36), `notInPrimeBound_2` (+19), `existsStepStab`
   (+11), cell/box bookkeeping of layers 1–2.

## 14. Files

- `own-abc/OwnAbc/S07R2Witt/WittAction.lean`: comparison calculus; layers 1–5 (nodes 20, 19, 18, 16, 15);
  part (a) (node 9a); compositions `existsAtTop_deep` (to node 15), `existsAtTop_deeper` (to node 14); `Check.*`.
  3 min 34 s.
- `own-abc/OwnAbc/S07R2Witt/FunCalc.lean`: part (b) `flShift_of`; part (c) `funCalc_of`; nodes 7, 9, 4, 6, 8, 10;
  `node9_deep`; `Check.*` incl. `node10_imported`. 3 min 06 s.
- `own-abc/OwnAbc/S07R2Witt/Sizes.lean`: size probes (third run as it stands; earlier runs' output kept).
- `own-abc/OwnAbc/S07R2Witt/audit-output.txt`: all audit lines.
The two Lean files are independent (each imports only the release and `OwnAbc.Audit`); node 9a enters `FunCalc.lean`
as a hypothesis and is ours in `WittAction.lean`. Not committed.
