# Step 7, round 20: Witt-action nodes 11–14 and the atom calculus

*Dec 31 2026. Piece: round 2's "Witt-action nodes 11–14 + atom calculus (+851, +1,205 overlapping): plain math
written, Lean not ported". Lean: `own-abc/OwnAbc/S07R20Witt/Witt.lean` (1,208 lines, about 430 of them the audit
tools copied from `S07R19Opp/Opp.lean`), `audit-output.txt`, in /home/user/absolute-shtuka-extract. Not committed.
Written incrementally; a section marked (in progress) is not final.*

Node numbers are those of `human-proof-6-11/resists/step7-pinches.md` §5, as in round 2's
`own-abc/step7-memos/round2/witt-action-memo.md`.

## 0. Status table

Sizes: the round-19 convention (`#w20o_*`, copied from `#o19_*`): release theorems in the closure, projections,
internal names and `_eq_`/`.eq_def` lemmas excluded; all numbers come from one run of `Witt.lean`, so they are
comparable with each other. "**Outside 8 ∪ 10**" = outside the union of the closures of node 8
(`ValNegFgSpanSingletonTheory.polynomialInProof_29`, 1,837) and node 10 (`ValNegFgSpanSingletonTheory.submoduleTor`,
2,466). That union has 2,493 theorems. Both nodes are already ours in round 2 (`S07R2Witt/FunCalc.lean`: `node8_of`,
`node10_of`, down to Langer convergence, the Lucas/Hasse core and `powMemLab`). So "outside 8 ∪ 10" is what nodes
11–14 and the atom calculus add on top of round 2.

"ours" means: the `*_of` theorem states the release statement verbatim (`type_of% @release`) and cites **0** release
theorems under the strict check (`#w20o_direct2`). Its closure beyond the statement's vocabulary is 0, apart from
equation lemmas (`gam.eq_1`, `argInProof_4.eq_1`, `aevalIff_5.eq_1`, `derivMemW.eq_1`, `colIdentity.eq_1`), which only
unfold release definitions. Axioms: propext, Classical.choice, Quot.sound.

| node / part | release name | release closure / outside 8 ∪ 10 | now | Lean (ours) |
|---|---|---|---|---|
| 14 additive defect of the conjugated shear | `SubfieldActSubgroupZModModulesData.gamGt_2` | 2,666 / 173 | **ours** | `gamGt_2_of` (`N14Facts`) |
| 11 node 10 at level i (four-coordinate climb) | `DisjointEraseApplyTheory.subringBGtSubmodule` (+ re-export) | 2,655 / 162 | **ours** | `subringBGtSubmodule_of`, `subringBGtSubmodule'_of` (`N11Facts`) |
| 11b boxed comparison in 4 coordinates | `…isCMConditionSubmodule` | 2,633 / 140 | **ours** | `isCMConditionSubmodule_of` (`CMFacts`) |
| 11a node 10 moved by g ∈ GL₄ | `…isCMConditionSubmodule_2` | 2,610 / — | **ours** | `isCMConditionSubmodule_2_of` (`CM2Facts`) |
| 11c cancel the auxiliary summands | `…subringBGt` | 874 / 54 | **ours** | `subringBGt_of` (`CancelFacts`) |
| 10 packaged | `…ofForallSubmoduleTor` | 2,467 / 0 | **ours** | `ofForallSubmoduleTor_of` |
| 12c torus comparison `tor_{a+c}` vs `tor_a` | `…aevalIffGt_2` | 2,033 / 103 | **ours** | `aevalIffGt_2_of` (`TorFacts`) |
| 12b TorCondition of the level-i plane | `…subringConditionFinsupp_2` | 2,014 / 94 | **ours** | `subringConditionFinsupp_2_of` (`TransFacts`) |
| 12a TorCondition of the level-0 plane | `…subringConditionFinsupp_3` | 1,921 / — | **ours** | `subringConditionFinsupp_3_of` (`LineFacts`) |
| atoms: action of an atom list | `…addGt_32` | 2,273 / 326 | **ours** | `addGt_32_of` (`AtomFacts`) |
| atoms: normal form | `…valuationBound_35` | 2,268 / — | **ours** | `valuationBound_35_of` |
| atoms: translation | `…mvPolynomialGt_5` | 2,274 / — | **ours** | `mvPolynomialGt_5_of` |
| atoms: shear adds the b-shadow | `…gamGt_3`, `gamGt_4` | 2,323 / 373, 2,325 / 375 | **ours** | `gamGt_3_of` (`ShearFacts`), `gamGt_4_of` |
| consumer: node 15 | `matrixSubmoduleSubfield` | 2,939 / 446 → **2,923 / 430** with our drop-ins | (round 2: ours) | — |
| consumer: the Witt action under the pinch | `CardSubMembershipCondition.existsAtTop` | 3,199 / 706 → **3,183 / 690** with our drop-ins | (round 2: ours to node 15) | — |

(With drop-ins: the release closure walked with every node of this file replaced by our version, built on release
leaves, `#w20o_sub … with a => a', …`. Round 1's 3,211 for `existsAtTop` used the `#audit_ours` convention, which
counts projections; the 3,199 here does not.)

## 1. Main finding (changes the picture)

1. **Nodes 11–14 and the atom calculus are small once nodes 8 and 10 are counted as ours.** Round 2 weighed node 12
   at +851, node 14 at +1,450 and the atom calculus at +1,205. Almost all of that is nodes 8 and 10, which round 2
   had already made ours. Outside 8 ∪ 10: node 14 adds **173**, the atom calculus (`addGt_32`) **326**, and the two
   together **383** (116 shared). The whole Witt action `existsAtTop` adds **706** (690 with this round's drop-ins).
   It adds only **284** beyond nodes 8, 10, 14 and the torus action on atoms (`torGt`).
2. **Round 2's "atom calculus rests on node 11/12 (overlap 969 with node 14)" is wrong.** `addGt_32` uses neither node
   11 nor node 14. Their common part is node 8 (all of node 8, 1,837, lies inside `addGt_32`) plus shared vocabulary.
   The atom calculus enters node 8 through a different door: the TorCondition of an arbitrary unit line
   (`subringConditionFinsupp`, §5.3).
3. **What is left of this piece is one block: the atom reordering `valuationBound_47`** (2,257; **310 outside
   8 ∪ 10**). The torus action on atoms `torGt` contains it entirely (366 outside, union 369). Inside it, the
   TorCondition of a unit line `subringConditionFinsupp` takes 154. All the other leaves of our layers are at most 62
   each outside 8 ∪ 10 (§6).
4. **"Tor" here means torus, not homological Tor.** `TorCondition`/`SubringCondition_6` say that a filtration is
   approximately fixed by the torus `tor_k(t)` of a weight vector `k`: every `1/p^D`-periodic step function of the
   grading moves it by at most `c/p^D`. No Tor of Witt modules appears, and no Artin–Hasse exponential appears in
   nodes 11–14 or the atom calculus. The classical inputs are listed in §7.

## 2. Notation

`X : SubfieldActSubgroupZModModulesData m Ω κ` is the pinch's Witt data. `V = (ℤ/p^{m+1})^{(ℕ)}`, with basis `e_l`
(`basisVec l`). For a submodule `N ⊂ V`, `ζ(N)` is its filtration. `X.a g` is the action of the stable `GL(V)`.
`g_{a,u}` (`submoduleInProof_42 a u`) is the shear `v ↦ v + v_a·u`. `tor_k(t)` (`(X.powBoundInProof_16 k).tor p D t`;
`nlImpl a` = weight `e_a`) is the digit-`D` torus of weight `k`. `γ_{a,b}(t) = tor_a(t)⁻¹ g_{a,e_b} tor_a(t)`
(`gam a e_b D t`), with `γ(0) = 1`. `P_i(a,b;s)` (`primrecGtUnpair_2 i a b s`) is the level-`i` plane lattice of slope
`s` in `⟨e_a, e_b⟩`. Shearing it moves the slope: `g_{a, q e_b}·P_i(s) = P_i(s+q)` (`submoduleEqAdd`).
`T_a(s;t) = tor_a(t)⁻¹ζ(P_i(a,b;s))` (`argInProof_4`). `x ≈ y` (`AtTopCondition p`) means
`x_D(i) ≈ y_D(i)` within `c/p^D` for all large `D`, uniformly in the index.

## 3. Node 14 (`gamGt_2_of`) — ours

**Claim.** For `s, t : ι → k̄` with `s + t ≠ 0`: `γ(t)⁻¹ γ(s+t) γ(s)⁻¹ · ζ(P_i(0)) ≈ ζ(P_i(0))`.
1. (`gamEqTor_2'`, definition) for a unit `t`, `γ(t) = tor_a(t)⁻¹ g tor_a(t)`.
2. (`gamIdentity_35'`) `γ(t)^{±1}·ζ(P_i(0)) = T_a(±1; t)`: `tor_a` fixes `ζ(P_i(0))` (the lattice lies in
   `{v_a = 0}`: `powBoundInProof_24`, `torEqY`), the shear moves the slope (`submoduleEqAdd`), and `γ(-q) = γ(q)⁻¹`
   (`gamIdentity_7`, `gamEqOne_2`).
3. (`mulEqTor_2'`) `T(s; t·r) = tor_a(r)⁻¹·T(s; t)`.
4. (`gamGt_5'`) for units with `s + t = r`: put `σ = s/r`, `τ = t/r` (`σ + τ = 1`). Node 11 gives
   `g·T(−1; σ) ≈ T(+1; τ)`. Act by `tor_a(r)⁻¹`, then by `γ(t)⁻¹`, and rewrite with steps 1–3.
5. The index set splits into `{s = 0 ∨ t = 0}` (exact, since `γ(0) = 1`) and its complement (step 4). A finite
   partition costs the larger constant (`AtTop.finite_partition`, ours). ∎

Leaves (`N14Facts`): node 11 and nine vocabulary-level facts (`gamEqOne`, `gamEqOne_2`, `gamIdentity_7`, `torEqY`,
`powBoundInProof_24`, `zModSubfieldEq`, `submoduleEqAdd`, `aevalIdentitySup`, `zMod_93`).

## 4. Node 11 (`subringBGtSubmodule_of`): node 10 climbed to level `i` — ours

**Claim** (`SubfieldSubmoduleCondition i a b`). For units `σ + τ = 1`: `g_{a,e_b}·T_a(−1; σ) ≈ T_a(+1; τ)` on the
level-`i` plane. Node 10 is the same statement at level 0.

**Proof (four-coordinate climb).** Pick two fresh coordinates `c, d` (`existsEraseOfNotMemSupport`; `a, b, c, d`
pairwise distinct). Let `g₄ = g_{c, p^i e_a}·g_{d, p^i e_b}` (`subgroupZMod_16 (p^i) a b c d`).

1. (11a, `isCMConditionSubmodule_2_of`) Node 10 on the auxiliary plane `(c, d)` at level 0, with torus `tor_c`.
   Replace `tor_c` by `tor_{a+c}` on both sides (12c with roles swapped). Insert the shear `g_{a,e_b}`, which acts
   trivially there (`submoduleIdentity_173`). Then act by `g₄`. It commutes with `tor_{a+c}` (`starIdentity_31`,
   `powBoundIdentity_8`), and `g₄ (g_{c,e_d} g_{a,e_b}) g₄⁻¹ = g_{a,e_b} g_{c,e_d}` (`submoduleEqSubgroupZMod`,
   together with the fact that `g_{a,e_b}` and `g_{c,e_d}` commute, a direct computation from
   `(g g')v = g(g'v)` and `g_{a,u}v = v + v_a u`).
2. (11b, `isCMConditionSubmodule_of`) Box with `ζ(⟨e_c, e_d⟩)`. The lattice identity
   `g₄·P_0(c,d;s) ⊞ ζ⟨c,d⟩ = P_i(a,b;s) ⊞ ζ(p^{m+1−i}⟨c,d⟩) ⊞ ζ⟨c,d⟩` (`aevalIffIdentity_9`: `g₄` carries the level-0
   `(c,d)`-plane to the level-`i` `(a,b)`-plane modulo the auxiliary lattice) moves the comparison to the level-`i`
   plane, with the auxiliary summands still attached. Compare `tor_{a+c}` with `tor_a` there (12c). The box sum
   commutes with the group action (`boxIdentity`) and with `≈` (`AtTopCondition.box`).
3. (11c, `subringBGt_of`) Cancel the auxiliary summands. `n = (ζ⟨c,d⟩, ζ(hyp c ∩ hyp d))` is an opposite pair
   (`oneLtLog`). Every point involved lies in its apartment (`comapBound`, `comapBoundHA`, `IsOpposite.stepInProof`),
   so `ζ⟨c,d⟩` cancels (`AtTopCondition.equivEqZero`). The remaining `ζ(p^{m+1−i}⟨c,d⟩)` is a sum of single columns
   at level `i` (`zModEqFinrankIdentity`). It is removed coordinate by coordinate (`inductionOnEmpty`), since every
   point lies over `{N : FinrankIdentityCondition 1 l N}`, `l ∈ {c, d}` (`over`).
4. (11, `subringBGtSubmodule_of`) Assemble: both sides are of the form `tor(n)⁻¹ζ(B)` with `B ⊂ hyp c ∩ hyp d`
   (`submoduleInProof_409`, `leInfInProof`). ∎

This is the classical way to move an elementary matrix between levels by conjugating inside a larger `GL`
(Steinberg relations / Whitehead lemma). Correction to round 2: the strategy is as round 2 described, but the torus
comparison `aevalIffGt_2` is not "+944 of node 12's transport". Outside node 8 it is 103.

## 5. Node 12: the TorCondition transport — ours

`SubringCondition_6 k B` = `ζ(B)` satisfies the TorCondition for `tor_k`.
1. (12a, `subringConditionFinsupp_3_of`) **Level-0 plane, unit slope.** For slope 1 this is node 8 (the line lattice
   is a TorCondition point for `tor_a`: Lucas, `outPrime_12`, round 2). For slope `u` a unit, transport by the
   diagonal scaling `e_b ↦ u e_b` (`finsuppLapply_5`: it preserves the weights). It maps `P_0(1)` to `P_0(u)`
   (`finsuppLapplyEqMul`). Uses the `.map` rule (`SubringCondition_6.map`: TorCondition transports along any `g`
   preserving the weight decomposition).
2. (12b, `subringConditionFinsupp_2_of`) **Level-`i` plane.** With fresh `c, d`, `P_0(c,d;s)` has the TorCondition
   for `e_a + e_c`. The `e_a` part holds trivially because the lattice lies in `{v_a = 0}` (`subringCondition_2`).
   The `e_c` part is 12a. Weights add (`.add`). Move by `g₄` (`.map`, `starIdentity_31`), then project away `c` and
   then `d` (`.proj` twice). This lands on `P_i(a,b;s)` with weight `e_a` (`subgroupZModIdentity_2`).
3. (12c, `aevalIffGt_2_of`) **Torus comparison.** On `P_i(a,b;s)`, `tor_{a+c}(t)⁻¹ζ ≈ tor_a(t)⁻¹ζ`. This is torus
   multiplicativity on TorCondition points (`powBoundGt`: `tor_{k+k'} ≈ tor_k tor_{k'}`), together with `tor_c`
   fixing the lattice exactly (it lies in `{v_c = 0}`: `torEqY`).
4. (`ofForallSubmoduleTor_of`) node 10 for all `σ + τ = 1`, constant 6.

Smallest remaining sub-lemma of the transport: `SubringCondition_6.proj` (62 outside 8 ∪ 10). Projecting away a
coordinate keeps the TorCondition. Its proof is a swap through an opposite pair plus `offHN`.

### 5.3 The TorCondition of an arbitrary unit line (`subringConditionFinsupp`, release; read, not ported)

`ζ(⟨v⟩)` satisfies the TorCondition for `tor_a` whenever `v_a = 1`. Proof (release): identify `V ≅ (ℤ/p^{m+1})[X]`
(`e_l ↔ X^l`). The ideal `J = (X − 1, p)` satisfies `X^{p^m} − 1 ∈ J^{m+1}`. This is classical:
`(1 + y)^{p^m} ≡ 1 mod (p, y)^{m+1}`, by Kummer, `v_p binom(p^m, j) = m − v_p(j)`. Elements of `J^n` are reached from
the TorCondition of the identity grading by applying the shift-minus-identity and multiplication by `p`
(`castMemPow`, induction on `n`). So `⟨e_{p^m} − e_0⟩` satisfies the condition for weight `e_{p^m}` (`castAevalIdentity`,
then `squareAlt`: divide the weight by `p^m`). A linear map sending `e_{p^m} − e_0` to `v` and preserving weights
transports this to `⟨v⟩`. This is where the atom calculus touches node 8's content.

## 6. The atom calculus (`addGt_32_of`, `gamGt_3_of`, `gamGt_4_of`) — ours down to the reordering

An atom list `𝔴 = [(w_k, τ_k)]` acts by `∏_k γ_{0}(w_k; τ_k)` (`subInProof_11`). `P(𝔴) = ∏γ·ζ(⟨e_0⟩)`
(`valuationBound_13`). `Σ𝔴 = Σ_k w_k[τ_k]` is its formal sum (`finiteDimensionalAdjoin`), and `x ↦ atoms(x)`
(`derivMemW`) is the normal form, with `Σ atoms(x) = x` (`xIdentity_44`).
1. (`valuationBoundErase'`) `P(atoms x) ≈ P((x_t, t) :: atoms(x − x_t[t]))`. The two lists are permutations of each
   other, up to the zero atom when `x_t = 0` (`γ(0) = 1`). **The input here is `valuationBound_47`: reordering the
   atoms changes `P` by `O(1/p^D)`.**
2. (`valuationBound_92'`) `P(𝔴) ≈ P(atoms Σ𝔴)` by induction on `𝔴`. The head atom merges with the atom of the
   same point (`γ(w)γ(w') = γ(w+w')`, `gamIdentity_7`).
3. (`valuationBound_147'`, `valuationBound_35_of`) `Σ𝔴 = Σ𝔴'` implies `P(𝔴) ≈ P(𝔴')`.
4. (`addGt_32_of`) `∏γ(𝔴)·P(x) = P(𝔴 ++ atoms x) ≈ P(Σ𝔴 + x)`. (`mvPolynomialGt_5_of`) the same for `𝔴 = atoms y`.
5. (`gamGt_3_of`) `γ_{a,b}(s)·P(χ e_a + y) ≈ P(χ e_a + s χ e_b + y)` when `y` has no `a`-component. Write
   `s = ε·r` (`ε ∈ {0, 1}`, `r` a unit). Conjugate by the torus `tor_a(r)` (`torGt`: it multiplies the
   `a`-coordinate by `r`). The plain shear `g_{a,e_b}` then doubles every atom into its `b`-shadow
   (`submoduleEqValuationBound`; a list identity, `flatMapEqAevalIff'`). Normalise (step 3). `gamGt_4_of` is the
   inverse.

**Where it stops: `valuationBound_47`** (310 outside 8 ∪ 10). Plain math, read only: place the atoms on *distinct*
fresh coordinates `e_{l_k}` (`subfieldNodup`). There `P` has a closed form,
`P ≈ ∏_k tor_{l_k}(τ_k)·ζ(⟨e_0 + Σ_{τ_k ≠ 0} e_{l_k}⟩)` (`valuationBoundGtTor`). This is proved by induction with
`UnitsValIffRightTheory.gamGt`, which is torus multiplicativity on the line `⟨e_0 + v⟩` and needs that line's
TorCondition (`aevalIdentityGt_6` → §5.3). The closed form is symmetric in the atoms (`rhsIdentity`). Then project
`e_{l_k} ↦ w_k` (`valuationBoundSubfieldNodup_3`, the private `mapZeroMvPolynomialGt`). Its sub-blocks outside 8 ∪ 10
(scratch probe, same convention, release closures): `valuationBoundSubfieldNodup` 211 → `valuationBoundGtTor` 209 →
`UnitsValIffRightTheory.gamGt` 207 → `polynomialIdentity_2` 188 → `aevalIdentityGt_6` 159 → `subringConditionFinsupp`
154 → `castAevalIdentity` 148 → `castMemPow` 144. Inside that, the closure lemma `submoduleInProof_72.polynomialIdentity_2`
(a lattice with the TorCondition for the identity weight `l ↦ l` stays so under `shift − id` and `p·`; the proof doubles
indices `l ↦ 2l, 2l+1`) carries nearly all of it, and `submoduleInProof_72.map` takes 93. The projection
`valuationBoundSubfieldNodup_3` adds 108 and `rhsIdentity` 17.

**Where `existsAtTop` stands.** Outside nodes 8 ∪ 10 ∪ `torGt` ∪ `gamGt_2` (2,915), `existsAtTop` has only **284**
left. These are round 2's layers 1–5 and their leaves: `existsAtTop_2` 78, `wittVectorSubfield_3` 40,
`submoduleSubfield_15` 28, `matrixSubmoduleSubfield` 24, Witt arithmetic `addMemPow` 7, `wittVectorMemPow` 8.

## 7. Classical sources

- **Freshman's dream at level 0** (node 10): `(σ + τ)^{p^D} = σ^{p^D} + τ^{p^D}` in characteristic `p` (Mathlib
  `add_pow_char_pow`), round 2.
- **Moving between levels** (node 11): conjugation by elementary matrices in `GL₄` (the Steinberg relation
  `[e_{ca}(x), e_{ab}(y)] = e_{cb}(xy)`, Whitehead lemma; Milnor, *Introduction to algebraic K-theory*, §3/§5;
  Hahn–O'Meara, *The classical groups and K-theory*, §4).
- **Kummer / Lucas** (§5.3, node 8): `v_p binom(p^m, j) = m − v_p j`, so `X^{p^m} ≡ 1 mod (X − 1, p)^{m+1}`; Lucas's
  theorem for the binomial step functions (round 2).
- **Witt vector arithmetic** (node 17/18, round 2, unchanged): `ℤ[A]/I^{m+1} ≅ W_{m+1}(A)` for perfect `A`
  (Cuntz–Deninger). Nodes 11–14 do not use it.
- **Torus multiplicativity** (`powBoundGt`, `torInProof`): elementary (round 2: 41 outside the tower).
- Not used here: Artin–Hasse exponentials; Tor of Witt modules.

## 8. Ranked residue (smallest sub-lemmas)

1. **`valuationBound_47`** (atom reordering, 310 outside 8 ∪ 10). It has a closed form on fresh coordinates
   (`valuationBoundGtTor` 209), which is symmetric (`rhsIdentity` 17) and is then projected
   (`valuationBoundSubfieldNodup_3` 108). The smallest sub-lemma carrying the weight is
   `submoduleInProof_72.polynomialIdentity_2` (inside `castMemPow`, 144). It is the induction step of Kummer's
   congruence `X^{p^m} ≡ 1 mod (X−1, p)^{m+1}` acting on lattices (§5.3), and is **classical in content**: binomial
   valuations plus node 8. Next to port: `subringConditionFinsupp_of` (one public statement, three private helpers
   to re-prove), then `valuationBoundGtTor_of`.
2. `SubringCondition_6.proj` (62), `aevalIffIdentity_9` (41, the `g₄` lattice identity), `…Condition_2.over` (24),
   `inductionOnEmpty`, `submoduleInProof_409` (17 each), `submoduleIdentity_173` (16), `submoduleEqValuationBound` (15),
   `submoduleIdentity_117` (14); `powBoundGt`, `.add`, `.map`, `torEqY`, `box`, `equivEqZero` ≤ 10 each.

## 9. Files

- `own-abc/OwnAbc/S07R20Witt/Witt.lean`: audit tools; the comparison calculus (copied from round 2); node 14; node 11
  (11, 11a–c); node 12 (12a–c, node 10 packaged); the atom calculus; plugs `*_release`, `*_ours` (every field
  listed), drop-ins `*_imp`; audit and measurements. About 10 min.
- `own-abc/OwnAbc/S07R20Witt/audit-output.txt`.
