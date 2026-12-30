# Step 7 round 5: the PG(2,p) plane count — `ResidueGeometry.finsuppEqAdd`

*Dec 30 2026. Lean: `own-abc/OwnAbc/S07R5Plane/` in /home/user/absolute-shtuka-extract (not committed).
Status: complete for this round (Dec 30). `Plane.lean`, `Measure.lean`, `Measure2.lean` compile (`lake env lean`, exit 0,
no sorry, no warnings in `Plane.lean`); axioms of every ours-theorem: propext, Classical.choice, Quot.sound. Audit in
`S07R5Plane/audit-output.txt`, sizes in `measure-output.txt`, `measure2-output.txt`.*

## Status table

| piece | before (round 4) | now | Lean | size (closure w/o proj.) |
|---|---|---|---|---|
| plane count `ResidueGeometry.finsuppEqAdd` | leaf 2,078, "no source we know" | **source found** (§1: the incidence identity NᵀN = pI + J of PG(2,p), as an inequality for Frobenius limits); **ours** `finsuppEqAdd_of` | `Plane.lean` | 2,078 → imported 2,075 (top layer), 2,067 (all layers ours) |
| transfer `lhsLeRhs` | inside, 863 outside `countImpl` | plain math §2.5; **ours** `lhsLeRhs_of` from 6 `TransferFacts` | `Plane.lean` | 1,877; every transfer leaf ≤ 35 own; 118 outside the Frobenius core |
| finite count `countImpl` | inside, 1,214 | plain math §2.4; **ours** `countImpl_of` from lower, upper, 2 moment identities | `Plane.lean` | 1,214 → imported 1,213 / 1,205 (bounds ours); 205 outside the core |
| upper bound `logHeightLeFinrank_3` | inside, 1,113 (569 own) | plain math §2.3 (Castelnuovo residual sequence); **ours** `upper_of`, `projection_of` | `Plane.lean` | 1,113 → imported 1,111; leaves 1–49 own each |
| lower bound `finitePlaceLeInfinitePlace` | inside, 614 (70 own) | plain math §2.2 (restriction to rational points); **ours** `lowerP_of`, `lower_of`, `incidence_of`, `lineInj_of` | `Plane.lean` | 612 → imported 609; incidence and injectivity now Mathlib-only (0 release theorems) |

## 0. First reading (Count.lean, Approx.lean)

* `finsuppEqAdd` is literally `CoeffConditionEvalEvalCondition.lhsLeRhs countImpl onePointInfty_5 f c z s`
  (Count.lean, one line). `lhsLeRhs` (Approx.lean) **takes the count as a hypothesis** (∀ P, …); its own content is
  a density argument: rescale by p^{f+i}, round, pass to the limit i → ∞ by continuity.
* `countImpl` (Count.lean, 15 lines) compares two eventual (n ≫ 0) estimates of rank E_n, from
  `finitePlaceLeInfinitePlace` (lower) and `logHeightLeFinrank_3` (upper), using the first-moment identities
  `sumIdentity_158`, `sumIdentity_128`, and `nlinarith` on the n-expansion.

## 1. The classical source: the incidence identity of PG(2, p) (NᵀN = pI + J)

Let N be the (p²+p+1)×(p²+p+1) line–point incidence matrix of PG(2, p): every point lies on p+1 lines, every two
points on exactly one line, so **NᵀN = (p+1)I + (J − I) = pI + J** (Bose 1939; the BIBD identity NᵀN = (r−λ)I + λJ with
r = p+1, λ = 1; Fisher's inequality is its corollary). For vectors v_P (P a point) in a Hilbert space, put L_ℓ = Σ_{P∈ℓ} v_P.
Then

  Σ_ℓ |L_ℓ|² = ⟨v, NᵀN v⟩ = p·Σ_P |v_P|² + |Σ_P v_P|²,  i.e.  **Σ_lines |L_ℓ|² − p·Σ_points |v_P|² = |Σ_P v_P|².**

And the total can be read on the pencil through any point c: Σ_P v_P = Σ_{ℓ∋c} L_ℓ − p·v_c (the p+1 lines through c
cover every point once, c itself p+1 times).

The plane count is **exactly this identity, with "sum" replaced by the Frobenius limit and "=" weakened to "≤"**
("point"/"line" here in the abstract plane PG(2,p); in P²(K) the filtrations sit on rational lines and the limits at
rational points, §2.1 — the same incidence structure, PG(2,p) being self-dual):
 * points: the filtrations z_P (c.z at the special point, z(j, a) at the others) — the v_P;
 * line ℓ: the Frobenius limit of the p+1 filtrations on ℓ ≅ P¹ — `onePointOnePoint j` (the p+1 lines through c),
   `onePointInfty_2 a b` (the p² others) — the L_ℓ;
 * the total: `AddSubmonoidIsFormCondition` = (Frobenius limit over the pencil P¹ of the lines through c, each line limit
   read in c's cell, `H j`) ⊞ p·c.z′ — literally Σ_{ℓ∋c} L_ℓ − p·v_c, with c.z′ (the opposite of c.z) for −v_c;
 * `PlaneCount`: Σ_ℓ |L_ℓ|² − p·Σ_P |z_P|² ≤ |total|².
In the split (abelian) case — all filtrations in one apartment, i.e. real functions on a probability space — the
Frobenius limit of a line is the sum of its points (a Hecke modification of the trivial bundle on P¹ by integer
weights a_v is ⊕ O(Σ a_v) on each graded piece), and the count is the identity above with equality.
The first-moment identities are the linear shadow of the same matrix: `sumIdentity_128` (Σ_ℓ fm(L_ℓ) = (p+1)·Σ_P fm(z_P):
the column sums of N are p+1) and `sumIdentity_158` (fm(total) = Σ_P fm(z_P)).

So the round-4 statement "no source we know" is corrected: **the plane count is the CAT(0)/Frobenius-limit
version of the variance identity NᵀN = pI + J of the projective plane.** What is the framework's own is only that the
nonlinear "sum" (Frobenius limit = Langer's strong HN filtration) satisfies the identity as an inequality in the right
direction, and the proof method below (a Hilbert-function sandwich) — itself classical in kind.

## 2. Plain math of the proof (numbered; Lean names in brackets)

**Weights.** For an integer-step filtration x with weights w_i (one per graded piece, Σ over a basis of the mass
system) and a level c: `onePoint_11 x c` = c·mass − fm(x) = Σ_i (c − w_i) =: Σ_i m_i, and
`onePoint_10 x c` = (|x|² − (2c−1)fm(x) + c(c−1)mass)/2 = **Σ_i C(m_i, 2)** (m_i = c − w_i the "multiplicity" on piece i).
So the radius² enters only through Σ C(m_i, 2).

**2.1 The linear system** [`ComputableIrreducibleCondition`, `E n`, `subInProof_63`]. Data: a cell c (filtration c.z with
steps in [−R, R]) and filtrations z(j, a) (j ∈ P¹(F_p), a ∈ F_p), all with integer steps in [−R, R]. Attach them to the
p²+p+1 **F_p-rational lines of P²(K)**: c.z to L = x₀, z(∞, a) to a·x₀ + x₂, z(s, a) to a·x₀ + x₁ + s·x₂
[`matrixInProof_165`: the condition is on the first row of the matrix, `subInProof_63` substitutes rows]. E_n = degree-n
ternary forms (coefficients in the mass system) which on graded piece i are divisible by ∏_l L_l^{m_l(i)} — a
**filtered divisor supported on all rational lines**. One condition alone has codimension
(n+1)·Σ_i m_i − Σ_i C(m_i, 2) = (n+1)·o11 − o10 [`SubVecMulTheory.subEqAdd_2`] (divisibility by a form of degree m in
degree n: C(n+2,2) − C(n−m+2,2)). The "lines" of the count are the p²+p+1 **rational points** x (where p+1 of the rational
lines meet); by self-duality of PG(2,p) the incidence structure is the same (NᵀN = NNᵀ = pI + J).

**2.2 Lower bound: restriction to the rational points** [`ComputableIrreducibleCondition.finitePlaceLeInfinitePlace` =
reindexing of `SubVecMulTheory.finitePlaceLeInfinitePlace`, Point.lean]. For n ≫ 0:
 1. (generic codimension lemma, [`sumBound_66`]) if J_x : forms → (q-jets at x) are simultaneously surjective with sections
    S_y, J_x S_y = δ_{xy} [`matrixIdentity_353`, needs n ≥ (#points − 1)q² + q], then
    codim(⋂_l E_l) ≤ Σ_l codim E_l − Σ_x (Σ_{l∋x} codim B_{x,l} − codim ⋂_{l∋x} B_{x,l}),
    B_{x,l} ⊇ J_x(E_l) the jet condition of line l at x [`matrixLeSubmoduleIdentity`, `matrixEqMul_56`].
    (Pure linear algebra: rank–nullity for the block map, `comapSubmoduleSub_2`, `comapSubmoduleSubmoduleSystem`.)
 2. (the P¹ count at a point, [`matrixEqOnePoint` ← `sumIdentity_236`]) at x, the p+1 lines through x become p+1 points on
    the P¹ of directions at x; for q ≥ 2(p+1)R the dependency of their jet conditions is exactly
    Σ_t codim B_t − codim ⋂_t B_t = o10(line limit at x) − Σ_{l∋x} o10(z_l),
    the "line limit" being the fibre at ∞ of the saturated filtration of the Hecke modification of the trivial bundle on
    P¹ at the p+1 points (`onePointData`; after rescaling it is the Frobenius limit, §2.5). This is Riemann–Roch /
    Grothendieck splitting on P¹: sections of degree q of ⊕O(d_i) number Σ (q + 1 − d_i).
 3. (incidence, [`sumIdentity_388`]) Σ_x Σ_{l∋x} f(l) = (p+1)·Σ_l f(l): every rational line has p+1 rational points.
 4. Hence rank E_n ≥ C(n+2,2)·mass − (n+1)·Σ_l o11(z_l) − p·Σ_l o10(z_l) + Σ_x o10(line limit at x)  [`LowerBound`].
 Abelian check: with plain multiplicities m_l, the true codimension of divisibility by ∏ L_l^{m_l} is (n+1)D − C(D,2),
 D = Σ m_l; and C(D,2) = Σ_l C(m_l,2) + Σ_{l<l'} m_l m_{l'} = Σ_l C(m_l,2) + Σ_x [C(Σ_{l∋x} m_l,2) − Σ_{l∋x} C(m_l,2)]
 because **two rational lines meet in exactly one rational point** (λ = 1). So 4 is exact in the abelian case.

**2.3 Upper bound: residual sequence along the special line** [`logHeightLeFinrank_3`, LogHeightLeFinrank.lean,
AevalNeIdeal.lean]. Let G = `AddSubmonoidIsFormCondition` = (Frobenius-type limit over the p+1 rational points of the
special line x₀ = 0 of the cell-evaluated point limits H j) ⊞ p·c.z′, an integer-step filtration at level
(p²+p+1)R [`boxSmul_2`].
 1. (layers) D_{n,i} = forms in E_n whose x₀^k-coefficients for k < i are one c-step deeper [`differentialEqAevalAeval`];
    E_n ≤ D_{n,0} [`stepIffLe`]; rank D_{n,i} ≤ rank D_{n,i+1} + rank(the x₀^i-layer) [`addBound_331`]; the x₀^i-layer is a
    space of binary forms of degree n−i+1 on the line x₀ = 0 with conditions at its p+1 rational points (the filtrations
    H j, already split by c) and values in the graded piece gr_{R−i} of c [`sliceMemAdd`, `mapDomainEqDegree`].
 2. (P¹ section bound, [`rangeBound_17`]) rank(layer i) ≤ Σ_{r<e} rank(gr_{R−i}c ∩ fibre_∞.step(sumR − ((p+1)i + r))).
 3. (box sum, [`stepBoundInProof_60`, `rangeBound_22`]) regrouping by d = i + r, Σ_i rank(gr_{R−i}c ∩ fibre-step) ≤
    rank G.step((p²+p+1)R − d): the graded pieces of c inside a filtration split by c add up to the box-sum step.
    Together: rank E_n ≤ rank D_{n,n+1} + Σ_{d≤n} rank G.step(·−d) [`rangeBound_12`].
 4. (residual) D_{n+1,n+2} embeds in E_n by division by x₀ [`addBound_161`]; D_{0,1} = 0 [`botIdentity_21`]. So by
    induction rank E_n ≤ Σ_{d≤n} Σ_{i≤d} rank G.step(·−i) [`addLeRange_5`].
 5. (Abel summation for one filtration, [`rangeLeAdd_4`]) for n ≥ 2·level this double sum is
    ≤ C(n+2,2)·mass − (n+1)·o11(G) + o10(G)  [`UpperBound`].
 Classical: this is Castelnuovo's residual exact sequence 0 → I_{Z:ℓ}(n−1) → I_Z(n) → I_{Z∩ℓ, ℓ}(n) along the line
 ℓ = {x₀ = 0}, iterated, with the restriction to ℓ ≅ P¹ bounded by splitting type.

**2.4 The count** [`countImpl`; ours `countImpl_of`]. For one large n: lower ≤ rank E_n ≤ upper. The n² terms are equal;
the n-terms cancel since o11 is affine in fm and fm(G) = Σ_l fm(z_l) [`sumIdentity_158`], Σ_x fm(line_x) =
(p+1)Σ_l fm(z_l) [`sumIdentity_128`]; the mass terms cancel by the counts p²+p+1, p+1. What is left is
  Σ_x |line_x|² − p·Σ_l |z_l|² ≤ |G|²   [`PlaneCount`].

**2.5 Transfer to Frobenius limits** [`lhsLeRhs`, Approx.lean; ours `lhsLeRhs_of`]. For arbitrary filtrations z and a cell c
at Frobenius level f: approximate p^{f+i}·z by integer-step roundings at level p^{f+i}(R + i) [`approx`,
`tendstoGtDist_7`]; for an integer-step configuration P with P.c = p^i·c both sides scale by p^{−2(f+i)}
[`lhsEqValuationBound`, `rhsEqValuationBound`: the Frobenius limit of a rescaled integer-step family is the rescaled
saturated fibre, `powEqImage`, and cell evaluation is invariant under (f, c) ↦ (f+i, p^i c), `addIdentity_366`]; both sides
are continuous [`continuousLhs`, `continuousRhs`: the Frobenius limit and cell evaluation are 1-Lipschitz]; the right side
does not depend on the fibre [`rhsIdentity_2`]. Pass to the limit (`le_of_tendsto_of_tendsto'`).

## 3. Sizes of the release proof (`S07R5Plane/Measure.lean`, `measure-output.txt`; closures w/o projections; own = outside the other leaves of the same row group)

| node | closure | leaves (closure; own) |
|---|---|---|
| `ResidueGeometry.finsuppEqAdd` | 2,078 | `countImpl` (1,214; 200), `lhsLeRhs` (1,877; 863); outside both: 1 (itself) |
| `lhsLeRhs` (transfer) | 1,877 | `continuousLhs` (1,505; 2), `continuousRhs` (1,781; 12), `rhsIdentity_2` (1,484; 41), `tendstoGtDist_7` (276; 2), `lhsEqValuationBound` (1,561; 5), `rhsEqValuationBound` (1,795; 25) |
| `countImpl` | 1,214 | lower `finitePlaceLeInfinitePlace` (614; 67), upper `logHeightLeFinrank_3` (1,113; 146), `sumIdentity_158` (977; 19), `sumIdentity_128` (538; 4) |
| upper `logHeightLeFinrank_3` | 1,113 | `addLeRange_5` (1,099; 9), `boxSmul_2` (987; 5), `rangeLeAdd_4` (285; 7), `rangeBound_12` (1,089; 0), `botIdentity_21` (74; 1) |
| `addLeRange_5` | 1,099 | `rangeBound_12` (1,089; **993**), `addBound_161` (105; 9) |
| projection `rangeBound_12` | 1,089 | `addBound_331` (1,027; 73), P¹ bound `rangeBound_17` (518; 9), `stepBoundInProof_60` (985; 45), `rangeBound_22` (574; 2), `stepIffLe` (80; 1) |
| generic lower `SubVecMulTheory.finitePlaceLeInfinitePlace` | 612 | `sumBound_66` (91; 8), `matrixIdentity_353` (14; 6), **`matrixEqOnePoint` (551; 218)**, `subEqAdd_2` (322; 7), `matrixLeSubmoduleIdentity` (120; 19), matrix facts ≤ 4 each |
| P¹ count at a point `matrixEqOnePoint` | 551 | `sumIdentity_236` (528) |
| moment `sumIdentity_158` | 977 | `onePointInfty_5` (938; 5), `onePointEqSum_2` (531; 14), `stepIdentityEq_3` (827; 5) |
| `rhsEqValuationBound` | 1,795 | `powEqImage` (1,101; 0), `valuationBoundIdentity_35` (1,793; 12), `onePointEqValuationBound_2` (1,557; 0), `addIdentity_366` (1,027; 0) |
| `continuousRhs` | 1,781 | `continuousOnePoint_2` (1,556; 57), `continuousGt_19` (1,023; 214), `continuousOnePoint_3` (1,499; 0) |

Against the round-4 Frobenius-limit core (`existsSubmonoidEndSub` ∪ `tendstoGtValuationBound` ∪ `submoduleIdentity_2` ∪
`submoduleInProof_52`, 1,759): `finsuppEqAdd` minus core = **319**, `countImpl` minus core = **214**. So most of the 1,214
of `countImpl` and almost all of the 863 of `lhsLeRhs` is the shared core (saturated filtrations on P¹, cell evaluation
`subInProof_12` through `H j`, Frobenius limits and their continuity/scaling), not plane geometry. Every transfer leaf has
≤ 41 own theorems: the transfer is bookkeeping on top of the core.

**Second pass** (`Measure2.lean`, `measure2-output.txt`). Each leaf minus the Frobenius core: `addBound_331` 80 (one
layer of the residual recursion), `sumIdentity_158` 29, `addBound_161` 28, `subEqAdd_2` 27, `boxSmul_2` 27,
`stepBoundInProof_60` 26, `matrixEqOnePoint` 23, `matrixLeSubmoduleIdentity` 16, `sumIdentity_128` 12, `rangeBound_17` 9,
`sumBound_66` 8, `rangeLeAdd_4` 8, `rangeBound_22` 4; `lhsLeRhs` 118. Inside `countImpl` the core piece is the
cell-evaluation map `OnePointHzTheory.existsSubmonoidEndSub` (1,004; 207 outside the other core pieces), reached through
H j = cell evaluation of a saturated family. The P¹ count `sumIdentity_236` (528) is saturated-family theory on P¹
(`Data.onePointInfty` 505, `Data.rangeIdentity_12` 503, `Data.sumIdentity_3` 508: the fibre filtration of a Hecke
modification and its section count — Grothendieck splitting / Riemann–Roch on P¹), with ≤ 2 own theorems outside.

## 4. Lean (ours) — `own-abc/OwnAbc/S07R5Plane/Plane.lean`, audit in `audit-output.txt`

`#r5_proof`: every theorem below has **0 release theorems beyond its statement's vocabulary**; `#r5_direct`: cites no release
theorem. Axioms: propext, Classical.choice, Quot.sound.

| ours | replaces (release) | closure (= vocabulary) | hypotheses (release leaf) |
|---|---|---|---|
| `countImpl_of` | `ComputableIrreducibleCondition.countImpl` | 935 | `LowerBound` (`finitePlaceLeInfinitePlace`), `UpperBound` (`logHeightLeFinrank_3`), `MomentTotal` (`sumIdentity_158`), `MomentLines` (`sumIdentity_128`) |
| `lhsLeRhs_of` | `CoeffConditionEvalEvalCondition.lhsLeRhs` | 1,135 | count ∀ P, `hH` (`onePointInfty_5`), `TransferFacts`: `contL` (`continuousLhs`), `contR` (`continuousRhs`), `fibre` (`rhsIdentity_2`), `approx` (`approx` + `tendstoGtDist_7`, stated as an existence of rescaled integer-step approximants), `lhsScale` (`lhsEqValuationBound`), `rhsScale` (`rhsEqValuationBound`) |
| `finsuppEqAdd_of` | `ResidueGeometry.finsuppEqAdd` | 1,135 | the union of the two rows above |
| `upper_of` | `logHeightLeFinrank_3` | 935 | `proj` (`rangeBound_12`), `div` (`addBound_161`), `bot` (`botIdentity_21`), `abel` (`rangeLeAdd_4` with `boxSmul_2`) |
| `projection_of` | `FinRotateCeilSubNatCastTheory.rangeBound_12` | 935 | `start` (`stepIffLe` + rank monotone), `layer` (`addBound_331`), `p1` (`rangeBound_17`), `box` (`stepBoundInProof_60`), `split` (`rangeBound_22`) |
| `lower_of` | `SubVecMulTheory.finitePlaceLeInfinitePlace` | 516 | `codim` (`sumBound_66`, generic in all types), `sep` (`matrixIdentity_353` with `detIdentity_21`, `matrixIdentity_581`), `jet` (`matrixLeSubmoduleIdentity` with `matrixEqMul_56`), `pencil` (`matrixEqOnePoint`), `single` (`subEqAdd_2` with `matrixNeZero_51`), `top` (`rank_top_eq_card_mul_mass` + `cardEqAdd_3`) |
| `lowerP_of` | `ComputableIrreducibleCondition.finitePlaceLeInfinitePlace` | 516 | the generic lower bound ∀ z (`GenericLower`) |
| `incidence_of` | `SubVecMulTheory.sumIdentity_388` | **0** | none (Mathlib only): Σ_x Σ_{l∋x} f(l) = (p+1)Σ_l f(l) |
| `lineInj_of` | `SubVecMulTheory.injectiveInProof_150` | **0** | none (Mathlib only) |

Imported composites (release leaves plugged in; closures w/o projections): `countImpl_imported` 1,213 (release 1,214),
`countImpl_imported_deep` (upper ours) 1,210, `countImpl_imported_both` (both bounds ours) 1,205; `upper_imported` 1,111,
`projection_imported` 1,088, `lower_imported` 609 (release 612); `finsuppEqAdd_imported` 2,075 (release 2,078),
`finsuppEqAdd_imported_deep` (every layer ours) **2,067**.

**Leaves of `finsuppEqAdd_imported_deep`** (2,067; outside all leaves: 6 tiny matrix facts `detIdentity_21`,
`matrixEqMul_56`, `matrixIdentity_581`, `matrixIdentity_800`, `matrixNeZero_51`, …). Own = outside all other leaves:
`addBound_331` 38, `rhsIdentity_2` 35, `rhsEqValuationBound` 18, `continuousRhs` 12, `matrixEqOnePoint` 10, `subEqAdd_2` 9,
`addBound_161` 8, `sumIdentity_158` 8, `sumBound_66` 7, `rangeBound_17` 6, `matrixIdentity_353` 6, `lhsEqValuationBound` 5,
`matrixLeSubmoduleIdentity` 5, `boxSmul_2` 4, `sumIdentity_128` 4, `stepBoundInProof_60` 3, `rangeLeAdd_4` 3, ≤ 2 the rest.
No leaf carries more than 38 theorems of its own: **the plane count is now 25 small leaves on top of the shared
saturated-family / Frobenius-limit core** (1,759 of round 4; the count's own share outside it is 205, the transfer's 118).

## 5. Corrections to round 4

1. "The one inequality with no source we know: the plane count" — it is the **incidence/variance identity of PG(2,p)**,
   NᵀN = pI + J (Bose; BIBD with λ = 1), i.e. Σ_lines |L_ℓ|² − p Σ_points |v_P|² = |Σ v_P|² with the total read on the pencil
   through c as Σ_{ℓ∋c} L_ℓ − p v_c — weakened to "≤" for Frobenius limits (equality in the split case, §1). Classical
   identity; the framework's content is that the nonlinear sum satisfies it as an inequality.
2. The geometry: the filtrations sit on the p²+p+1 **rational lines** of P²(K) (divisibility conditions, a filtered
   divisor), and the "line limits" are taken at the p²+p+1 **rational points** (the P¹ of directions at a point carries the
   p+1 lines through it). Round 4 said "points" and "lines" the other way round; PG(2,p) is self-dual so the count is the
   same.
3. "Upper bound by degree recursion (569 own)": the 569 is almost all the core (cell evaluation of saturated families);
   outside the core the upper bound's leaves own 80 + 28 + 27 + 26 + 9 + 8 + 4. The recursion is Castelnuovo's residual
   exact sequence along the special line, the P¹ step is Grothendieck splitting.
4. "`lhsLeRhs`: 863 outside `countImpl`, passing the count to Frobenius limits" — those 863 are the Frobenius-limit
   core (continuity, scaling, fibre independence); outside the core `lhsLeRhs` is 118, and each of its six leaves owns ≤ 35.

## 6. What still resists (ranked; smallest sub-lemma; why)

1. **The shared core reached by the count**: `OnePointHzTheory.existsSubmonoidEndSub` (cell evaluation map, 1,004; 207
   outside the rest of the core) and the saturated-family fibre theory on P¹ (`Data.onePointInfty` 505,
   `Data.rangeIdentity_12` 503, `Data.sumIdentity_3` 508). Classical in kind (Hecke modifications of the trivial bundle on
   P¹, Grothendieck splitting, Langer's strong HN) — the same core as round 4 §3b; not specific to the plane count.
2. **One layer of the residual recursion** `FinRotateCeilSubNatCastTheory.addBound_331` (80 outside the core; 38 outside all
   leaves): the x₀^i-layer of E_n maps into binary forms on the special line with the H j conditions (`sliceMemAdd`,
   `tEqPolynomial`: a projector onto gr_{R−i} c). Bookkeeping on monomial slices; next: `addBound_331_of`.
3. **Transfer leaves** `rhsIdentity_2` (35 own: the right side does not depend on the fibre, `powIdentity_346` /
   `matrixIdentity_819`: pairings with the opposite of c are fibre-independent) and `rhsEqValuationBound` (18). Bookkeeping.
4. **The P¹ count at a point** `matrixEqOnePoint` → `sumIdentity_236` (23 outside the core): Riemann–Roch on P¹ for the
   jets; classical.
5. Not formalized: the abelian-case equality of §1 (a check of the classical identity, not needed by the proof).

## 7. Files
`own-abc/OwnAbc/S07R5Plane/Plane.lean` (ours: `countImpl_of`, `lhsLeRhs_of`, `finsuppEqAdd_of`, `upper_of`, `projection_of`,
`lower_of`, `lowerP_of`, `incidence_of`, `lineInj_of`; imported composites; audit), `audit-output.txt`, `Measure.lean`,
`measure-output.txt`, `Measure2.lean`, `measure2-output.txt` (sizes; nothing ours).
