# Step 7 round 4: the partner construction — `matrixBound_54` (approximate tail signatures)

*Dec 30 2026. Lean: `own-abc/OwnAbc/S07R4Partner/` in /home/user/absolute-shtuka-extract (not committed).
Status: complete for this round (Dec 30). `Partner.lean` compiles, no sorry; axioms of the four ours-theorems:
propext, Classical.choice, Quot.sound; audit in `S07R4Partner/audit-output.txt`, sizes in `measure*-output.txt`.*

## Status table

| piece | before (round 3) | now | Lean | size (closure w/o proj.) |
|---|---|---|---|---|
| `matrixBound_54` (ε-tail signatures) | unread leaf, 3,153 ("1,290 own") | plain math §2; **ours** `matrixBound_54_of` (layer A) | `Partner.lean` | 3,153 → leaves Cut 2,063, Sig 2,575, Eval 2,033/2,200, Align 2,278, SmallFacts 1,200; imported 3,150 |
| (Sig) explicit signature `icoEqTop` | inside the leaf | **ours** `icoEqTop_of` (layer B) from 13 cell-condition facts | `Partner.lean` | 2,575 → imported 2,573; deepest field = extremality |
| (Align) `icoGe_2` | inside the leaf | **ours** `icoGe_2_of` (layer C) from averaging + convergence + 3 splitting facts | `Partner.lean` | 2,278 → imported 2,277; avg 1,352, conv 1,935 |
| extremality `AtTopMeasureCondition.finsuppEqAdd` | inside the leaf | **ours** `extremal_of` (layer D) from the **plane count** + 7 facts | `Partner.lean` | 2,330 → imported 2,327; plane count 2,078 |
| all four layers composed | — | `matrixBound_54_imported_ABCD` | `Partner.lean` | 3,148 (release 3,153) |


## 0. Route
spectral theorem `ResidueGeometry.measurableSetEqIoc` (5,059) → partner existence `algebraMapEqIsUnit` (4,235) →
tail signature `powBoundInProof_565` (3,940) → **`matrixBound_54`** (3,153), file
`src/P/Framework/PointHyperplaneModels/CellDecompositions/ElimInrLeMatrix.lean`.

## 1. Sizes, first two layers (`Measure.lean`, `Measure2.lean`, run Dec 30; closures w/o projections)

`matrixBound_54`: 3,153 in closure, 868 reached by its statement's vocabulary, 2,285 beyond.

| step | release | closure | own (outside the other steps) | content |
|---|---|---|---|---|
| (Cut) | `PerfectRingPosTheory.existsSubalgebraEndSubmoduleSystem` | 2,063 | 47 | cell projection makes a signature ε-balanced against every model of the family |
| (Sig) | `icoEqTop` | 2,575 | 370 | the explicit signature `X.topInProof_22 j θ ϱ` is an ε-signature for j, ϱ large |
| (Align) | `icoGe_2` | 2,278 | 372 | parameters (ϱ, j, j′, θ′) aligning the signature of X with the moved signature of the dual X^∨ |
| (Eval) | `topEqSetoid`, `subgroupZModEqSetoid` | 2,033 / 2,200 | 0 / 34 | the signature's `sig` = cell-evaluated Frobenius limit of the point filtrations |
| assembly | — | — | 107 | inequality chase |

Union of (Cut) ∪ (Sig) ∪ (Align) = 3,003 of 3,153. The three steps share a core of ≈ 2,000 theorems (Frobenius
limits of saturated families on P¹, cell evaluation `subInProof_12`, the L² cone). The Frobenius-limit convergence
`tendstoGtValuationBound` (1,483) has 0 own: it lies inside (Align).

Second layer (own = outside the other leaves listed in the same row group):

| inside | leaf | closure | own | content |
|---|---|---|---|---|
| (Sig) | `AtTopMeasureCondition.finsuppEqAdd` | 2,330 | **319** | the extremality lower bound of the signature (field `finsuppEqAdd`), from the **plane count** `ResidueGeometry.finsuppEqAdd` over P²(F_p) |
| (Sig) | `AtTopMeasureCondition.existsArithmeticAbelianHeights` | 2,041 | 62 | the `elimInr` bound |
| (Sig) | `supportMonomialTop` | 653 | 12 | the cell `supportMonomial_3` approximates (p^j f₀, p^j h₀) within tail + 2/p^j |
| (Sig) | others (`comapBoundZeroLeOneLe`, `powLeMul_7`, `aIdentity`, `appCone_5`, `mulZeroEq`, …) | 1,761–1,999 | 0–24 | |
| (Align) | `zIdentityLeMul` = `supportMonomialDistinct` | 1,352 | 200 | **random-phase averaging**: for most of J phases the two cell evaluations commute |
| (Align) | `distGe_4` | 1,935 | 177 | Frobenius-limit convergence + uniform cell approximation |
| (Align) | `distGe_4` → `tendstoGtValuationBound` | 1,483 | 519 (in distGe_4) | Cauchy sequence of rescaled Frobenius pullbacks |
| (Align) | `distGe_4` → `OpensIsAffineOpenCondition.distBound_151` | 1,284 | 415 (in distGe_4) | at a fixed Frobenius level f, cell evaluation at depth j′ ≈ cell-cut of depth-j evaluation |
| (Cut) | `existsCutSmall` → `ZModTailDistSigData.pderivEqAeval` | 1,990 | 1,386 outside `supportMonomialTop` | the cell projection of a signature is again a signature |

Against the whole of `matrixBound_54` (each own = outside the other eight):
`supportMonomialDistinct` 182, `finsuppEqAdd` 292, `distBound_151` 142, `existsArithmeticAbelianHeights` 68,
`pderivEqAeval` 44, `appCone_5` 10, `supportMonomialTop` 8, `tendstoGtValuationBound` 0; outside all nine: 297.

## 2. Plain math of `matrixBound_54` (numbered; Lean names in brackets)

**Setting** (as in round 3, §2): K = F̄_p; M a mass-1 system with the stable GL action a; M.F its complete CAT(0)
cone of L²-filtrations (pairing ⟨·,·⟩ = `conePairing`, box sum ⊞, radius |·|). A point–hyperplane model X has line
filtrations F(d) and hyperplane filtrations H(φ); f_i = F(e_i), h_i = H(coord_i), V = f₀ ⊞ f₁, V′ = h₀ ⊞ h₁, and the
*point filtrations* π_s = ½(F(pt s) ⊞ H(pt* s)) at the p+1 points s ∈ P¹(F_p) [`pointFiltration`]. X^∨ is the dual
model (F and H exchanged, GL acting through transpose-inverse) [`evalIdentity_3`; `X^∨.f i = X.h i`, `X^∨.h i = X.f i`].
w = the transposition of coordinates 0 and 1 [`subgroupZMod_5 p 0 1`].

**2.1 Frobenius limits on P¹** (vocabulary; round 2 and track 37). For filtrations z_v at finitely many points
v ∈ N ⊂ P¹(K), `submoduleInProof_34 p N z` =: ξ(z) is the limit over f of p^{-f}·(saturated filtration of the
f-th Frobenius pullback of the Hecke modification of the trivial family by the z_v) [`tendstoGtValuationBound`].
This is Langer's *strong* Harder–Narasimhan filtration of a parabolic bundle on P¹ (HN filtration on the perfection);
in rank 2 with three points the gap is Han's syzygy gap δ* (Han–Monsky), project memory track 37 / HK thread.
Its fibre at s is `frobeniusLimit p N z s` [`submoduleIdentity_2`]; `onePointInfty_3 X` = fibre at ∞ of
ξ(F(pt ·)) ("the star of X"); |star| = |ξ| for every fibre [`submoduleIdentity_7`].

**2.2 Cells.** A *cell* c = (z, z′, R) [`TopIntSmulSubData`] is a pair of opposite filtrations with integer steps
in [−R, R]; it splits M into graded pieces π_m = z_{≥m} ∩ z′_{≥−m} (m ∈ [−R, R]) [`TopIntSmulSubData.iccIff`],
i.e. it is an *apartment* (a splitting into ≤ 2R+1 pieces). Two maps come with it:
 * the *cell projection* c♭ [`valueNonnegPolynomialLe`, a lax endomorphism S ↦ ⊕_m gr_m S]: rank preserving, fixes every
   filtration split by c, never decreases pairings with filtrations split by c [`hxTopLe`, `yIdentity_11`]. In building
   language: the retraction onto the apartment of c (passing to the associated graded).
 * the *cell evaluation* ξ ↦ ξ⟨j, s, c⟩ [`submonoidEnd.subInProof_12`]: the fibre at s of the Frobenius-limit object ξ,
   taken *after the elementary modification at s along c at Frobenius depth j* (generators of level j+i are evaluated
   against c scaled by p^i, `genEqSmul`). It preserves the rank law and the radius [`matrixIdentityMatrixEq_2/_3`],
   is 1-Lipschitz in ξ [`distBound_68`], its result is split by c [`submonoidEndComapBound`], it is invariant under
   (j, c) ↦ (j+1, p·c) [`smulIdentity_10`], and with c = 0 it is the plain fibre [`submonoidEndAevalIffEq`].
The cells used are `supportMonomial_3 h j θ ϱ` for an opposite pair h = (n, n′): z = round_R((p^j·n) shifted by θ),
R = ϱp^j, from `cellIff` (SubStep.lean); so p^{-j}z ≈ n within tail_ϱ(n) + 2/p^j [`distBound_129`,
`supportMonomialTop`]. θ ∈ [0,1) is the *phase* of the rounding.

**2.3 Tail signatures** [`ZModTailDistSigData X ε`]. A GL-equivariant, scalar-invariant line family H on F_p^(∞)
whose value H₀ = H(e₀) imitates the star of X up to ε: same tail profile, |H₀| = |star| ± ε, first moment ≈ 0,
ε-balanced against (f_i, h_i) for i ≤ 2 (`polynomialMvPolynomial_2 x x′ z = −(⟨z,x⟩ + ⟨z,x′⟩) ≤ ε`),
⟨H₀, f₀ + f₁⟩ ≈ (p+1)|f₀|², and the *extremality lower bound*
  (p² + p + 1)(|star|² − p|f₀|²) ≤ |ξ(H(pt ·) ⊞ (p/(p+1))h₀)_∞|² + ε. [field `finsuppEqAdd`]
Derived: b = box limit of H(e_n) (GL-fixed), `fromBlocksIdentity` = b ⊞ ((p+1)/2)h₀, `sig` = H₀ ⊞ ((p+1)/2)V′.
*Domination* [`DerivationIntermediateFieldCondition δ`]: in every rank-preserving image and every opposite pair (n, n′)
splitting the images, Σ_s ⟨F(pt s), n⟩ − δ|n| ≤ ⟨H₀, n⟩.

**2.4 Statement** [`matrixBound_54`]. For a finite pairwise compatible family 𝒢, X = 𝒢 i₀, ε > 0: there are an
ε-signature Φ of X and an ε-signature Ψ of X^∨ with (i) Φ is ε-dominating; (ii) Φ is ε-balanced against
every 𝒢 i at i ≤ 2 [`AtTopCondition_3`]; (iii) ⟨Ψ.sig, Ψ.b′⟩ − ε ≤ ⟨Φ.sig, w·Ψ.b′⟩ (b′ = `fromBlocksIdentity`).

**2.5 Proof** (ElimInrLeMatrix.lean, 30 lines).
 1. (Cut) [`existsSubalgebraEndSubmoduleSystem`, δ = ε]: there is η > 0 such that every η-signature Φ₀ of X has an
    ε-signature Φ and a lax endomorphism D (a composite of cell projections, one per model of the family) with
    Φ.H₀ = D Φ₀.H₀, D fixing what is balanced against all 𝒢 i, domination preserved, and Φ ε-balanced at (f₀, h₀) of
    every 𝒢 i [`SubalgebraEndTopIntIdemData`]. Proof: induction over the family; one step [`existsCutSmall`] projects
    by the cell of 𝒢 i at phase 0, and [`pderivEqAeval`] shows the projected family is again a signature.
 2. (Sig) [`icoEqTop`], applied to X with tolerance η and to X^∨ with tolerance ε: for j ≥ j₀, ϱ ≥ ϱ₀, θ ∈ [0,1),
    the *explicit signature* H(v) = ξ(F on the pencil ⟨e₀, v⟩)⟨j, 0, cell(f₀, h₀; j, θ, ϱ)⟩ [`topInProof_22`] is a
    tolerance-signature that dominates exactly (δ = 0) and satisfies the `ElimInrCondition_2 0` and `elimInr` bounds.
    In words: **the signature is the fibre at 0 of the Frobenius limit of the pencil of lines through e₀, read after
    the elementary modification at 0 along the p^j-rescaled, rounded pair (f₀, h₀).**
 3. (Eval) [`topEqSetoid`, `subgroupZModEqSetoid`]: Φ.sig = ξ(π)⟨j′, 0, cell(f₀,h₀; j′, 0, ϱ)⟩ and
    w·Ψ.sig = ξ(π)⟨j, 0, cell(h₁, f₁; j, θ′, ϱ)⟩, ξ(π) = Frobenius limit of the point filtrations of X.
 4. (Align) [`icoGe_2`] with T = P¹(F_p), z = π, α = f₀, α′ = h₀, β = f₁, β′ = h₁ and tolerance ε/B,
    B = |star(X^∨)| + ε + (p+1)/2·|X^∨.f₀|: there are ϱ, j, j′ (past the thresholds of 2) and θ′ with
      d( ξ(π)⟨j′,0,c₀⟩ , c₀♭ ξ(π)⟨j,0,c₁(θ′)⟩ ) ≤ ε/B,   c₀ = cell(f₀,h₀; j′,0,ϱ), c₁(θ′) = cell(h₁,f₁; j,θ′,ϱ).
    So after 3: d(Φ₀.sig, c₀♭(w·Ψ.sig)) ≤ ε/B.
 5. Take Φ₀, Ψ the explicit signatures with these parameters, Φ the cut of Φ₀ (step 1). Then
    (i) from the exact domination of Φ₀ and step 1 (δ = 0 ≤ ε); (ii) n = 0 is step 1, n = 1 is a radius bound
    [`addBound_209`], n = 2 is D's monotonicity plus `valueNonpos_4` (exact balance at f₂, h₂); (iii) with
    u = w·Ψ.b′ (balanced against every 𝒢 i, `subgroupZMod_45`):
      ⟨Ψ.sig, Ψ.b′⟩ = ⟨w·Ψ.sig, u⟩ ≤ ⟨c₀♭(w·Ψ.sig), u⟩ ≤ ⟨Φ₀.sig, u⟩ + |u|·ε/B ≤ ⟨D Φ₀.sig, u⟩ + ε = ⟨Φ.sig, u⟩ + ε
    (GL-invariance of the pairing; c₀♭ raises pairings with split u; Cauchy–Schwarz with |u| ≤ B [`addBound_205`];
    D raises pairings with balanced u; `cut.sig`).

**2.6 The (Align) step, one layer down** [`icoGe_2`, IcoGe2.lean]. Let ξ = ξ(π).
 1. (f₀,h₀) and (f₁,h₁) are two *commuting* opposite pairs (each splits the other) [`ComapBoundStepData`]; their box
    sums (α⊞β, α′⊞β′) are opposite and split everything both split [`matrixIdentityHnEq`]; ξ's fibres are split by it
    [`onePointLab`].
 2. **Random-phase averaging** [`supportMonomialDistinct`]: represent the two commuting pairs jointly as real functions
    (a, b) on a probability space (Ω, ν) [`TopComapBoundConstData.repGt_2`: joint spectral representation]. For J phases
    i/J, the set B_i ⊂ Ω where rounding p^j a with phase (i − m)/J and rounding −p^j b with phase i/J disagree are
    pairwise disjoint [`pairwiseGtDep`], so Σ_i ν(B_i) ≤ 1. Hence for J ≥ τ^{-2}, the average over the J phases of
    d(ξ⟨j,0,c_i⟩, ξ⟨j,0,cell(h₁,f₁; j, i/J, ϱ)⟩) is ≤ ε, where c_i is the cell refined from a common coarse cell e of
    the box sum. (This is the random-offset rounding argument: with a uniformly random grid shift, two roundings of
    nearby values disagree with probability ≤ the distance/mesh; here "nearby" is enforced inside each graded piece.)
 3. **Uniform cell approximation at a fixed Frobenius level** [`distGe_4` ← `distBound_151` + Frobenius-limit
    convergence]: replace ξ by its f-th approximant p^{-f}·HN(Frob^f …) (error ε/3, Cauchy); for a single saturated
    filtration of finite degree, evaluation in the depth-j′ cell c₀ is ε/3-close to c₀♭ applied to the depth-j evaluation
    in any refinement c of the cell (`submonoidEndBound_2`, a rank-distance bound + `distBound_138` truncation).
 4. Pick a good phase θ′ = i/J by pigeonhole (`Finset.exists_le_of_sum_le`) and combine 2–3 with the 1-Lipschitz cell
    projection [`lipschitzWithInProof_3`].

**2.7 The (Sig) step, one layer down** [`icoEqTop`, PderivEqAeval.lean]. With c = cell(f₀,h₀; j, θ, ϱ) and
η = tail_ϱ(f₀) + 2/p^j, the data (X, j, c) satisfies `AtTopMeasureCondition X j c η` (c is GL-fixed, splits everything
balanced at 0, and p^{-j}c ≈ (f₀,h₀) within η) [`supportMonomialTop`]. Every signature field follows from this
condition plus the 2.2 properties of cell evaluation:
 * equivariance and scalar invariance: GL permutes pencils, c is GL-fixed [`appHzAIdentityEq`, `mulZeroEq`];
 * radius, rank law, tail, mean: cell evaluation preserves the rank law [`matrixIdentitySumIdentityEq`, `distIdentity_79`,
   `valueEqZero_307`];
 * balance and the pairing with f₀+f₁ [`comapBoundZeroLeOneLe`, `powLeMul_7`]: from c splitting the f_i, h_i;
 * exact domination [`aIdentity`, `appCone_5`]: ξ dominates the sum of its inputs (`matrixBound_125`/`matrixBound_81`);
 * `elimInr` [`existsArithmeticAbelianHeights`]: comparison of two models' Frobenius limits (`powLeDist_2`);
 * **extremality** [`AtTopMeasureCondition.finsuppEqAdd`, ElimOnePoint.lean]: the only deep field. It is the
   **plane count** [`ResidueGeometry.finsuppEqAdd` = `ComputableIrreducibleCondition.countImpl`, Count.lean]: for a
   configuration of filtrations on the p²+p+1 points of P²(F_p) (one point c.z, and z(i, r) on the p+1 lines through it),
     Σ_{lines through c} |ξ(line)|² + Σ_{other lines} |ξ(line)|² − p·Σ_{points} |z|²  ≤  |iterated Frobenius limit|²,
   the iterated limit being the fibre at ∞ of ξ over the pencil of the cell-evaluated line limits, boxed with p·c.z′.
   Applied with the points of the plane ⟨e₀, e₁, e₂⟩ (`zModOnePoint_6`), every line limit has radius |star| up to 2η
   (GL moves each line to the standard one, `matrixIdentity_677`, `subLeMatrix_8`), which gives
   (p²+p+1)(|star|² − p|f₀|²) ≲ |…|².

## 3. Lean, layer A: `matrixBound_54_of` (ours) — `S07R4Partner/Partner.lean`, audit in `audit-output.txt`

`#r4_proof matrixBound_54_of`: 1,290 repository theorems in closure, **0 beyond the statement's vocabulary**;
`#r4_direct`: only vocabulary-level facts (pairing symmetry, `valueNonneg`, `IsOpposite.symm`, the GL-isometry facts
`matrixIdentity_20`/`coneIdentity_4`, `topConstSmul`). Axioms: propext, Classical.choice, Quot.sound.
`matrixBound_54_imported` (release leaves plugged in): 3,150 (release 3,153).

| hypothesis | release leaf | closure | own outside the other leaves |
|---|---|---|---|
| `CutExists` | `existsSubalgebraEndSubmoduleSystem` | 2,063 | 39 |
| `SigExists` | `icoEqTop` | 2,575 | 364 |
| `SigEval` | `topEqSetoid` ∧ `subgroupZModEqSetoid` | 2,033 / 2,200 | 0 / 2 |
| `Aligned` | `icoGe_2` | 2,278 | 372 |
| `SmallFacts` (15 fields) | see below | 1,200 (union) | 104 |

`SmallFacts` fields and their release lemmas (closure; own inside the 15): `cutMono` = `SubalgebraEndTopIntIdemData.matrixNonpos`
(289; 1), `cutSig` = `.sig` (594; 10), `cellMono` = `hxTopLe` (627; 107), `cellSplits` = `supportMonomial_5` (515; 21),
`cs` = `matrixLeDist` (22; 3), `commute` = `topEqOrNe`, `opp` = `eqOrNeElim`, `pointsSplit` = `Compatible.setoidInProof_5`,
`balV` = `topStep`, `balI` = `eqOrNeInl`, `domV` = `valueNonpos_12`, `dom2` = `valueNonpos_4`, `idx1` = `addBound_209`
(553; 7), `radB` = `addBound_205` (791; 234: the radius of the box limit b, `IsometryEquivCondition.leOfSqLeSqSqNonnegLe`),
`movedBal` = `subgroupZMod_45` (763; 110). Re-proved in our layer instead of cited: `distLeMul_8` (from `cutMono`),
`subLeSubLeftMulLeMulOfNonnegRight_2`, `memMapZModMem`/`leftInverseInvFunInjective`, `onePointMatrixEq` (rfl).
**Correction to round 3's "1,290 own":** the assembly of `matrixBound_54` itself is bookkeeping (107 own, almost all
the 15 small facts); the weight is in its three steps, which share a ≈ 2,000-theorem core.

## 2.8 (appendix to §2) The extremality field, one layer further: the plane count (Count.lean, FinitePlaceLeInfinitePlace.lean, LogHeightLeFinrank.lean)

Data [`ComputableIrreducibleCondition p M`]: a cell c (filtration z₀ = c.z with integer steps in [−R, R]) at one point
of P²(F_p), and filtrations z(j, a) at the other p² + p points (j ∈ P¹(F_p) a direction, a ∈ F_p a position on the
line). For n ≥ 0 let E_n ⊂ M ⊗ (ternary forms of degree n) [`E n`, `subInProof_63`] be the space of degree-n forms
whose Taylor expansion at each of the p²+p+1 rational points (moved to [0:0:1] by `matrixInProof_165`) lies in the
filtration step indexed by the order of vanishing (step R − m₀ for monomial exponent m₀) — the **linear system of
degree-n forms with filtration-weighted fat points at all F_p-points of P²**. Two estimates of rank(E_n):
 1. lower [`finitePlaceLeInfinitePlace`, via `SubVecMulTheory.finitePlaceLeInfinitePlace`]: C(n+2,2)·mass −
    (n+1)·Σ_points (first moments) − p·Σ_points (second moments) + Σ_{p²+p+1 lines} (second-moment term of the
    Frobenius limit of the line's p+1 points) — the expected dimension, corrected by the lines (each F_p-line carries p+1
    of the points, and its contribution is the line's Frobenius-limit filtration `onePointData … ∞`);
 2. upper [`logHeightLeFinrank_3`]: C(n+2,2)·mass − (n+1)·(first moment) + (second moment) of the single
    filtration `AddSubmonoidIsFormCondition` = fibre at ∞ of the Frobenius limit of the cell-evaluated line limits
    through the special point, boxed with p·c.z′ (a degree recursion `addLeRange_5`: E_{n+1} ≤ E_n + (a slice)).
Comparing the n-linear and constant terms (first moments cancel by `sumIdentity_128`) gives the count
  Σ_{lines} |ξ(line)|² − p·Σ_{points} |z|² ≤ |iterated limit|²  [`countImpl`, then `lhsLeRhs` passes to Frobenius limits].
Classification: the *technique* is the classical one of bounding the dimension of a linear system of plane curves with
prescribed (here filtered) multiplicities at points from below by the expected dimension plus line corrections and from
above by a restriction/degree recursion (Hilbert-function arguments for fat points; cf. Harbourne, Hirschowitz; for
F_p-rational configurations, the p²+p+1 points and lines of PG(2, p)). The *content* — that the iterated Frobenius limit
over the pencil dominates the line limits with weight p — is the framework's own; we know no source.

## 3b. Lean, layers B–D (all in `Partner.lean`; `#r4_proof` = 0 beyond the vocabulary, `#r4_direct` = no release theorem)

| layer | ours | closure | replaces (release) | hypotheses |
|---|---|---|---|---|
| B | `icoEqTop_of` | 1,149 | `icoEqTop` 2,575 | `SigFacts` (13 fields: `supportMonomialTop`, `L2Filtration.tendstoGtDist_2`, `appHzAIdentityEq`, `mulZeroEq`, `matrixIdentitySumIdentityEq`, `distIdentity_79`, `valueEqZero_307`, `AtTopMeasureCondition.comapBoundZeroLeOneLe`, `.powLeMul_7`, `.finsuppEqAdd`, `.aIdentity`, `.existsArithmeticAbelianHeights`, `appCone_5`); `toSubmoduleBound_3` re-proved from Mathlib (`eventually_le_of_continuous`) |
| C | `icoGe_2_of` | 1,152 | `icoGe_2` 2,278 | `AlignFacts` (5 fields: `avg` = `zIdentityLeMul`, `conv` = `distGe_4`, `box` = `matrixNonposMatrixIdentity`+`matrixIdentityHnEq`+`IsOpposite.constSmul(Const)`, `fibSplit` = `onePointLab`+`submoduleIdentity_2`, `lip` = `lipschitzWithInProof_3`); the pigeonhole over phases is Mathlib's `Finset.exists_le_of_sum_le` |
| D | `extremal_of` | 1,126 | `AtTopMeasureCondition.finsuppEqAdd` 2,330 | `PlaneFacts` (8 fields: `count` = `ResidueGeometry.finsuppEqAdd`, `star` = `subLeMatrix_8`, `rad` = `matrixIdentity_188`, `upper` = `logHeightLeBound`, `crude` = `matrixBound_34`, `lines` = `matrixIdentity_677`, `pts` = `powIdentityInftyEq`, `card` = `onePointEqAdd`) |

**Leaves of `matrixBound_54` after A–D** (`matrixBound_54_imported_ABCD`, 3,148; own = outside all other leaves; 16 outside all):

| leaf | closure | own | what it is |
|---|---|---|---|
| plane count `ResidueGeometry.finsuppEqAdd` | 2,078 | **222** | §2.8 |
| random-phase averaging `zIdentityLeMul`/`supportMonomialDistinct` | 1,352 | **175** | §2.6.2 |
| cell approximation at fixed Frobenius level `distGe_4` | 1,935 | **146** | §2.6.3 |
| small facts (15) | 1,200 | 104 | §3 |
| `elimInr` bound `existsArithmeticAbelianHeights` | 2,041 | 59 | comparison of two models' limits |
| the cut `existsSubalgebraEndSubmoduleSystem` | 2,063 | 40 | §2.5.1 |
| `onePointLab` (fibres split) | 1,234 | 33 | |
| all others (`supportMonomialTop`, `appCone_5`, Eval, …) | — | ≤ 8 each | |

**The shared core.** The Frobenius-limit object and its cell evaluation — `OnePointHzTheory.existsSubmonoidEndSub`
(1,004: the evaluation map exists), `tendstoGtValuationBound` (1,483: convergence), `submoduleIdentity_2` (fibre =
`frobeniusLimit`), `submoduleInProof_52` (degree condition) — has union **1,759**. `matrixBound_54` minus this core:
**1,394**. Outside the core: plane count 319, averaging 283, the cut's extremality transfer
`ComputableSizedCondition.finsuppEqAdd` 159. Inside `distGe_4`, the fixed-level cell approximation
`OpensIsAffineOpenCondition.submonoidEndBound_2` is 1,232 (949 outside `distBound_138`).

## 4. Known constructions? (our assessment, with sources; nothing checked against a source doing exactly this)

* **Frobenius limit of HN filtrations on P¹** (the core): Langer's strong HN filtration (A. Langer, *Semistable sheaves
  in positive characteristic*, Ann. Math. 159 (2004)); Brenner's HK slopes of syzygy bundles (H. Brenner, *The rationality
  of the Hilbert–Kunz multiplicity in graded dimension two*, Math. Ann. 334 (2006)); Trivedi's HK density / strong HN on
  curves (V. Trivedi, *Semistability and Hilbert–Kunz multiplicities for curves*, J. Algebra 284 (2005)). In rank 2 with
  three points the gap is Han's δ* (C. Han, thesis 1991; Han–Monsky, *Some surprising Hilbert–Kunz functions*, Math. Z.
  214 (1993)) — project memory, HK thread. **Classical.**
* **Cell evaluation at depth j with phase θ** (`subInProof_12` + `supportMonomial_3`): reading a Frobenius-limit object after
  an elementary modification along the p^j-rescaled, rounded filtration. The p^j rescaling with a phase θ ∈ [0,1) is the
  self-similarity used in Monsky–Teixeira p-fractals (P. Monsky, P. Teixeira, *p-Fractals and power series I*, J. Algebra
  280 (2004)); "cells" are integer splittings (apartments), **not** Farey/cell decompositions of P¹(ℝ). Citeable in spirit.
* **Random-phase averaging** (§2.6.2): the random-offset rounding argument (two roundings with a common uniformly random
  shift disagree with probability ≤ distance/mesh), run on the joint spectral representation of two commuting opposite
  pairs. Classical technique (Fubini; randomized rounding with a random shift); the joint representation `repGt_2` is the
  standard simultaneous diagonalization of commuting filtrations as functions on a probability space.
* **Plane count** (§2.8): Hilbert-function bound for linear systems with filtered fat points at all F_p-points of P²,
  lower bound by expected dimension plus line corrections, upper bound by a degree recursion; then Frobenius limits.
  Technique classical (fat points; Harbourne–Hirschowitz-type expected dimension), statement the framework's own: we know
  no source for "line limits − p·points ≤ iterated limit" over PG(2, p). This is the one genuinely new inequality
  in `matrixBound_54`; it is what makes the signature *extremal* (equality p − 1 = |N| − 2 of round 3 / track 37:
  the p+1 points on each line and the p²+p+1 lines are exactly where the weight p enters).
* Not involved: Farey/Stern–Brocot cell decompositions of P¹(ℝ), Bruhat–Tits, GIT.

## 5. Corrections to round 3

1. "`matrixBound_54`: 1,290 of its own" was measured against `existsLimSig` ∪ `existsDiagAct` ∪ `matrixLeMul_5` ∪
   convergence, i.e. against its *siblings* in `powBoundInProof_565`. Inside, its own assembly is bookkeeping (107);
   the weight is three steps sharing a 1,759-theorem core (Frobenius limit + cell evaluation, classical in kind).
2. "Built from the cell decompositions of P¹": the cells are integer splittings of the mass system (apartments) at
   depth j and phase θ, not decompositions of P¹. P¹ enters through the pencils of lines (P¹(F_p) = the p+1 lines
   through a point of a plane) and through the Frobenius limit on P¹_K.
3. "No classical source" narrows to one inequality: the **plane count** over PG(2, p) (and the transfer of
   extremality through a cell projection, `ComputableSizedCondition.finsuppEqAdd`, 159 outside the core).

## 6. What still resists in `matrixBound_54` (ranked; smallest sub-lemma; why)

1. **Plane count** `ResidueGeometry.finsuppEqAdd` (2,078; 222 own; 319 outside the core) = `countImpl` (1,214) +
   `CoeffConditionEvalEvalCondition.lhsLeRhs` (1,877; 863 outside `countImpl`: passing the finite-level count to
   Frobenius limits). Inside `countImpl`: the upper bound `logHeightLeFinrank_3` (1,113; 569 own: degree recursion
   `addLeRange_5`, `FinRotateCeilSubNatCastTheory.rangeBound_12`) and the lower bound `finitePlaceLeInfinitePlace`
   (614; 70 own: `SubVecMulTheory.finitePlaceLeInfinitePlace`). Genuinely the framework's own; smallest next target:
   write `countImpl_of` from the two rank bounds (pure algebra of the n-expansion, ≈ 25 lines release).
2. **Random-phase averaging** `supportMonomialDistinct` (1,351; 283 outside the core): private `stepLeReal_2` (the
   rank-distance bound on good phases), `repGt_2` (joint representation, 588), `existsIntMono` (common refinement,
   621). Classical technique; writable as a layer with `stepLeReal_2`'s statement as hypothesis (it is private, so
   the imported version must go through `supportMonomialDistinct`).
3. **Fixed-level cell approximation** `submonoidEndBound_2` (1,232; 949 outside `distBound_138`): for one saturated
   family of finite degree, cell evaluations at depths j′ ≥ j commute with the cell projection up to η. Bookkeeping on
   saturated families; not read this round.
4. **Cut transfer of extremality** `ComputableSizedCondition.finsuppEqAdd` (1,816; 159 outside the core) inside
   `pderivEqAeval`.
5. The core itself (1,759: Frobenius-limit convergence and cell evaluation) — classical in kind (Langer/Brenner/Trivedi),
   heavy in Lean.
6. Not reached this round: the other half of `powBoundInProof_565` (the ultrapower limit `existsLimSig`, 1,631;
   `existsDiagAct` 537; `matrixLeMul_5` 989), and P1–P7 of `algebraMapEqIsUnit` beyond P3.

## 7. Files
`own-abc/OwnAbc/S07R4Partner/Partner.lean` (ours: layers A–D, `SmallFacts`/`SigFacts`/`AlignFacts`/`PlaneFacts`,
imported versions, audit commands), `Measure.lean`, `Measure2.lean`, `Measure3.lean`, `Measure4.lean` (sizes; nothing
ours), `audit-output.txt`, `measure-output.txt`, `measure2-output.txt`, `measure3-output.txt`, `measure4-output.txt`.
