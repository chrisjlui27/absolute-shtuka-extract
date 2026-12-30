# Step 7 round 3: the lifting-model construction (`massSubgroupZMod`)

*Dec 29 2026. Lean: `own-abc/OwnAbc/S07R3Model/` in /home/user/absolute-shtuka-extract (not committed).
Status: complete for this round (Dec 29). `Model.lean` compiles, no sorry; axioms of the ours-theorems: propext, Classical.choice, Quot.sound; audit in `S07R3Model/audit-output.txt`.*

## Status table

| piece | before (round 2) | now | Lean | size (closure w/o proj.) |
|---|---|---|---|---|
| lifting-model existence `massSubgroupZMod` | one leaf T1, "ultralimit + weighted projective model, no source" | **ours** `modelExists_of` from (UL), (Fix), (PH), (WPM); plain math §2 | `Model.lean` | 6,619 → leaves UL 1,948, Fix 4,068, PH 4,572, WPM 5,074; `model_imported` 6,618 |
| (WPM) weighted projective model | inside T1 | plain math §2.4: descent (393) + spectral theorem + 15 of bookkeeping | — | 5,074 (15 outside the spectral theorem) |
| spectral theorem `ResidueGeometry.measurableSetEqIoc` | unseen | **ours** `spectral_of` from S1, S2, S3, S4 | `Model.lean` | 5,059 → S1 4,679, S2 4,504, S3 3,077, S4 2,390; `spectral_imported` 5,053 |
| S1 enlarge `existsNullCondition_4` | unseen | **ours** `specBig_of` from (Closure), (Rat), (Dense) | `Model.lean` | 4,679 → Rat 2,323 |
| (Closure) `nullConditionMemBoxCondition` | unseen | **ours** `closure_of` + `tasks_enum` from (Iter) | `Model.lean` | Iter 4,274 (= partner existence 4,235 + 39) |
| partner existence `algebraMapEqIsUnit` | unseen | plain math P1–P7 (§4), measured | `Measure2.lean` | 4,235; deepest own route P3 `powBoundInProof_565` 3,940 (1,202 own) |
| S3 dense ⇒ spectral | unseen | plain math (§2.5 S3); S3.3 is the classical orthogonally-scattered-measure integral | — | 3,077 (82 own) |
| other tower leaves (tent lift, rounding, good-of-lift), `tendstoGtValuationBound` | measured in round 2 | not attempted this round (time); `tendstoGtValuationBound` (1,483) shown to lie inside S3 and inside (PH) | — | — |

## 0. The theorem
`ResidueGeometry.massSubgroupZMod (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) : Nonempty (LiftingModel D η l G)`
(src/P/Framework/PrimePowerFiltrations/LiftingModels/MassSubgroupZMod.lean). Round 2: 6,619 release theorems in
closure, 5,871 beyond its vocabulary. Its proof is three lines:
1. `subgroupMulAction` (DirectionalUltralimit.lean): a directional ultralimit T of the stable GL action along the
   coordinate box sums V_d = coordBoxSum G d exists, given that every g fixes V_d for d large
   (`subgroupZModEqRangeRenaming`, Congr.lean).
2. `spanGtFinsuppSingle T h hG` (Below.lean): the low filtrations at lines and the hyperplane filtrations form
   point/hyperplane data satisfying a compatibility condition `SubfieldMatrixConditionElimTagData`.
3. `.measurableSetEqIoc T.mass` (TagMove.lean): such data over a mass-1 system has a weighted projective model Z.

## 1. Sizes of the first layer (`Measure.lean`, run Dec 29; w/o projections unless noted)

| sub-step | release | closure | beyond its vocabulary | outside the others |
|---|---|---|---|---|
| lifting model exists | `massSubgroupZMod` | 6,619 (7,098 with proj.) | 5,871 | — |
| (UL) directional ultralimit | `subgroupMulAction` | 1,948 | 1,283 | 70 outside spectral ∪ PH |
| (UL) per-step stabiliser quotient | `existsSubfieldSub` | 1,922 | — | — |
| (UL) ultraproduct of mass systems | `FiniteMassSubmoduleSystem.subGt` | 234 | — | — |
| (UL) ultraproduct of actions | `IntegralMonoUltrafilterTheory.filterEqIdealInclusion` | 119 | — | — |
| (Fix) eventual fixity | `subgroupZModEqRangeRenaming` | 4,068 | 3,321 | 3 outside spectral ∪ PH |
| (PH) point/hyperplane data in the limit | `spanGtFinsuppSingle` | 4,572 | 3,823 | 1,480 outside spectral |
| (PH) its GL-rank invariance | `matrixConditionGtFinsuppSingle` | 4,425 | — | — |
| (WPM) weighted projective model | `SubfieldMatrixConditionElimTagData.measurableSetEqIoc` | 5,074 | 4,366 | 15 outside spectral |
| (WPM) descent to generated subsystem | `existsSub_5` | 393 | — | — |
| **spectral theorem** | `ResidueGeometry.measurableSetEqIoc` | **5,059** | 4,352 | **1,898** outside UL ∪ Fix ∪ PH |

`massSubgroupZMod` minus the spectral theorem: 1,560; minus (PH): 2,047. **So the lifting model is two blocks:
the spectral theorem for point–hyperplane models (5,059) and the point/hyperplane data in the ultralimit (4,572),
sharing ≈ 3,000 (their common vocabulary: Frobenius limits, L² filtrations, the CAT(0) cone).** The ultralimit
itself is small (70 of its own); the weighted projective model beyond the spectral theorem is 15 (bookkeeping).

## 2. Plain math of the lifting model (numbered; Lean names in brackets)

**Setting.** K = F̄_p. A *mass system* M [`FiniteMassSubmoduleSystem`] is an abstract module with a real-valued rank
on all its submodule lattices M.Sub ι (ι finite), stable under matrices, total rank `M.mass` < ∞: a "module of
continuous dimension" (ultraproducts of finite-dimensional spaces with normalised dimension are the model case;
`FiniteMassSubmoduleSystem.subGt` is exactly that ultraproduct). M.F = decreasing ℝ-filtrations of M with finite
L² mass, a complete CAT(0) cone (distance d₂, pairing ⟨·,·⟩ = `conePairing`, box sum x ⊞ y = `⊞₂`). A *rank-preserving
hom* φ : M → N induces an isometric cone embedding `mapFiltration φ`. GL = `eventuallyFixingGL p` acts on F_p^(∞).

**2.1 The lifting model** [`LiftingModel D η l G`] over a good rule G at level j is a pair (T, Z):
 * T a *directional ultralimit* of the stable GL action along V_d = `coordBoxSum G d` = G(e₁) ⊞ … ⊞ G(e_d);
 * Z a *weighted projective model* over T's limit system N, whose weight-1 line filtrations are the limits of the
   subspace filtrations of G (`F_one_eq_low`) and whose weight-1 hyperplane filtrations are the embedded
   hyperplane filtrations of G (`H_one_eq_embed`).

**2.2 The directional ultralimit** [`DirectionalUltralimit a V`]: a mass-1 system N, an ultrafilter U ≥ atTop on ℕ,
a map `low : (ℕ → M.F) → N.F` defined on sequences x with x_d − V_d uniformly square-integrable, with
  d(low x, low y) = lim_U δ_{V_d}(x_d, y_d),  δ_Ξ(x, y) := inf_{t ≥ 0} d(x ⊞ tΞ, y ⊞ tΞ)  [`asymptoticDist`],
an embedding u ↦ low(u ⊞ V_d) of M, and a GL action b on N with b_g(low x) = low(g·x) [`act_low`].
δ_Ξ is the distance of the rays x ⊞ tΞ, y ⊞ tΞ at infinity: the metric on strong-asymptote classes of rays towards
the ideal point [Ξ]. So T is the ultralimit, over d → ∞, of the **transversal spaces at the ideal points [V_d]**.
Construction [`subgroupMulAction`]:
 1. For each d, V_d is fixed by its stabiliser H_d. Pass to the associated graded of V_d: a system N_d, a lax hom
    M → N_d and the split filtration V'_d, with the stabiliser acting on N_d [`existsSubfieldSub`, from
    `ultrafilterLeAtTop`: ultraproduct of finer and finer graded pieces of V_d]. In a building this is the classical
    fact that the transversal space at an ideal point is the building of the Levi factor (graded pieces).
 2. Take the ultraproduct N = Π_U N_d (U = hyperfilter on ℕ) [`FiniteMassSubmoduleSystem.subGt`].
 3. Every g ∈ GL lies in H_d for U-almost all d (hypothesis (Fix)), so the H_d-actions glue to a GL action on N
    [`IntegralMonoUltrafilterTheory.filterEqIdealInclusion`].
 4. low x := ultralimit of (image of x_d in N_d) ⊞ V'_d; the distance formula, embedding and equivariance are limit
    identities (`tendstoGtDist`, `lowIdentity_6`, `srcEqLim`).
(Fix) [`subgroupZModEqRangeRenaming`]: g ∈ GL moves only finitely many coordinates, so for d past its support g
permutes the summands of V_d up to renaming, and G's equivariance gives g·V_d = V_d. Its 4,068 theorems are almost
all vocabulary shared with (PH): only 3 are its own.

**2.3 Point/hyperplane data in the limit** [`spanGtFinsuppSingle`]: put F(d) = low(subspace filtrations of G on
span{d}) and H(φ) = embedded hyperplane filtration of G at φ. They satisfy `SubfieldMatrixConditionElimTagData`:
 (a) GL-invariance of all ranks of finite configurations Σ_i t_{ki}·F/H(a_i)_{≥α_i} [`matrixConditionGtFinsuppSingle`,
     4,425; proof: for g and a configuration, choose d₀ past all supports, lift g to the stable GL mod p^j, and use
     that g moves each subspace filtration to the subspace filtration of the moved subspace (`moveSubgroupZModEq`),
     plus a splitting lemma for box sums with an opposite pair (`appCone_2`)];
 (b) F(0) = 0, F and H invariant under scalars c ≠ 0 (span{cd} = span{d}, ker(cφ) = ker φ);
 (c) F(e₀) centred, F(e₀) and H(coord₀) opposite (`spanZMod`: a line not in a hyperplane);
 (d) three orthogonalities ⟨F e₀, F e₁⟩ = ⟨F e₀, H c₁⟩ = ⟨H c₀, H c₁⟩ = 0 and two box identities
     F(e₀+e₁) ⊞ F(e₁) = F(e₀) ⊞ F(e₁), same for H (span{d+d'} + span{d'} = span{d} + span{d'}).
 (b)–(d) are linear algebra over F_p plus nine named facts on `lowOnePoint` (`botEqZero_3`, `valueEqZero_153`,
 `matrixEqZero_38`, `matrixNonneg_7`, `matrixIdentity_156`, `hBSupLeEq`, `onePointIdentity_11`,
 `linearMapIdentity_3`, `elimLam`): 147 theorems of (PH) lie outside (a).

**2.4 The weighted projective model** [`WeightedProjectiveModel p N`] = a mass-1 system M₀ with GL action, a
*point–hyperplane model* X on M₀ [`PointHyperplaneModel`: GL-equivariant F : F_p^(∞) → M₀.F, H : dual → M₀.F with
(b)–(d) above], a **spectral representation** B of X, and a rank-preserving φ : M₀ → N. Z.F γ d = φ((B.ofWeight γ).F d).
Construction from data satisfying (a)–(d) [`SubfieldMatrixConditionElimTagData.measurableSetEqIoc`]:
 1. (a) says the GL-translates of the tagged filtrations have the same rank configuration, so on the subsystem
    M₀ ⊂ N generated by their steps GL acts by rank-preserving automorphisms [`existsSub_5`, 393; via
    `toRingHomEqAlgebraMap`: a rank-preserving map defined on generators extends].
 2. Descend F, H to M₀; (b)–(d) transfer along the isometric embedding (injectivity, first moment, opposition,
    pairing and box are preserved): this is a point–hyperplane model X.
 3. X has a spectral representation (§2.5). Then Z = (M₀, X, B, inclusion). 15 theorems of its own.

**2.5 The spectral theorem** [`ResidueGeometry.measurableSetEqIoc`: every point–hyperplane model over a mass-1
system has a `SpectralRepresentation`]. A spectral representation of X is a finite measure m on [1, p) and a
functional calculus γ ↦ X_γ on bounded weights γ : [1, p) → ℝ≥0 with X_{γ+γ'} = X_γ ⊞ X_γ' (box sum of compatible
models), X_{cγ} ≅ c·X_γ, ⟨X_γ, X_γ'⟩ = ∫ γγ' dm, X_1 ≅ X, and indicator weights give *star-extremal* models.
The interval [1, p) is a fundamental domain for ℝ_{>0}/p^ℤ: weights are periodic under Frobenius scaling.
Proof [`spectral_of`, ours]:
 S1 (enlarge) [`existsNullCondition_4`]: after a rank-preserving enlargement X ↦ X', X' has a spectral
    representation. Proof [`specBig_of`, ours]:
    S1a [`nullConditionMemBoxCondition`; ours `closure_of` from (Iter)]: enumerate all tasks "box-combine Y_i, Y_j
        with rational coefficients" and "adjoin a partner of Y_i"; perform them one at a time, each by a further
        enlargement [`mvPolynomialInProof_2.polynomialIdentity_2`], and pass to the limit of the countable chain of
        enlargements [`CompatPerfectRingTheory_2.valuedLeMultiplicative`]. The result: a countable family 𝒟 ∋ X' of
        pairwise compatible models, closed under rational box combinations, in which every model has a **partner**.
        A partner P of Y [`ExpSymCondition Y P`] is compatible with Y, *star-extremal* (the Frobenius-limit value at
        ∞ of the p+1 rational point filtrations has the maximal radius (p − 1)·|pt(∞)|: equality in the off-node
        bound of piece 4 with |N| − 2 = p − 1) and at the prescribed distance S(Y) = d((p+1)·Y_pt(∞), 2·P_pt(∞)).
        **The existence of one partner after enlargement is `algebraMapEqIsUnit`** — the framework's own core.
    S1b [`rangeNNRat`]: from 𝒟, choose partners P_l of l·X for rational l; partners are monotone
        (l < l' < pl ⇒ P_l ≤ P_l' ≤ p·P_l, `downActSmul`): *dense partner data* [`DenseDenseBaseToNNRealCoeData`].
    S1c (Dense, below) gives the spectral representation of X'.
 S2 (back) [`SubringGenEvalCanData.existsSubgroupZModExt`]: using the spectral representation of X' (its measure's
    non-atoms are dense, `denseRangeGe`), construct after a further extension E dense partner data for the image of
    X itself (`existsExtSrc_3`: the partners of l·X are read off X' at the weight `const l`, rounded p-adically).
 S3 (Dense) [`DenseDenseBaseToNNRealCoeData.outPrime`]: dense partner data ⇒ spectral representation.
    1. Fix l₀ ∈ Λ ∩ (1, p). The partners give a monotone family Q(t), t ∈ ℝ: P_{l₀} for t ≤ l₀, P_t on the dense
       set, p·P_{l₀} for t ≥ pl₀ [`subgroupEquivEqApp`]; from Q one gets a *spectral family* E_t (compatible,
       monotone, with orthogonal increments ⟨E_s, E_t⟩ = |E_s|² for s ≤ t, E_t = 0 below l₀, E_t = P_{l₀} above pl₀,
       P_{l₀} ⊞ (p−1)E_t = Q_t) [`MeasureSubgroupEquivCondition`].
    2. Extend E to all t by monotone limits in the complete CAT(0) cone (`wittVectorIdentity_32`).
    3. G(t) = |E_t|² is a Stieltjes function; n = dG; the map 1_{(−∞,t]} ↦ E_t extends isometrically to
       L²(n) → compatible models [`Integral`, `coeffEqMvPolynomial`] [`polynomialEqEval_8` → `Spec`].
       **This is the classical construction of the integral with respect to an orthogonally scattered measure /
       a spectral family (Kolmogorov–Cramér; the spectral theorem's resolution of the identity).**
    4. Change variables [lo, p·lo] → [1, p) and set m = n with density x⁻² (`Spec.outPrime`): verify the
       axioms; star-extremality of indicator weights comes from that of the partners.
 S4 (descent) [`SpectralRepresentation.sizeBound`]: a spectral representation of the image of X under a
    rank-preserving embedding descends to X (the images of X_γ lie in the closed range of the embedding,
    `isClosedRange`, `existsEqv`).

**2.6 Why it gives the tower.** The tower step (round 2, `towerStepExists`) needs, over a good G_j, a family of
*lifts*: rules at level j+1 with radius ϱ and weight γ on [1, p) (`LiftingModel.Lift`). The weights of a lift are
exactly the spectral weights γ of Z; the tent lift (T3) is the lift with weight γ obtained from Z.F γ through `lab`,
and rounding (T4) is a limit of lifts. The ultralimit makes the level-j data GL-equivariant in the limit, and the
weighted projective model is what lets one choose any weight.

**2.7 Known constructions?** (our assessment; not checked against a source that does exactly this)
 * Directional ultralimit = ultralimit of transversal spaces (strong-asymptote classes of rays) at the ideal points
   [V_d]: Karpelevich's transversal space of a symmetric space; Leeb, *A characterization of irreducible symmetric
   spaces and Euclidean buildings of higher rank by their asymptotic geometry* (Bonner Math. Schriften 326, 2000),
   §2; ultralimits of CAT(0) spaces are CAT(0) (Bridson–Haefliger II.3.10) and ultralimits of Euclidean buildings
   are buildings (Kleiner–Leeb, Publ. IHÉS 86, 1997). The mass systems are continuous-dimension modules:
   ultraproducts of finite-dimensional spaces with normalised rank (von Neumann continuous geometries; Elek–Szabó
   sofic rank functions). The space M.F with d₂ is the space of filtrations with the L² metric
   (Boucksom–Eriksson, *Spaces of norms, determinant of cohomology and Fekete points*, Adv. Math. 2021).
   **Citeable in spirit, not verbatim**: no source we know does the stable-GL, mass-system version.
 * The spectral theorem S3.3 is classical (orthogonally scattered measures). S3.1, S1a's partners and S2 are the
   framework's own: they are the p-adic/Frobenius part (star-extremal partners, p-periodicity of weights).
 * GIT/Kempf–Ness, HN/Langer limits, Bruhat–Tits, Faltings–Totaro: not used here. The partners' defining property
   is an equality case of the Frobenius-limit off-node bound (piece 4), not a semistability statement.

## 3. Lean written this round (`S07R3Model/Model.lean`; audit Dec 29 in `audit-output.txt`)

All four are **ours**: `#r3_direct` = 0 release theorems cited; `#r3_proof` = 0 beyond the statement's vocabulary
(`modelExists_of` 444 in closure, `spectral_of` 601, `closure_of` 462, `tasks_enum` 0). The imported versions
reproduce the release weight: `model_imported` 6,618 (release 6,619), `spectral_imported` 5,055 (release 5,059).

| layer | ours | replaces (release, closure) | hypotheses = leaves (release, closure w/o proj.) |
|---|---|---|---|
| A | `modelExists_of` | `massSubgroupZMod` 6,619 | (UL) `subgroupMulAction` 1,948; (Fix) `subgroupZModEqRangeRenaming` 4,068 (first component only); (PH) `spanGtFinsuppSingle` 4,572; (WPM) `…measurableSetEqIoc` 5,074 |
| B | `spectral_of` | `ResidueGeometry.measurableSetEqIoc` 5,059 | (SpecBig) `existsNullCondition_4` 4,679; (Back) `SubringGenEvalCanData.existsSubgroupZModExt` 4,504; (Dense) `DenseDenseBaseToNNRealCoeData.outPrime` 3,077; (Desc) `SpectralRepresentation.sizeBound` 2,390 |
| C | `specBig_of` | `existsNullCondition_4` 4,679 | (Closure) `nullConditionMemBoxCondition`; (Rat) `rangeNNRat` 2,323; (Dense) |
| D | `closure_of`, `tasks_enum` | `nullConditionMemBoxCondition` | (Iter) `CompatPerfectRingTheory_2.existsSubgroupZModNullCondition` 4,274; the enumeration of tasks is ours, including the countability of the task type (the release's derived `Countable`/`Nonempty` instances were the only 2 theorems beyond the vocabulary in a first draft) |

**Where the weight of the spectral theorem sits (§2.5 numbering; "own" = outside the union of the other leaves):**

| leaf | closure | own | content |
|---|---|---|---|
| S1 enlarge (`existsNullCondition_4`) | 4,679 | 544 outside S2 | |
| S2 back (`existsSubgroupZModExt`) | 4,504 | 369 outside S1 | |
| spectral beyond S1 | — | 380 | S2 + S4 glue |
| S1a (Iter) iterated enlargement | 4,274 | 417 outside S2 ∪ S3 ∪ S4 | of which only 39 outside the one-partner step |
| **partner existence** `algebraMapEqIsUnit` | **4,235** | 400 outside S2 ∪ S3 ∪ S4 | the framework's core |
| limit of a chain of enlargements `valuedLeMultiplicative` | 887 | — | |
| S1b (Rat) `rangeNNRat` | 2,323 | 88 outside Iter ∪ S3 | monotonicity of partners |
| S3 (Dense) `DenseDenseBaseToNNRealCoeData.outPrime` | 3,077 | 82 outside S1a ∪ S1b ∪ S2 ∪ S4 | |
| S3.1 spectral family `CompatPerfectRingTheory.subgroupEquivEqApp` | 1,868 | — | |
| S3.3 Stieltjes/isometric integral `polynomialEqEval_8` | 1,035 | — | classical |
| S3.4 `Spec.outPrime` | 2,959 | S3 minus it: 118 | |
| S4 (Desc) `sizeBound` | 2,390 | 10 outside S1a ∪ S2 ∪ S3 | |
| Frobenius-limit convergence `tendstoGtValuationBound` | 1,483 | — | inside S3 entirely (S3 minus it: 1,594); also inside (PH) |
| definition `frobeniusLimit` | 515 | — | S3 minus it: 2,562 |

So the spectral theorem is not a stack of separate weights: every leaf reaches the same ≈ 3,000-theorem core
(Frobenius limits on P¹, the L² cone, compatible models and box sums), and the one leaf that is big *and* mostly
its own route is the **partner existence** (`algebraMapEqIsUnit`, 4,235; 400 of its own beyond S2–S4).

**(PH) and the shared core.** `spanGtFinsuppSingle` minus its rank-invariance part `matrixConditionGtFinsuppSingle`:
147. `matrixConditionGtFinsuppSingle` minus the spectral theorem: 1,334. Union spectral ∪ (PH) = 6,539 of the
lifting model's 6,619. `massSubgroupZMod` minus (spectral ∪ Frobenius-limit convergence) = 1,560 = minus spectral
alone: the Frobenius-limit convergence is entirely inside the spectral theorem's closure.

## 4. One layer further: the partner existence `algebraMapEqIsUnit` (4,235) — plain math, measured, not written

Statement: for a finite pairwise compatible family 𝒢 of point–hyperplane models and i₀, after a rank-preserving,
GL-equivariant enlargement there are images 𝒢' and a model P compatible with all of them with ExpSym(𝒢'_{i₀}, P).
Proof (AlgebraMapEqIsUnit.lean), with sizes (`Measure2.lean`; "own" = outside the union of the other six):

| step | release | closure | own | content |
|---|---|---|---|---|
| P1 | `logBound_8` | 573 | — | re-index along n ↦ n+2 (two fresh coordinates) |
| P2 | `existsNullCondition_5` | 1,457 | 110 | split the family: enlarge to a system where all steps of the f₀, h₀ are complemented (`SublatticeMemMemIsComplData`; `existsChainIsChain`, `eqvEqUniv`) |
| **P3** | **`powBoundInProof_565`** | **3,940** | **1,202** | **tail signature**: an exact `ZModTailDistSigData` Φ for 𝒢_{i₀} (a GL-equivariant line family H(d) whose value at e₀ has the tail, radius and mean of the Frobenius-limit value at ∞ and pairs correctly with the f_i, h_i), with |Φ.fromBlocks|² ≤ S²/2 |
| P4 | `existsZModFix` | 1,163 | — | make the box sum b of the H(e_n) GL-fixed after a further extension |
| P5 | `ZModTailDistSigData.appBound` | 2,715 | 23 | the line model Q(v) = c(H v) ⊞ b′ with (p²+1)|Q e₀|² ≤ |star|² and d(Q e₀, ((p+1)/2)·X.f 1)² = S²/2 |
| P6 | `SubDegLowFlagData.existsNullCondition_3` | 1,365 | 80 | complete the line model Q to a point–hyperplane model P compatible with the family (`existsWittVectorTruncate`) |
| P7 | `leAntisymmSqLeSq` | 2,003 | — | these inequalities force equality: P is a partner (ExpSym) |

`algebraMapEqIsUnit` minus P3: 295; P3 minus the Frobenius-limit convergence: 2,457; the partner existence minus
it: 2,752. **P3 is the deepest single route of the lifting model.** Its proof: for each ε = 1/(n+1) an
ε-approximate tail signature exists (`matrixBound_54`, built from the cell decompositions of P¹:
`existsSubalgebraEndSubmoduleSystem`, `icoEqTop`, `icoGe_2`), together with an approximate independence estimate
(`ZModTailDistSigData.matrixLeMul_5`); take the diagonal ultrapower of the ambient system (`existsDiagAct`) and the
limit of the ε-signatures (`ZModTailDistSigData.existsLimSig`); the bound |Φ.fromBlocks|² ≤ S²/2 comes from a
pairing inequality after the transposition of coordinates 0 and 1 (`subgroupZMod_5 p 0 1`, `powLeNorm`).
**Understanding stops at `matrixBound_54`** (the cell-decomposition construction of approximate signatures): not
read this round. Classification: genuinely the framework's own (it is where the Frobenius limit at ∞ of the p+1
rational point filtrations is realised by an equivariant line family); no classical source known to us.

## 5. Corrections to round 2

1. "Ultralimit of the stable GL action plus a weighted projective model" is accurate as a description of the
   *structure*, but the weight is not in the ultralimit: the ultralimit has only 70 theorems outside the spectral
   theorem ∪ (PH). The lifting model's weight is (i) the **spectral theorem for point–hyperplane models** (5,059)
   and (ii) the **rank invariance of the limit data** `matrixConditionGtFinsuppSingle` (4,425; 1,334 outside (i)).
2. "No classical source": partly corrected. The ultralimit is an ultralimit of transversal spaces at ideal points
   (Karpelevich/Leeb; Kleiner–Leeb for ultralimits of buildings), and the step "spectral family ⇒ functional
   calculus" (S3.3) is the classical integral against an orthogonally scattered measure. What has no source we know
   is the **partner** (star-extremal model at prescribed distance, `ExpSymCondition`) and its existence
   (`algebraMapEqIsUnit`, in particular the tail signature P3), and the p-periodic monotonicity of partners that
   turns them into a spectral family (S1b, S3.1).
3. Round 2's "T1 has 146 theorems outside T3 ∪ T4 ∪ T5": consistent; the spectral theorem and (PH) are shared
   with the tent lift / rounding / good-of-lift leaves, which all go through the lifting model.
4. The Frobenius-limit convergence `tendstoGtValuationBound` (1,483) is not a separate block of the lifting model:
   it is inside S3 (dense ⇒ spectral) and inside (PH). `massSubgroupZMod` minus (spectral ∪ it) = minus spectral.
5. (Fix) `subgroupZModEqRangeRenaming` (4,068) is almost all shared vocabulary: 3 theorems of its own.

## 6. What still resists (ranked by weight; smallest sub-lemma a human proof needs, and why)

1. **Tail signature** `powBoundInProof_565` (3,940; 1,202 of its own route inside the partner existence): smallest
   piece `matrixBound_54` (ε-approximate tail signatures from the cell decompositions of P¹, `icoEqTop`,
   `icoGe_2`, `existsSubalgebraEndSubmoduleSystem`), then the ultrapower limit `ZModTailDistSigData.existsLimSig`.
   Framework's own; not read. Sizes (`Measure3.lean`): `matrixBound_54` 3,153, of which **1,290 outside**
   `existsLimSig` (1,631) ∪ `existsDiagAct` (537) ∪ `matrixLeMul_5` (989) ∪ the Frobenius-limit convergence;
   `powBoundInProof_565` minus `matrixBound_54`: 787. **This (1,290) is the deepest named own block found.**
2. **Rank invariance of the limit data** `matrixConditionGtFinsuppSingle` (4,425; 1,334 outside the spectral
   theorem): plain math §2.3(a); the named sub-lemmas `moveSubgroupZModEq`, `appCone_2`
   (`submoduleSystemSub_7`), `belowEqIsLeft`/`linearMapIdentity_3`. Looks like bookkeeping on top of the
   equivariance of G (lift g to the stable GL mod p^j, `subgroupIdentity`) — the next cheapest large target.
3. **Dense ⇒ spectral** (3,077, of which 1,483 Frobenius-limit convergence): S3.1 `subgroupEquivEqApp` (1,868) is
   the framework's own (building the spectral family from partners); S3.3 `polynomialEqEval_8` (1,035) is classical
   and could be written from Mathlib's `StieltjesFunction` + an isometric extension, given the cone facts.
4. **Back** S2 (369 of its own): read off partners for X from the spectral representation of X′ at constant weights.
5. **Partner completion P6** (80 own), splitting P2 (110 own), monotonicity of partners S1b (88 own), descent S4
   (10 own), WPM bookkeeping (15 own): small; writable as further `_of` layers.
6. Not attempted: tent lift via `lab`, rounding limit, good-of-lift (round 2: 367 / 118 / 8 theorems outside the
   lifting model), and a plain-math read of `tendstoGtValuationBound` (Cauchy sequence of rescaled saturated
   filtrations of Frobenius-twisted data, `cauchySeqInProof` + `labGt_2`; round 2's Langer-type citation stands).

## 7. Files
`own-abc/OwnAbc/S07R3Model/Model.lean` (ours, layers A–D + imported versions + audit commands),
`Measure.lean` (first-layer sizes; the cut-off agent's file, checked: it compiles and its numbers are those of §1),
`Measure2.lean` (partner existence), `Measure3.lean` (tail signature), `audit-output.txt`.
