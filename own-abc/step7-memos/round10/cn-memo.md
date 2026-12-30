# Step 7 round 10: the CN inequality on the L² filtration cones (leaf `JetCN`)

*Dec 30 2026. Lean: `own-abc/OwnAbc/S07R10CN/CN.lean` in /home/user/absolute-shtuka-extract (not committed).
Status: COMPLETE for this round. `CN.lean` compiles (`lake env lean`, 0 errors, 0 warnings, ~5.5 min with
measurements), no sorry; 18 new ours-theorems, each 0 release theorems beyond its statement's vocabulary and 0 cited
directly; axioms propext / Classical.choice / Quot.sound. Output: `S07R10CN/audit-output.txt`.*

## Status table ("outside" = outside the 479 object vocabulary of Φ', as in rounds 8–9; closures w/o projections)

| piece | before (round 9) | now: ours (`_of`) | plugged: closure / outside 479 | what it is now |
|---|---|---|---|---|
| CN at every t, `JetCN` (`IsCompleteCAT0.distBound_37` at `iccHaveI`) | 387 / 154 | `cn_of` (143 = vocab, 0 beyond) | `cn_r10b` 345 / **117** (release density); `cn_r10` 355 / 127 (our density) | explicit t-point (1−t)x ⊞ t y; no completeness, no dyadic t-points |
| finite-range superadditivity `measureIntegrableBound` | 174 / 79 | `superFin_of` (72, 0 beyond) | `superFin_r10` 170 / 75 | layer cake + pointwise modularity integrated + Choquet (`DegBound` 58) |
| density `dense_finiteRange` | 153 / 23 | `denseFin_of` (141, 0 beyond) | `denseFin_r10` 176 / 33 standalone, but its leaves `distEqMax` (24) and `distLeMul` (16) — `distEqMax` is already round 9's `DistMax` | truncate a discretisation |
| quadrilateral on the jet cones `Quad` | `quad_r9` 398 / 154 | `quad_of` (round 9) | `quad_r10` 364 / 127 (with release density: 117) | Reshetnyak from CN |
| **`subLeGen`** | release 824 / 345; round 9 746 / 267 | `subLeGen_r10_of` (492 = vocab, 0 beyond) | **705 / 226** (`subLeGen_r10_deep`); CN layer alone `subLeGen_r10a` 713 / 234 | |

`jetCN_imported` minus `jetCN_r10`: 53 theorems removed (among them completeness `completeSpace` 20, the dyadic t-points
`distBound_175` 9, `priorityNormedAddCommGroup` 5, the midpoint→instance packaging, `prodIdentityBound`/`_2`,
`prodIdentityEqZero`, `addBound_41`, `rangeStrictBound_2` …); `jetCN_r10` minus `jetCN_imported`: 26 added
(mainly the `distLeMul`/`distEqMax` functional calculus behind our density, and `addIdentity_498`'s `evalIffEqMeasure` side), of which the `distEqMax` part is
already paid for in `subLeGen` (round 9's `DistMax`).

## 0. Reading log (release)
- `L2Filtrations/DistIdentity.lean`: `IntegralMapAemeasurableTheory.iccHaveI : IsCompleteCAT0 (L2Filtration L)` =
  `IsCompleteCAT0.priorityNormedAddCommGroup dense_finiteRange` + midpoint `m = dilate (1/2) (convolution x y)` for
  finite-range x, y, proved from `measureIntegrableBound` and the moment identities `distEqAdd_4`, `evalIffEqMul_8`,
  `evalIffEqMul_6`, `addIdentity_579`.
- `CAT0Geometry/IsCompleteCAT0.lean`: the class = `CompleteSpace` + midpoint CN (`exists_mid_dist_sq_le`).
- `CAT0Geometry/MidpointEuclideanGeometry.lean`: `MetricSpaceMidTheory.priorityNormedAddCommGroup`: CN at midpoints on a
  dense set D (for z ∈ D) ⇒ complete CAT(0): Cauchy sequence of midpoints of approximants (`cauchySeqInProof_3`), limit.
- `CAT0Geometry/LeOfSqLeSqInterLeft.lean`: `distBound_175`: CN at every t from midpoints (closed set of good t,
  midpoint-closed, `iccSubsetS`: dyadic density). `IsClosedConvexNonempty.lean`: `distBound_37` = `distBound_175`.
- `L2Filtrations/MixedMoment.lean`: `measureIntegrableBound` = `IsUpperSetMeasurableSndTheory.prodIdentityBound`
  (`ProdIdentity.lean`): M(z,x) = integratedDegree (S ↦ M(z, 1_S)) x [`prodIdentityIdentity_4`], S ↦ M(z,1_S) is
  supermodular [`prodIdentityBound_2`, pointwise `addBound_41` integrated, via `integrableEqStep_5`], and integrated
  degrees of supermodular functions are superadditive under ⊞ for finite-range filtrations [`degBoundInProof_2`,
  `FramePre.lean`].
- Ranks of `M.Sub ι` are real-valued (`FiniteMassSubmoduleSystem.rank = (M.rel A ⊥).toReal`), so L² filtrations of
  the jet cones need not have finite range: the density/limit step is not vacuous.

## 1. What the release does (plain math, Lean names)

Notation: X = L2Filtration L (L a `CompleteRankLattice`: modular, real rank `val`), ⟨x, y⟩ = `mixedMoment x y` =
∫ p₁p₂ dJ(x,y), where J(x,y) = `jointRankMeasure x y` is the joint rank measure (J(Ici a × Ici b) = rk(x_a ∩ y_b): any
two filtrations are split by a common "apartment", Bruhat). x ⊞ y = `convolution x y` (step c = ⨅_{c'<c} ⨆_a x_a ∩ y_{c'−a});
s·x = `dilate s x`; 0 = `const 0`; 1_S = `ofLatticeElement S`.

1.1 Moments [`IntegralMapAemeasurableTheory.distEqAdd_4`, `evalIffEqMul_6/8`, `constEqZero_9`]: d(x,y)² = ⟨x,x⟩ + ⟨y,y⟩ − 2⟨x,y⟩,
    ⟨x, s y⟩ = s⟨x,y⟩, ⟨x, 0⟩ = 0. (Push-forwards of J; 0 outside the vocabulary.)
1.2 The apartment of x, y [`addIdentity_60`, `evalIffEqMeasure` → `addIdentity_579`, `addIdentity_498`]: the rank measure of
    x ⊞ y is the image of J(x,y) under (p₁,p₂) ↦ p₁+p₂, and J(x, x ⊞ y) the image under (p₁, p₁+p₂). Hence
    |x ⊞ y|² = |x|² + |y|² + 2⟨x,y⟩ and ⟨x, x ⊞ y⟩ = |x|² + ⟨x,y⟩: inside the common apartment ⊞ is vector addition.
    (~42 outside the vocabulary; shared.)
1.3 Midpoint bound against a third point [`measureIntegrableBound` = `IsUpperSetMeasurableSndTheory.prodIdentityBound`]: for
    finite-range x, y and every z, ⟨z, x⟩ + ⟨z, y⟩ ≤ ⟨z, x ⊞ y⟩. z need not lie in the apartment of x, y; this is the only
    genuinely non-flat input. Proof in three steps:
    (a) layer cake [`prodIdentityIdentity_4`]: ⟨z, x⟩ = ∫deg_z(x_a) da (normalised `integratedDegree`), deg_z(S) = ⟨z, 1_S⟩;
    (b) [`integrableEqStep_5`] deg_z(S) = ∫ (rk(z_a ∩ S) − [a≤0] rk S) da, and [`prodIdentityBound_2`] deg_z is
        supermodular because S ↦ rk(u ∩ S) is, pointwise in u = z_a [`RealValuedLattice.addBound_41`: modularity of rk];
    (c) [`degBoundInProof_2`, `FramePre.lean`] for a supermodular deg with deg ⊥ = 0 and finite-range x, y (jumps
        β₀<…<βₙ, γ₀<…<γₘ): the two chains generate a distributive sublattice, F(D) = ⨆_{(i,j)∈D} x_{βᵢ} ∩ y_{γⱼ} is a lattice
        map from up-sets of the grid [`framePreIdentity_10`, `framePreIdentity_13`]; x_a, y_b and (x ⊞ y)_c are F of the
        level sets of β∘π₁, γ∘π₂ and β∘π₁+γ∘π₂ [`stepEqFramePre_4/2/3`; `_3` needs the step formula of ⊞ at finite range,
        `stepIdentity_44`]; and the integrated degree is the Choquet integral of these functions for the capacity deg∘F
        [`degIdentity_13`]; supermodular (convex) capacity ⇒ Choquet integral superadditive [`univFilterBound`]
        (Choquet 1953; Schmeidler 1986; Denneberg, *Non-additive measure and integral*, Prop. 6.3).
1.4 Midpoint CN on the dense set: with m = ½(x ⊞ y), 1.1–1.3 give d(z,m)² ≤ ½d(z,x)² + ½d(z,y)² − ¼d(x,y)² for
    finite-range x, y [`iccHaveI`, body].
1.5 Extension [`IsCompleteCAT0.priorityNormedAddCommGroup` = `MetricSpaceMidTheory.priorityNormedAddCommGroup`]: density
    [`dense_finiteRange` ← `rangeStrictBound_2`: truncate + discretise] + **completeness** [`L2Filtration.completeSpace`]:
    midpoints of approximants are Cauchy (`cauchySeqInProof_3`), their limit is a midpoint. Packaged as the instance
    `IsCompleteCAT0 (L2Filtration L)` (`iccHaveI`, 144 outside).
1.6 t-points [`IsCompleteCAT0.distBound_37` = `MetricSpaceMidTheory.distBound_175`, 9]: the set of t admitting a CN point
    is closed, contains 0, 1 and is midpoint-closed, hence everything (dyadic density, `iccSubsetS`).

Classical reading. X is the Euclidean cone over the (continuous-rank) spherical building of L — for L = subspaces of
Kⁿ, the space of ℝ-filtrations = the Euclidean building of GL_n over K with trivial valuation (Tits cone; the "space of
norms"). It is CAT(0) because every pair lies in a flat (apartment), and the CN inequality against a third point is
the Bruhat–Tits CN inequality (Bruhat–Tits 1972, "inégalité de la médiane"). The L² (rather than ℓ²) version is a
continuous-rank analogue of Kleiner–Leeb's Euclidean buildings / Sturm's L² spaces of CAT(0)-valued maps and Korevaar–Schoen:
integrating a pointwise CN inequality. Here the "pointwise" statement is (b): modularity of rk, i.e. S ↦ rk(u ∩ S)
supermodular; (c) is what turns it into convexity along ⊞ (Choquet).

## 2. Ours (Lean `S07R10CN/CN.lean`, section `CN`; every `_of` 0 beyond vocabulary)

2.1 **CN at every t for p = tPoint x y t = (1−t)x ⊞ t y** [`cn_of`]. With a = (1−t)x, b = t y:
    (i) |p|² = (1−t)²|x|² + t²|y|² + 2t(1−t)⟨x,y⟩ [`tPoint_sq_of`: `MomConvSq` + `MomDil`];
    (ii) CN at t for p against w ⇔ ⟨w,p⟩ ≥ (1−t)⟨w,x⟩ + t⟨w,y⟩ (expand by `MomDist`; a polynomial identity in t);
    (iii) for finite-range x, y this is `SuperFin` at (a, b) (dilation keeps finite range, `dilate_fin_of`)
          [`tPoint_superFin_of`];
    (iv) **no completeness**: p pairs with x, y exactly as the convex combination,
          (1−t)⟨p,x⟩ + t⟨p,y⟩ = ⟨p,a⟩ + ⟨p,b⟩ = (|a|²+⟨a,b⟩) + (|b|²+⟨a,b⟩) = |p|² [`tPoint_pair_of`: `MomConv`, `ConvComm`];
          so for finite-range xₙ → x, yₙ → y with pₙ = tPoint xₙ yₙ t,
          d(pₙ,p)² = |pₙ|² + |p|² − 2⟨p,pₙ⟩ ≤ |pₙ|² + |p|² − 2((1−t)⟨p,xₙ⟩ + t⟨p,yₙ⟩) → 2|p|² − 2|p|² = 0
          (iii at w = p; continuity of ⟨·,·⟩ by polarisation through 0, `mom_eq_of`, `mom_tendsto_of`) [`tPoint_tendsto_of`];
    (v) pass (iii) to the limit at every w [`tPoint_super_of`], then (ii) [`cn_of`].
    So the candidate point is explicit and the limit is identified by the flat (apartment) identities alone; the
    release's completeness (1.5) and dyadic t-points (1.6) are not needed.
2.2 **Superadditivity at finite range** [`superFin_of`]: (a) `DegForm`, (b) `StepForm` + ours [`infMod_of`: rk(u∩S) +
    rk(u∩T) ≤ rk(u∩(S∨T)) + rk(u∩S∩T) from modularity and monotonicity, class fields only; `degSuper_of`: integrate it;
    `degBot_of`], (c) `DegBound`.
2.3 **Density** [`denseFin_of`; release `dense_finiteRange` ← `IntegrableSqMeasureTheory.rangeStrictBound_2`]: discretise at
    mesh δ (moves x by ≤ δ√rk, `DiscDist` = `distLeMul`), then truncate at n (→ 0 by dominated convergence from the second
    moment, `truncTendsto_of` = round 9's `tendstoTrunc_of` for any L, leaves `DistMaxL` = `distEqMax`, `SqIntL` =
    `memLpInProof` — the *same* release theorems as round 9's `DistMax`/`SqInt`); a truncated discretisation has finite
    range (`truncDisc_fin_of`, definitional: ⊤, ⊥ and the grid values in [−n, n]).

## 3. The round-10 leaves of `JetCN` (outside the 479 vocabulary / own part outside the vocabulary and the other leaves of `subLeGen_r10_deep`)

| leaf | release theorem | outside / own | plain math | kind |
|---|---|---|---|---|
| `MomDist` | `distEqAdd_4` | 0 / 0 | d² = |x|² + |y|² − 2⟨x,y⟩ | in vocabulary |
| `MomZero` | `constEqZero_9` | 0 / 0 | ⟨x, 0⟩ = 0 | in vocabulary |
| `MomDil` | `evalIffEqMul_6` | 0 / 0 | ⟨x, s y⟩ = s⟨x,y⟩ | in vocabulary |
| `MomConv` | `addIdentity_498` | 42 / 2 | ⟨x, x ⊞ y⟩ = |x|² + ⟨x,y⟩ | apartment of x, y (shared block, below) |
| `MomConvSq` | `addIdentity_579` | 43 / 3 | |x ⊞ y|² = |x|² + |y|² + 2⟨x,y⟩ | apartment of x, y |
| `ConvComm` | `convolution_comm` | 11 / 2 | x ⊞ y = y ⊞ x | bookkeeping |
| `DegForm` | `prodIdentityIdentity_4` | 18 / 2 | layer cake: ⟨z,x⟩ = ∫deg_z(x_a) | Fubini on J(z,x) |
| `StepForm` | `integrableEqStep_5` | 17 / 1 | ⟨z,1_S⟩ = ∫(rk(z_a∩S) − [a≤0]rk S) | quadrant values of J |
| `DegBound` | `degBoundInProof_2` | **58 / 34** | Choquet superadditivity on the grid of two chains | classical (Choquet/Schmeidler), finite combinatorics |
| `DiscDist` | `distLeMul` | 16 / 9 | discretising moves ≤ δ√rk | functional calculus (`distEqIntegral_5`, shared with `DistMax`) |
| `DistMaxL`, `SqIntL` | `distEqMax`, `memLpInProof` | 24 / 10, 0 | = round 9's `DistMax`, `SqInt` | already leaves of `subLeGen` |

The apartment block under `MomConv`/`MomConvSq` (~40 shared): `evalIffEqMeasure` J(x, x ⊞ y) = (p₁, p₁+p₂)_*J(x,y)
(40 outside), proved by checking quadrant values: J(x,y){p₁ ≥ a, p₁+p₂ > c'} = rk(x_a ∩ ⨆_{q∈ℚ², q₁+q₂>c'} x_{q₁} ∩ y_{q₂})
[`realEqStep_5`: inclusion–exclusion on finite unions of quadrants (`realEqSup`, 15; uses that two chains generate a
distributive sublattice, `supIdentity_5`, 9) + monotone limits (`realIdentity_5/_12`, continuity of rk along chains)],
the step formula of ⊞ (`stepEqIio_4`, 14; `stepEqIio_2`, 10 = "⊞ is an L² filtration", `iioGt`), and uniqueness of a
finite measure on ℝ² from its quadrant values (`L2Filtration.measureIdentity`, 0 outside). Classically: the joint
rank measure is the "apartment" of the pair, and ⊞ is addition in that apartment.

`DegBound` (58 / 34 own), smallest sub-lemmas [`degBoundInProof_2` = 10 lines over its citations]:
* `stepIdentity_44` (21 outside; own `stepEqIio_2` 10, `strictMonoEqUniv` 6): for finite-range x,
  (x ⊞ y)_c = ⨆_a x_a ∩ y_{c−a} (at finite range the ⨅_{c'<c} regularisation in the definition of ⊞ can be dropped). Bookkeeping.
* `framePreIdentity_10` (13; `supIdentity_5` 9): F(D ∩ E) = F(D) ∩ F(E) on up-sets of the grid — two chains in a modular
  lattice generate a distributive sublattice (Birkhoff). Classical.
* `univFilterBound` (13; `sumBound_119` 3): Choquet superadditivity, ∫u dg + ∫v dg ≤ ∫(u+v) dg for a supermodular
  g on up-sets and monotone u, v with u+v strictly monotone, via a greedy additive minorant m ≤ g exact on the chain
  of level sets of u+v (Shapley 1971 / Edmonds 1970: convex games have the greedy vector in the core). Classical.
* `degIdentity_13` (11): integrated degree = Choquet integral on the grid. Bookkeeping.

## 4. Where it stops (ranked; leaves of `subLeGen_r10_deep`, own part outside the vocabulary and the other leaves)

`subLeGen_r10_deep` 705 (479 vocabulary + **226** beyond; round 9: 746 / 267; release 824 / 345).
1. **`DegBound`** 58 / 34 — Choquet superadditivity of integrated supermodular degrees at finite range (§3). Classical
   (Choquet, Schmeidler, Shapley–Edmonds greedy + Birkhoff distributivity of two chains); the next sub-lemma to own is
   `univFilterBound` (13, finite, Mathlib-level combinatorics) and the grid representation (`stepIdentity_44` 21,
   `framePreIdentity_10` 13).
2. **Apartment identities** `MomConv`/`MomConvSq` 42–43 / 2–3 (shared, also under rounds 6–8's L² leaves): the joint
   measure of (x, x ⊞ y). Next sub-lemma: `evalIffEqMeasure` from `stepEqIio_4` + `realEqStep_5` + measure uniqueness.
3. GL₂ coordinate change (`ChartSat` 26, `PullJetLe` 35, shared block; round 9 item 2) — untouched.
4. L² step-integral calculus `PairStep`/`JetStepInt` 30 each (round 9 item 3); functional calculus `DistMax` 24 / 10 and
   `DiscDist` 16 / 9 (`distEqIntegral_5` shared) — untouched.
5. Everything else ≤ 18 outside, own ≤ 8 (`ConvComm` 11/2, `DegForm` 18/2, `StepForm` 17/1, `Scale` 13/8, …).

## 5. Corrections to round 9

* "CN at t for (1−t)x ⊞ t y would bypass `completeSpace`/`dense_finiteRange`/`distBound_175`": completeness and the
  dyadic t-points are bypassed, but **density is still needed**, because the release's superadditivity
  (`measureIntegrableBound`) holds only for finite-range filtrations and ranks in `M.Sub ι` are real-valued (no finite
  height, so L² filtrations of the jet cones need not have finite range). What makes completeness unnecessary is that
  the limit point is known in advance: the apartment identities give (1−t)⟨p,x⟩ + t⟨p,y⟩ = |p|², which forces the
  t-points of approximants to converge to p (2.1 iv).
* "Generalise `measureIntegrableBound` from 1/2 to t": no generalisation is needed — the bound is already for arbitrary
  pairs (a, b); the t-version is the same bound at a = (1−t)x, b = t y (dilation keeps finite range).
* `iccHaveI` (144 outside) is mostly not CAT(0) geometry: 79 is the finite-range superadditivity (of which 58 is the
  Choquet/grid combinatorics), ~42 the apartment identities, 23 density, 20 completeness, 5 packaging.

## 6. Files

`own-abc/OwnAbc/S07R10CN/CN.lean`: round 9's `S07R9Jet/Jet.lean` copied (namespace `S07R10CN`, macros `#r10_*`), then
section `CN` (generic in `L`: `dilate_fin_of`, `mom_symm_of`, `mom_eq_of`, `mom_tendsto_of`, `tPoint`, `tPoint_sq_of`,
`tPoint_pair_of`, `tPoint_superFin_of`, `tPoint_tendsto_of`, `tPoint_super_of`, `cn_of`, `infMod_of`, `degSuper_of`,
`degBot_of`, `superFin_of`, `truncTendsto_of`, `truncDisc_fin_of`, `denseFin_of`), section `ImportedR10`
(`*_imported` leaves, `superFin_r10`, `denseFin_r10`, `cn_r10a/b`, `cn_r10`, `cn_release`, `jetCN_r10`, `quad_r10`,
`subLeGen_r10_of`, `subLeGen_r10a`, `subLeGen_r10_deep`), audit, sizes. `audit-output.txt` alongside.
Scratch in /tmp/r10-cn/. Not committed.
