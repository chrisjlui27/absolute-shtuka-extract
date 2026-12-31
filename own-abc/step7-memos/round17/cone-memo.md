# Step 7 round 17: the merged consumers, the CAT(0) cone leaves, the density chain, small leaves

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R17Cone/Cone.lean` in /home/user/absolute-shtuka-extract (not committed).
Written incrementally; the status line is the latest. Scope (brief + task): (a) merge the two round-16 files,
(b) CAT(0) cone leaves on `M.F` (`jetSuper`, `jetBox`, `csL`, `satSuper`, `finUpper`, `satMixed`, `satLeft`),
(c) density (`densePairs_r14`, `avgApprox`, `finApprox`), (d) small leaves (`comapSym`, `jetCoord`, `oneStepInt`,
`botZero`, `finTail`). Not touched (other agent): `EvalSplit`, `ConstFilt`, `FibLim`'s own leaves.*

**Status (final).** All four parts done; one file, `Cone.lean` (11,632 lines), compiles with
`lake env lean` (EXIT 0, no errors, 7 min 59 s); full output in `S07R17Cone/audit-output.txt`. Every new layer cites
0 release theorems under the strict `#r16_direct2` (the only exception is `geoSpec_r17`, which cites
`IsCompleteCAT0.distBound_37`, the definition of `geodesicPoint` itself, so it is in vocabulary). Axioms: `propext`,
`Classical.choice`, `Quot.sound`. No sorry, no new axiom, autoImplicit false.

| piece | before (release-backed) | now | Lean | `_of` layer |
|---|---|---|---|---|
| `JetSuper` | 424 / 26 | **398 / 0** | `jetSuper_r17` | `jetSuper_of` 398 / 0 |
| `JetBox` | 459 / 40 | **433 / 14** | `jetBox_r17` | `jetBox_of` 419 / 0 (14 = `ShiftPairL` 11 + `PiPair` 8, overlapping) |
| `csL` (cone CS on `M.F`) | 410 / 175 | **237 / 2** | `csL_r17` (= `coneCS_r16`) | — |
| `OneStepInt` | 503 / 34 | **469 / 0** | `oneStepIntL_r17` | `oneStepInt_of` 178 / 0 |
| `BotZero` | 470 / 1 | **469 / 0** | `botZeroL_r17` | `botZero_of` 178 / 0 |
| `FinTail` | 318 / 1 | **317 / 0** | `finTailL_r17` | `finTail_of` 0 / 0 |
| `ComapSym` | 30 / 30 | 69 / 68 standalone (see flag 3) | `comapSym_r17` | `comapSym_of` 67 / 0 |
| `JetCoord` | 103 / 36 | **79 / 12** | `jetCoord_r17` | `jetCoord_of` 67 / 0 (12 = `SymRow` 10 + `MapLeIff`) |
| `MapMulU` | 2 / 2 | free (Galois) | `mapMulU17` | 0 cited |
| `FinApprox` | 475 / 70 | **422 / 17** | `finApproxL_r17` | `finApprox_of` 127 / 0 |
| `AvgApprox` | 477 / 72 | **422 / 17** | `avgApproxL_r17` | `avgApprox_of` 130 / 0 |
| `FinStepApprox` | 488 / 83 | **435 / 30** | `finStepApprox_r17` | — |
| `EvDense` = `DensePairs` | 500 / 86 | **447 / 33** | `evDense_r17`, `densePairs_r17` | — |

Consumers (closure / beyond vocabulary):

| consumer | r16 Meet | r16 Upper | merged r17m | **round 17** |
|---|---|---|---|---|
| `phi_subLeDist_5` / `_7` | 977 / 498 | 922 / 443 | 915 / 436 | **861 / 382** |
| `phi_subLeDist_14` | 828 / 341 | 612 / 125 | 603 / 116 | **599 / 112** |
| `matrixBound_3` | 474 / 191 | 403 / 120 | 403 / 120 | **384 / 101** |
| `addBound_8` = `satSuper` | 674 / 230 | — | 668 / 224 | **615 / 171** |
| `subLeDist` = `satLeft` = `satMixed` | 446 / 163 | — | 446 / 163 | 446 / 163 (unchanged, see residue) |
| `finUpper` | 798 / 304 | — | 731 / 237 | **712 / 218** |
| `FibLim` | — | 415 / 152 | 341 / 78 | 341 / 78 |
| `ConePairCof` | — | 515 / 40 | — | **507 / 32** |
| `JetUpper` | — | 374 / 116 | — | **355 / 97** |
| `JetConstPi` | — | 351 / 268 | — | **332 / 249** |
| `rangeStrictBound_3` | 484 / 79 (r14) | — | — | **429 / 24** |
| `distLeAdd_24` = `DegDense` | 502 / 88 (r14) | — | — | **447 / 33** |
| `isAdmissibleEqRange` | 500 / 86 (r14) | — | — | **447 / 33** |

## (a) The merge

`Cone.lean` = round 16's `Meet.lean` (up to its audit) + round 16's `Upper.lean` round-16 part (namespaces
`S07R14Level0 → S07R16Meet`, `S07R15Gram → S07R16Gram`, `S07R15Density → S07R16Density`; the bases of the two files
are identical after renaming, checked by `diff` on the Gram and Lattice parts) + the round-17 part (namespace
`OwnAbc.S07R17Cone`). The merged consumers (`*_r17m`) take, from the Meet half, `MeetRankLim`, `JetShiftW`, `JetInc`,
`ConstW`, `BotRank`, `FibreRank`; from the Upper half, `JetUpper` + `JetConstPi` (via `chart_r16`), `ConePairCof`,
the cone Cauchy–Schwarz on `M.F` (`coneCS_r16`, replacing `csL_imported` under `FibreCS`/`JetGeneric`), and `FibLim`
re-assembled on the Meet half's meet-rank limit (`fibLim_r17`).

| consumer (closure / beyond vocabulary) | round 16 Meet half | round 16 Upper half | **merged (r17m)** |
|---|---|---|---|
| `phi_subLeDist_5` / `_7` | 977 / 498 | 922 / 443 | **915 / 436** |
| `phi_subLeDist_14` | 828 / 341 | 612 / 125 | **603 / 116** |
| `SaturatedFiltration.matrixBound_3` | 474 / 191 | 403 / 120 | **403 / 120** |
| `SaturatedFiltration.addBound_8` (= `satSuper`) | 674 / 230 | — | **668 / 224** |
| `SaturatedFiltration.subLeDist` (= `satLeft`, `satMixed`) | 446 / 163 | — | **446 / 163** |
| `finUpper` | 798 / 304 | — | **731 / 237** |
| `FibLim` | — | 415 / 152 | **341 / 78** |

## (b) The CAT(0) cone leaves

### `JetSuper` = `RadialMetricAction.matrixBound` on the jet cones (424 / 26 → **398 / 0**)

Plain math. X a metric space with a radial ℝ≥0-action (`RadialMetricAction`: 0·x = 0, d(ax, ay) = a·d(x,y),
d(ax, bx) = |a − b|·|x|) and the CAT(0) class (`IsCompleteCAT0`), whose geodesic points γ_t(x, y) =
`geodesicPoint x y t` are *chosen* (`Classical.choose`) points satisfying CN; `x ⊞₂ y = 2·γ_{1/2}(x,y)`,
⟨x, y⟩ = (|x|² + |y|² − d(x,y)²)/2. The only input is
`GeoSpec X`: d(z, γ_t)² ≤ (1−t)d(z,x)² + t·d(z,y)² − t(1−t)d(x,y)² for all z — the defining property of the chosen
point (`geoSpec_r17` is its `choose_spec`, citing only `IsCompleteCAT0.distBound_37`, which the definition of
`geodesicPoint` already contains, so it is in the vocabulary of every statement about `⊞₂`).
1. Uniqueness [`geoUnique17`]: d(x,p) ≤ t·d and d(p,y) ≤ (1−t)·d force p = γ_t (CN at z = p gives d(p,γ_t)² ≤ 0).
2. Rays [`geoRay17`]: γ_a(0, x) = a·x for a ≤ 1 (the action's distance fields + 1).
3. Homogeneity [`pairSmulGe17`, `pairSmulLe17`, `pairSmul17`; release `matrixIdentity_4`]: ⟨a x, y⟩ = a⟨x,y⟩ —
   CN at the ray point gives ≥ for a ≤ 1, the symmetric instance with ⟨ax, ay⟩ = a²⟨x,y⟩ gives ≤, inversion gives a > 1.
4. Concavity [`concave17`; release `matrixInProof_147`]: (1−t)⟨w,x⟩ + t⟨w,y⟩ ≤ ⟨w, γ_t⟩ — CN at T·w for every T ≥ 0,
   expand with 3, the T² terms cancel, divide by T → ∞.
5. `JetSuper` [`boxSuper17`, `jetSuper_of`]: ⟨w,x⟩ + ⟨w,y⟩ ≤ 2⟨w, γ_{1/2}⟩ = ⟨w, x ⊞₂ y⟩ (4 at t = ½ and 3).
Also proved for (b)'s `JetBox`: `geoDist17` (d(x, γ_t) = t·d), `geoRad17` (|γ_t|² formula), `boxRad17`
(|x ⊞₂ y|² = |x|² + |y|² + 2⟨x,y⟩), `boxPairL17` (⟨x, x ⊞₂ y⟩ = |x|² + ⟨x,y⟩), `boxChar17` (x ⊞₂ y is the only w
with |w| ≤ |x ⊞₂ y| and |x ⊞₂ y|² ≤ ⟨w,x⟩ + ⟨w,y⟩). Classical: Bridson–Haefliger II.1–II.2 (CN ⇒ unique geodesics,
convexity of the metric); the cone homogeneity is the Euclidean-cone structure (Berestovskii).
Lean audit: all 15 layers cite 0 release theorems (strict); note: `linarith` over an atom containing `1/2` makes
Lean generate `geodesicPoint.congr_simp`, which the strict check counts; we `generalize` the midpoint first.

### `JetBox` = `distDistIdentityGt`: jets of `z ⊞₂ z'` (459 / 40 → **433 / 14**; `jetBox_of` 419 / 0)

Statement: J_q(z ⊞₂ z') = J_q(z) ⊞₂ Π_q(z'), where J_q(z) = `subInProof_25 z q` is the q-jet filtration and
Π_q(z') = `subInProof_42 (fun _ => z')` the constant product. Inputs: `GeoSpec` on `M.F` and on every
`L2Filtration (M.Sub (Fin q))`, `ShiftPairL` (⟨x.shift c, y⟩ = ⟨x,y⟩ + c·m(y), m = first moment) and `PiPair`
(⟨Πx, Πy⟩ = Σ_j ⟨x_j, y_j⟩).
1. m(y) = ⟨0.shift 1, y⟩ and −m(y) = ⟨0.shift(−1), y⟩ [`mom17`, `momNeg17`] (ShiftPairL at x = 0, ⟨0,y⟩ = 0).
2. m is additive under ⊞₂ [`momAdd17`]: by `boxSuper17` both pairings in 1 are superadditive, so m(x⊞₂y) ≥ m(x)+m(y)
   and −m(x⊞₂y) ≥ −m(x)−m(y).
3. (x ⊞₂ y).shift c = x.shift c ⊞₂ y [`shiftBox17`]: by `boxChar17` it suffices to check |w| and the two pairings for
   w = (x⊞₂y).shift c; all are polynomial in ⟨·,·⟩, |·|², m, and follow from 1–2, `shiftPairR17`, `momShift17`,
   `boxRad17`, `boxPairL17`.
4. Π(x ⊞₂ y) = Πx ⊞₂ Πy [`piBox17`]: same characterisation; PiPair turns each pairing into a coordinate sum, and
   each coordinate is `boxPairL17` / `boxRad17` on `M.F`.
5. `jetBox_of`: the jet is a shift of the product coordinatewise; combine 3 and 4.
Classical: in a Euclidean cone, translation by a fixed direction and products are isometries that commute with the
midpoint map (uniqueness of geodesics). Remaining leaves: `ShiftPairL` (round 15's, 189 / 11) and `PiPair`
(262 / 8) — both are integral identities of the L² filtration metric, not cone geometry.

### `csL`, `satSuper`, `finUpper`, `satMixed`, `satLeft`

`csL` is round 16's `coneCS_r16` (Cauchy–Schwarz from CN on `M.F`) at `L := M.Sub Unit`: 410 / 175 → 237 / 2.
The four `Sat*` consumers are round 16's `_of` layers fed with `jetSuper_r17`, `jetBox_r17`, `csL_r17`,
`jetUpper_r17`; the numbers are in the consumer table. `satMixed`/`satLeft` do not move: their whole residue is
round 16's `rescale_r16` (235 own theorems outside vocabulary), which is none of this round's leaves (residue 2).

## (d) Small leaves

1. `BotZero` [`botZero_of`; `L2Filtration.botEqZero`]: 1_⊥ and 0 have the same step function (⊤ on (−∞,0], ⊥ after:
   both `ite`s collapse by `ite_self`), so they are equal by round 16's extensionality `lext16_of`. 470/1 → 469/0.
2. `FinTail` [`finTail_of`; `L2Filtration.existsHxStep`]: a finite-range antitone step function attains its max
   (= ⊤, by the `step` limit field at −∞) and its min (= ⊥ at +∞) at finitely many places; R = |b| + |c| for
   the two witnesses. 318/1 → 317/0 (closure 0 for the `_of`).
3. `OneStepInt` [`oneStepInt_of`; `stepIdentity_3`, `integrableGtStep`]: ⟨1_S, x⟩ = ∫ (val(S ⊓ x_a) − 1_{a≤0} val S) da
   is round 12's `StepForm` at z = x read through ⟨·,·⟩ = mixed moment (`MomDist`, `MomZero`, i.e. polarisation and
   ⟨x,0⟩ = 0, round 13 instances) and `inf_comm`. 503/34 → 469/0.
4. `ComapSym` [`comapSym_of`; `comapSubmoduleEqMatrix`]: A.comap(Sym^e g) = A.map(Sym^e g⁻¹) — Sym^e g and
   Sym^e g⁻¹ are inverse (`symMul_of`, `symOne_of`, ours from earlier rounds), and map ⊣ comap (`MapLeIff`) turns
   "inverse matrices" into "image = preimage" (`comap_one17`, `comap_comap_of`).
5. `JetCoord` [`jetCoord_of`; `SaturatedFamily.coordIdentity`]: the fibre at p_g is the image of the first-order jet
   module under the constant coefficient. Images commute with suprema (left adjoint: `gc.l_iSup`), compose
   (`mapMul17`, `mapMulU17`), ignore a nonzero scalar (`comapSmul17`, `mapSmulU17`), and
   (B.comap S).map S = B for invertible S (`mapComapSym17`). The only computation left is the polynomial row
   identity `SymRow` (row(p_g)·Sym^e g = det^{e−1}·(constant coefficient)), supplied by
   `ComapEqTruncTheory.matrixEqDet_17` (`symRow_imported`, 10 / 10: no submodule system in it). 103/36 → 79/12.
6. `MapMulU` (`mapMulU17`): free from the Galois connection; plugged into `jetUpper_r17`.

## (c) Density

1. `FinApprox` [`finApprox_of`; `L2Filtration.rangeStrictBound`]: given x, ε, truncate at A (`trunc13`; distance²
   = ∫ (|a|−A)₊² d rk_x → 0 as A → ∞ by `SqIntL`, dominated convergence), then discretise at mesh
   δ = min(ε/(2(√T+1)), 1) (`DiscDist13`: distance ≤ δ√rk). The result has finite range and, since δ ≤ 1, steps in
   the window [−A−1, A+1] (`discTruncLow17`), which is the `LowStepFtopData` R = A+1. 475/70 → 422/17.
2. `AvgApprox` [`avgApprox_of`; `BotTopRankBoundLiminfData.existsIsAlgebraicEval`]: same truncation + discretisation,
   but ∫ e(y_a) ≤ ∫ e(x_a) is also needed for the lattice degree e (lsc, e(⊤) = e(⊥) = 0).
   - Truncation does not increase ∫ e (`truncInt17`): inside (−A, A] steps agree (`truncStep17`), outside the
     truncated steps are ⊤ or ⊥ where e = 0.
   - Discretisation at offset θ reads the step at the grid point above a (`discStep17`), so
     ∫ e(y_a) da = δ·Σ_k e(x_{θ+kδ}). Averaging over θ ∈ (−δ, 0] gives exactly ∫ e(x_a) da (tiling of ℝ by translates
     of (0, δ]), so some θ does at most as well (`gridAvg17`, a copy of `integralBound_11`'s argument).
   - Measurability of a ↦ e(x_a) (`stepMeas17`): e lsc, a ↦ x_a continuous off the countable jump set of rk.
   477/72 → 422/17.
3. Chain: `finStepApprox_r17`, `evDense_r17`, `densePairs_r17` (round 14's `_of`s), and the round-7/8 consumers
   `rangeStrictBound3_r17`, `distLeAdd24_r17`, `degDense_r17`, `isAdmissibleEqRange_r17` (table above). The
   remaining 33 of `densePairs_r17` are 16 in `finApproxL_r17`'s instance inputs (round 13's `DistComp`/`SqInt`
   instances) + ~17 in round 14's pull/gen leaves (each ≤ 6).

## Flags (these change the picture)

1. **The φ residue is mostly a vocabulary effect, not missing proofs.** `#r16_beyond phi_subLeDist_7_r17`: of 382
   beyond, `jetSuper_r17` alone has 154 outside φ's vocabulary and `jetBox_r17` 167 (with "own" 0 each: they
   overlap). But both leaves are 0 beyond *their own* vocabulary. The CAT(0) geodesic theory (`geodesicPoint`,
   `IsCompleteCAT0`) is reached from `⊞₂`, which is not in `phi_subLeDist_7`'s statement. So for `phi_5/7` the
   "beyond" count can't go much below ~150–170 by proving leaves. The honest measure is per leaf (all of (b) is now 0
   or a named 14), or the vocabulary should be widened by the definitions φ is built from. The lead should decide
   which one STEP7 reports.
2. `JetSuper`/`JetBox` are **generic CAT(0)-cone facts** from the one defining property of the chosen geodesic points
   (`GeoSpec`) + the radial action; nothing specific to filtrations is used except `ShiftPairL`/`PiPair` in
   `JetBox`. The first moment is additive under ⊞₂ via pairing with 0.shift(±1); that is the trick replacing
   `L2Filtration.addIdentity`.
3. `ComapSym` is **worse standalone** (30/30 → 69/68) because `comapSym_of` goes through `MapLeIff`
   (`mapLeIff_imported`, 69/2), but `MapLeIff` is already a leaf of every consumer, so under the consumers it is free
   (`jetConstPi`: 351/268 → 332/249).
4. Strict-check trap: `linarith`/`nlinarith`/`positivity` over atoms containing `geodesicPoint x y (1/2)` make Lean
   generate `geodesicPoint.congr_simp`, which `#r16_direct2` counts as a release theorem. Fix: `generalize` the
   midpoint first, or isolate the real-number step (`sqHalf17`).
5. Conjunction packaging (`phi17_of` returning `A ∧ B`) inflates measured closures; measured consumers are separate
   theorems (`satMixed_r17`, `satLeft_r17`); `phi_5/7_r17` are still projections of `phi17_of` (as in round 16).
6. Measurement must be in one file: in a file that imports the base as a module, the closure walk does not enter
   the imported non-repo module, so numbers are too small. That is why everything is concatenated.

## Corrections
- Round 16's `constJetTB_r16` still uses `botLatQ_imported` (`BotZero` at `Fin q`); not re-threaded through
  `botZero_of` here (small, the next pass can do it).
- `JetUpper` and `jetConstPi` keep round 16's `chart_r16` (68 outside φ's vocabulary, own 0).

## Ranked residue (smallest sub-lemmas first)
1. `coneMeetLim_imported` (1 own outside), `piOfLat_imported` (1), `piTopBot_imported` (1) — single release lemmas.
2. `ShiftPairL` (189/11) and `PiPair` (262/8): the last two leaves of `JetBox`; integral identities of the L² metric
   (shift = add c·m; product = coordinate sum). Then `JetBox` is 0.
3. `SymRow` (10/10): the polynomial identity `matrixEqDet_17` (pure matrix algebra on Sym^e of 2×2). Then `JetCoord`
   is 0 beyond `MapLeIff`.
4. `coordNullity_imported` (68/1), `piMapLe_imported` (72/5), `mapLeIff(U)_imported` (69/2 each).
5. `layerCake_imported` (195/~19, own 9), `topPair_imported` (198/22, own 12): the remaining `ConePairCof` leaves.
6. Density: round 13's `DistComp`/`SqInt` instance inputs (16 in `finApproxL_r17`) and round 14's
   `ptDist`/`distSupp`/`constBounds` (4–6 each).
7. Larger: `qLim_r16` (133 own in `addBound_8`), `rescale_r16` (235 own; all of `satMixed`/`subLeDist`'s 163),
   `constW_r16` (80 out, own 7) and `famQLim_r13` (57) in `matrixBound_3`, `chart_r16` (68) in `jetUpper`.
8. Other agent: `EvalSplit`, `ConstFilt`, `FibLim`'s leaves (`fibreRank_r16` 31, `meetRankLim_r16` 33 outside).
