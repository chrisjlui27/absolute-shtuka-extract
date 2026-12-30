# Step 7 round 6: the Frobenius-limit half of the shared core

*Dec 30 2026. Lean: `own-abc/OwnAbc/S07R6Frob/` in /home/user/absolute-shtuka-extract (not committed).
Status: complete for this round (Dec 30). `Frob.lean` compiles, no sorry; axioms of every ours-theorem: propext,
Classical.choice, Quot.sound; audit in `S07R6Frob/audit-output.txt`, release sizes in `measure-output.txt`.*

Scope: `ResidueGeometry.tendstoGtValuationBound` (1,483, Frobenius-limit existence), `submoduleIdentity_2` (fibre of the
limit = `frobeniusLimit`), `submoduleInProof_52` (the limit satisfies the degree condition), and continuity/scaling of
Frobenius limits. Not ours this round: the cell-evaluation map `OnePointHzTheory.existsSubmonoidEndSub` and saturated
families on P¹ (other agent); overlap with them is measured, not rewritten.

## Status table

| piece | before (round 5) | now | Lean | size (closure w/o proj.) |
|---|---|---|---|---|
| Frobenius-limit existence `tendstoGtValuationBound` | leaf, 1,483 | plain math §1 (Thm A); **ours** `tendstoGtValuationBound_of` + `cauchy_of`, `stab_of` | `Frob.lean` | 1,483 → 1,480 (layer 2) → 1,470 (layers 2–4 ours) |
| fibre identity `submoduleIdentity_2` | leaf, 1,537 | **ours** `submoduleIdentity_2_of`, without the fibre-wise convergence `tendstoAtTop_5` | `Frob.lean` | 1,537 → 1,481 → 1,471 |
| degree condition `submoduleInProof_52` | leaf, 1,498 | **ours** `submoduleInProof_52_of` + `closed_of`, `tendsto_point_of` | `Frob.lean` | 1,498 → 1,488 → 1,478 |
| continuity of ξ, fibre Lipschitz | `continuousOnePoint_3` 1,499, `distBound_8` 1,083 | **ours** `lipschitz_of`, `continuous_of`, `fibre_lipschitz_of` | `Frob.lean` | 1,488 / 1,489 |
| finite level `labGt_2`, descent `starPosSpec`, stability leaf `subLeDist_7`, finite-level HN `Data.eRealSubmonoidEnd` | inside | **ours** `labGt_2_of`, `starPosSpec_of`, `mixedLip_of`, `eRealSubmonoidEnd_of` | `Frob.lean` | leaves ≤ 28 own each (§4) |
| shared core (with `existsSubmonoidEndSub`) | 1,759 | | | 1,686 |


## 0. First reading (Submodule.lean, StarPosSpec.lean, ClipTendstoIffDistTendstoZero.lean, EnumOnePoint.lean)
The three statements sit in `P/Framework/PointHyperplaneModels/ProjectiveLineConfigurations/Submodule.lean` and are each
2–4 lines: completeness + a Cauchy criterion; continuity of a fibre map + uniqueness of limits; closedness of the degree
condition under limits. The weight is in four lemmas they cite (sizes in §2).

## 1. Plain math (numbered; Lean names in brackets)

**Setting.** K = F̄_p (any perfect infinite field of char p), Λ = Frobenius (q = p), M a finite-mass submodule system,
M.F its CAT(0) cone of L²-filtrations (pairing ⟨·,·⟩ = `conePairing`, radius |·|). Q_f = p^f.
* **Perfected subsheaves** [`submonoidEnd_2 Λ M`]: families x = (x(s))_{s ∈ P¹(K)} of fibre subspaces that are, for every
  ε, ε-close in rank distance to the fibres of a Frobenius pullback `𝔟.at Λ f` (s ↦ 𝔟(down_f s)) of a finite-degree
  saturated subsheaf 𝔟 of the trivial bundle M ⊗ O_{P¹}. Degree deg x = lim_ε inf p^{-f}·deg 𝔟 [`ringHomEqSupport`]:
  the normalized degree on the perfection of P¹ (deg F^{f*}E = p^f deg E). These are the subsheaves of the trivial
  bundle on the perfection P¹_perf; ξ ∈ 𝒞 := `submonoidEnd Λ M` = L²-filtrations of this lattice.
* **The parabolic functional.** For data z = (z_v)_{v∈N}, z_v ∈ M.F at finitely many points v ∈ N ⊂ P¹(K):
    T_z(ξ) = Σ_{v∈N} Φ_v(z_v, ξ) − deg ξ   [`TotalDegreeTopCondition`; deg ξ = ∫ deg ξ_a da = `matrixInProof_16`],
  where Φ_s(z, ·) [`isIntegralToSubring`] is the parabolic weight at s: on generated elements it is
  p^{-f}·(c-degree of 𝔟 at down_f s against p^f z), extended to all of 𝒞 by Lipschitz continuity from the dense set
  of finite-level elements [`submonoidEnd_2.genLeMul` ← `BiSupAddNonemptyIoiTheory.existsSubmonoidEndGenCondition`].
* **The degree condition** [`DegMatrixCondition N z h`]: deg h < ∞, and
    (le) T_z(ξ) ≤ ⟨ξ, h⟩ for every finite-degree ξ,   (eq) T_z(h) = |h|².
  Equivalently (law of cosines, `powLeDist`): h is the unique maximizer of 2T_z(ξ) − |ξ|², with
  2T_z(ξ) − |ξ|² ≤ |h|² − d(ξ, h)². This is the **variational characterization of the Harder–Narasimhan filtration**
  of the parabolic bundle (trivial bundle with weights z_v at v), on the perfection: h is the HN "vector" (the point of
  the cone of filtrations at which the slope functional is extremal). Classical form: Atiyah–Bott / Kempf / the
  "optimal destabilizing vector" (Bruasse–Teleman, *Harder–Narasimhan filtrations and optimal destabilizing vectors in
  complex geometry*, Ann. Inst. Fourier 55 (2005); Zamora; Haiden–Katzarkov–Kontsevich–Pandit for the gradient-flow form).
* **The Frobenius limit** [`submoduleInProof_34 p N z` =: ξ(z)]: limUnder of h_f := p^{-f}·Sat(F^{f*}(data z))_f
  [`(Q f)⁻¹ • (frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ f`]. Its fibre at s is
  `frobeniusLimit p N z s` (limUnder of the fibres `frobeniusFiber`). This is Langer's strong HN filtration (HN of the
  f-th Frobenius pullback, rescaled by p^{-f}, stabilizes/converges), here as a point of 𝒞.

**Theorem A (existence) [`tendstoGtValuationBound`]** h_f → ξ(z). Proof:
 A1. *Finite level* [`LeOfTendstoOfTendstoSqueezeZeroTheory.labGt_2`]: h_f solves the degree condition for the rounded
     data lab_f(z_v) = p^{-f}·round_{f p^f}(p^f z_v) [`lab`]. Two steps: (i) *Frobenius scaling* [`starPosSpec`, from
     `matrixIdentity_709`/`imageEqMul`]: pulling back by F^f preserves pairings and multiplies degree and point terms by
     p^f (deg F^{f*} = p^f deg), so the condition at level f is equivalent to the condition at level 0 for the moved
     data; (ii) *finite-level HN* [`Data.eRealSubmonoidEnd` = `OfLeAddMulInfiniteTheory.matrixBound_85` (le) +
     `powBoundInProof_308` (eq)]: the saturated filtration of a finite Hecke datum on P¹ solves its degree condition —
     every finite-level filtration c has T(c) ≤ ⟨c, Sat⟩ (`matrixBound_183` ← `Data.finrankPos`), passed to all ξ by
     density (`tendstoBound_9`), and T(Sat) = |Sat|² (`subLeSubLeftLe`, the section count of the saturation).
 A2. *Stability* [`DegMatrixCondition.filterLeDist`]: if h solves for z and h' for z', then d(h, h') ≤ Σ_v d(z_v, z'_v).
     Proof: d(h,h')² = |h|² + |h'|² − 2⟨h,h'⟩ = T_z(h) + T_{z'}(h') − ⟨h',h⟩ − ⟨h,h'⟩
     ≤ [T_z − T_{z'}](h) − [T_z − T_{z'}](h') ≤ Σ_v d(z_v,z'_v)·d(h,h'), the last step the **mixed Lipschitz bound of the
     parabolic weight** [`submonoidEnd.subLeDist_7`]: (Φ_s(z,ξ) − Φ_s(z',ξ)) − (Φ_s(z,η) − Φ_s(z',η)) ≤ d(z,z')·d(ξ,η).
     This is the monotone-operator (Minty / Browder) argument: the HN vector is the resolvent of a monotone map.
 A3. *Rounding* [`tendstoGtLab`]: d(lab_f x, x) ≤ √mass/p^f + d(x_{≤f}, x) → 0 (`distBound_73`).
 A4. So (h_f) is Cauchy [`cauchySeqInProof`] and 𝒞 is complete [`L2Filtration.completeSpace`]; h_f → limUnder = ξ(z).
 Classical source (our assessment, theorem numbers not checked): Langer, Ann. Math. 159 (2004) (existence of the strong
 HN filtration: for f ≫ 0 the HN filtration of F^{f*}E is strongly semistable, so the rescaled slopes p^{-f}μ_i converge); for curves, the convergence of p^{-f}·HN polygon is Brenner's and
 Trivedi's HK-slope argument. Our route is not Langer's (boundedness of instability) but a contraction argument: the
 Lipschitz stability A2 makes the rescaled HN vectors Cauchy as soon as the rescaled data converge. The
 "subadditivity/Fekete" route is not used.

**Theorem B (fibres) [`submoduleIdentity_2`]** ev_s(ξ(z)) = frobeniusLimit p N z s.
 The release: ev_s is 1-Lipschitz [`L2Filtration.lipschitzWithInProof`], ev_s(h_f) = frobeniusFiber f [`submonoidEndEq`],
 and the fibres converge on their own [`tendstoAtTop_5` ← `PerfectRingInfiniteTheory_2.tendstoAtTop_7`, 1,081, 509 own].
 **Ours avoids the separate fibre convergence**: ev_s(h_f) → ev_s(ξ(z)) by continuity, so frobeniusFiber converges and
 its limUnder is ev_s(ξ(z)) (Mathlib `Tendsto.limUnder_eq`).

**Theorem C (closedness) [`submoduleInProof_52`]** ξ(z) solves the degree condition for z.
 [`matrixLeOfTendstoOfTendsto`]: if h_n solves for z_n, z_n → y, h_n → g, then g solves for y: (le) passes to the
 limit because Φ_s is jointly continuous (`tendstoGtMatrix_2`, from `subLeDist_7` at η = 0 plus the ξ-Lipschitz bound
 `subLeDist_5` and Φ_s(z, 0) = 0, `valueEqZero_801`) and the pairing is continuous; (eq) because the degree is lower
 semicontinuous (`matrixLeLiminf`, Fatou) — deg g ≤ lim deg h_n = Σ Φ − |g|², and (le) at ξ = g gives the reverse.

**Continuity and scaling.** ξ is 1-Lipschitz in the data: d(ξ(z), ξ(z')) ≤ Σ d(z_v, z'_v) [A2 applied to C;
`continuousOnePoint_3`]; each fibre too [`continuousOnePoint_2`; release `distBound_8` proves the fibre bound through the
separate fibre theory `distBound_157`]. Scaling at integer steps [`onePointEqValuationBound_2`]: for data p^{-e}y with
integer steps, ξ = p^{-e}·Sat_e(y) (the limit is attained at level e); release route via B + `powEqImage` (fibre theory).

## 2. Sizes of the release proof (`S07R6Frob/Measure.lean`, `measure-output.txt`; closures w/o projections; own = outside the other direct citations)

| node | closure | direct citations (closure; own) |
|---|---|---|
| `tendstoGtValuationBound` | 1,483 | `labGt_2` (1,473; 319), `cauchySeqInProof` (1,156; 4), private `tendstoGtLab` (279; 5), `L2Filtration.completeSpace` (143; 0) |
| `submoduleIdentity_2` | 1,537 | `tendstoGtValuationBound` (1,483; 344), **`tendstoAtTop_5` (1,081; 53)**, `submonoidEndEq` (666), `lipschitzWithInProof` (228), … |
| `submoduleInProof_52` | 1,498 | `matrixLeOfTendstoOfTendsto` (1,184; 14), `labGt_2`, `tendstoGtLab`, `tendstoGtValuationBound` (3) |
| `cauchySeqInProof` | 1,156 | `DegMatrixCondition.filterLeDist` (1,155) → private `subLeDist_34` (1,154) → `submonoidEnd.subLeDist_7` |
| `labGt_2` | 1,473 | `Data.eRealSubmonoidEnd` (1,423; 430), `starPosSpec` (922; 29), `submonoidEndEq` (666), `valuationBoundIdentity_25` (346), … |
| `starPosSpec` | 922 | `matrixIdentity_709` (869), `imageEqMul` (871), `mulIdentity_38` (865; 19), … |
| `Data.eRealSubmonoidEnd` | 1,423 | `OfLeAddMulInfiniteTheory.matrixBound_85` (1,412; 214), `powBoundInProof_308` (1,207; 6), `matrixENNRealLe` (348) |
| `matrixLeOfTendstoOfTendsto` | 1,184 | `tendstoGtMatrix_2` (1,160; 304), `matrixLeLiminf` (854; 21) |
| `tendstoGtLab` | 279 | `distBound_73` (270; 111), `L2Filtration.tendstoGeAtTop` (167) |
| `tendstoAtTop_5` (fibre convergence) | 1,081 | `PerfectRingInfiniteTheory_2.tendstoAtTop_7` (1,067; **509**) |
| `continuousOnePoint_3` (ξ continuous) | 1,499 | `submoduleInProof_52` + `filterLeDist` |

Union of the three = 1,552; with the cell-evaluation map `existsSubmonoidEndSub` = 1,759 (round 4). Inside the 1,759:
`existsSubmonoidEndSub` has 207 outside our three; `tendstoGtValuationBound` has 686 outside `existsSubmonoidEndSub`.
Against the saturated-family leaves of round 5 (`Data.onePointInfty` 505, `Data.rangeIdentity_12` 503,
`Data.sumIdentity_3` 508) and `existsSubmonoidEndSub`, `tendstoGtValuationBound` has **577** outside all four.

## 3. Lean (ours) — `own-abc/OwnAbc/S07R6Frob/Frob.lean`, audit in `audit-output.txt`

Every theorem below: `#r6_proof` = 0 release theorems beyond its statement's vocabulary, `#r6_direct` = no release
theorem cited, axioms propext / Classical.choice / Quot.sound. Hypotheses are named `Prop`s over release vocabulary.

| layer | ours | replaces (release) | hypotheses (release leaf plugged in) |
|---|---|---|---|
| 0 | `dist_sq_of`, `pairing_comm_of`, `pairing_self_of`, `tendsto_pairing_of` (0 repo theorems in closure) | `integrableOnEqIoi`, `matrixIdentity`, `matrixEqPow`, `tendstoGtLim` | — (Mathlib only) |
| 1 | `stab_of` | `DegMatrixCondition.filterLeDist` | `MixedLip` (`subLeDist_7`) |
| 1 | `cauchy_of` | `cauchySeqInProof` | `MixedLip` |
| 1 | `tendsto_point_of` | `tendstoGtMatrix_2` | `MixedLip`, `RightLip` (`subLeDist_5`), `AtZero` (`valueEqZero_801`) |
| 1 | `closed_of` | `matrixLeOfTendstoOfTendsto` | + `DegLSC` (`matrixLeLiminf`) |
| 2 | `tendstoGtValuationBound_of` | `tendstoGtValuationBound` | `FiniteLevel` (`labGt_2`), `Rounding` (`tendstoGtLab`), `MixedLip`, completeness (`L2Filtration.completeSpace`) |
| 2 | `submoduleIdentity_2_of` | `submoduleIdentity_2` | the convergence, `submonoidEndEq`, ev 1-Lipschitz (`distBound_21`) — **no fibre convergence `tendstoAtTop_5`** |
| 2 | `submoduleInProof_52_of` | `submoduleInProof_52` | `FiniteLevel`, `Rounding`, `MixedLip`, `RightLip`, `AtZero`, `DegLSC`, the convergence |
| 2 | `lipschitz_of`, `continuous_of`, `fibre_lipschitz_of` | `continuousOnePoint_3`, `continuousOnePoint_2`, `distBound_8` | `MixedLip`, the degree condition, the fibre identity |
| 3 | `mixedLip_of` | `submonoidEnd.subLeDist_7` | `RightLip`, `DensePairs` (`isAdmissibleEqRange`), `FiniteMixedLip` (`OfLeAddMulLipschitzWithTheory.subLeDist_14`) |
| 3 | `qpos_of`, `updown_of` (Mathlib only) | `Frobenius.starPos`, `Frobenius.sIdentity_5` | — |
| 3 | `starPosSpec_of` | `starPosSpec` (+ `imageEqMul`, `mulIdentity_38`) | `FrobScaling` (`matrixIdentity_709`), `Homog` (`mulIdentity_37`, `matrixIdentity_64`, `RadialMetricAction.matrixIdentity_4`) |
| 3 | `labGt_2_of` | `labGt_2` | descent (= `starPosSpec_of`), identification p^f·V^f h_f = Sat_0 (release `have` inside `labGt_2`), finite-level HN at level 0 (`Data.eRealSubmonoidEnd`) |

**Vocabulary floor.** The statement of `stab_of` alone reaches 828 release theorems through its vocabulary: the
*definition* of the parabolic weight `submonoidEnd.isIntegralToSubring` is `(genLeMul s z).choose`, so the existence
theorem of its Lipschitz extension (`BiSupAddNonemptyIoiTheory.existsSubmonoidEndGenCondition`) and the lattice
`submonoidEnd_2` are inside the vocabulary; `tendstoGtValuationBound`'s statement reaches 938 (adding the Frobenius data
and saturated filtrations). Leaves below are therefore also measured *outside the statement's vocabulary* (§4).

## 4. Leaves with release leaves plugged in (`audit-output.txt`; closures w/o projections)

**Sizes of the composed versions.**

| statement | release | layer 2 plugged (`*_imported`) | layers 2–4 plugged (`*_imported_deeper`) |
|---|---|---|---|
| `tendstoGtValuationBound` | 1,483 (vocabulary 651, beyond 832) | 1,480 | 1,470 (beyond vocabulary 819) |
| `submoduleIdentity_2` | 1,537 | **1,481** (−56: no `tendstoAtTop_5`) | 1,471 |
| `submoduleInProof_52` | 1,498 | 1,488 | 1,478 |
| union of the three | 1,552 | 1,489 | 1,479 |
| union with `existsSubmonoidEndSub` (round 4's core) | 1,759 | 1,696 | **1,686** |
| fibre Lipschitz (`distBound_8`) | 1,083 | 1,489 (ours goes through the global theory: cheaper only when the core is present anyway) | — |

**Leaves of `tendstoGtValuationBound_imported_deeper` (1,470; 2 outside all leaves: `injectiveInProof_27`, `matrixIff_5`).**
"out V" = outside the 651 theorems that the *release statement's* vocabulary already reaches; "out other half" =
outside `existsSubmonoidEndSub` ∪ `Data.onePointInfty` ∪ `Data.rangeIdentity_12` ∪ `Data.sumIdentity_3`.

| leaf (what it is) | closure | own (outside other leaves) | out V | out other half |
|---|---|---|---|---|
| `OfLeAddMulInfiniteTheory.tendstoBound_9` (every finite-degree ξ is a limit of finite-level c_f with T bounded below; approximation in degree) | 1,177 | 24 | 624 | 381 |
| `OfLeAddMulInfiniteTheory.matrixBound_183` (finite-level HN inequality T_f(c) ≤ ⟨c_f, Sat_0⟩, ← `Data.finrankPos`) | 1,188 | 2 | 539 | 316 |
| `OfLeAddMulInfiniteTheory.powBoundInProof_308` (section count |Sat|² ≤ T(Sat)) | 1,207 | 6 | 558 | 332 |
| `submonoidEnd.subLeDist_5` (parabolic weight |z|-Lipschitz in ξ) | 1,153 | 0 | 600 | 358 |
| `OfLeAddMulLipschitzWithTheory.subLeDist_14` (finite-level mixed Lipschitz, ← `SaturatedFiltration.subLeDist_7`) | 958 | 0 | 406 | 198 |
| `submonoidEnd.isAdmissibleEqRange` (density of finite-level elements, ← `distBound_134`) | 886 | 0 | 336 | 148 |
| `matrixIdentity_709` (Frobenius scaling: V^f keeps ⟨,⟩, deg × p^f) | 869 | 18 | 328 | 132 |
| `submonoidEnd.mulIdentity_37`, `matrixIdentity_64`, `RadialMetricAction.matrixIdentity_4` (homogeneity) | 850 / 487 / 30 | 4 / 2 / 0 | 306 / 15 / 28 | — |
| identification pieces (`valuationBoundIdentity_25`, `submonoidEndEq`, `submonoidEndStepEq`, `matrixMatrixIdentityEq`, `labEqZIdentity`) | 249–666 | ≤ 5 | ≤ 18 | — |
| `tendstoGtLab` (rounding) | 279 | 5 | 32 | — |
| `L2Filtration.completeSpace` | 143 | 0 | 20 | — |
| `SaturatedFiltration.matrixENNRealLe` (finite degree of Sat) | 348 | 0 | — | — |
| for `submoduleInProof_52` also: `matrixLeLiminf` (degree l.s.c.) | 854 | 7 | 43 | 118 |

So the convergence/closedness/fibre layers are now ours down to small leaves, and **the whole Frobenius-limit half is
one shared foundation**: no leaf owns more than 28 theorems outside the others and the vocabulary. `tendstoGtValuationBound`
has **564** theorems outside the other agent's half (round 4/5's 577, now with every layer ours).

## 5. Corrections to rounds 4–5

1. Round 4 §1: "`tendstoGtValuationBound` (1,483) has 0 own: it lies inside (Align)" — the *proof* of convergence is a
   four-line contraction argument (Cauchy from 1-Lipschitz stability + completeness), now ours. Its size is the
   foundation it stands on: 651 of the 1,483 are already in its statement's vocabulary (the parabolic weight is defined
   as a `choose` of its Lipschitz-extension theorem, 828 theorems).
2. Round 4 "Cauchy sequence of rescaled Frobenius pullbacks (519 own in distGe_4)": the Cauchy property is not a
   Frobenius estimate. It is the stability d(h,h') ≤ Σ d(z_v, z'_v) of HN vectors applied to the *rounded data*
   lab_f(z) → z; the Frobenius enters only through the finite-level identification (A1) and the descent
   `starPosSpec` (deg F^{f*} = p^f deg).
3. The release proves the fibre statements twice: globally (`submoduleIdentity_2` ← global limit) and fibre-wise
   (`tendstoAtTop_5`/`distBound_8` ← `PerfectRingInfiniteTheory_2`, 1,081, 509 own). The fibre-wise theory is not
   needed for `submoduleIdentity_2` (ours drops it, −56).
4. "Subadditivity/Fekete" is not the mechanism (nothing in the closure is a Fekete argument). Neither is Langer's
   boundedness of instability: existence here is a metric fixed-point fact on the CAT(0) cone of filtrations.

## 6. What still resists (ranked; smallest sub-lemma; why)

All leaves are the **foundation of the perfected parabolic cone**: the lattice `submonoidEnd_2` of perfected subsheaves,
its degree, and the parabolic weight Φ_s, each built at finite Frobenius level and extended by density. Ranked by
size outside the other half:
1. **Finite-level HN, three pieces** (`tendstoBound_9` 381, `powBoundInProof_308` 332, `matrixBound_183` 316 outside the
   other half; each ≤ 24 own): approximation of a finite-degree ξ by c_f with control of the degree
   (`continuousGtSum` 274 own, `distLeAdd_15`), the section count of the saturation (`dataImageIdentity` 101 own,
   `Data.onePointInftyEq`), the finite-level inequality `Data.finrankPos` (21 own). Classical: HN filtration of the Hecke
   modification of the trivial bundle on P¹ = Grothendieck splitting; "T(c) ≤ ⟨c, Sat⟩" is the statement that the
   saturation maximizes the parabolic degree pairing. Shared with the other agent's saturated families.
   Next: `finrankPos_of`, `powBoundInProof_308_of` (one layer each; the release proofs are 2–6 lines).
2. **The parabolic weight's Lipschitz calculus** (`subLeDist_5` 358, `subLeDist_14` 198, `isAdmissibleEqRange` 148):
   finite-level Lipschitz bounds for saturated filtrations (`SaturatedFiltration.subLeDist_7`, private
   `subIdentity_13` 72 own, `distIdentity_122` 38 own) and density (`MonotoneOnToRealTheory.distBound_134`). Bookkeeping
   on the definition of Φ_s by extension; classical in kind (Lipschitz extension, approximation of L² filtrations).
   Next: `subLeDist_5_of` (truncation + density, the same closed-set argument as `mixedLip_of`).
3. **Frobenius scaling** `matrixIdentity_709` ← `submonoidEnd.matrixIdentity_252` (132 outside the other half): one
   Frobenius pullback preserves the lattice order (pairing), multiplies the degree by p (`valuationBoundEqMul_2`) and
   moves Φ (`valuationBoundEqMul`). Classical (deg F*E = p deg E). Next: `matrixIdentity_252_of`.
4. Degree lower semicontinuity `matrixLeLiminf` (118 outside the other half; `eRealSubmonoidEnd_2` 158 own): Fatou.
5. Not done: the scaling statement `onePointEqValuationBound_2` (release: `submoduleIdentity_2` + `powEqImage`, 19 own) —
   with `stab_of` it could be proved by uniqueness instead (p^{-e}Sat_e(y) solves the condition for p^{-e}y via
   `starPosSpec_of` + finite-level HN), avoiding the fibre theory `powEqImage` (1,101); not written.

## 7. Files
`own-abc/OwnAbc/S07R6Frob/Frob.lean` (ours: layers 0–4, named hypothesis `Prop`s, imported versions `*_imported`,
`*_imported_deep`, `*_imported_deeper`, audit and measurement commands; compiles with `lake env lean`, 0 errors, no sorry),
`Measure.lean` (release sizes; nothing ours), `audit-output.txt` (output of `Frob.lean`), `measure-output.txt`
(output of `Measure.lean`). Macros copied from `S07R5Plane/Measure2.lean` into each file (no shared /tmp file).
