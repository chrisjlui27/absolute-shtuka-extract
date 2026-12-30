# Step 7 round 9: the q-jet asymptotics under Frobenius (the content of `subLeGen`)

*Dec 30 2026. Lean: `own-abc/OwnAbc/S07R9Jet/Jet.lean` in /home/user/absolute-shtuka-extract (not committed).
Status: COMPLETE for this round. `Jet.lean` compiles (`lake env lean`, 0 errors, ~8 min with measurements), no sorry;
38 new ours-theorems (+ the round-8 chain copied, re-audited), each 0 release theorems beyond its statement's
vocabulary and 0 release theorems cited directly; axioms propext / Classical.choice / Quot.sound.
Output: `S07R9Jet/audit-output.txt`.*

## Status table (closures w/o projections; "outside" = outside the 479 object vocabulary of Φ', as in round 8)

| leaf (round 8) | before: closure / outside 479 | now: ours (`_of`) | plugged: closure / outside 479 | what it is now |
|---|---|---|---|---|
| jet stabilisation `SaturatedFamily.matrixIdentity_699` | 440 / 112 | `matrixIdentity_699_of` (258 = vocab, 0 beyond) | 410 / **82** (`jetArith_deep9`) | bookkeeping over two exact sequences of jet modules |
| `addIdentity_212` (top step) | 199 / 56 | `truncTop_of` | 197 / 54 | rank–nullity + `JetRk` + `JetTrunc` |
| `addIdentity_150` (bottom step) | 195 / 52 | `truncShift_of` | 193 / 50 | `JetShift` + injectivity of ·X |
| jet rank `SaturatedFamily.mulIdentity_17` (= `ComapEqTruncTheory.mulIdentity_17`, 186 own) | 187 / 47 | `jetRk_of` ← `chartFam_of`, `stdRk_of`, `slopeQ_of` | 181 / 41 | chart (GL₂ preserves saturation, 26) + Hilbert slope (0) + saturation `SatDiv` (4) |
| `ComapEqTruncTheory.mulIdentity_670` (standard jets) | 154 / 14 | `stdRk_of` | 152 / 12 | **classical, every input ≤ 7 outside** |
| `comapSubmoduleIdentity_45` (shift) | 162 / 21 | `stdShift_of` | 159 / 18 | `StdMulInto` (6) + rank count |
| `chartIdentity_4` / chart | 118 / 30 | `chartFam_of` | 116 / 29 | `ChartSat` = `famGtComapSubmodule_2` (26) |
| pull-jets `pullEqStep` (160 own) | 405 / 61 | `pullEqStep_of` | 394 / 50 | = `pullSum_of` + dilation (definitional) |
| `pullEqMatrix` | 458 / 101 | `pullJet_of` | 439 / **82** (`pullJet_deep9`) | integral change of variables over `pullEqStep` |
| `pullEqSum` | 237 / 58 | `pullSum_of` | 229 / 50 | `PullFam` + interleaving bookkeeping (2) |
| `pullEqFam` (157 own) | 227 / 55 | `pullFam_of` | 220 / 48 | `PullJetLe` (35; own 4) + rank count (0–1) |
| truncation `tendstoGtDist_2` | 167 / 25 | `tendstoTrunc_of`, `truncLow_of` | 225 / 24 | dominated convergence; leaf `distEqMax` (24) |
| quadrilateral `matrixLeDist_3` | 18 / 18 (generic) | `quadPair_of`, `quad4_of`, `quadT_of` (**0**, Mathlib only) | as used on the jet cones: `quad_imported` 406 / **162** → `quad_r9` 398 / 154 | leaf = CN inequality at every t on L² filtrations (`JetCN`, 154) |
| **`subLeGen`** | release 824 / 345; round 8 800 / 321 | `subLeGen_r9_of` (488 = vocab, 0 beyond) | **746 / 267** (`subLeGen_r9_deep`) | see §6 |

Intermediate composites: `subLeGen_r9` 786 / 307 (stabilisation + recursions only), `subLeGen_deep9` 763 / 284 (+ chart,
standard jets, pull-sum, truncation, quadrilateral), `subLeGen_r9_deep` 746 / 267 (+ pull-jet modules, chart family,
round-8 `JetRank` from `jetRank_of`).

## 0. Reading log
- Jet stabilisation: `SaturatedFamilies/IntegrableOnLim.lean` (`matrixIdentity_699`, private `integralIdentity_26`,
  `stepIdentity_78/72`, `stepEqMul`, `integrableEqStep_2`), `SaturatedFamilies/Trunc.lean` (`truncInProof`,
  `addIdentity_212/150/177/246`, `valueEqZero_173`).
- Jet rank / chart: `SaturatedFamilies/Chart.lean` (`ComapEqTruncTheory.mulIdentity_17` = `elimIdentity_2` (rfl) +
  `mulIdentity_670` + `chartIdentity_4`; `truncIdentity_6`, `comapSubmoduleIdentity_45`, `chartImpl`,
  `famGtComapSubmodule_2`); `PullEqFam.lean` (`SaturatedFamily.truncIdentity`, `comapSubmoduleIdentity_12`,
  `mulIdentity_17` = chart versions transported); `SatTendstoAtTopCiSup.lean` (`tendstoGtAtTop_21`).
- Pull-jets: `MonotoneLeTopLe.lean` (`pullEqStep`, `pullEqMatrix`), `PullEqSum.lean` (`pullEqSum`, private `frameIff`),
  `FinCasesEq.lean` (`ComapEqTruncTheory.pullEqFam`, `finCasesEq_2`), `Length.lean` (`pullBound`, `pullEqSum_2`, `icoEqExp`).
- Truncation: `FiniteMassSystems/LowStepFtopData.lean` (`tendstoGtDist_2`, `lowIteEqLeft`), `L2Filtrations/TendstoGeAtTop.lean`
  (`distEqMax`). Quadrilateral: `CAT0Geometry/BoxMatrixIdentityEq.lean`, `DistBound2.lean` (`distBound_4`, `distBound_190`),
  `IsClosedConvexNonempty.lean` (`geodesicPoint := (distBound_37 x y t).choose`), `LeOfSqLeSqInterLeft.lean`
  (`distBound_175`), `L2Filtrations/TopComapBoundConstData.lean` + `DistIdentity.lean` (`iccHaveI`: the CAT(0) instance).

## 1. Jet stabilisation `matrixIdentity_699` (plain math; Lean names; ours in `S07R9Jet/Jet.lean`)

Notation: 𝔟 a saturated family (graded pieces 𝔟_e ⊂ Sym^e ⊗ W), g ∈ GL₂ a chart, S_q = S_q(𝔟, g) = `𝔟.supportMemIdeal g q`
⊂ W^q the module of q-jets of 𝔟 at the point of P¹ fixed by the chart g (first q Taylor coefficients of the sections in the coordinates g),
r = rk 𝔟. For constraints X : ℕ → Sub(W), T_q(X) = `𝔟.truncInProof g q X` = rk(S_q ∩ Π_{i<q} X_i).
For a filtration z, st_q(z, a) = T_q(i ↦ z_{a−i}) (`stepInProof_5`), and the jet pairing
m_q(z) = ⟨Z_q z − Z_q 0, 1_{S_q}⟩ = ∫ (st_q(z,a) − st_q(0,a)) da (`matrixInProof_209`, `integrableEqStep_2`).

1.1 **Top step** [`addIdentity_212`; ours `truncTop_of`]: if X_q = W then T_{q+1}(X) = T_q(X) + r. Proof: rank–nullity
    for the truncation τ: W^{q+1} → W^q on S_{q+1} ∩ Π X [`TruncNullity`], Π_{i≤q} X_i = τ⁻¹(Π_{i<q} X_i) [`TruncPi`],
    projection formula (A ∩ τ⁻¹B)τ = Aτ ∩ B [`ProjFormula`], τ(S_{q+1}) = S_q [`JetTrunc`]; the kernel has rank
    rk S_{q+1} − rk S_q = (q+1)r − qr = r [`JetRk`] and lies in τ⁻¹(anything) [`ComapMono`].
1.2 **Bottom step** [`addIdentity_150`; ours `truncShift_of`]: if X_0 = 0 then T_{q+1}(X) = T_q(X_{·+1}). Proof: jets
    with zero constant term are X·(jets of order q) [`JetShift`: S_{q+1} ∩ X·W^q = X·S_q], ·X is injective [`MulRank`],
    projection formula, Π_{i≤q} X_i = X·Π_{i<q} X_{i+1} when X_0 = 0 [`ShiftPi`].
1.3 **Iterates** [`addIdentity_177`, `addIdentity_246`; ours `truncTopN_of`, `truncShiftN_of`]: induction.
1.4 **Step ranges** [`stepIdentity_78`, `stepIdentity_72`, `stepEqMul`; ours `stepHigh_of`, `stepLow_of`, `stepZero_of`;
    zero filtration steps `zero_top_of`, `zero_bot_of`, `zero_low_of` are definitional]: for z with steps in [−R, R]:
    for a ≤ q − R all extra orders are unconstrained, st_{q+n}(z,a) = st_q(z,a) + n r; for a > R the order-0 constraint
    vanishes, st_{q+1}(z,a) = st_q(z,a−1); the zero datum on (R−1, R] at order 2R counts R·r.
1.5 **Stabilisation** [`matrixIdentity_699`; ours `matrixIdentity_699_of`, `jetArith_of`]: m_{q+1} − m_q =
    ∫_{R−1}^{R}(st_{2R}(z,a) − R r) for q ≥ 2R: split ℝ at R; below, the top step; above, a unit shift; inserting one unit
    interval [`integral_shift_of`, release private `integralIdentity_26`, Mathlib only] leaves exactly the window (R−1, R].
1.6 Step integral [`integrableEqStep_2`, `integrableGtStep_11`; ours `jetIntForm_of`, `jetIntegrable_of`] from
    ⟨1_S, x⟩ = ∫ (rk(S ∩ x_a) − [a ≤ 0] rk S) da [`PairStep` = `L2Filtration.stepIdentity_3`] and its integrability at the
    diagonal jet [`JetStepInt` = `L2Filtration.integrableGtStep` at `subInProof_25 z q`]. (Both 30 outside; Fubini on the
    joint rank measure, `integrableEqStep`/`integrableGtStep_2` — L² foundations, shared with rounds 6–7.)

Classical reading. 1.1–1.2 are the two exact sequences of jets of a vector bundle E at a point:
0 → m^q E/m^{q+1}E → J_{q+1}E → J_q E → 0 (the graded piece has rank r) and X·: J_q E ≅ m·J_{q+1}E. 1.5 says the
constrained jet count of a filtration with bounded steps is eventually linear in q (exactly linear from 2R on). This is
**not** Castelnuovo–Mumford regularity (round 8's guess): the global input sits in the jet rank (§2), not here.
Measured: stabilisation alone 112 → 101 outside (`jetArith_stab`); with the recursions ours 92 (`jetArith_r9`); with the
chart and standard jets ours **82** (`jetArith_deep9`).

## 2. The jet rank `mulIdentity_17` and the jet modules (chart + standard jets)

2.1 **Chart** [`ComapEqTruncTheory.chartImpl`, `elimIdentity_2`, `chartIdentity_4`; ours `chartFam_of`, then `jetRk_of`,
    `jetTrunc_of`, `jetShift_of`]: S_q(𝔟, g) is by definition the standard jet module J_q(𝔠) = ⨆_e τ_q(𝔠_e) of the
    translated family 𝔠_e = (Sym^e g)⁻¹-preimage of 𝔟_e (`evalEqZero_34`), and 𝔠 has the same Hilbert function, hence the
    same rank. Leaves: `ChartSat` (GL₂ preserves saturation, `famGtComapSubmodule_2` ← `IsSaturated.algebraMapInProof_7`,
    26 outside), `ChartRkPieces` (Sym^e g invertible: `matrixNeZero_2` etc.). Classical: GL₂(K) acts on P¹ and on
    binary forms; a saturated sub-family is a sub-bundle, and pulling back by an automorphism keeps it a sub-bundle.
2.2 **Standard jets have rank q·r** [`mulIdentity_670`; ours `stdRk_of`, `slopeQ_of`]: the q-truncation of the degree-(e+q)
    piece has rank h(e+q) − h(e) (h = Hilbert function), because its kernel is X^q·𝔠_e [`KerSplit`: exactness of
    0 → W^e —X^q→ W^{e+q} —τ_q→ W^q → 0; `SatDiv`: saturation, X^q f ∈ 𝔠 ⇒ f ∈ 𝔠, `polynomialMvPolynomial_16`]; the jets are
    the increasing union of these truncations [`StdMono`, `SupVal`]; and h(e+q) − h(e) → q·r [`slopeQ_of` from the slope
    `HilbSlope` = `tendstoGtAtTop_21`, 0 outside: the slope is the *definition* of rk]. Classical: for a sub-bundle F of
    O^n on P¹ (saturated graded module), the fibre of F at 0 has rank r, and J_q F ≅ F ⊗ O/m^q is free of rank qr; the
    proof here is the "Hilbert function in high degree" form of that, with saturation replacing local freeness.
    Every input is ≤ 7 outside the vocabulary: `stdRk_r9` 12 outside.
2.3 **Shift** [`comapSubmoduleIdentity_45`; ours `stdShift_of`]: X^i·J_q ⊂ J_{q+i} [`StdMulInto` = `powBoundInProof_388`:
    sections form a K[x]-module], and the X^i-divisible part of J_{q+i} has rank (q+i)r − ir = qr (kernel of truncation onto
    J_i, [`KerSplit`, `StdTrunc`]), so equality [`EqOfLeRank`]. `StdTrunc` (`truncIdentity_6`, 5 outside) is map/⨆
    bookkeeping (τ_q ∘ τ_{q'} = τ_q).

## 3. Pull-jets `pullEqStep` / `pullEqMatrix` / `pullEqSum` / `pullEqFam`

3.1 **Pull-jet modules** [`ComapEqTruncTheory.pullEqFam`; ours `pullFam_of`, `toZeroUp_of` (Mathlib only)]:
    S_n(F*𝔟, s) = Pull_p(S(𝔟, F s))_n, where Pull_p of a graded family takes, for each residue r mod p, the sub-jet of
    the coordinates ≡ r (orders ⌈(n−r)/p⌉). Proof: inclusion [`PullJetLe`: the order-n jet of f(x^p, y^p) only involves
    coefficients of f in residue classes, 35 outside, **own 4**: the rest is the GL₂ coordinate-change block shared with
    `ChartSat`], and ranks n·r = Σ_r ⌈(n−r)/p⌉·r [`PullLen` 0, `LenSum` 1, `PullRank` 0, `JetRk`], equality by
    [`EqOfLeRank`]. Classical: F*: the Frobenius pullback of a bundle; locally at 0, K[[x]] is free over K[[x^p]] with
    basis 1, x, …, x^{p−1}, so J_{pm}(F*E) ≅ ⊕_{r<p} x^r·J_m(E)^{(p)}.
3.2 **Interleaving** [`pullEqSum`; ours `pullSum_of`]: the constrained count splits over residues [`PullSplit`, the index
    bijection Fin(pm) ≃ Fin m × Fin p; 2 outside].
3.3 **Steps** [`pullEqStep`; ours `pullEqStep_of`, `smul_step_of` (definitional)]: st_{pm}(F*𝔟, p·z, a) =
    Σ_r st_m(𝔟, z, (a − r)/p).
3.4 **Pairing** [`pullEqMatrix`; ours `pullJet_of`]: integrate 3.3 — p translates, each dilated by p — so
    m_{pm}(F*𝔟, p z) = p²·m_m(𝔟, z). With round 8's `pullWeight_of_jets` this is Φ_{F*𝔟}(s, p z) = p Φ_𝔟(F s, z).

## 4. Truncation convergence `tendstoGtDist_2`

Ours [`tendstoTrunc_of`, `truncLow_of` (definitional), `truncData_of`]: d(x, trunc_n x)² = ∫ (|a| − n)₊² dμ_x
[`DistMax` = `distEqMax`, 24 outside: the functional calculus of L² filtrations, `distEqIntegral_5`] → 0 by dominated
convergence (dominated by a², integrable because μ_x has a second moment [`SqInt` = `memLpInProof`, 0 outside]).

## 5. The quadrilateral `matrixLeDist_3` — and a correction

Ours, Mathlib only [`quadT_of`, `quad4_of`, `quadPair_of`]: from the CN inequality at every t ∈ [0,1]
(`CNt`: ∃ p, d(z,p)² ≤ (1−t)d(z,x)² + t d(z,y)² − t(1−t)d(x,y)²), apply it to (x', y) at z = x and z = y', add, use the
triangle inequality, and optimise t = d(x,x')/(d(x,x') + d(y,y')) (Reshetnyak / Berg–Nikolaev quadruple inequality);
⟨·,·⟩ is the polarisation of the radius. **Correction to round 8**: `matrixLeDist_3` is generic (18), but `Quad` is used
on the jet cones L2Filtration(M.Sub (Fin q)), and there it costs the CAT(0) instance of the L² filtrations:
`quad_imported` is **162 outside** (not 18). With ours, the leaf is `JetCN` (154 outside, own 139 outside all other
leaves) = `IsCompleteCAT0.distBound_37` at `L2Filtration.instIsCompleteCAT0` = `iccHaveI`: completeness
(`L2Filtration.completeSpace`), density of finite-range filtrations (`dense_finiteRange`), the midpoint bound via
convolution (`measureIntegrableBound`, `addIdentity_579`) and the dyadic construction of t-points from midpoints
(`distBound_175`, 9). **This is the single largest block left in `subLeGen`, and it is not jet asymptotics: it is the
L² (Hilbert-cone) geometry of filtrations.** Note the quadrilateral needs only CN at all t, not completeness; for
L² filtrations the natural route is CN at t directly for the box combination (1−t)x ⊞ t y (same measure inequality as
the midpoint), which would bypass `completeSpace`/`dense_finiteRange`/`distBound_175`.

## 6. Where it stops (ranked; leaves of `subLeGen_r9_deep`, own part outside the 479 vocabulary and the other leaves)

`subLeGen_r9_deep` 746 (479 vocabulary + **267** beyond; round 8: 800 / 321; release 824 / 345). Leaves outside the
vocabulary (closure-outside / own):
1. **CAT(0) geometry of the L² jet cones** `JetCN` 154 / 139 (§5). Not jet asymptotics; L² foundations
   (`iccHaveI` 144 outside; under it, outside the vocabulary: `measureIntegrableBound` 79 (midpoint bound via convolution), `dense_finiteRange` 23, `completeSpace` 20, `distBound_175` 9 (t-points from midpoints)).
   Smallest next sub-lemma: CN at t for (1−t)x ⊞ t y directly (generalise `measureIntegrableBound` from 1/2 to t).
2. **GL₂ coordinate change on binary forms** `ChartSat` 26 + `PullJetLe` 35, sharing a block: outside everything else
   chart 11, pull-inclusion 15 (`comapSubmoduleEqMatrix` 19 outside: comap by Sym^e g = map by Sym^e g⁻¹;
   `IsSaturated.algebraMapInProof_7`: GL₂ preserves saturation; `matrixNeZero_2` 13: det Sym^e g ≠ 0). Classical
   (functoriality of Sym^e); bookkeeping-heavy.
3. **L² step-integral calculus** `PairStep`/`JetStepInt` 30 each, own 2 each (Fubini on the joint rank measure,
   `matrixIdentityEq` 11 own; shared with the rest of the L² cone).
4. **Functional calculus of filtrations** `DistMax` 24 / 14 (`distEqIntegral_5`).
5. Round-8 leaves untouched here: `Scale` (`distIdentity_40`) 13 / 8, `OneStepPair` (`matrixIdentity_29`) 15 / 0.
6. Everything else ≤ 7 outside, own ≤ 4: `SatDiv` 4 (saturation), `StdMulInto` 6, `KerSplit` 7, `StdTrunc` 5,
   `StdMono` 3, `TruncPi` 3, `MulRank` 3, `ShiftPi` 1, `LenSum` 1, `PullSplit` 2, `JetMono` 1; 0: `HilbSlope`,
   `SupVal`, `PullLen`, `PullRank`, `TruncNullity`, `ProjFormula`, `ComapMono`, `RankZero`, `EqOfLeRank`, `MapLeIff`,
   `SqInt`, `PullFin`, `PullFib`.

**So the q-jet asymptotics are understood and ours down to classical, small inputs** (jet exact sequences, Hilbert slope,
saturation = divisibility by X, Frobenius = K[[x]] free over K[[x^p]], index bookkeeping); the jet-specific residue
outside the vocabulary is ≲ 30 (items 2 and 6). What remains of `subLeGen`'s 267 is mostly the L² cone geometry
(items 1, 3, 4: ~200 with overlaps) that rounds 6–8 also sit on.

## 7. Corrections to round 8

* "Quadrilateral `matrixLeDist_3` 18" undercounted: as used (on L2Filtration(M.Sub (Fin q))) it is 162 outside the
  vocabulary, via the CAT(0) instance `iccHaveI`. Its own proof is Mathlib-only given CN at every t.
* Jet stabilisation is not Castelnuovo–Mumford regularity: it is two exact sequences of jet modules plus integral
  bookkeeping; the global (Hilbert-function) input is in the jet rank, and there it is just the slope h(e+1) − h(e) → r
  (in-vocabulary, since rk is defined by it) plus saturation.
* `pullEqStep`'s 160 own is mostly `pullEqFam` (157 own): the pull-jet module identity, which is an inclusion (4 own,
  plus the shared GL₂ block) plus a rank count.

## 8. Files

`own-abc/OwnAbc/S07R9Jet/Jet.lean` (macros copied from `S07R8Phi/Phi.lean` as `#r9_*`; Φ' definition and the round-8
`subLeGen` chain copied; Parts 1–4; `subLeGen_r9_of`; release leaves plugged in; audit; sizes) and `audit-output.txt`.
Scratch in /tmp/r9-jet/. Not committed.
