# Step 7, round 20: window pigeonholes, `locCastNonneg`/`levelLevelCondition`, and the lift family (T3–T5)

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R20Pigeon/`. Written incrementally.*

## Log

- Start. Read BRIEF (round 20), STEP7.md rounds 2, 3, 18, 19; round-18 bundle memo; round-2 lifts memo; tools of
  `S07R18Bundle/Bundle.lean` (projection-aware closure `#b18`) and `S07R19Part/Part.lean` (`#r19_deps`), copied as
  `#r20`, `#r20_p`, `#r20_deps`, `#r20_direct2`.
- Release sources located: `stepCondition_23` (`LocalDegreesAtPrimes/PrimeWeightedDegrees/StepCondition.lean`),
  `stepIdentityDeg` (`LocalDegreesAtPrimes/LipschitzStepBounds/StepIdentityDeg.lean`), `locCastNonneg`,
  `distLeLogFinrank`, `levelLevelCondition` (`GaussianGeometryEstimates/LevelPackages/ValuationIdentity.lean`),
  T3 `LiftingModel.liftEqLab` (`Framework/PrimePowerFiltrations/GoodRuleTowers/LiftEqLab2.lean`), T4
  `LiftingModel.distLePow_6` and T5 `LiftingModel.Lift.algebIdentity` (`…/GoodRuleTowers/AlgebIdentity.lean`).
- Sizes re-measured: `stepCondition_23` closure 1,757 / beyond vocabulary 1,043; `stepIdentityDeg` 1,230 / 685
  (round 18 reproduced).
- Release-state constituents (`#r20_deps`, no substitutions): `stepIdentityDeg` 1,230 = layer cake
  `stepIdentity_5` 893 (309 of its own) + `degEqZero`/`degEqZero_2` 710 (4 own each; shared with the layer cake) +
  small window/L² facts. `locCastNonneg` 2,762, `levelLevelCondition` 2,643, `distLeLogFinrank` 2,761 in the release
  state: all carried by `LevelCondition.distLevel` 2,455 and the frame lemma `levelInProof_3` 2,445 (bundle
  destructuring; round 3's drop-ins bring these to 220/186, hence round 18's 606/560).
- Lean (a): `Window.stepCondition23_of` (SC23Facts: per-prime window bound + `rangeBound_34`),
  `Window.factorizationBound_of` (FBFacts: `relLeAdd_3` + six small facts), `Window.cutIntegral_of`,
  `Window.cutConst_of`, `Window.stepIdentityDeg_of` (SIDFacts ⊇ CutFacts). Compile.
- Lean (b): `Place.ValuationCondition_4.locCastNonneg_of`, `distLeLogFinrank_of`, `levelLevelCondition_of`
  (PlaceFacts, LevelFacts, KFacts), with `placeScale_of`, `placeRename_of`, `twoLeQ59_of`. Compile.

## (a) The window pigeonholes: plain math

Notation as round 18: a k-tuple step datum `E` (binary-form data; filtrations `E(p)` at points `p ∈ P¹(ℚ)`,
section spaces `E.sections e`, integer steps in `[−R, R]`, `R = E.sumR`, height `H = E.H`); `D(y) = −∫ deg(y_t) dt`
(Arakelov degree of a filtration); `degLog_{q,n}(T) = deg T + log q · grpOverPrimes_q(T, n)`;
`λ_{q,n}(y) = D(y) − log q · b_q(y, n)` (`logInProof_34`).

### Field 1 `stepCondition_23` (`StepCondition_10`)

Statement: for `k ≥ 2`, `s ≠ 0`, `u ∣ s`, `E` defined at `(0,1)` and `(s,1)`, and a window length `L > 0`: some
`a ∈ (a₀, a₀+L]` has `L · logFact_u,G(E(0,1)_a, E(s,1)_{a−Gk}) ≤ Σ_v D(z_v) − D(E(0,1)) + 186 R² log(2HR)`, where
`logFact_u,G(U, U') = Σ_{ℓ ∣ u} log ℓ · rel_ℓ(U, scale_{G·v_ℓ(u)} U')` (`logFactorization_2`: how far the step of `E` at 0
fails to contain the step at `s` shifted by `G·v_ℓ(u)` at each prime of `u`).

1. **Local step bound** (`relLeAdd_3`, input; via `addLeEvalDistinct`): for each prime ℓ and `j < 2R`,
   `rel_ℓ(E(0,1)_{R−j}, scale_{G v_ℓ(u)} E(s,1)_{R−j−Gk}) ≤ localImageDefect_ℓ(ev₀, sections_{j+1})`. Content: the
   (j+1)-st section space lies in the image of the product of the steps at `(s,1)` under `Sym^{j+1}[[1,−s],[0,1]]`
   (the Taylor shift x ↦ x − s), and at ℓ the shift costs `i · v_ℓ(s) ≥ i · v_ℓ(u)` on the i-th coordinate.
2. **Per-prime window bound** (`Window.factorizationBound_of`, release private `factorizationBound_2`): for any finite
   window `W`, `Σ_{a ∈ W} rel_ℓ(a) ≤ rangeInProof_2(E, ℓ) := Σ_{e < 2R} localImageDefect_ℓ(e+1)`. The summand vanishes
   off `(−R, R]` (steps are ⊤ below −R and ⊥ above R, `rel_eq_zero_of_le`), and on `(−R, R]` each `a = R − j` is
   bounded by step 1. Pure bookkeeping once 1 is given.
3. **Global bound** (`rangeBound_34`, input): `Σ_ℓ log ℓ · rangeInProof_2(E, ℓ) ≤ Σ_v D(z_v) − D(E(0,1)) + 186 R² log(2HR)`.
   Content: the local image defects at all primes sum to at most the global (Arakelov) image defect of the evaluation
   map on the section spaces (`summableGtLog`), which telescopes over `e` into `deg sections₀ − deg sections_{2R}` plus
   the step degrees of `E(0,1)` (`= −D(E(0,1))`), the last section degree bounded by `logLeDeg` (a Siegel-lemma-type
   bound by `Σ_v D(z_v)`) and binomial entropies `4·lamBinEntropy(4R)` (≈ log of binomial coefficients, `≤ 186 R² log(2HR)`
   after `logBound_9`).
4. **Pigeonhole** (`Window.stepCondition23_of`): `Σ_{a ∈ (a₀, a₀+L]} logFact(a) = Σ_{ℓ ∣ u} log ℓ · Σ_a rel_ℓ(a)`
   `≤ Σ_ℓ log ℓ · rangeInProof_2(E,ℓ) ≤ B` (2, 3), so some `a` has `L · logFact(a) ≤ B` (`Finset.exists_le_of_sum_le`).

Classical source: the pigeonhole is the averaging step of Thue–Siegel–Roth/Dyson-type arguments (an average over a
window is ≤ the total budget / length). The content is step 3 = product formula + Siegel-lemma degree bound for the
section spaces (Bombieri–Gubler, *Heights*, §2.9 and Ch. 6 Siegel's lemma; Bost's slope inequality is the Arakelov
form), and step 1 = Taylor shift `x ↦ x − s` acting on binary forms with ℓ-adic valuation `v_ℓ(s)` (Mahler/Dyson index
estimates). Nothing new in kind.

### Field 6 `stepIdentityDeg` (`PrimesIntegralIdentityCondition_8`)

Let `z = cut(a, L, y)` (`sumMemSubmodule_2`): `z_t = y_t` for `t ≤ a`, `z_t = y_{t+L}` for `t > a` (the window
`(a, a+L]` cut out and the rest slid down). Statement: z is finitely step generated, has integer steps within `R+L`,
`D z ≤ D y`, `radius z ≤ radius y`, cutting commutes with reduction at every `P`, and some `c ∈ (a, a+L]` has
`λ_{q,n}(z) − λ_{q,n}(y) ≤ L · degLog_{q,n}(y_c)`.

1. **Cut integral identity** (`Window.cutIntegral_of`, release private `stepIdentity_58`): for any `χ` with
   `χ(⊥) = χ(⊤) = 0` and integer steps within `R`: `∫ χ(y_t) dt = ∫ χ(z_t) dt + Σ_{i ∈ (a, a+L]} χ(y_i)`. Proof: both
   integrals are Ioc sums over `(−M, M]` (`stepEqIoc`, `M = R + L + |a|`), split at `a` and `a+L`, shift by `L`. Ours
   modulo the definitional facts (`stepIdentity_10`, `supportMonomial_10`, `stepEqIoc`).
2. `D z ≤ D y`: apply 1 to `χ = deg`; `deg ≤ 0` on step generated lattices (`d.nonpos`, a field).
3. `radius z ≤ radius y`: `radius y = dist(y, const(m_y))` (Pythagoras `distEqPow_3`), `cut(const c)` is a constant
   (`Window.cutConst_of`), cutting is 1-Lipschitz (`distBound_62`) and `radius ≤ dist(·, any constant)` (`distBound_72`).
4. Reduction commutes with cutting (definitional, `resEqRed`).
5. **Pigeonhole** (`Window.stepIdentityDeg_of`): apply 1 to `χ = deg` and to `χ = grpOverPrimes_q(·, n)`, convert `b_q`
   by the **layer cake** `b_q(y, n) = ∫ grpOverPrimes_q(y_t, n) dt` (`stepIdentity_5`), and bound the window sum
   `λ(z) − λ(y) = Σ_{i ∈ (a,a+L]} degLog(y_i) ≤ L · max = L · degLog(y_c)`.

Classical source: 1–4 are elementary (step functions, L² distance to constants); 5's pigeonhole is trivial; the
content is the layer cake `stepIdentity_5` — the same identity round 18 found as the largest piece (371 there) of the
local box lemma: a Busemann function of a filtration is the integral over its steps of the local (twisted) degree
(cf. the slope/HN integral formula of a filtration, Grayson/Stuhler; for Arakelov filtrations Bost–Chen).

**Flag.** Both "window pigeonholes" are trivial pigeonholes. Field 1's weight is the per-prime Taylor-shift bound and
the Siegel-type global degree bound; field 6's weight is the layer cake shared with the box lemma.

### (a) Lean and sizes

All layers: `#r20_direct2` 0 release theorems cited; `#r20_p` 0 beyond statement vocabulary.

| layer | Facts (fields) | `_of` closure / beyond | drop-in (release leaves plugged) | release |
|---|---|---|---|---|
| `Window.stepCondition23_of` (field 1) | `SC23Facts` (per-prime bound, `rangeBound_34`) | 421 / **0** | `Plug.stepCondition23'` 1,756 / 1,042 | 1,757 / 1,043 |
| `Window.factorizationBound_of` (private `factorizationBound_2`) | `FBFacts` (7: `relLeAdd_3` + 6 small) | 501 / **0** | `Plug.factorizationBound'` | — |
| `Window.rangeBound34_of` + `stepDefect_of` (private `logLeDeg_2`) | `RBFacts` (16) | 0 cited (strict, run PR3) | `Plug.rangeBound34'` | 1,659 |
| `Window.stepIdentityDeg_of` (field 6) + `cutIntegral_of`, `cutConst_of` | `SIDFacts` ⊇ `CutFacts` (15 + 5) | 310 / **0** | `Plug.stepIdentityDeg'` 1,229 / 684 | 1,230 / 685 |

Where the weight of field 1 sits (`#r20_deps`, release state): `rangeBound_34` 1,659 (1,072 of its own), `relLeAdd_3`
671 (97 own; `addLeEvalDistinct` 599, 172 own). Inside `rangeBound_34`: the Siegel-type bound
`RedDisjointEmptyLeftTheory.logLeDeg` 1,440 (103 own), the degree-shift bound `degBoundInProof_5` 1,227, `D` as an Ioc sum
`ArakelovDegree.iocIdentity_2` 1,197, the `ev₀` defect bound `integralIdentityLeAdd` 854, `trivEqDeg`/`trivIdentity` 769
(all overlapping: the Arakelov-degree calculus of step lattices). Field 6: layer cake `stepIdentity_5` 893 (309 own),
`degEqZero(_2)` 710, the rest ≤ 222.

Consumers (bundle-aware closure, `#r20 … block bundle sumCongrMatrixBound watch …`, run PR3):

| consumer | reads | release | with `stepCondition23'` / `stepIdentityDeg'` |
|---|---|---|---|
| `NumFactorialBoundRootAckLevelData.levelInProof_10` | field 1 only | 3,135 / 2,171 | 3,133 / 2,169 |
| `DepPrimesMatrixDepData.bLeLogFinrank` | field 6 only | 3,045 / 2,083 | 3,044 / 2,082 |

The projection-aware closure confirms that each consumer reads exactly one field, so the bundle never enters in full.
With the drop-ins the consumers fall by only 1–2. The layers name the leaves without discharging them, and the
consumers stay large because of other constituents: `leRflHyPrimes` 1,611, `dsimpZMod_3` 1,056 and
`LevelCondition.levelInProof` 2,040, which are outside this brief.

## (b) `locCastNonneg`, `distLeLogFinrank`, `levelLevelCondition`: plain math

Setting: the K-package (`h : K.AddBoundPowBoundLevelLamLevelData`), a dependency datum `R` with reference filtrations
`y₀` (and `yp`), a prime `q` in the level's ideal with exponent `m` (`hg : ValuationCondition_4 R q m`: `m log q` within
`[levelInProof_2 − J/Q⁶⁰, levelInProof_2 − realInProof_15]`, plus the elementary-move condition `hg.step`). The **place
point** is `Λ = (m·y₀)_q := isUnitIffEval_q(m • y₀)` (`iffLinearIndependentSubmodule`), the image of the scaled reference
filtration in the Bruhat–Tits-type space at `q`.

1. **Place geometry** (inputs; `ScaleFacts`, `placeRename_of`): the place map `y ↦ (y)_q` is 1-Lipschitz on centred
   filtrations (`integralIdentityIdentity`), scaling commutes with centring and multiplies distances by `m`, and centring is
   1-Lipschitz in rank 1; hence `dist((m y)_q, (m y')_q) ≤ m·dist(y, y')` (`placeScale_of`, release private `distBound_95`).
   Renamings commute with the place map (`placeEq`), so `dist(g·(m y)_q, (m y)_q) ≤ m·dist(g y, y)` (`placeRename_of`,
   private `distBound_99`). `dist((y)_q, o) = radius(y)` (`distIdentity_5`).
2. **Level-condition core** (`CoreFacts`): the frame lemma `levelInProof_3` (the residue law at the frame is
   equidistributed, after renaming) and the distance estimate `LevelCondition.distLevel` (two filtrations satisfying level
   conditions with weights `a, b` have `|dist y y' − ext(a,b)| ≤ e + e' + 1`, `|radius y − ext(a,0)| ≤ e`, …).
3. `levelLevelCondition_of`: `log q · dist(Λ, o) = m log q · radius(y₀) ≤ levelInProof_2 · (ext(a,0) + logFinrank₆₀)`
   `≤ Q⁸ λ J` (1, 2's third component, `hg.hi`, K-arithmetic `levelLeLevelLam_2`).
4. `distLeLogFinrank_of`: for a renaming `g` that is "off" on the inl-part (`hoff`), the renamed level condition
   (`smul`, `valEMembership`) and 2 give `dist(g y₀, y₀) ≤ 3 logFinrank₆₀`, then 1 gives `dist(gΛ, Λ) ≤ 3m·logFinrank₆₀`.
5. `locCastNonneg_of`: the composite column move `univInProof(q^m)` (≤ Q¹⁵ elementary moves `v_{i+1} += q^m v_i`) moves Λ
   with probability ≤ π/4 and distance ≤ `m·2Q²λ`: `hg.step` gives each elementary move at the base point `(m·yp)_q`;
   `univDep_3` composes them (factor Q¹⁵); the base point is moved from `(m·yp)_q` to Λ (`isTranscendenceBasisInProof`:
   δ ↦ δ + 2 dist) with `dist ≤ m·dist(yp, y₀) ≤ m(7/10 Q²λ + 2 logFinrank₆₀ + 1)` (1, 2's first component,
   `levelLeLevelLam_4`), then K-arithmetic.

Classical shape: (1) is the contraction property of the retraction/projection to a place (Bruhat–Tits building of
`GL_n(ℚ_q)`, the CAT(0) nearest-point map); (2) is round 3's level-condition calculus (pigeonhole over the window primes +
equidistribution); (3)–(5) are bookkeeping. Nothing new.

### (b) Lean and sizes

`Place.ValuationCondition_4.locCastNonneg_of` (`LocFacts` = `CoreFacts` + `ScaleFacts` + 13),
`distLeLogFinrank_of` (`DistFacts` = core + scale + 6), `levelLevelCondition_of` (`LDFacts` = core + 11): **0 cited, 0
beyond** (closures 362 / 364 / 328, all vocabulary). Facts split per lemma so that each drop-in's plug reaches only what
its proof uses (a first version with one shared structure inflated `levelLevelCondition'` by 137 — the bundle effect of
round 18/19, flag 3).

Sizes, as constituents of `fieldIdentity_11` in round 18's state (G) (`Measure` run, `#b18!`; validation: (G) reproduced
exactly, 1,103 with `locCastNonneg` 606):

| target | release in (D) | our drop-in in (D) | composition (constituents, overlapping) |
|---|---|---|---|
| `locCastNonneg` | 606 | `Plug.locCastNonneg'` 605 | place map `integralIdentityIdentity` 213 (via `distBound_95` 220), `distLevel'` 220, frame `levelInProof3'` 186, `univDep_3` 42 |
| `levelLevelCondition` | 560 | `Plug.levelLevelCondition'` 559 | `distLevel'` 220, `levelInProof3'` 186, `distIdentity_5` 139, `levelLeLevelLam_2` 17 |
| `distLeLogFinrank` | 641 | `Plug.distLeLogFinrank'` 640 | `distBound_99` 242, `distLevel'` 220, `distBound_95` 220, `levelInProof3'` 186, `submoduleConditionLocMeasure` 179, `smul'` 57, `placeEq` 53 |
| `fieldIdentity_11` (G) | 1,103 | 1,100 with the three drop-ins | `valuationIdentity5'` 1,072, `locCastNonneg'` 605, `hnPolynomialLog` 378, place map 213, `levelFieldIdentity` 197, `submoduleConditionLocMeasure` 179 |

**Correction to round 18:** `distLeLogFinrank` is 641 in (D), not 560 (560 is `levelLevelCondition`; the two were listed
together). **Where it stops:** the three are glue around exactly three leaves — round 3's `distLevel'` (220), the frame
lemma / equidistribution `levelInProof3'` (186), and the place-map geometry (`integralIdentityIdentity` 213,
`distIdentity_5` 139, `placeEq` 53). Owning the glue moves 1–3 theorems; the weight is in those leaves.

## (c) The lift family: tent lift (T3), rounding (T4), good-of-lift (T5) — plain math

Located from round 2's lifts memo §2.5–2.7: T3 `LiftingModel.liftEqLab` (`GoodRuleTowers/LiftEqLab2.lean`), T4
`LiftingModel.distLePow_6` and its helper `LiftingModel.liftGt`, T5 `LiftingModel.Lift.algebIdentity`
(`GoodRuleTowers/AlgebIdentity.lean`); consumer: the tower step `finrankEqSpan` and the tower `strictMonoEqUniv`
(`GoodRuleTower.lean`). Release state (`#r20_deps`, core = T1 `massSubgroupZMod` 6,619): T3 8,563 (2,090 outside T1),
T4 8,293 (1,821), T5 8,144 (1,671).

Setting: a good rule `G` at level `j`, a lifting model `O` over it (T1), the window `(lo, hiEnd) = (l(1−η/4), l(1+η/2))`,
`windowMass = log(hiEnd/lo)`, the measure `logMeasure p` on `[1, p)`. A **lift** `O.Lift ϱ γ q` (structure
`LiftingModel.Lift`): `q` is a level-(j+1) rule, centred equivariant, `Le q (ϱ·entropy)`, pairing with `G.up` equal to
`ϱ·j·windowMass`, embedding into the model equal to `ϱ·G' ⊞ Z.F γ`, and asymptotic to the digit filtration with weights
`liftDigitWeight(ϱ, γ)`.

**The lift calculus (the leaves).** (L1) Pairing formula `Lift.lowIdentity`:
`⟨q L, q' L⟩ = ϱϱ' j windowMass + ∫ γγ' dlogMeasure`; hence for equal `ϱ` the isometry
`dist(q L, q' L)² = ‖γ − γ'‖²_{L²}` (`distEqIntegral_2`). (L2) Mass formula `Lift.eNNRealLeMetric`:
`⟨entropy L, q L⟩ = ϱ j windowMass + ∫ γ`. (L3) Scaling `Lift.smul`, monotonicity `Lift.mono`, unit invariance
`Lift.mvPolynomialIdentity`. (L4) **Completeness** `existsLift_2`: if lifts `q_n` have weights `γ_n → γ` in `L²`, the
`q_n L` are Cauchy (by L1) and the limit is a lift with weight `γ`. (L5) **Truncation** `liftGt_2`: projecting a lift
to the radius-`c` cone (`shiftProj`) gives a lift with weight `c ⊓ β`. (L6) Base lifts: `G.up` is a `(1, 0)`-lift
(`liftInProof_2`), the low-digit extension a `(1, 1)`-lift (`liftInProof_5`). In words: **inside a lifting model, lifts
are parametrised isometrically by their weights in `ℝ ⊕ L²([1,p), logMeasure)`**, and the parametrisation is closed under
scaling, truncation and `L²` limits.

**T4 rounding** (`Lift.distLePow6_of`, `liftGt_of`): given a tent lift `q` (weight `tent`, radius `hiEnd`) and `ρ ≥ 1`,
`shiftProj_l(ρ q)` is a lift with weight `l ⊓ ρ·tent` (L3 + L5, `liftGt_of`); `‖l ⊓ ρ·tent − l·1_window‖² ≤ l²/ρ`
(`toNNRealLePow_2`, an elementary integral); so the weights converge to `l·1_window` and L4 gives a lift `q'` with that
weight; `G' = l⁻¹ q'` is a `(1, 1_window)`-lift (L3), and the estimate `dist(shiftProj_l(ρq) L, l G' L)² ≤ l²/ρ` is L1.

**T5 good-of-lift** (`Lift.algebIdentity_of`): the six fields of `IsGoodRule` for a `(1, 1_window)`-lift `G'`:
centred equivariant (a field of the lift); unit invariance (L3); `Le G' G'` (L3 mono with itself); asymptotic to the
window digit filtration (the lift's own asymptotics + `liftDigitWeight(1, 1_window) = windowDigitWeight`,
`mulIdentity_128`); **mass** `⟨entropy, G'⟩ = j windowMass + ∫ 1_window = (j+1) windowMass` (L2 + `indicatorBaseIdentity`);
`Le G'.up (lowDigitExtension G')` from mono against the base lifts (L6) and `eqvReflLeSucc`.

**T3 tent lift** (`Lift.liftEqLab_of`): given a lift `x` with weight `l·1_S` (`S ⊇ window`), produce a tent lift `q`
whose value of `lab` at the point `6 ∈ P¹(F_p)` is the `aevalEqRange`-cut of `x`'s fibre over the three nodes
`onePointZMod_5 p`. Steps: split the weight into two prime-independent indicator weights (`existsIndicator`); choose a
base `g` of `GL` mod `p^j` in general position for the points `0, 2, 6` (`existsRangeAlgebraicIndependent`); the fibre of
`lab x` at the nodes is a ball datum (`aevalEqAlgebraMap`); a ball datum has a **limit signature** `Φ`
(`LevelLift.existsLimSig`), which is a tent lift (`subfieldInProof_3.lift`) and splits as `hiEnd·G.up ⊞ proj Φ`; the
value at 6 is computed by the unit matrix sending 6 to ∞ (`Lift.onePointInfty_4`), and transported to any uniform pair
`(E₁, E₂)` by a renaming σ (conjugacy of uniform pairs `algebraicNumbersEqConj`, equivariance).

Classical shape: L1–L5 are the statement that lifts form a closed convex cone isometric to a cone of `L²` weights
(Hilbert-space completeness, nearest-point projection onto a closed convex cone); T4 is "approximate the indicator by
truncated tents in `L²` and pass to the limit"; T5 is bookkeeping; T3's limit signature is the same ultralimit/
interpolation machinery as the Frobenius-limit interpolation of piece 4 (`lab` at a point of P¹(F_p)).

**Correction to round 2's reading.** "T5 is bookkeeping" holds only for the six-field check itself (8 own nodes). Its mass
field goes through L2 (`Lift.eNNRealLeMetric`, the isometry), and that reaches `LiftingModel.castGtNeSec`, which is the
real content of the whole lift family (see the next section).

### (c) Lean and sizes

Lean: `OwnAbc/S07R20Pigeon/Lifts.lean`. Facts: `TruncFacts`, `RoundFacts`, `GoodFacts`, `TentFacts` (29 fields). Layers:
`liftGt_of`, `distLePow6_of`, `algebIdentity_of`, `liftEqLab_of`. Plugs (every field listed explicitly): `distLePow6'`,
`algebIdentity'`, `liftEqLab'`.

| layer | strict (release thms cited) | beyond vocab | drop-in closure / outside vocab | release |
|---|---|---|---|---|
| `liftGt_of` | 0 | 0 | — | — |
| `distLePow6_of` (T4) | 0 | 0 | 8,291 / 7,537 | `distLePow_6` 8,293 / 7,539 |
| `algebIdentity_of` (T5) | 0 | 0 | 8,143 / 7,395 | `Lift.algebIdentity` 8,144 / 7,396 |
| `liftEqLab_of` (T3) | 0 | 10 (all instance proofs: `IsIsometricSMul`/`SMulCommClass` instances, `coneIdentity_2`, `isometryCone`, `subgroupEquivNatAbsEq`, `distIdentity_30`, …) | 8,562 / 7,808 | `liftEqLab` 8,563 / 7,809 |

Each drop-in saves 1–2 nodes (the release statement's own constant). The layers move nothing yet: they name the deeper
pieces, and the measurement says what those pieces are.

**Block** (`#r20_block`, core = closure of `massSubgroupZMod`, 6,619). Outside the core: `liftEqLab` 2,090,
`distLePow_6` 1,821, `Lift.algebIdentity` 1,671. Union 2,221; in at least 2 of the 3: 1,728; in all 3: 1,633. Parts only
in one: T3 367, T4 118, T5 8.

**Deps one layer down** (outside the core; "own" = not shared with the lemma's other citations):
- `Lift.eNNRealLeMetric` (L2): 1,631, rooted at `LiftingModel.castGtNeSec` (closure 8,008; 1,544 outside the core; 1,493 own).
- `IsDenseEqvTheory_2.liftGt_2` (L5): 1,800. `castGtNeSec` 1,544 (1,279 own), `logHeightLeFinrank_3` 294,
  `finitePlaceLeInfinitePlace` 190, `IsAsymptotic.zMod_3` 97, `liftLeCard` 45.
- `LevelLift.existsLimSig` (T3): 1,819. `finitePlaceLeInfinitePlace` 1,686 (70 own); through it `powEqMeasure_2` 1,572
  (the measure identity again), `logHeightLeFinrank_3` 312 (76 own).
- `LevelLift.aevalEqAlgebraMap` (T3): 1,736. `Lift.spanUnivGeMatrixCondition` 1,640 (1,295 own), `isUnitEqDomain` 199,
  `labEqCard` 155, `finsuppEqZMod` 139.

**FLAG (changes the picture).** The roughly 1,630-node block shared by T3, T4 and T5 is essentially one theorem,
`LiftingModel.castGtNeSec : O.Z.m = logMeasure p` (`LiftingModels/EqvOnePoint.lean:160`). It says that **the
spectral measure of a lifting model is the log measure** on `[1, p)`. Its proof: the univariate finsupp bound
`univFinsuppBound`, from `cardLePow_28` (a Cauchy–Schwarz / cone-pairing lower bound on box radii) and `labEqCard`. Then
`measureRealEq` turns that one-sided bound into equality of measures, given equal total mass (`realEqLog`). The lift
calculus L1–L6 is the Hilbert-space envelope around it. In other words, the lift family stands on the same "model
measure = log measure" identification that sits under the adelic reading. It is the single cheapest target that removes
most of T3+T4+T5 together.

Consumers (run LC2): `finrankEqSpan` 8,841 / 8,087 in the release, 8,837 / 8,083 with the three lift drop-ins.
`strictMonoEqUniv` 8,843 / 8,089 in the release, 8,839 / 8,085 with the drop-ins.

## Status

| piece | before (closure / beyond vocab) | now | Lean | what is ours now |
|---|---|---|---|---|
| field 1 `stepCondition_23` | 1,757 / 1,043 | drop-in 1,756 / 1,042; `_of` 421 / 0 | `Pigeon.lean` `Window.stepCondition23_of`, `factorizationBound_of`, `rangeBound34_of`, `stepDefect_of` | pigeonhole + factorization glue. Open: `rangeBound_34` (Siegel bound `logLeDeg`), `relLeAdd_3` |
| field 6 `stepIdentityDeg` | 1,230 / 685 | 1,229 / 684; `_of` 310 / 0 | `Window.stepIdentityDeg_of`, `cutIntegral_of`, `cutConst_of` | cut/Ioc bookkeeping. Open: layer cake `stepIdentity_5`, `degEqZero(_2)` |
| `locCastNonneg` (in (D)) | 606 | 605; `_of` 362 / 0 | `Place.…locCastNonneg_of` | glue. Open: `distLevel'`, `levelInProof3'`, place map |
| `levelLevelCondition` (D) | 560 | 559; `_of` 328 / 0 | `…levelLevelCondition_of` | same |
| `distLeLogFinrank` (D) | 641 (round 18 said 560) | 640; `_of` 364 / 0 | `…distLeLogFinrank_of` | same, plus `distBound_99` |
| `fieldIdentity_11` (G) | 1,103 | 1,100 | `Measure.lean` | — |
| T4 `distLePow_6` | 8,293 / 7,539 | 8,291 / 7,537; `_of` 0 / 0 | `Lifts.lean` `distLePow6_of`, `liftGt_of` | rounding argument. Open: L1–L5, `castGtNeSec` |
| T5 `Lift.algebIdentity` | 8,144 / 7,396 | 8,143 / 7,395; `_of` 0 / 0 | `algebIdentity_of` | six-field check. Open: L2 mass, hence `castGtNeSec` |
| T3 `liftEqLab` | 8,563 / 7,809 | 8,562 / 7,808; `_of` 10 beyond (instances only) | `liftEqLab_of` | tent construction. Open: `existsLimSig`, `aevalEqAlgebraMap`, `onePointInfty_4` |

Every `_of` layer cites 0 release theorems under the strict check. Every plug lists its fields explicitly. All three
folder files compile with `lake env lean` (Measure has one deprecation warning). Axioms are
`propext, Classical.choice, Quot.sound`. Outputs are in `audit-output.txt`.

## Ranked residue (smallest named sub-lemmas that carry the weight)

1. **`LiftingModel.castGtNeSec`** (model measure = log measure). About 1,490 own nodes outside the `massSubgroupZMod`
   core; it carries roughly 1,630 shared nodes of T3+T4+T5. It is the biggest single lever, and it is the
   measure-identification statement.
2. **`RedDisjointEmptyLeftTheory.logLeDeg`** (Siegel-type bound inside `rangeBound_34`): 1,440 in closure, 103 own.
   Removing it with `degBoundInProof_5`/`iocIdentity_2` (the overlapping Arakelov step-lattice calculus) takes most of
   field 1's 1,659.
3. **Layer cake `stepIdentity_5`** (893, 309 own) plus `degEqZero(_2)` (710): almost all of field 6.
4. **Place leaves `distLevel'` 220, `levelInProof3'` 186, place map `integralIdentityIdentity` 213 / `distIdentity_5`
   139 / `distBound_99` 242**: these carry all three (b) lemmas.
5. **`relLeAdd_3`** (671, 97 own; `addLeEvalDistinct` 599): the second half of field 1.
6. **T3-specific**: `LevelLift.existsLimSig` (via `finitePlaceLeInfinitePlace` 1,686, which mostly reaches the same
   measure identity through `powEqMeasure_2`) and `aevalEqAlgebraMap` (via `Lift.spanUnivGeMatrixCondition`, 1,295
   own relative to its siblings). Once (1) is in hand, T3's private part is about 367.

## Flags

1. **The lift family (T3/T4/T5) is one theorem deep.** Its shared ~1,630-node block outside the `massSubgroupZMod`
   core is rooted at `castGtNeSec : O.Z.m = logMeasure p`. This changes round 2's picture, where T5 was "bookkeeping":
   its mass field needs the isometry L2, which needs this theorem. For the step-6 / adelic question: this is the place
   where the release identifies a model's spectral measure with the log measure on `[1, p)`.
2. **Correction to round 18:** `distLeLogFinrank` is 641 in state (D), not 560.
3. **The layers move almost nothing by themselves** (1–4 nodes per consumer). Each piece is glue around 1–3 large leaves,
   now named as Facts fields. Real reductions need those leaves discharged (ranked above).
4. `liftEqLab_of` has 10 theorems beyond its statement vocabulary. All are instance proofs that the statement's
   elaboration pulls in, not mathematical content; the strict check still shows 0 cited.
5. Method note: `#r20_roots` over the 8,000-node lift closures runs past 3,500 s. Output piped to a file is
   block-buffered, so a killed run loses everything. Use `#r20_deps` against a core instead.

## Log (end)

- Runs: Pg (strict/vocab/drop-ins (a)(b)), M (state (G)), LM (lifts strict/vocab/drop-ins; roots killed), LR1 (lift
  block + deps), PR3 (rangeBound34/stepDefect strict + (a) consumers), LC2 (lift consumers). Folder files compiled:
  Pigeon 15 s, Lifts 11 s, Measure 29 s.
