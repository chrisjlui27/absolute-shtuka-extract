# Step 7, round 21: `LiftingModel.castGtNeSec : O.Z.m = logMeasure p` — what forces the log measure

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R21Log/`. Written incrementally (this file is updated as runs finish).*

## Answer first: what forces the model's spectral measure to be dμ/μ

**Not a new invariance argument.** `castGtNeSec` is a two-line composition (EqvOnePoint.lean:160–164):

    O.Z.m  =  (D.B evenEmbedding).m      -- comparison with the digit model (the new content)
           =  D.m                          -- D.m_B, a structure field of PrimeDigitModel
           =  logMeasure p                 -- PrimeDigitModel.measureIdentity_2 = round 5's Weyl block

1. The **log measure enters only through the digit model D**: `D.measureIdentity_2` (round 5: D.m is invariant under
   the rotation μ ↦ √2·μ mod p^ℤ, i.e. rotation by log √2 on ℝ/log p, by the self-similarity
   `existsSubalgebraAlgebraicIndependent`; Weyl ⇒ Haar). It is used verbatim, not re-proved. It lies **entirely inside the
   `massSubgroupZMod` core** (closure 3,834, 0 outside the core) — so it is *not* part of the ~1,490.
2. What `castGtNeSec` itself adds is **Z.m = D.m**, proved by **domination + equal mass + rigidity**, not by invariance:
   - (dom) for every scale l > 0, the *star functional* of Z is at most that of the digit model:
     `univFinsupp_Z(l) ≤ univFinsupp_{D.B}(l)` (`LiftingModel.univFinsuppBound`), where
     `univFinsupp_B(l) = radius²( Frobenius limit over P¹(F_p), at ∞, of  v ↦ l·B.F 1 (e₀ + v·e₁) )`;
   - (mass) both measures have total mass log p (`LiftingModel.realEqLog`: radius²(Z.F 1 d) = log p, the low limit of
     a line filtration of G; `PrimeDigitModel.isFiniteMeasureEqReal`: ⟨Ent e, D.wF 1 e⟩ = H(uniform Z/p) = log p);
   - (rigid) `WeightedProjectiveModel.measureRealEq`: the star functional is an explicit integral against the measure,
     `univFinsupp_B(l) = (p+1)² l²/2 · B.m(ℝ) + ∫ k_l dB.m`, `k_l(μ) = 2((p+1)l/2 − μ·p^⌈log_p(l/μ)⌉)²`
     (`univFinsuppEqReal`, from the spectral representation's `starEqLogb`), and two finite measures on [1, p) with the
     same mass and `∫k_l dm ≤ ∫k_l dm'` for all l are equal (`mIdentity_3`).
3. **Where the Haar measure of ℝ_{>0}/p^ℤ does appear** (a second, independent, *classical* use): inside `mIdentity_3`.
   The kernel is scaling-covariant, `k_l(μ) = l² · w(log_p μ − log_p l)` with `w(t) = 2((p+1)/2 − p^{frac t})²` 1-periodic
   (the self-similarity of the star under l ↦ p·l, i.e. Frobenius on the scale). Integrating u = log_p l over one period
   (Haar measure dl/l on ℝ_{>0}/p^ℤ, Fubini) gives `m(ℝ)·∫₀¹ w` for *every* m; so a one-sided inequality between continuous
   periodic functions with equal averages is an equality at every scale. Then the "call-function" inversion
   `constCountableGe` (the star integral is a quadratic in l plus −2(p+1)(p−1)∫(a−l)⁺ d(a·m)(a); its l-derivative gives
   the tails, Breeden–Litzenberger / second-derivative of a convex function) recovers m. No Weyl, no irrationality here.
4. **Same as round 5? No.** Round 5's argument (rotation by log √2, Weyl unique ergodicity, self-similarity
   `existsSubalgebraAlgebraicIndependent`) identifies **D.m**; it is reached only through `measureIdentity_2`, used three
   times (in `castGtNeSec`, in `univBound_2`, and in `spanUnivGeMatrixCondition_3`, where it only rewrites D.m ↔
   logMeasure back and forth). The lifting model's measure is pinned to D.m by an **extremal comparison**: the model Z
   sits inside the ultralimit T and its star is *squeezed* between the lift part and the digit configuration of W.
5. **The input fields.** No scaling or Frobenius-equivariance field of `LiftingModel` is used, and `D.one`/`D.eqv` are not
   used directly. The inputs are: `LiftingModel.F_one_eq_low` (Z's point filtrations are the T-low limits of G's line
   filtrations — gives the mass and, with `xLeExp`/`H_one_eq_embed`, the orthogonal decomposition
   `embed(onePointZMod_11 G c v) = Z.F(c·1)(line v) ⊞ (lift part)`, `succConditionEqFinsupp`), the isometry of
   `T.embed` (`matrixIdentityEq_2`), `PrimeDigitModel.m_B` (all D.B ι have measure D.m), and from round 5 `D.m = logMeasure`.
6. **Where the weight is (measured, outside the core 6,619):** `castGtNeSec` 8,008 / 1,544 outside the core, of which
   `univFinsuppBound` 1,516 (`univBound_2` 1,445 → `spanUnivGeMatrixCondition_2` 1,424; `powEqIntegral_2` 1,113 shared;
   `WeightedProjectiveModel.indicatorIdentityIdentity` 1,111 shared). Rigidity `measureRealEq` 23 outside the core,
   mass `realEqLog` 10, round 5's `measureIdentity_2` **0**. So the ~1,490 is **the domination inequality**, i.e. the
   upper bound in W by the digit configuration (`spanUnivGeMatrixCondition_3`) and the star calculus of weighted
   projective models over finite sets C ⊆ P¹(F_p) (`powEqIntegral_2`, `indicatorIdentityIdentity`, the
   `OnePointMeasurableRealToNNRealTheory` package), not the measure identification.
7. **Deepest named lemma:** `OnePointMeasurableRealToNNRealTheory.cardIdentity_65` (883 of its own outside the core):
   the Frobenius limit of a star of point filtrations with indicator-type weight collapses onto one "trace" point
   (`existsMatrixTrace`) plus a multiple of the common part V; its weight is `hLMonoFibreGt` (874 own, SL2-representation
   fibre lemma). It also carries T3 and the tower, which reach it
   without `castGtNeSec` (correction to round 20 below).

Classical sources. Weyl equidistribution / unique ergodicity of irrational rotations (H. Weyl 1916; Kuipers–Niederreiter,
*Uniform distribution of sequences*, Ch. 1) — for D.m only. Haar measure on ℝ_{>0}/p^ℤ ≅ ℝ/ℤ (log_p coordinates;
Lebesgue measure is translation invariant; Fubini) — the averaging in `mIdentity_3`. Recovery of a measure from its
"call function" C(l) = ∫(a − l)⁺ dν (C'' = ν; Breeden–Litzenberger 1978; in analysis: the second distributional
derivative of a convex function) — `constCountableGe`. Self-similarity under p-scaling of a star configuration over
P¹(F_p): the shape is that of Hilbert–Kunz / Monsky (`e_HK` functions satisfying φ(p·t) = p^d φ(t) up to lower order,
Monsky 1983, Monsky–Teixeira p-fractals 2004) — an analogy for the kernel's log-periodicity, not a citation the proof
uses. The domination step (a sub-model's star functional is below the ambient digit model's) has **no classical source
we know**; it is the same "star-extremal" flavour as round 3's partners (equality p − 1 = |N| − 2), and it is where the
weight is.

## Log
- Start. Read BRIEF, STEP7 rounds 3, 5, 20, round-20 pigeon memo, round-5 Pythagoras memo §5, round-3 lifting-model memo.
- Run M0 (7 min): castGtNeSec 8,008 / 1,544 outside core; citations: univFinsuppBound 7,980/1,516 (own 1,510),
  measureRealEq 2,380/23, realEqLog 4,224/10, measureIdentity_2 3,834/**0**, isFiniteMeasureEqReal 945/0.
  univFinsuppBound: univBound_2 7,607/1,445 (own 319), indicatorIdentityIdentity 4,263/1,111 (own 0),
  succConditionEqFinsupp 53, finsuppSingle_22 41, cardLePow_28 18, univFinsuppEqUniv 13, labEqCard 11.
  measureRealEq: mIdentity_3 34/19, univFinsuppEqReal 2,345/3. Block: castGtNeSec ∩ measureIdentity_2 outside core = 0.
- Run M1 (12 min): univBound_2 → spanUnivGeMatrixCondition_2 7,530 / 1,424 outside core (309 own), powEqIntegral_2
  4,265 / 1,113 (0 own). indicatorIdentityIdentity → OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14
  1,107 / realUniv 1,105 / completionIdentityGt 137 / SignIdentityWittVectorCondition.fieldEqZero 44.
  spanUnivGeMatrixCondition_3 → (matrixConditionGtIndicatorIdentity, indicatorIdentityEqIntegral,
  PrimeDigitModel.indicatorIdentityIdentity, indicatorIdentityIdentity_5, powEqIntegral_2) all ≈ 1,113–1,123 and 0–7
  own (one shared block), transcendentalEqAdjoin 193 (104 own), cardInProof_25 77 (72 own), existsSpanUnivMatrixCondition 75.
  Block: spanUnivGeMatrixCondition_3 / WPM.indicatorIdentityIdentity / univBound_2 outside core: union 1,445, in all 3: 1,111.
- Lean C1/C2: layers (A)–(E) and plugs compile (8 s).

## Plain math (numbered, Lean names)

Setting (round 3, round 20 §c). `O : LiftingModel D η l G` has a directional ultralimit `T` (an ambient space `T.N`
with an isometric `T.embed : W.M → T.N`) and a weighted projective model `Z` over `T.N`, with the two fields
`F_one_eq_low : Z.F 1 d = T.low(line filtration of G along span{d})` and `H_one_eq_embed`. A weighted projective model
`B` carries a spectral representation: a finite measure `B.m` on `[1, p)` and filtrations `B.F γ d`, `B.H γ φ`
(γ a bounded weight on [1,p), d a point, φ a hyperplane of F_p^(ℕ)). `D : PrimeDigitModel W` is the digit model with
models `D.B ι` (ι : ℕ ↪ ℕ) all of measure `D.m` (field `m_B`). For a model B and scale l ≥ 0, the **star functional**
`B.univFinsupp l = radius²( fibZMod p P¹(F_p) (v ↦ l • B.F 1 (e₀ + v e₁)) ∞ )` is the squared radius of the
Frobenius limit, at the point ∞, of the p+1 point filtrations on the line ⟨e₀, e₁⟩, each scaled by l.

### A. Top layer `castGtNeSec` (ours: `castGtNeSec_of`)
A1. `D.m = logMeasure p` (`PrimeDigitModel.measureIdentity_2`, round 5) and `(D.B ι).m = D.m` (`m_B`): goal becomes
    `O.Z.m = (D.B evenEmbedding).m`.
A2. Rigidity `WeightedProjectiveModel.measureRealEq` applied to Z and D.B: needs equal total mass and
    `Z.univFinsupp l ≤ (D.B).univFinsupp l` for all l (A3, A4).
A3. Domination `LiftingModel.univFinsuppBound` (§D).
A4. Mass: `Z.m(ℝ) = log p` (`LiftingModel.realEqLog`: `‖Z.F 1 d‖² = ∫ 1 dZ.m` by the spectral representation
    (`WeightedProjectiveModel.matrixEqIntegral`), and `‖Z.F 1 d‖² = log p` (`powEqLog_2`: Z.F 1 d is the T-low limit of
    G's line filtration, whose squared radius is log p — the entropy of one uniform F_p digit)); `D.m(ℝ) = log p`
    (`PrimeDigitModel.isFiniteMeasureEqReal`: ⟨Ent e, D.wF 1 e⟩ = H(e) = log p). ∎

### B. Rigidity `measureRealEq` (ours: `measureRealEq_of`)
B1. Closed form (`WeightedProjectiveModel.univFinsuppEqReal`, from the spectral representation's star formula
    `SpectralRepresentation.starEqLogb`): for l > 0,
    `B.univFinsupp l = (p+1)² l²/2 · B.m(ℝ) + ∫ k_l dB.m`, `k_l(μ) = 2((p+1)l/2 − μ p^⌈log_p(l/μ)⌉)²`.
    Reading: `μ p^⌈log_p(l/μ)⌉` is the unique element of `μ·p^ℤ` in `[l, p l)` — the spectral parameter μ "rounded up" to
    scale l along its Frobenius orbit; the star sums p+1 copies and compares with the p-adic rounding.
B2. With equal masses the first terms cancel, so `∫ k_l dZ.m ≤ ∫ k_l dD.B.m` for all l > 0; B3 gives equality. ∎

### C. Inversion `mIdentity_3` (ours: `mIdentity3_of`; averaging lemmas ours with Mathlib only)
C1. Scaling covariance (`kernel_eq`): `k_l(μ) = l² w(log_p μ − log_p l)`, `w(t) = 2((p+1)/2 − p^{frac t})²` (`profile`),
    continuous (`profile_continuous`: the two branches agree at t ∈ ℤ, `w(0) = w(1⁻)`) and 1-periodic.
    So `F_m(u) := ∫ w(log_p μ − u) dm(μ) = p^{−2u} ∫ k_{p^u} dm`, and the hypothesis says `F_m ≤ F_{m'}` pointwise.
C2. Haar averaging (`shift_average`): `∫_a^{a+1} F_m(u) du = m(ℝ) ∫_0^1 w` (Fubini + translation invariance of Lebesgue
    measure on ℝ/ℤ = Haar measure of ℝ_{>0}/p^ℤ in log_p coordinates).
C3. `F_m`, `F_{m'}` are continuous (`shift_continuous`, dominated convergence); a pointwise `≤` with equal averages over
    a period and strict somewhere would give strictly smaller integral (`shift_eq`), so `F_m = F_{m'}` at every scale.
C4. Call-function inversion (`constCountableGe`, field `InvFacts.call`; release `IsFiniteMeasureLogbTheory`): for
    l ∈ [1, p], `∫ k_l dm = (p+1)²/2 m(ℝ) l² − 2(p+1)p (a·m)(ℝ) l + 2p² ∫a d(a·m) − 2(p+1)(p−1) ∫ (a − l)⁺ d(a·m)(a)`
    (`constInProof_14`, with `a·m` = `wt m` the measure with density a). Equality for all l ⇒ the call functions of
    `a·m` and `a·m'` differ by a quadratic in l ⇒ their right derivatives (the tails `(a·m)[b, ∞)`, `realEqAdd`,
    `tendstoGtMax`) differ by an affine function ⇒ `a·m = a·m' + c·Leb|[1,p)` (`volumeIdentity_9`); comparing masses
    (∫ a⁻¹ d(a·m) = m(ℝ)) gives `m(ℝ) − m'(ℝ) = c log p` while `c = (p+1)(m(ℝ) − m'(ℝ))/(2(p−1))`, and
    `log p > 2(p−1)/(p+1)` (`Real.lt_log_one_add_of_pos`) forces c = 0
    (`mIdentity_31`). Classical (Breeden–Litzenberger; second derivative of a convex function). 33 theorems, all in the core.

### D. Domination `univFinsuppBound` (ours: `univFinsuppBound_of`)
Fix c ≥ 0. In W consider, for v ∈ P¹(F_p), `x_v = onePointZMod_11 G c v = c·lowDigitExtension G (E_v) ⊞ c·G.up (E'_v)`
(`lab` of the pair (low-digit extension, G.up) at the point v; E_v, E'_v the even forms of two columns of a matrix g_v
sending ∞ to v).
D1. Upper bound in W (`IsDenseAtTopTheory.univBound_2`, §E): `‖fib_{P¹}(x) ∞‖² ≤ 2((p+1)c)² j m_W + D.B.univFinsupp c`.
D2. Embed into the model: `‖·‖` is preserved by `T.embed` (`matrixIdentityEq_2`), and the embedding commutes with the
    Frobenius limit of `lab` data (`labEqCard`, with `finsuppSingle_22` checking the data condition).
D3. Decomposition in the model (`succConditionEqFinsupp`): `embed x_v = Z.F (c·1) (e₀ + v e₁) ⊞ y_v` with the lift part
    `y_v = c·(G'(a_v) ⊞ G'(a'_v))` in Z's "successor" cone (orthogonal to every Z.F, Z.H; from `F_one_eq_low`,
    `H_one_eq_embed`, `xLeExp`).
D4. Orthogonal splitting of the star (`WeightedProjectiveModel.indicatorIdentityIdentity`): the Frobenius limit of
    `Z.F γ(line v) ⊞ y_v` is `fib(Z.F γ) ⊞ fib(y)`, the two orthogonal; so by Pythagoras (`powEqMatrix`)
    `‖fib embed x‖² = Z.univFinsupp c + ‖fib y‖²` (`univFinsuppEqUniv`).
D5. Lift part from below (`cardLePow_28`, Cauchy–Schwarz): with `V = embed(coordBoxSum G 2)`, `‖V‖² = 2 j m_W`, and
    `⟨y_v, V⟩ ≥ c‖V‖²` for each v (each of the two columns pairs with V to at least `j m_W`); summing, `|C| c ‖V‖² ≤ ⟨fib y, V⟩ ≤
    ‖fib y‖ ‖V‖`, so `‖fib y‖² ≥ 2(|C| c)² j m_W`.
D6. D1 − D5: `Z.univFinsupp c ≤ D.B.univFinsupp c`. ∎

### E. The upper bound in W (ours: `univBound2_of`; weight in `spanUnivGeMatrixCondition_3`)
E1. Scaling (`starIdentity_5`, `distMeasureIdentity`): c·(low-digit extension) and c·G.up are asymptotic to the lift
    digit filtrations of weights (c, c·1) and (c, 0) (`IsGoodRule.matrixInProof_207`).
E2. `spanUnivGeMatrixCondition_3` (release): for q, y asymptotic to lift digit filtrations with weights (ϱ, γ), (ϱ, 0),
    `‖fib_C(lab q y E₁ E₂) s‖² ≤ 2(|C|ϱ)² j m_W + ∫ Q_C(γ) dlogMeasure`. Its proof: (i) each `lab q y` at v is
    asymptotic, relative to the entropy filtration Ξ = spanUniv of (E₁, E₂) mod p^{j+1}, to an explicit digit
    configuration `z_v = (top-digit filtration of weight γ along the line v) ⊞ ϱ·(low-digit part)`
    (`transcendentalEqAdjoin`, 104 own); (ii) the Frobenius limit of an asymptotically-replaced family is no longer than
    that of the replacement (`cardInProof_25`, 72 own: contraction of the projection onto the opposite-pair cone of
    `existsSpanUnivMatrixCondition`); (iii) the explicit limit splits orthogonally into the star of D's weighted
    projective model (`= ∫ Q_C(γ) dD.m`, `indicatorIdentityEqIntegral` via `powEqIntegral_2`) and |C|ϱ copies of the
    low part (`2 j m_W`); (iv) `D.m = logMeasure` (only a rewrite: `univBound_2` rewrites it back).
E3. `univBound_2` rewrites the right side as `D.B.univFinsupp c` (`powEqIntegral_2`'s second half at C = P¹, the line
    pair (e₀, e₁), `linearIndependentZMod_2`). ∎

### F. The star calculus over finite C ⊆ P¹(F_p) — where the ~1,100 sits
`powEqIntegral_2`, `WeightedProjectiveModel.indicatorIdentityIdentity`, `PrimeDigitModel.indicatorIdentityIdentity`
and `matrixConditionGtIndicatorIdentity` all rest on one package, `OnePointMeasurableRealToNNRealTheory`
(`AsymptoticGeometry/AevalIdentityCondition.lean`, `Field.lean`, `ThreeToNNReal.lean`): for any weighted projective
model B, line pair (d, d') and C,
F1. `iciBound`: move (d, d') to standard position by an element of the eventually-fixing GL (B' with the same measure).
F2. `aevalIdentityIdentity_90`: for weights `ω·1_I(μ)·μ` (indicators times the identity) the Frobenius limit of the star is
    explicit: `fib_C(B.F) s = a_C(ω)·V ⊞ b_C(ω)·B.F(point existsMatrixTrace_C(ω, s))` — the star of p+1 (or |C|) points
    collapses onto one point chosen by the "trace" `existsMatrixTrace`, with coefficients `algebraMapIdentity`,
    `onePointZMod_10` (piecewise-linear functions of the scale ω = l/μ).
F3. `toNNRealGt_2`: by induction, the same for step weights `Σ c_k 1_{κ=k} μ`, and orthogonal splitting
    (`AevalIdentityCondition_3`) when a successor-cone family y is added.
F4. `realUniv`: every bounded weight is a uniform limit of step weights (`measurableLtMul`), and both sides are
    Lipschitz in the weight (`distLeReal`, `distLeCard_10`), so the identity holds for all γ.
F5. `powEqIntegral_2`: hence `‖fib_C(B.F γ(line)) s‖² = ∫ Q_C(μ, γ(μ)) dB.m` with an explicit kernel Q_C.
This is a fibrewise (in μ) computation of Frobenius limits of point filtrations in the spectral representation —
"spectral calculus commutes with the star". It is classical *in kind* (functional calculus is continuous; compute on
simple functions, extend by density) but its fibre computation F2 (the trace point and the piecewise-linear
coefficients over P¹(F_p)) is specific to these models; no source.

## Log (continued)
- Run M2 (20 min): strict check and vocabulary of the layers, drop-ins, round-5 overlap, deeper deps, consumers.
- Final file `S07R21Log/Log.lean` compiles (`lake env lean`, 49 s wall incl. load); axioms of `Plug.castGtNeSecDeep`:
  propext, Classical.choice, Quot.sound.
- Run M3 (8.5 min): the star calculus root and the consumers' routes (below).
- Run M4 (1.5 min): cardIdentity_65 → hLMonoFibreGt 2,854 / 987 outside core / 874 own; sumBound_6 115; rest ≤ 18.

## Status

| piece | before (closure / outside core 6,619) | now | Lean | what is ours |
|---|---|---|---|---|
| `castGtNeSec` | 8,008 / 1,544 | `castGtNeSec_of` 707 / 1 beyond vocab (instance `instIsFiniteMeasureRealM`); drop-ins `castGtNeSec'` 8,007, `castGtNeSecDeep` 8,003 | `Log.lean` (A) | comparison + D-measure composition |
| `measureRealEq` (rigidity) | 2,380 / 23 | `measureRealEq_of` 523 / 1 (same instance); `measureRealEq'` 2,377 | (B) | star ⇒ measure |
| `mIdentity_3` (inversion) | 34 / 19 | `mIdentity3_of` 1 / 0; `mIdentity3'` 33 | (C) | **Haar averaging over ℝ_{>0}/p^ℤ ours (Mathlib only)**; open: `constCountableGe` (33, classical) |
| `univFinsuppBound` (domination) | 7,980 / 1,516 | `univFinsuppBound_of` 707 / 1 (eq. lemma `embed.eq_1`); `univFinsuppBound'` 7,978 | (D) | squeeze: upper − lift part |
| `univBound_2` (upper bound in W) | 7,607 / 1,445 | `univBound2_of` 695 / 5 (instance/eq lemmas: `coneIdentity_2`, `subgroupEquivNatAbsEq`, `IsAsymptotic.eq_1`, two `SMulCommClass` instances); `univBound2'` 7,606 | (E) | kernel Q named once (∃ Q) |

Strict check (`#r21_direct2`): **0 release theorems cited** by every `*_of` and by `shift_eq`, `kernel_integral`,
`profile_continuous`. Axioms of `Plug.castGtNeSecDeep`: propext, Classical.choice, Quot.sound. Every plug lists its
fields. Facts: `CastFacts` 5, `RigidFacts` 2, `InvFacts` 1, `DomFacts` 12, `UpperFacts p` 12 (one of them the ∃ Q kernel).

Consumers (closure of release theorems; `#r21 … with a => a' block …`, run M2/M3):

| consumer | release | castGtNeSec ⇒ `castGtNeSecDeep` | castGtNeSec blocked (= fully ours) | `univBound_2` + WPM.`indicatorIdentityIdentity` blocked | star calculus `realUniv` blocked | `realUniv` + `spanUnivGeMatrixCondition_3` + castGtNeSec blocked |
|---|---|---|---|---|---|---|
| `castGtNeSec` | 8,008 | 8,003 | — | 4,541 | — | — |
| T3 `liftEqLab` | 8,563 | 8,558 | **8,518** | 8,557 | 7,753 | 7,516 |
| T4 `distLePow_6` | 8,293 | 8,288 | **6,945** | 6,998 | 7,384 | — |
| T5 `Lift.algebIdentity` | 8,144 | 8,139 | **4,577** | 4,687 | 7,235 | — |
| tower `strictMonoEqUniv` | 8,843 | 8,838 | **8,799** | 8,837 | 8,036 | 7,866 |

Overlap with round 5's window-mass block (`measureIdentity_2` ∪ `indicatorBaseIdentity`, 3,839): **all of it lies in
`castGtNeSec`'s closure** (∩ = 3,834 + 6) and **none of it lies outside the `massSubgroupZMod` core**; castGtNeSec's part
outside the window-mass block is 4,169, of which 1,544 outside the core. The self-similarity
`existsSubalgebraAlgebraicIndependent` is inside the core too. So owning round 5's block moves nothing here.

Where the ~1,544 sits (outside the core; overlapping):
- star calculus `OnePointMeasurableRealToNNRealTheory.realUniv` 1,105 → `toNNRealGt_2` 1,095 (956 own) →
  `AevalIdentityCondition_3.h0SmulApply` 1,092 (906 own) → **`cardIdentity_65` 1,020 (883 own)**; beside it
  `aevalIdentityIdentity_90` 183, `mulEqSubringIdentity` 181, `completionIdentityGt` 137, `constIndicatorIdentity` 187.
  Same 1,105 in `spanUnivGeMatrixCondition_3`, `castGtNeSec`, `liftEqLab` and `strictMonoEqUniv` (∩ = 1,105 each).
- `spanUnivGeMatrixCondition_3` beyond the star calculus: 312 — `transcendentalEqAdjoin` → `spanUnivGtAdd` (185 own:
  asymptotics of the explicit digit configuration), `cardInProof_25` → `distCardLeAntisymmGt` (70 own: the contraction),
  `existsSpanUnivMatrixCondition` 75.
- small: `succConditionEqFinsupp` 53, `finsuppSingle_22` 41, `mIdentity_3` 19, `cardLePow_28` 18, `univFinsuppEqUniv`
  13, `labEqCard` 11, `realEqLog` 10.

## Corrections to round 20

1. **"The lift family is one theorem deep (castGtNeSec)" holds for T4 and T5 only.** Blocking `castGtNeSec` (i.e.
   owning it completely) takes T5 8,144 → 4,577 and T4 8,293 → 6,945, but T3 only 8,563 → 8,518 and the tower
   `strictMonoEqUniv` 8,843 → 8,799. T3 reaches the same block through `LiftingModel.Lift.spanUnivGeMatrixCondition`
   (→ `spanUnivGeMatrixCondition_2/3`, `powEqIntegral_2`) without `castGtNeSec`. The **common root is the star calculus**
   (`realUniv`, 1,105, in all of castGtNeSec / T3 / tower) together with `spanUnivGeMatrixCondition_3` (1,423).
2. **castGtNeSec is not "where the release identifies the model measure with the log measure" in substance.** The
   identification with dμ/μ is round 5's (inside the core); castGtNeSec identifies Z.m with D.m by a comparison
   (domination + equal mass + rigidity). The weight of castGtNeSec is the domination, i.e. the star calculus.
3. The round-20 description "univariate finsupp bound from `cardLePow_28` and `labEqCard`" names the two smallest pieces
   (18 and 11 outside the core); the inequality's weight is `univBound_2` (1,445).
4. The lift-family block shared by T3/T4/T5 outside the core is 1,544 (= castGtNeSec's), not ~1,630: the in-all-three
   count (1,633) includes 89 nodes that castGtNeSec does not reach.

## Ranked residue (smallest sub-lemmas carrying the weight)

1. **`OnePointMeasurableRealToNNRealTheory.cardIdentity_65`** (883 own outside the core; 1,020 outside): the Frobenius
   limit over C ⊆ P¹(F_p) of ω·(point filtrations of an indicator-type weight `1_I·μ`) plus a successor-cone family
   equals `((|C|ω − b_C(ω))/2)·V ⊞ b_C(ω)·B.F(trace point existsMatrixTrace_C(ω, s)) ⊞ fib(y)`. Each point filtration is
   split as a "setoid" part plus V/2 (common part), and the setoid configuration's Frobenius limit is computed by
   `hLMonoFibreGt` (`PointHyperplaneModels/SL2Representations/HLMonoFibreGt.lean`; closure 2,854, **987 outside the core,
   874 own**; run M4). Its statement: for a "top-place" family L of rank-one coordinate filtrations indexed by P¹(K)
   and weights ω on C, `frobeniusLimit_C(ω_v·L_v ⊞ y_v) s = a_C(ω)·L(point b_C(ω, s)) ⊞ frobeniusLimit_C(y) s` — a
   weighted configuration of points collapses onto one point (shape of a weighted median/barycentre of ends in a tree);
   proved as `(hLMono p hM hL).fibre`. **This is the single sub-lemma under castGtNeSec's weight and under the whole
   lift-family block.** Not read below `hLMono` this round.
2. Star calculus glue above it: `h0SmulApply`/`toNNRealGt_2` (step-weight induction, ~25 own), `realUniv` (density),
   `aevalIdentityIdentity_90`, `mulEqSubringIdentity`, `completionIdentityGt` (137) — elementary once (1) is given.
3. `spanUnivGeMatrixCondition_3`'s own part: `spanUnivGtAdd` (185) and `distCardLeAntisymmGt` (70).
4. Classical, inside the core: `constCountableGe` (33; call-function inversion), `starEqLogb` (spectral star formula),
   `PrimeDigitModel.measureIdentity_2` (round 5: Weyl + self-similarity).
