# Step 7, round 22: the domination step under `castGtNeSec` — the star collapse `hLMonoFibreGt` and the star calculus

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R22Star/Star.lean`. Written incrementally (updated as runs finish).*

## Classical-source verdict for `hLMonoFibreGt` (answer first)

**`hLMonoFibreGt` is not, as a whole, the step with no classical source.** Read completely, it is three blocks
(outside the `massSubgroupZMod` core 6,619; union 915 of its 987):

1. **The fibre computation is classical** (`SpecialLinearGroupSubalgebraEndOne.rangeConditionGt`, 597 outside core,
   373 own among the three). For a family that *is* an SL₂-orbit of a weight filtration, the Frobenius limit of the
   weighted star is the Frobenius-normalized fibre of the **Harder–Narasimhan filtration of a rank-2 parabolic bundle on
   P¹** (the trivial bundle modified along the tautological flag "the line v ⊂ K²" at each point v ∈ C ⊆ P¹(F_p), with
   weight ω_v). The integral computation `RatFuncOnePointTheory.onePointIdentity_19` (313 own) is the
   **Birkhoff–Grothendieck splitting** of that modification (`sumIdentity_46`: a basis (x,y),(x′,y′) of degrees Σn ∓ G with
   determinant ∏(t−b_v)^{2n_v}) and the **uniqueness of the maximal destabilizing sub-line-bundle** (`mulBoundInProof_33`:
   a coprime (f,g) scores 2G iff (f:g) = (x:y), else ≤ −2G). The "single point" onto which the star collapses is the
   fibre at s of that sub-line-bundle, φ(s) = (x(s):y(s)) (`onePointZMod_14`), and the weight is the normalized slope gap
   δ = lim p^{−e}·2G_e (`onePointZMod_7`). Sources: Grothendieck 1957 (*Sur la classification des fibrés holomorphes sur
   la sphère de Riemann*); Harder–Narasimhan 1975; Mehta–Seshadri 1980 (parabolic bundles); the Frobenius normalization
   (limit of p^{−e}·slopes of Frobenius pull-backs, stabilization of the destabilizing subsheaf) is the shape of
   **Langer's strong HN filtration** (Langer, Ann. Math. 2004, Thm 2.7). The SL₂-equivariance (`valuationIdentity_73`,
   `stepMembership_3`: the weight space π_i shifts by G(2i+1)) is the HN filtration of an associated bundle through a
   torus reduction (Ramanan–Ramanathan 1984 in kind).
   **GIT is the degree-0 shadow, not the statement.** Restricting to constant φ ≡ c (sub-line-bundles of degree 0) the
   score is 2ω_c − Σ_v ω_v: positive iff one point carries more than half the weight — **Mumford's numerical criterion
   for weighted points on P¹** (GIT Ch. 3; Hilbert–Mumford for binary forms; Kempf–Ness / weighted Fermat–Weber point;
   the weighted median of ends of a tree is a vertex unless one end has > ½ the weight). But the star also sees
   **non-constant** φ: with all p+1 points of P¹(F_p) and ω ≡ 1, φ(t) = t^{p^e} meets every flag to order p^e and scores
   (p+1)·p^e − 2p^e, so δ ≥ p − 1 while every constant φ scores 2 − (p+1) < 0. This is round 3's star-extremal
   equality p − 1 = |N| − 2. Faltings–Totaro/Klyachko semistability of multi-filtered vector spaces is likewise only the
   degree-0 part. So the classical source is **parabolic HN on P¹ under Frobenius**, not GIT of point configurations.
2. **The realization step has no classical source**: `OnePointFlagTheory.stepEqOnePoint` (283 outside core, **170 own**;
   `OnePointTopPlaceData.stepBoundInProof_2` 82 own, `SubalgebraEndUZeroStabData.stepLePow` 68, `existsStab` 44,
   `subBound_24` 14). Statement: an atomless "top-place" family L : P¹(F̄_p) → filtrations (pairwise opposite on
   P¹(F_p), and each L(s) is the 3-point star of L(0), L(1), L(∞)) is, after rounding to p^{−j}ℤ, *the* SL₂(F̄_p)-orbit
   family s ↦ ρ(g_s)·W of a representation with divided powers: L(0), L(∞) give the grading (an apartment, `existsStepStab`),
   L(1) gives the unipotent u(1) = Σ U_l, and the place condition **at every Frobenius power** gives the integrality
   (−i−1 choose n)-conditions that make U_l divided powers (`stepBoundInProof_2`, `relLeNotInPrime`, `distBound_21`).
   Nearest classical analogues — Jacobson–Morozov and Deligne's monodromy weight filtration (a nilpotent with
   N^k : Gr_k ≅ Gr_{−k} extends to an sl₂-triple), Schmid's SL₂-orbit theorem, Moufang sets / root-group orbits in
   buildings — none states "a 3-point-determined P¹-family of opposite filtrations is a representation family", and the
   char-p integrality through all Frobenius twists is specific. **This is where understanding is complete but no
   citation exists.**
3. **The atom removal is classical in kind, bespoke in form**: `OnePointTopPlaceData.existsSub_4` (148 own;
   `DiracSFiniteTheory.subalgebraGt_3` 119): dyadic perturbations killing the atoms of the jump measures, glued by an
   ultraproduct (`valuedLeMultiplicative`, hyperfilter) into a rank-preserving embedding M ↪ M′.

The rest of hLMono is bookkeeping (rescaling, approximation, transport, ε → 0) — now ours or listed as fields.

## Status (closure of release theorems / outside the `massSubgroupZMod` core 6,619)

| piece | before | now: `*_of` closure / beyond vocabulary (strict: release theorems cited) | drop-in closure | Lean | Facts fields |
|---|---|---|---|---|---|
| `hLMonoFibreGt` (via private `hLMono`) | 2,854 / 987 | `hLMonoFibreGt_of`, `hLMono_of` 895 / **0** (0) | `hLMonoFibreGt'` 2,851 | (A) | `HLFacts` 9 |
| `OnePointFlagTheory.stepEqOnePoint` (realization) | 1,508 / 283 | `stepEqOnePoint_of` 478 / **0** (0) | `stepEqOnePoint'` 1,505 | (F) | `RealizeFacts` 8 |
| `cardIdentity_65` | 3,706 / 1,020 | `cardIdentity65_of` 777 / **0** (0) | `cardIdentity65'` 3,705; `cardIdentity65Deep` 3,702 | (B) | `Card65Facts` 19 |
| `AevalIdentityCondition_3.h0SmulApply` | 4,240 / 1,092 | `h0SmulApply_of` 780 / 3 equation lemmas (0) | `h0SmulApply'` 4,235 | (C) | `StepFacts` 19 |
| `toNNRealGt_2` | 4,244 / 1,095 | `toNNRealGt2_of` 777 / **0** (0) | `toNNRealGt2'` 4,238 | (C) | `StepsFacts` 7 |
| `OnePointMeasurableRealToNNRealTheory.realUniv` | 4,256 / 1,105 | `realUniv_of` 777 / **0** (0); `measurableLtMul'` 0 / 0 | `realUniv'` 4,248 | (C) | `DensityFacts` 6 |
| `spanUnivGtAdd` | 6,199 / 187 | `spanUnivGtAdd_of` 426 / **0** (0) | `spanUnivGtAdd'` 6,198 | (D) | `SpanFacts` 14 |
| `distCardLeAntisymmGt` | 1,742 / 70 | `distCardLeAntisymmGt_of` 519 / **0** (0) | `distCardLeAntisymmGt'` 1,741 | (D) | `LaxFacts` 2 |
| `constCountableGe` | 33 (all in core) | **`Call.constCountableGe'` Mathlib only**: 2 / 1 (`BoundedWeight.logbPrime_2.eq_1`, a definition's equation) (0) | `constCountableGe''` 2 | (E) | — |

Ours outright (no release theorem): `fibreData_mono`, `fibreData_of_approx`, `nonpos_of_forall` (release
`OnePointFibreZModFibreData.mono`, `.algebraMapIdentity_20`), `measurableLtMul'`, `emb_zero`, `emb_one`, and all of (E)
(`call_deriv`, `tail_affine`, `tail_low`, `tail_high`, `measure_of_tails`, `integrable_of_bdd`, `integral_wt`,
`integral_wt_inv`, `wt_inv`, `kernel_on`, `star_formula`, `tails_eq`, `eq_of_mass_le`, `constCountableGe'`).
"Beyond vocabulary" for `h0SmulApply_of`: `AevalIdentityCondition_3.eq_1`, `algebraMapIdentity.eq_1`,
`natDegreeNeEval.eq_1` (unfoldings of definitions in the statement). Every plug lists its fields. Axioms of
`Plug.realUniv'` and `Call.constCountableGe'`: propext, Classical.choice, Quot.sound.

**Consumers** (closure of release theorems; run M3; "plugged" = all eight drop-ins substituted, release leaves in the
Facts; "+ leaves blocked" = additionally the three hLMono leaves `rangeConditionGt`, `OnePointTopPlaceData.stepLePow`,
`existsSub_4` treated as ours):

| consumer | release | plugged | + hLMono leaves blocked |
|---|---|---|---|
| `castGtNeSec` | 8,008 | 7,980 | 7,274 |
| T3 `liftEqLab` | 8,563 | 8,535 | 7,926 |
| T4 `distLePow_6` | 8,293 | 8,265 | 7,559 |
| T5 `Lift.algebIdentity` | 8,144 | 8,116 | 7,410 |
| tower `strictMonoEqUniv` | 8,843 | 8,815 | 8,208 |

The plugged drop is 28 in every consumer (mostly `constCountableGe`'s 31 → 0 plus the glue); the weight is in the
leaves, as expected — owning the three hLMono leaves would remove a further ~610–710 from every lift-family consumer.

**Where the star calculus's 1,105 sits now** (outside core, run M2/M3): `hLMonoFibreGt` 987 (all of it inside
`realUniv`), of which `rangeConditionGt` 597 (373 own among the three leaves), `stepEqOnePoint` 283 (170 own),
`existsSub_4` 148 (148 own), union 915 + ~72 glue (approx/rescale/transport/stab lemmas, 112 shared). Beyond hLMono:
118 (`toNNRealGt_2` 84 own: `aevalIdentityIdentity_90` 11, `mulEqSubringIdentity` 7, `completionIdentityGt_2` 137
shared, …; `distLeCard_10` 4).

## Plain math (numbered, Lean names)

**Vocabulary.** K = F̄_p (`PrimeFieldClosure p`, or any algebraically closed K of char p). M a finite-mass submodule
system (continuous-dimension module, `M.mass` the total rank). `OneCoordFiltration M` = L²-filtrations of M: a complete
CAT(0) cone with scaling a•x, the "box" x ⊞₂ y (sum of filtrations), `radius` (L² norm), `conePairing`.
`frobeniusLimit p N z s`: modify the trivial binary-form bundle M ⊗ O_{P¹} at the points v ∈ N by the filtrations z_v
(`dataOfPoints`, `saturatedFiltration`), take the fibre at s, pull back by Frobenius^f with weights × p^f, divide by p^f,
and let f → ∞ (`frobeniusFiber`). `fibZMod p N z s` is this for N ⊆ P¹(F_p). `OnePointTopPlaceData p L`: (top) L(s), L(s′)
opposite for s ≠ s′ in P¹(F_p); (place) `frobeniusLimit {0,1,∞} L s = L s`. `OnePointInftyCondition L y`: y's pairings
cancel on each pair among L(0), L(1), L(∞). For weights ω on C ⊆ P¹(F_p): with a_v = 2⌊p^e ω_v/2⌋ (`wt`) and
score(f,g) = Σ_{v∈C} min(a_v, 2·ord_{t=v}(g − v f) − a_v) − 2·max deg(f,g) (`matrixIdentityOnePoint`; ∞ via degree
drop), δ = `onePointZMod_7 C ω` = lim_e p^{−e}·max_{coprime (f,g)} score and φ = `onePointZMod_14 C ω` = the eventually
constant value map s ↦ (f:g)(s) of a maximizer (`existsOnePointZMod_2`, Hermite–Padé maximization over F_p[t]).
`onePointZMod_10 N ω = δ` for constant weight, `existsMatrixTrace N ω = φ` for constant weight.

### A. `hLMonoFibreGt` (ours: `Star.hLMono_of`, `Star.hLMonoFibreGt_of`; Facts `HLFacts`, 9 fields)
Statement: for L top-place of mass 1, y_v ∞-admissible (v ∈ C), weights w with w(v) = ω_v on C:
`frobeniusLimit_C (w_v • L_v ⊞₂ y_v) s = δ • L(φ(s)) ⊞₂ frobeniusLimit_C y s`. It is the `fibre` field of
`OnePointFibreZModFibreData p L {y | OnePointInftyCondition L y}` (`hLMono`).
A1. Representation families are exact (field `rep` = `SpecialLinearGroupSubalgebraEndOne.rangeConditionGt`; the `par`
    half from `repOpp` = `valuationSub`, `oppIff` = `IsOpposite.iffStepAddComm`, `repPar` = `matrixIdentityStab`). Below:
    A1a truncation to bounded torus weights (`aevalDistinct_4`, `isFiniteMeasureIdentity`; errors → 0 with the rank of
    the removed piece); A1b at Frobenius level e, round ω to even integers and truncate y (`evenTwoMulStarGt`,
    `distLeCard_36`; error ≤ |C|(2 radius W + 2(1+√mass)), divided by p^e); A1c the integral identity
    (`toNatIdentity` → `univIdentity_5` → `onePointIdentity_19`): move C to finite points by γ ∈ GL₂ (`backOnePointEq`),
    split the modification (`sumIdentity_46`, Birkhoff–Grothendieck: basis of degrees Σn ∓ G, determinant ∏(t−b_v)^{2n_v}),
    score of (f,g) is 2G iff (f:g) = (x:y) else ≤ −2G (`mulBoundInProof_33`), trivialize by g ∈ SL₂(K(t))
    (`nullConditionIdentity`), and the torus weight i shifts by G(2i+1) (`stepMembership_3`), so the fibre at s is
    (2G)·ρ(g(s))·W ⊞₂ (old fibre) and ρ(g(s))·W = L((x:y)(s)) (`valuationIdentity_73`, `aevalAevalEqEvalEval`).
A2. Atomless families are p^{−j}-limits of representation families (field `realize` = `OnePointTopPlaceData.stepLePow`):
    `stepEqOnePoint` builds S from L(0), L(∞) (grading, `existsStepStab`) and L(1) (unipotent with divided powers,
    `existsStab`; integrality `stepBoundInProof_2` from the place condition at every Frobenius power), then on {0,1,∞}
    the rounding error is ≤ ½√mass/p^j (`distLeMul_57`) and the place condition spreads it to P¹(F_p) with factor 3
    (`rangeBoundEqPow`, Lipschitz `distBound_8`): `dist(p^{−j}•S_s, L_s) ≤ (3/2)√mass/p^j`.
A3. Rescaling (field `rescale` = `smulSmulMulInv`): δ(p^j ω) = p^j δ(ω), φ(p^j ω) = φ(ω).
A4. Approximation (field `approx`): an exact identity for L′ with dist(L′_s, L_s) ≤ ε gives the identity for L up to
    (Σω + δ)ε; **ε → 0 is ours** (`fibreData_of_approx`, `nonpos_of_forall`, Mathlib only), and **mono is ours**
    (`fibreData_mono`).
A5. General L (field `existsSub` = `existsSub_4`): embed M ↪ M′ rank-preservingly with an atomless top-place L′
    ε-close to the image of L, ∞-admissibility transported; apply A2–A4 in M′ and pull back by the isometry (field
    `transport` = `appOnePoint_2`). ∎

### B. `cardIdentity_65` (ours: `Star.cardIdentity65_of`; Facts `Card65Facts`, 19 fields)
For a weighted projective model B and an indicator weight γ = 1_I·μ, with point filtrations F(v) = `natDegreeNeEval B γ v`,
common part V = F(e₀) ⊞₂ F(e₁) and hyperplane filtrations H(v):
B1. F(v) = S(v) ⊞₂ ½V with S(v) = ½(F(v) ⊞₂ H(v)) the "setoid" part (`setoidIdentity_2`); the S(v) form a top-place
    family (`setoidGt`, from the model's star-extremality at 3 points `isStarExtremal_indicator`) of mass 1
    (`matrixIdentity_7`), and any y with nonnegative pairings against all F, H is ∞-admissible (`setoidGt_2`) and
    "parallel" to (V, V′) (`ElimInrCondition_2.setoidInProof_7`).
B2. ω•F(v) ⊞₂ y_v = (ω•S(v) ⊞₂ y_v) ⊞₂ (ω/2)•V (`elimHyEq`, parallelism); V leaves the star with weight |N|ω/2
    (`cardIdentity_36`).
B3. The S-star collapses (§A): `fib_N(ω•S ⊞₂ y) s = δ•S(φ(s)) ⊞₂ fib_N y s`.
B4. Recombine: δ•S(φ s) = δ•F(φ s) ⊟ (δ/2)V, so the V-weight is |N|ω/2 − δ/2 = (|N|ω − δ)/2 (δ ≤ |N|ω, `sumBound_6`). ∎

### C. The star calculus (ours: `h0SmulApply_of` / `toNNRealGt2_of` / `realUniv_of`; Facts `StepFacts` 19,
`StepsFacts` 7, `DensityFacts` 6; `measurableLtMul'` ours, Mathlib only)
`AevalIdentityCondition_3 B N s y γ`: `fib_N(F_γ ⊞₂ y) s = R(γ) ⊞₂ fib_N y s` with R(γ) = `aevalIdentity_3` (a field of
the model built from the weight transforms `hom (algebraMapIdentity N) γ`, `hom (completionIdentity N s t) γ`).
C1. One indicator step on a disjoint support (`h0SmulApply`): F_{ωγ+γ′} = ω•F_γ ⊞₂ F_{γ′} (`addIdentity_13`,
    `smulEq`), reassociate in the commuting family `onePointZMod_30` (`topExacts`, `elimInProof`, `exactsInProof_2`),
    apply §B to the γ-part with y′ = F_{γ′} ⊞₂ y (positivity of pairings: `matrixIdentityBox_2`, `matrixIdentityBox`),
    the induction hypothesis to the γ′-part, and R(ωγ + γ′) = R(ωγ) ⊞₂ R(γ′) (`mulEqSubringIdentity`) with
    R(ωγ) = `algebraMapIdentity N ω`•V ⊞₂ δ•F(φ s) (`aevalIdentityIdentity_90`).
C2. Step weights Σ_{k<n} c_k 1_{κ=k} μ by induction on n (`toNNRealGt_2`; base γ = 0, `constIndicatorIdentity`).
C3. Density (`realUniv`): κ(μ) = ⌊γ(μ)/(δμ)⌋ gives |γ − κδμ| ≤ δp on [1,p) (`measurableLtMul'`, ours); both sides are
    Lipschitz in the weight (`distLeReal`, `distLeCard_10`, `distBound_33`), so the defect is ≤ δ·C → 0. ∎

### D. `spanUnivGeMatrixCondition_3`'s own part (ours: `spanUnivGtAdd_of` (`SpanFacts`, 14), `distCardLeAntisymmGt_of`
(`LaxFacts`, 2))
D1. `spanUnivGtAdd`: rows g_α·E of an invertible g are jointly uniform (`mapSumMapMulGt`, `valuationIdentity_2`,
    `iffCardSubmoduleIndep`); each x_α asymptotic to its digit filtration is polar-to-invariants after boxing with the
    entropy filtration (`IsAsymptotic.zMod_3`, 90 own); boxSums of coordinatewise asymptotic families over independent
    coordinates are asymptotic (`spanUniv_16`); then change coordinates (`spanUnivGtSpan`, `subgroupInProof_22`).
D2. `distCardLeAntisymmGt`: dist(d(lim z), lim d z) ≤ √(2(|N|−2)S(S′−S)) + √(S′²−S²) (`distCard_2`, 69 own; S, S′
    the radii) and S ≤ S′ always (`smulContLe`); equal radii force equality.

### E. `constCountableGe` — **ours, Mathlib only** (`Call.constCountableGe'`, 0 release theorems)
E1. On l ∈ [1,p], μ ∈ [1,p): ⌈log_p(l/μ)⌉ = 0 if μ ≥ l, = 1 if μ < l (`kernel_on`, `Int.ceil_eq_iff`, `Real.logb_*`),
    so the star integral is `(p+1)²/2 m(ℝ) l² − 2(p+1)p (a·m)(ℝ) l + 2p²∫a d(a·m) − 2(p+1)(p−1)∫(a−l)⁺ d(a·m)`
    (`star_formula`).
E2. Equal star integrals ⇒ the call functions of a·m, a·m′ differ by a quadratic ⇒ (left derivative, dominated
    convergence, `call_deriv`) the tails differ by an affine function (`tail_affine`) ⇒ a·m = a·m′ + c·Leb|[1,p)
    (`measure_of_tails`, `Measure.ext_of_Ici`).
E3. Masses: m(ℝ) = ∫a⁻¹ d(a·m) gives m(ℝ) − m′(ℝ) = c log p, while c = (p+1)(m(ℝ)−m′(ℝ))/(2(p−1)); since
    log p > 2(p−1)/(p+1) (`Real.lt_log_one_add_of_pos`), c = 0 (`eq_of_mass_le`). ∎ With round 21's `mIdentity3_of`
    (Haar averaging, ours) the whole inversion `mIdentity_3` is now ours.

### F. The realization `stepEqOnePoint` (ours: `Star.stepEqOnePoint_of`; Facts `RealizeFacts`, 8 fields)
F1. L(0), L(∞) are opposite (top condition at 0, ∞), so (`existsStepStab`, field `grading`) there is a grading
    (π_i)_{i∈ℤ} with L(0) at step i/p^j = ⊕_{l≥i} π_l and L(∞) the opposite flag (atomlessness of L(0) makes the
    rounding exact at the lattice points).
F2. P_i := L(1) at step i/p^j; the integrality "(−i−1 choose n)-twisted grading moves P_j into P_{j−n}"
    (field `integral` = `OnePointTopPlaceData.stepBoundInProof_2`, from the place condition at every Frobenius power) and
    its two companions (field `integral'` = `subBound_24`) are exactly what is needed to write P = u(1)·L(0) with
    u(α) = Σ_l α^l U_l, U_l divided-power raising operators, and dually v(β) (field `unipotent` = `existsStab`;
    complements from L(1) ⟂ L(∞), L(1) ⟂ L(0) via `isComplLinearMap`).
F3. Extend to an SL₂(K)-representation (field `extend` = `SubalgebraEndUZeroStabData.stepLePow`); every ∞-admissible
    y is S-stable (`sEqStep_2`, `PairingsCancelAt.symm`). ∎ The small coordinate lemmas `emb_zero`, `emb_one` are ours.

## Corrections to round 21

1. **"Weighted median / barycentre of ends in a tree" is only the degree-0 shadow.** The trace point
   `existsMatrixTrace` / `onePointZMod_14` is the value at s of the maximizing pair (f:g) of a Hermite–Padé problem over
   F_p[t] — the fibre of the maximal destabilizing sub-line-bundle of a rank-2 parabolic bundle on P¹ under Frobenius.
   Constant maps φ give Mumford's weighted-points criterion; but φ can be non-constant (uniform weights on all of
   P¹(F_p): φ = Frobenius-twisted identity, δ ≥ p − 1), which is exactly round 3's star-extremality.
2. **"hLMonoFibreGt is the single sub-lemma with no source" → it splits**: its fibre computation (597) is classical
   (Birkhoff–Grothendieck + HN uniqueness), the realization (283, 170 own) has no source, the atom removal (148) is
   bespoke ultraproduct work. The three leaves cover 915 of hLMono's 987; the other ~72 are the approximation/rescaling/transport/pairing lemmas (now fields of `HLFacts` or ours).
3. **`constCountableGe` is no longer imported**: Mathlib-only proof in (E). With round 21's Haar averaging
   (`mIdentity3_of`), `mIdentity_3` is now provable with 0 release theorems; `measureRealEq`'s only remaining leaf is the
   star formula `univFinsuppEqReal`.
4. Round 21's "star calculus beyond the fibre lemma is elementary" is confirmed and now ours as glue: 118 outside core
   beyond `hLMonoFibreGt`, the right-hand side R(γ) (`aevalIdentityIdentity_90`, `mulEqSubringIdentity`,
   `completionIdentityGt_2`) being the only non-trivial leaves.

## Ranked residue (smallest sub-lemmas carrying the weight)

1. **Realization (no classical source)** — `stepEqOnePoint` now ours as glue; leaves: `OnePointTopPlaceData.stepBoundInProof_2`
   (131 outside / 82 own: the place condition at every Frobenius power ⇒ the binomial integrality
   (−i−1 choose n)·π moves L(1)_β to L(1)_{β−n/p^j}; through `SubAddChooseEqTheory.relLeNotInPrime`,
   `notInPrimeBound_2`), `SubalgebraEndUZeroStabData.stepLePow` (115/68: extend the unipotent data to an
   SL₂(K)-representation), `existsStab` (113/44: divided-power unipotents `IdemStabTheory.appBound`), `subBound_24` (48/14).
2. **Fibre computation (classical, large)** — `RatFuncOnePointTheory.onePointIdentity_19` (313 own): split into
   `sumIdentity_46` (Birkhoff–Grothendieck basis; `InjOnInftyTheory.submoduleEqLinearMap`), `mulBoundInProof_33`
   (score 2G / ≤ −2G: uniqueness of the destabilizing sub-line-bundle), `nullConditionIdentity` (gauge matrix in
   SL₂(K(t))), `stepMembership_3`/`subgroupIffMatrix` (weight shift G(2i+1)). Next to it `existsOnePointZMod_2` (111:
   existence of δ and stabilization of φ, `ExpandEvenTheory.tendstoGtAtTop_32`, `zModIdentity_73` — Langer-type) and the
   truncations `aevalDistinct_4` (120/26), `isFiniteMeasureIdentity` (80/19).
3. **Atom removal** — `existsSub_4` (148 own; `DiracSFiniteTheory.subalgebraGt_3` 119, `valuedLeMultiplicative` 11).
4. `spanUnivGtAdd`'s `IsAsymptotic.zMod_3` (97 / 90 own); `distCardLeAntisymmGt`'s `distCard_2` (69 own;
   `matrixBound_19` 34, `distLeSubmodule_2` 33).
5. Star calculus right side: `aevalIdentityIdentity_90` (183 outside / 11 own), `mulEqSubringIdentity` (181 / 7),
   `completionIdentityGt_2` (137 shared).

## Log
- Start. Read BRIEF, round-21 memo, Log.lean (tools copied to /tmp/r22, renamed `#r22*`).
- Run M0 (5 min): `hLMonoFibreGt` 2,854 / 987 outside core (all through private `hLMono`, 986). hLMono's citations
  (outside core / own): `OnePointTopPlaceData.stepLePow` 818 / 214, `SpecialLinearGroupSubalgebraEndOne.rangeConditionGt`
  597 / 0, `matrixIdentityStab` 151 / 4, `OnePointTopPlaceData.existsSub_4` 148 / **148**, `valuationSub` 129 / 4,
  `OnePointFibreZModFibreData.{smulSmulMulInv 118, approx 112, mono 112, algebraMapIdentity_20 112}`, `appOnePoint_2` 112.
  `cardIdentity_65` 3,706 / 1,020: hLMonoFibreGt 987 (874 own), `sumBound_6` 115, rest ≤ 18.
  `toNNRealGt_2` 4,244 / 1,095: `AevalIdentityCondition_3.h0SmulApply` 1,092 (906 own), `constIndicatorIdentity` 187.
- Run M1 (6 min): hLMono's weight is three blocks (outside core / own among them): the representation computation
  `SpecialLinearGroupSubalgebraEndOne.rangeConditionGt` 597 / 373 (→ `MatrixNumberFieldCondition.evenTwoMulStarGt` 525 →
  `toNatIdentity` 470 → `univIdentity_5` 383 → `RatFuncOnePointTheory.onePointIdentity_19` 319 / 313 own; the
  Hermite–Padé limits `existsOnePointZMod_2` 111; truncation `aevalDistinct_4` 120), the realization
  `OnePointFlagTheory.stepEqOnePoint` 283 / 170 (`OnePointTopPlaceData.stepBoundInProof_2` 131/82,
  `SubalgebraEndUZeroStabData.stepLePow` 115/68, `existsStab` 113/44), the ultraproduct `existsSub_4` 148 / 148
  (`DiracSFiniteTheory.subalgebraGt_3` 128/119). Union 915.
- Lean L0–L5 (each 6–12 s): layers (A)–(E) and plugs compile at the first or second attempt. Final file
  `own-abc/OwnAbc/S07R22Star/Star.lean` compiles (`lake env lean`, 12 s); axioms of `Plug.realUniv'` and
  `Call.constCountableGe'`: propext, Classical.choice, Quot.sound.
- Run M2 (10 min): strict check 0 for all `*_of` except `cardIdentity65_of` / `spanUnivGtAdd_of` (`box.congr_simp`,
  `boxEqTop`, `valueEqZero_3` from `simpa`); drop-in closures; `#r22_deps` of `spanUnivGtAdd` (187: `IsAsymptotic.zMod_3`
  97/90, `spanUnivGtSpan` 86/10, `subgroupInProof_22` 71, `matrixConditionMatrix_2` 55), `distCardLeAntisymmGt`
  (70: `distCard_2` 69 own), block `realUniv` ⊃ `hLMonoFibreGt` 987 ⊃ {597, 283, 148}, realUniv own 118.
- Fix: `simpa` → explicit `rw` with Facts fields (`zeroSmul`, `boxZero`, `invFun`); recompile.
- Run M3 (7 min): strict 0 for `cardIdentity65_of`; `h0SmulApply` deps (cardIdentity_65 883 own, aevalIdentityIdentity_90
  183, mulEqSubringIdentity 181, completionIdentityGt_2 137); `realUniv` deps beyond hLMono (118); consumers plugged and
  with the hLMono leaves blocked (table above).
- Lean: layer (F) `stepEqOnePoint_of` (realization glue) added; run M4 (1 min): strict 0 for `spanUnivGtAdd_of`,
  `stepEqOnePoint_of`, `emb_zero`, `emb_one`, `cardIdentity65_of`; `stepEqOnePoint_of` 478 / 0 beyond vocabulary;
  drop-in 1,505 (release 1,508).
- Final: `Star.lean` (≈1,250 lines incl. 400 lines of copied tools) compiles in 12 s; `audit-output.txt` holds M0–M4.
