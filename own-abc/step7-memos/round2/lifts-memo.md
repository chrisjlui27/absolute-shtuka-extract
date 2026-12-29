# Step 7 round 2, lifts: pieces 1 (digit tower, dense base case) and 4 (Frobenius-limit interpolation)

*Dec 29 2026 (continues a run cut off on Dec 27). Lean: `own-abc/OwnAbc/S07R2Lifts/` in
/home/user/absolute-shtuka-extract (not committed). Each file carries its own audit commands (`#r2_direct` = release
theorems cited, `#r2_proof` = closure beyond the statement's vocabulary, `#r2_size`, `#r2_minusU`, `#r2_union`; same
conventions as round 1's `#audit_direct`/`#audit_proof`). "Ours" = `#r2_direct` empty and `#r2_proof` 0.*

**Status: complete for this round (Dec 29). All Lean files compile; outputs in `S07R2Lifts/audit-output.txt`.**

*Units.* `#r2_size` counts repository theorems with structure projections (the round-1 `#audit_ours` convention);
`#r2_minusU`/`#r2_union`/`#r2_proof` count without projections. Both are given where they differ.

## 0. Bottom line

1. **The tower step is ours** (`Tower.lean`): `cons_of` replaces the release's `submoduleHj` (8,698) by eight named
   facts about lifting models; `towerExists_of` replaces `strictMonoEqUniv` (existence of the good rule tower, 9,474)
   by six. Both 0 beyond the vocabulary. The imported applications reproduce the release sizes (8,695 and 9,472), so
   the weight did not move: it is in the tower-construction leaves (lifting model 7,098, tent lift 9,180, rounding
   8,876, good-of-lift 8,724), which overlap almost completely.
2. **Main structural finding (correction to round 1).** Pieces 1 and 4 are one block, and its core is a single
   theorem: the existence of the good rule tower, `strictMonoEqUniv` (9,474 with projections, 8,843 without). The
   union of all twelve piece-1/piece-4 leaves (`strictMonoEqUniv`, `dense_zero/succ/small`, `numSucc`,
   `submoduleHj`, `combEqAdd_2`, `sizesResPrimes`, `logBoundUnfold`, `evalIdentity_9`, `haveILeRfl`) is 10,494
   (without projections); the whole lift family `arithmeticInProof_60` is 10,860, of which only **2,017 lie outside
   the tower core**. Outside the tower core: `submoduleHj` 13, `numSucc` 104, `dense_zero` 613, `dense_succ` 665
   (166 beyond tower ∪ zero), `dense_small` 142, `combEqAdd_2` 885, `sizesResPrimes` 901 (beyond tower ∪
   `submoduleHj`), `logBoundUnfold` 5, `evalIdentity_9` 19, `haveILeRfl` 52 (the last three beyond tower ∪
   `submoduleHj`). The Frobenius-limit interpolation (piece 4) is therefore not separate weight: it is part of the
   machinery the tower construction uses.
   **The tower core itself** is ≈ 6,600 of lifting-model existence (directional ultralimit of the stable GL action +
   weighted projective model, `massSubgroupZMod`; 5,871 beyond its vocabulary) plus ≈ 2,000 of lift calculus (tent
   lift via `lab`, rounding, good-of-lift). The Frobenius-limit convergence (≈ 1,560) is a smaller block inside it.
3. **`test` (`logBoundUnfold`) is ours** (`Interp.lean`, `test_of`) from six named facts about the Frobenius limit,
   and so is the pairing bound underneath it (`pairing_of`, the r = 0 case of `Ultralimits.distLeMatrix_3`) and the
   radius bound (`fl_radius_le`, release `sumBound_9`, derived from the variational characterisation). Understanding
   of piece 4 now stops at two named facts: (V) the variational characterisation of the Frobenius limit and (Off) the
   off-node bound with the constant |N| − 2 (§3).
4. **Cheap leaves made ours:** `halfDist` (`distInProof_4`), fully ours with no imported fact (`Cone.lean`); `fibre`
   (`logBoundPlaceForm`) ours modulo four structural facts (`Cheap.lean`).

## 1. Status table

| piece | before (round 1) | now | Lean | size before → imported leaves now |
|---|---|---|---|---|
| 1 `cons` (tower facts) | `submoduleHj`, statement only | **ours** `cons_of` from (M) `Lift.mono`, (P) box polarity = (A)+(Pa), (U₀) `liftInProof_2`, (X) exchange, (F), (E), (Pr), (D) | `Tower.lean` | 8,698 → `cons_imported₂` 8,695; leaves: asymBox 8,659, liftMono 4,845, polarOfAsym 4,461, liftUp 4,325, exchange 1,933, upTransport 514, eqvBox 491, fixedOfEqv 147, uniformPair 31 |
| 1 tower existence | inside every piece-1 leaf, unread | **ours** `towerExists_of` from (T0) zero rule good, (T1) lifting model exists, (T2) low-digit lift, (T3) tent lift, (T4) rounding, (T5) good-of-lift | `Tower.lean` | 9,474 → 9,472; T1 7,098, T2 4,653, T3 9,180, T4 8,876, T5 8,724, T0 491; unique parts T3 367, T1 146, T4 118, T5 8 |
| 1 `combEqAdd_2`, `sizesResPrimes` | statement only | measured: +885 / +901 outside the tower core | — | 10,487 / 10,522 |
| 1 dense base case | `numSucc` triangular induction on paper; `zero`, `succ`, `small` not understood | `succ` structure read (§4.2); all measured against the tower core | `Measure2/3.lean` | 9,493 / 10,054 / 4,469 → outside tower: 613 / 665 / 142; `numSucc` 104 |
| 4 `test` | `logBoundUnfold`, not understood | **ours** `test_of` from six FL facts; `pairing_of`, `fl_radius_le` ours | `Interp.lean` | 1,721 → `test_imported` 1,682; leaves V 1,573, Fib 1,612, Off 1,663, Lip 1,220, Ev 559, PH 23 (V/Fib/Off share ≈ 1,550) |
| 4 `lines` | `evalIdentity_9`, statement | plain math §3.5; stops at `TowerConstantsImpl.toNNRealDist` | — | 1,965 (+19 beyond tower) |
| 4 `red` | `haveILeRfl`, not understood | plain math §3.6; stops at `sumLeData` (good reduction of binary-form data) and `rangeBoundOnePointEq` | — | 1,215 (+52 beyond tower) |
| cheap `halfDist` | `distInProof_4`, paper | **fully ours** `halfDist_ours` (only class fields of `RadialMetricAction`, `IsCompleteCAT0`, Mathlib) | `Cone.lean` | 467 → 0 imported (closure 390 = its vocabulary) |
| cheap `fibre` | `logBoundPlaceForm`, paper | **ours** `fibre_of` from `IsRat.smul`, `IsRat.mono`, the residue isometry, `resIdentity` | `Cheap.lean` | 1,072 → `fibre_imported` 1,065; leaves IsRat.smul 803, IsRat.mono 136, isometry 284, resIdentity 282 |
| cheap `fibreSum`, `doublingStep` | `logBoundRed` 1,913, `fibreWide` 2,538 | measured only: 946 / 1,796 beyond the vocabulary | — | not attempted |

## 2. Piece 1: the digit tower (plain math, `Tower.lean`)

Notation. A *lifting model* `O` over a good rule `G` (level j) in a dense residue geometry W with admissible window
(p, η, l); `O.Lift ϱ γ q`: the level-(j+1) rule q is a lift with radius ϱ and weight γ on [1, p). A *good rule tower*
`L`: rules G_0 = 0, G_1, …, each good, with `L.step j`: a lifting model O over G_j in which G_{j+1} is a
window-indicator lift and q_j a tent lift (`IsGoodStep`).

**2.1 `box_selfLe` (ours).** If q, q' are centred equivariant, Le q q, Le q' q', and q(L) ⊞ q'(L) is polar to the
invariants at every uniform L, then Le (q ⊞ q') (q ⊞ q'). Proof: for a uniform pair (E, E') the components are
uniform and independent, and so is (E + E', E'). By the exchange law (X) at the independent pair (E + E', E'):
B(E+E') ⊞ B(E') = (q(E+E') ⊞ q(E')) ⊞ (q'(E+E') ⊞ q'(E')); by the two self-Le's this is
(q E ⊞ q E') ⊞ (q' E ⊞ q' E'); by (X) at (E, E') this is B(E) ⊞ B(E').

**2.2 `towerStep` (ours).** In a good rule tower, with g = G_j pulled up to level j+1 and q = G_{j+1}:
(i) Le g q, by (M) monotonicity of lifts, since g is a lift with ϱ = 1, γ = 0 (U₀) and q one with ϱ = 1, γ = window
indicator ≥ 0; (ii) q ⊞ g is centred equivariant: equivariant by (E), centred = polar by (P); (iii) Le (q⊞g)(q⊞g)
by 2.1, the self-Le's of q and g coming from (M) applied to each with itself. *The release gets (iii) from
`Lift.box` (the box of two lifts is a lift) plus `Lift.mono`; we need only the polarity of the box.*

**2.3 `cons_of` (ours; release `submoduleHj`, statement `PrimeNeZeroCondition_48`).** Transport 2.2 from level j+1 to
the top level n by digit truncation (D): truncations compose, and preserve Le and centred equivariance.

**2.4 `liftBoxPolar_of` (ours).** (P) = (A) the box of two lifts is asymptotic to a digit filtration with bounded
weights (the release's private `Lift.matrixInProof_149`, re-run as `asymBox_imported`) + (Pa) polarity transfers
along asymptotic equality to a digit filtration (`IsAsymptotic.zMod_3`).

**2.5 `towerStepExists`, `towerExists_of` (ours; release `finrankEqSpan`, `strictMonoEqUniv`).** Over a good G:
take a lifting model O (T1); the scaled low-digit extension l·lowDigit(G) is a constant-weight lift (T2); turn it into
a tent lift q (T3, the projective-line `lab` construction at the point 6); round q to a window-indicator lift G' with
the estimate d(shift(ρq), l·G')² ≤ l²/ρ for ρ ≥ 1 (T4, a limit of lifts); G' is good (T5). Start at G_0 = 0 (T0) and
choose one step at a time (`Nat.rec` over subtypes of good rules).

**2.6 Where understanding stops (piece 1, tower).** At T1–T5, which overlap almost entirely (union ≈ 9,470; unique
parts T3 367, T1 146, T4 118, T5 8). Their common core is the lifting-model theory: the stable GL action and its
ultralimit, the weighted projective model, and the Frobenius-limit (`lab`) calculus on P¹ — the same calculus as
piece 4 (§3). Sub-lemmas a human proof needs, smallest first: (T5) a window-indicator lift is good (8 own theorems:
bookkeeping once the lift is in hand); (T4) rounding = a limit argument in a complete CAT(0) space (118); (T1) the
model's existence (146 own; ultralimit + weighted projective model); (T3) the tent lift via `lab` (367 own).
Classification: T1 and T3 are genuinely the framework's own constructions (no classical citation known to us);
T4/T5 are bookkeeping on top of them.

**2.7 Vocabulary vs proof of the tower leaves (`Measure2.lean`).** The weight is proof, not vocabulary: the
statements reach 748–754 release theorems, the proofs the rest.

| leaf | release | closure (w/o proj.) | beyond vocabulary | outside T1 |
|---|---|---|---|---|
| T1 lifting model exists | `massSubgroupZMod` | 6,619 | 5,871 | — |
| T3 tent lift | `LiftingModel.liftEqLab` | 8,563 | 7,809 | 2,090 |
| T4 rounding | `LiftingModel.distLePow_6` | 8,293 | 7,539 | 1,821 |
| T5 good-of-lift | `LiftingModel.Lift.algebIdentity` | 8,144 | 7,396 | 1,671 |
| (M) monotonicity | `LiftingModel.Lift.mono` | 4,520 | 3,772 | — |

T1 has 146 theorems outside T3 ∪ T4 ∪ T5; the tower existence has 2,224 outside T1. T1's proof (MassSubgroupZMod.lean)
is two steps: (a) a directional ultralimit of the stable GL action on the coordinate box sums of G exists
(`subgroupMulAction`, needing the renaming invariance `subgroupZModEqRangeRenaming`), and (b) a weighted projective
model over the limit space, matching the low filtrations at lines and the hyperplane filtrations
(`spanGtFinsuppSingle … measurableSetEqIoc`). Only 515 of T1 (the definition `frobeniusLimit`'s closure) is shared
with the Frobenius limit; 6,104 of T1 is outside it. **So the tower core is the lifting-model theory (ultralimit of
the stable GL action + weighted projective model, ≈ 6,600), plus ≈ 2,000 of Lift calculus (tent/`lab`, rounding,
good-of-lift); the Frobenius-limit convergence (≈ 1,560) is a smaller, separate block inside it.**

## 3. Piece 4: the Frobenius-limit interpolation (plain math, `Interp.lean`)

### 3.1 The objects
K = F̄_p, P¹(K) = `OnePoint K`. For nodes N ⊂ P¹(K) and values z_v (filtrations of the one-coordinate lattice), the
release builds binary-form data (points g_v, rounded truncations of z_v), takes the saturated filtration, its fibre at
s, and the limit along Frobenius twists: `frobeniusLimit p N z s` =: FL_N z (s). The global object
Ξ_{N,z} = `submoduleInProof_34 p N z` lives in the space of filtrations of the binary-form lattice; its fibres are the
FL_N z (s). For a value x at a point s and a global ξ, I_s(x, ξ) = `submonoidEnd.isIntegralToSubring` (an integrated
degree), E(ξ) = `ringHomEqSupport ξ` = ∫ deg(ξ_a) ≥ 0, and Φ_{N,z}(ξ) = Σ_{v∈N} I_v(z_v, ξ) − E(ξ).
`hZImpl p c z σ` = FL at the integer nodes c_i, evaluated at the integer σ.

### 3.2 The six facts (hypotheses of `test_of`), with release names and sizes
| fact | statement | release | size (closure / beyond its own vocabulary) |
|---|---|---|---|
| (V) `FLVar` | Ξ_{N,z} has finite degree; Φ_{N,z}(ξ) ≤ ⟨ξ, Ξ_{N,z}⟩ for finite-degree ξ; Φ_{N,z}(Ξ_{N,z}) = \|Ξ_{N,z}\|² | `submoduleInProof_52` | 1,573 / 560 |
| (Fib) `FLFib` | Ξ_{N,z}(s) = FL_N z (s) | `submoduleIdentity_2` | 1,612 / 879 |
| (Ev) `FLEval` | evaluation at s preserves radius and does not decrease pairings | `matrixIdentityMatrixEq`, `matrixBound_5` | 559 |
| (Lip) `FLLip` | I_s(x, ξ) − I_s(x', ξ) ≤ d(x, x')·\|ξ\|; I_s(0, ξ) = 0 | `subLeDist`, `valueEqZero_29` | 1,220 |
| (Off) `FLOff` | s ∉ N, \|N\| ≥ 2, ξ ≥ \|N\| − 2: ⟨Ξ_{N,z}, η⟩/ξ ≤ I_s(ξ⁻¹·FL_N z (s), η) | `matrixBound_19` | 1,663 / 648 |
| (PH) `ConeHom` | a ≤ 1 ⇒ a⟨x, y⟩ ≤ ⟨a·x, y⟩ in a CAT(0) radial space | `matrixBound_219` | 23 |

(V), (Fib), (Off) share almost everything: (Off) has 47 theorems outside (V) ∪ (Fib), (V) 10 outside (Off) ∪ (Fib),
(Fib) 1. Their common core is the *existence of the Frobenius limit*: the rescaled saturated filtrations of the
Frobenius-twisted data form a Cauchy sequence and converge (`tendstoGtValuationBound`, 1,558, via
`LeOfTendstoOfTendstoSqueezeZeroTheory.cauchySeqInProof` and `labGt_2`). (V) adds only 15 theorems to it (the
variational inequality passes to the limit, `matrixLeOfTendstoOfTendsto`); (Off) adds 52 beyond the convergence of
the global object and of the fibres (`tendstoAtTop_5`, 1,140): `matrixBound_86`, the off-node bound at finite level,
then the limit. The definition `frobeniusLimit` itself reaches 561 (`Measure2.lean`).
The sizes are mostly vocabulary: (V)'s statement alone reaches 938 release theorems, (Off)'s 940. (V) is "Ξ is the
Riesz representer of the concave functional Φ": a Hilbert-space-type variational characterisation, plausibly
citeable in CAT(0)/Hadamard-space form (barycentre/projection theory), but here proved through the Frobenius limit.
(Off) is the real content of piece 4: at a point off the nodes the interpolated value, scaled by 1/(|N| − 2), pairs
with Ξ at least as well as Ξ with itself. The constant |N| − 2 = deg O(|N|) ⊗ K_{P¹} suggests a Riemann–Roch /
splitting-type origin on P¹; we have not read its proof (`LeOfTendstoOfTendstoSqueezeZeroTheory.matrixBound_86`).

### 3.3 The pairing bound `pairing_of` (ours; release `distLeMatrix_3` with r = 0)
Let N, N' be disjoint, |N'| ≥ 2, ξ ≥ |N'| − 2, Ξ = Ξ_{N',q}, H = Ξ_{N,a}, R = |FL_{N'} q (s)|. Then
Σ_{v∈N} (R²/ξ − d(a_v, ξ⁻¹·FL_{N'} q (v))·R) − R(Σ_{t∈N'} |q_t| − R) ≤ ⟨FL_N a (s), FL_{N'} q (s)⟩.
1. R = |Ξ| (Fib, Ev).
2. (V) for H at ξ = Ξ: Σ_{v∈N} I_v(a_v, Ξ) − E(Ξ) ≤ ⟨Ξ, H⟩ ≤ ⟨Ξ(s), H(s)⟩ (Ev) = ⟨FL_{N'} q(s), FL_N a(s)⟩ (Fib).
3. E(Ξ) ≤ R(Σ|q_t| − R): (V) for Ξ gives Σ_t I_t(q_t, Ξ) − E(Ξ) = R², and I_t(q_t, Ξ) ≤ |q_t|·R (Lip at x' = 0).
4. For v ∈ N (so v ∉ N'): R²/ξ ≤ I_v(ξ⁻¹·FL_{N'} q (v), Ξ) (Off with η = Ξ), and Lip gives
   I_v(a_v, Ξ) ≥ that − d(a_v, ξ⁻¹·FL_{N'} q (v))·R.
5. Sum 4 over N and combine with 2, 3. ∎
`fl_radius_le` (ours; release `sumBound_9`): |Ξ|² = Σ_t I_t(z_t, Ξ) − E(Ξ) ≤ |Ξ| Σ|z_t| since E ≥ 0, so
|FL(s)| ≤ Σ|z_t|. `fl_radius`: |FL(s)| = |Ξ| for every s (release `sqEqSqValueNonnegEq`).
*The release's `distLeMatrix_3` also carries a second family r and a mass hypothesis; logBoundUnfold uses r = 0 only,
and the mass hypothesis is unused.*

### 3.4 `test` = `test_of` (ours; release `logBoundUnfold`, statement `PrimeNeZeroCondition_14`)
Data: q(σ) of radius ν ≥ 2, centred, with (from the hypothesis `SumIdentityDistCondition`) the interpolation g of
q(1), …, q(k), k = ⌈l⌉, satisfying (kν)² − 2kS ≤ |g(σ)|² and d(g(σ), k·q(σ)) ≤ 3l/t, S = lo(hi − lo).
Take γ(σ) = g(σ)/k, μ = |g|/k.
1. |γ(σ)| = μ for all σ (`fl_radius`; radius scales, ours `radius_smul'`).
2. d(γ(σ), q(σ)) = d(g(σ), k q(σ))/k ≤ 3l/(tk) ≤ 3/t.
3. G := |g| ≤ kν (`fl_radius_le`), and ν − G/k ≤ d(q, γ) ≤ 3/t ≤ 2, so G ≥ k(ν − 2) and kν + G ≥ 2k(ν − 1);
   with (kν − G)(kν + G) ≤ 2kS this gives kν − G ≤ S/(ν − 1).
4. The nodes 0, −1, …, −(h+1) of a and 1, …, k of q are distinct in F̄_p because h + 1 + k < p (from 2l ≤ p,
   h = ⌈t⁷⌉, k ≤ l + 1, l ≥ t²⁰); ours `intCast_ne`, `nodeSet`, `nodeVal`, `sum_nodeSet` (Mathlib only).
   Apply `pairing_of` with ξ = k ≥ k − 2: G·(Σ_v (G/k − d(a_v, γ(c_v))) − S/(ν − 1)) ≤ ⟨interp(a)(σ), g(σ)⟩, using 3.
5. Divide by k and use (PH): k⁻¹⟨x, g⟩ ≤ ⟨x, g/k⟩. ∎

Audit (`Interp.lean`, Dec 29): `#r2_direct` of `pairing_of`, `fl_radius_le`, `test_of`: 0 release theorems;
`#r2_proof`: `pairing_of` 945 in closure, 0 beyond the vocabulary; `test_of` 945, 0 beyond; axioms propext,
Classical.choice, Quot.sound. `test_imported` (our proof on the release's six facts) has 1,682 theorems against
`logBoundUnfold`'s 1,721 (38 of the release's closure are no longer used: `sumBound_9`'s and
`sqEqSqValueNonnegEq`'s own routes and the `r`-family of `distLeMatrix_3`). The weight now sits in the shared core of
(V)/(Fib)/(Off) (≈ 1,550), i.e. in the existence of the Frobenius limit. Output: `audit-output.txt`.

### 3.4a Where (Off) stops
`matrixBound_19` = limit along Frobenius levels (`matrixBound_86`) of the finite-level bound `matrixBound_218`, which is
`geOfTendstoEventuallyGtAtTopLe` for the binary-form data at that level: a limit over truncation degrees q of
`matrixBound_224`, whose content is the lattice identity `invNeZeroLowEq`: at truncation q,
low(0) ⊞ ξ⁻¹·(degree-q sections of the saturated filtration) = low(ξ⁻¹·fibre at s), for s off the k nodes and
ξ ≥ k − 2. This is where the constant k − 2 enters: a statement about binary forms of degree q vanishing to prescribed
orders at k points of P¹ and their value at a further point (Lagrange-interpolation / degree count on P¹). It is
classical in flavour (sections of O(q) on P¹ through k points) but stated for filtrations; we have not written it.

### 3.5 `lines` (`evalIdentity_9`, plain math; not written)
For the level-j tower pair (G_{j+1}, G_j), q(σ) = lo·(G_{j+1}(E₁ + σE₂) ⊞ G_j(E₂)).
1. |q(σ)| = lo·√((2j+1)w), w = windowMass η: Pythagoras for the box of the two fixed filtrations
   (`powEqMatrixIdentity`, from the tower fields |G_j|² = jw).
2. q(σ) is centred (each G_j is centred at a uniform variable).
3. The k-node interpolation of the q(i + 1) satisfies (k|q|)² − |g|² ≤ 2k·lo(hi − lo), and g/(k·lo) is within
   η√(2w)/k of the geodesic interpolant G(1 − 1/k)(E₁ + σE₂) ⊞ G(1/k)(E₂) (`TowerConstantsImpl.toNNRealDist`, one
   field-level fact about tower constants and the Frobenius limit).
4. Triangle inequality along the geodesics G_j → G_{j+1} (`distEqMul`: d(G_j(α), G_j(β)) = |α − β|√w) and numerics
   (η√2 ≤ 1, √w ≤ 1/t) give d(g, k q(σ)) ≤ 3l/t.
5. Transport to the residue model by the isometry `S.evalEqZero_2`, which commutes with interpolation (`appIncGt`).
**Stops at** `toNNRealDist` (3): it is the interpolation estimate inside the tower construction (shared closure; only
19 theorems of `evalIdentity_9` lie outside the tower core).

### 3.6 `red` (`haveILeRfl`, plain math; not written)
For global filtrations z_v of integer step within R, the binary-form data E = `dataExtIff z R` at the integer nodes:
1. Good reduction of saturated data (`ScaleRegime.sumLeData`, from the degree condition's `goodReduction` field):
   outside a t_c-fraction of window primes, d(red E(x), E'(x)) ≤ t_c for every residue datum E' with the same points
   and values red z_v, at every x off the nodes. Needs 2HR·log ≤ λ^5, Σ D(z_v) ≤ J⁴.
2. Off the nodes mod p: Q ≢ node mod p for the good primes (`dataInProof_3`, a divisibility condition `hdvd`).
3. The residue datum's fibre at (Q, 1) is the interpolation: E'(Q, 1) = hZImpl p (nodes) (red z) Q
   (`rangeBoundOnePointEq`: F_p-rational data are fixed by Frobenius, so the Frobenius limit is the data's own fibre).
4. Lipschitz: d(hZImpl(red z), hZImpl(x)) ≤ Σ d(red z_v, x_v) (`distBound_19`).
5. Triangle inequality, t_5 ≤ 1. ∎
**Stops at** (1), whose content is the degree condition (an input of abc's statement, `NumberFieldAlgebraMapCondition`
field) plus 591-theorem bookkeeping, and (3)–(4), inside the Frobenius-limit framework (shared with the tower core;
only 52 theorems of `haveILeRfl` lie outside it).

## 4. Dense base case (`numSucc` and its inputs): measured; structure read, not written

**4.1 Sizes (`Measure2.lean`).** The release assemblies, with their inputs as hypotheses:

| leaf | closure | beyond its vocabulary | outside the tower core `strictMonoEqUniv` |
|---|---|---|---|
| `numSucc` (triangular induction + conversion) | 8,947 (w/o proj.) | 8,181 | 104 |
| `powZeroOneMul` (zero, k = 0) | 4,343 | 3,270 | 49 |
| `lamBound_25` (succ, the contraction step) | 2,365 | 1,448 | 95 |
| `admRound` (small, diagonal → global lift) | 1,010 | 415 | 122 |
| `hbaseOrder` (num) | 30 | — | 23 |

The statements share one vocabulary (917 theorems: tower constants, IsRat, the residue families). `numSucc`'s
8,181 beyond the vocabulary is the tower existence: its proof builds the *high-window* tower family
`T.high p := (strictMonoEqUniv …).some` (NumSucc.lean l. 26). Round 1's 9,493 / 10,054 / 4,469 for
`dense_zero/succ/small` counted these assemblies *with all their inputs plugged in*; the plugged-in versions are
measured against the tower core in `Measure3.lean` (§4.3).

**4.2 Plain math of the base case (structure).** `EqvMvPolynomialCondition T k j` (NameIsRat.lean): local equivariant
rules y_p at level j, at all but a 9m^k ε-fraction of window primes within m^k √(tε) λ of both λ·G_j(low window
η = t⁻²) and λ·G_{(j−k)..j}(high window η + 2/b), of radius ≤ 2m^k ελ, and for every V of size ≤ size(2n + 50 − k) a
global u with IsRat(6m^k λ t², 3m^k λ^255) reducing to y_p at V. (ε = `inlEqOne`, m = `mvPolynomialInProof_4` ≥ 202b.)
1. `numSucc` (read, round 1): induction on k ≤ j ≤ n; zero ⇒ (0, j); succ: (k, j+1), (k, j) ⇒ (k+1, j+1); small:
   (j, j) ⇒ global lift of G_j at small V; then rename V into the size-z statement.
2. `lamBound_25` (succ), read this round at the level of its 13 named inputs: from y (level j+1) and y′ (level j)
   at step k: (a) form the θ-combination y₄ of y and y′ (`PrimeNeZeroCondition_37`, θ = λ(2 − η′/2)); (b) take global
   lifts u₁ of y and u₀ of y′ on an independent uniform pair B = (X, Y) at sizes 1 and 2n + 50 − k; (c) combine them
   into one global u whose local values b_p are within 12m^kελ of y₄ (`SubringArithmeticCondition_8`, via
   `accAdm`); (d) project b_p to an equivariant rule Y_p (`PrimeNeZeroCondition_12`); (e) Y has global lifts at
   step k+1 (`SubringArithmeticCondition_4`); (f) the two window comparisons for Y at step k+1 follow from those of
   y, y′ and the windows' distance estimates (`PrimeNeZeroCondition_31/42/26/13`), with the error multiplied by m
   (the "contraction": m^k → m^{k+1}, the numerics `addLePow_12`). Its own proof is glue + numerics (95 theorems
   outside the tower core, most of them in `addLePow_12` and `lamBound_14`).
3. **Where understanding stops**: the named inputs (a), (c), (d) and the window comparisons (f) — `hyZMod`,
   `hyZMod_2`, `hGStep_2`, `zModAbel`, `accAdm`, `valuationIdentitySize`, `succPre` — whose proofs run mostly through
   the tower core (each has ≤ 66 theorems outside it, §4.3). Classification: the base case is a layer of ≈ 600
   theorems of window comparisons and numerics on top of the tower core; the genuinely new mathematics is the tower
   core itself. Not written in Lean this round (13 named inputs for `succ`, 9 for `zero`; writable as an assembly the
   way round 1 did `levelInduction`, but it would not move the imported weight).

**4.3 Plugged-in versions** (`Measure3.lean`, rebuilt exactly as round 1's `LeafAudit.lean`): `dense_zero` 9,493,
`dense_succ` 10,054, `dense_small` 4,469 (with projections; round 1's numbers reproduced). Outside the tower core:
613, 665, 142; `dense_succ` beyond tower ∪ `dense_zero`: 166. The inputs of `succ` outside the tower core:
`hyZMod` 17, `hyZMod_2` 54, `hGStep_2` 66, `zModAbel` 2, `tEqSupport` 9 (small's input), `submoduleZMod_54` 1 (zero's
input). **So the dense base case is ≈ 600–700 theorems of its own per step on top of the tower core**, spread over
its named inputs; none of them is individually large.

## 5. Cheap leaves

**`halfDist` (`Cone.lean`, fully ours).** In a complete CAT(0) space with radial action: ½y is the midpoint of 0 and
y (radial axioms give d(½y, 0) = d(½y, y) = |y|/2; the CAT(0) axiom's midpoint m satisfies d(½y, m)² ≤ 0). The CAT(0)
inequality at z = x then gives 4d(½y, x)² ≤ 2|x|² + 2d(y, x)² − |y|². With E = e²/c and 2|x| − |y| ≥ c/2:
4(|x| − |y|/2 + E)² − (2|x|² − |y|² + 2e²) = 2(|x| − |y|)² + (4(2|x| − |y|)E − 2e²) + 4E² ≥ 0. *Correction to round 1:
the cone identity (F1) is not needed; the CAT(0) inequality suffices.* Audit: 0 cited, 390 in closure, all vocabulary.

**`fibre` (`Cheap.lean`, ours from four facts).** T = 2 + ⌈t⁷⌉/2, N = T·lo. Rescale the global h of `fibreSum` by
1/N (IsRat scales and is monotone; N ≥ 1); at a good prime, `averaging` gives d(T⁻¹Z, q(Q)) ≤ 3lo(u + t⁻⁸); transport by
the isometry (commutes with scalars) and reduction (commutes with scalars); triangle inequality and
14/lo + 3t⁻⁸ ≤ u/2 (ours, `numerics`). Facts: `IsRat.smul`, `IsRat.mono`, `distIdentity_8`+`isometryDistEqEq`,
`resIdentity`. Audit: 0 cited; `#r2_proof` lists 3 beyond the vocabulary, all auto-generated definitional
equations (`lo.eq_1`, `arithmeticInProof_22.eq_1`, `toNNRealSubmodule_2.eq_1`, from `rw [lo]` etc.), so 0 real
theorems; `fibre_imported` 1,065 vs `logBoundPlaceForm` 1,072. Two fixes were needed to the Dec 27 draft (a
`beta_reduce` before rewriting under the almost-all-primes binder, and the explicit prime in `resIdentity`).

## 6. Corrections to round 1 and to STEP7.md
1. (Sizes) The piece-1 and piece-4 leaves are one block (union 10,494 without projections), 8,843 of it the tower
   existence; round 1's per-leaf sizes (8,698 … 10,522, 1,215 … 1,965) are not separate weights. STEP7.md residue
   items 1 and 4 should be restated as: "the good rule tower exists (8,843), plus ≈ 2,000 of dense-base-case and
   window-prime bookkeeping on top of it".
5. (Dense sizes) `powZeroOneMul`, `lamBound_25`, `admRound` alone are 4,343 / 2,365 / 1,010; round 1's 9,493 /
   10,054 / 4,469 are the versions with all inputs plugged in (both are correct for what they measure).
6. (Piece 4 is not "Frobenius limit from the mass") `logBoundUnfold` reduces to the variational characterisation and
   the off-node bound; `Ultralimits.distLeMatrix_3` is a 5-line consequence of six framework facts (§3.3).
2. (`halfDist`) needs no cone identity (§5).
3. (`test`) The pairing lower bound does not use the mass of the geometry (`hM` is unused in `distLeMatrix_3`); its
   content is the variational characterisation (V) and the off-node bound (Off).
4. (`cons`) The release's route through `Lift.box` (box of two lifts is a lift) is more than needed: polarity of the
   box suffices (§2.2).

## 7. What still resists, ranked by weight (smallest sub-lemma a human proof needs, and why)
1. **Lifting-model existence (T1, `massSubgroupZMod`, 6,619; 5,871 beyond vocabulary).** Sub-lemmas: (a) a
   directional ultralimit of the stable GL action on the coordinate box sums exists (`subgroupMulAction`, given
   renaming invariance); (b) a weighted projective model over the ultralimit with the line/hyperplane matching
   (`spanGtFinsuppSingle.measurableSetEqIoc`). Why it resists: genuinely the framework's own construction; no
   classical citation known to us. This is the single largest block of step 7's lift family.
2. **Lift calculus over a model (T3 tent lift `liftEqLab` +2,090 beyond T1, T4 rounding +1,821, T5 good-of-lift
   +1,671, largely shared).** T5 is bookkeeping (fields of `IsGoodRule` from the lift's fields; 8 theorems of its own);
   T4 is a limit of lifts in a complete CAT(0) space (`existsLift_2`, `liftGt`); T3 is the projective-line `lab`
   construction (367 of its own). Writable as layers like `towerExists_of` if wanted; the weight would stay in T1.
3. **Frobenius-limit existence (≈ 1,560, `tendstoGtValuationBound`)**: the rescaled saturated filtrations of the
   Frobenius-twisted binary-form data converge. Then (V) +15, (Off) +52 (finite-level off-node identity
   `invNeZeroLowEq`, §3.4a, classical in flavour).
4. **Dense base case on top of the tower (≈ 600–700 per step)**: window comparisons (`hyZMod`, `hyZMod_2`,
   `hGStep_2` ≤ 66 each outside the tower) and numerics; bookkeeping.
5. **Window-prime glue**: `combEqAdd_2` (+885) and `sizesResPrimes` (+901): local tower families at every window
   prime, built by `strictMonoEqUniv` at each prime; not read this round.
6. **Piece 4 remaining**: `lines` stops at `TowerConstantsImpl.toNNRealDist` (19 outside the core), `red` at
   `sumLeData` (good reduction; uses the degree condition of abc's statement) and `rangeBoundOnePointEq` (52 outside).
7. Cheap leaves not attempted: `fibreSum` (`logBoundRed`, 946 beyond vocabulary) and `doublingStep` (`fibreWide`,
   1,796 beyond vocabulary): glue plus numerics, but larger than round 1 suggested.
