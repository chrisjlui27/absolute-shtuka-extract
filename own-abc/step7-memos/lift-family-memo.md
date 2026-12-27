# Step 7, part A: the lift family (level-2 treatment)

*Dec 27 2026. Part A of the step-7 pass. Lean 4.34.1, built extract, `lake env lean <file>` only.*

Files (repo `/home/user/absolute-shtuka-extract`, branch `claude/project-thread-wp3h5f`, not committed):
- `own-abc/OwnAbc/S07Lifts/LiftFamily.lean`: our Lean (sections 1–5), the applications to the release (section 6), the
  audit commands, and `#print axioms`.
- `own-abc/OwnAbc/S07Lifts/LeafAudit.lean`: one `#audit_ours` line per imported leaf, plus release comparisons.
- `own-abc/OwnAbc/S07Lifts/audit-output.txt`: the audit output from both files (both exit 0, no `sorry`, axioms
  `propext, Classical.choice, Quot.sound`).

## 0. Bottom line

1. **Ours.** `liftFamily_of : (21 named inputs) → MaxLogCondition` and
   `rootPrimeData_of : PrimesResidueData → CardSizesCondition → MaxLogCondition → LogCardCondition_4` compile. The
   level induction (e) is ours: `levelInduction : LevelZeroLift → ArithmeticCondition_76`. It replaces the release's
   `leastSymDistinct`, and with it the release's `mulBoundInProof_20` (dyadic size induction), `oneLeLog`,
   `addBound_51`, `arithmeticInProof_23` (monotonicity) and the scale-regime facts of `lamBound_14`
   (`lamNonneg`, `mulLePow_2`, `aevalIdentity_9`, …). The parameter package `logScaleData_of` (the release's
   `containsSpecialLinearMax` + `logLeT_2`) is ours. None of our theorems cites a release theorem (`#audit_direct`: 0).
2. **The audit standard needs one refinement (Correction 1).** `#audit_ours` of our theorems is not 0: 230
   (`isRatVal_mono`), 235 (`levelInduction`), 771 (`liftFamily_of`), 576 (`rootPrimeData_of`). Every one of these
   theorems sits in the closure of the statement's own vocabulary, except for field projections of the hypotheses'
   Prop-structures (`IsRat.fin`, `NatAbsMinCondition.ok`, `Bd.le`, …: 2–9 per theorem, listed in audit-output.txt).
   Cause: the metric and cone structure on filtrations is *defined* with release theorems inside it. The bare
   statement `MaxLogCondition` already has 573 release theorems in its closure, and `ArithmeticCondition_76` has 226.
   Any statement about `dist` on filtrations therefore has a nonzero `#audit_ours`. I added `#audit_direct` (in our
   file): it treats release definitions, instances and projections as leaves, and lists the release theorems a proof
   cites. For our theorems it gives 0. For an `_imported` application it gives exactly the list of leaves.
3. **Imported, measured.** Our assembly applied to the release's inputs, `liftFamily_imported`, has 11,765
   repository theorems. The release's `arithmeticInProof_60` has 11,771, and the ledger records 11,772. Making the
   level induction ours removes only 6 theorems, because everything else it used is shared with the leaves.
   `rootPrimeData_imported` has 11,971. The weight is not in the assembly. It sits in four overlapping leaves:
   the dense-geometry base case (`dense_succ` 10,054, `dense_zero` 9,493, `numSucc` 9,595), the conclusion over
   window primes (`sizesResPrimes` 10,522), and the tower facts (`submoduleHj` 8,698). These five share most of their
   closure: the tower construction (`GoodRuleTower`, lifting models), the Frobenius-limit interpolation, and the
   CAT(0) cone and measure framework.

## 1. Status table

Sizes are repository theorems in the leaf's closure (`#audit_ours`, `audit-output.txt`). Each includes its own
statement's vocabulary: 226–573 for statements about filtrations, about 0–30 for pure numerics. The leaves overlap
heavily, so the sizes do not add up. "Paper" means we have the argument written in plain math, here or in an
earlier memo. "Statement" means we understand what it says but have not read the proof.

### Ours (0 release theorems cited, `#audit_direct`)

| name | plain math | `#audit_ours` (statement vocabulary) |
|---|---|---|
| `dyadic` | If P(r, z) holds on [10Δ, 30Δ] for every r, and P(r, z/2 + Δ) ⇒ P(r+1, z) for z ≥ 30Δ, then P(r, z) holds for 10Δ ≤ z ≤ 30Δ(5/3)^r | 0 |
| `floorExpHalf` | Q = ⌊e^{z/2}⌋ has Q ≥ 1 and z/2 − 1 ≤ log Q ≤ z/2 | 0 |
| `errRec`, `degRec` | e + r·5xu ≤ (5Rx − 4)u and L + r·2xL ≤ (2Rx − 1)L for x ≥ 1, e ≤ u, r ≤ R − 1 | 0 |
| `cover` | 2J ≤ 30Δ(5/3)^N for N = ⌊2 log J + 3⌋, since e^{1/2} ≤ 5/3 | 0 |
| `kappa_bounds` | 0 ≤ κ ≤ λ, where κ = (1 + 3/√t)·λ(1 − η/4)·log((1 + η/2)/(1 − η/4)), η = t⁻², t ≥ 16 | 0 |
| `params` | in the scale regime: 16 ≤ t ≤ λ, Δ ≥ 1, 0 ≤ κ ≤ λ, n(Δ + 1) ≤ λ, n ≤ λ, λ^530 ≤ J | 2 (class-field projections) |
| `degBudget` | κ i w + h ≤ J²/2 for i ≤ n ≤ λ, w ≤ 2J, h ≤ λ^257 | 0 |
| `isRatVal_mono` | "lifts at size z with error ε and degree D" is monotone in ε, D | 230 (vocabulary) |
| `levelInduction` | sub-lemma (e), §2 below | 235 (vocabulary 226 + 9 projections) |
| `liftFamily_of` | the assembly of `MaxLogCondition`, §2.4 | 771 (vocabulary 573 + …) |
| `logScaleData_of` | the parameter package at b = maxInProof_5 n, C = 530b, c₀ = 2000 | 0 |
| `rootPrimeData_of` | `LogCardCondition_4` from lifts, residue data and root-prime construction | 576 |

### Imported leaves of the lift family (hypotheses of `liftFamily_of`)

| hypothesis | release | plain math | status | size |
|---|---|---|---|---|
| **(a)/(b) local geometry in one residue model** ||||
| `halfDist` (_55) | `distInProof_4` | in a CAT(0) cone: d(y, x) ≤ e, c/2 + e ≤ \|x\| ⇒ \|y\|/2 − e²/c ≤ \|x\| − d(½y, x). Proof: the cone identity 4d(½y, x)² = 2\|x\|² − \|y\|² + 2d(y, x)², then algebra | imported, **paper** (given the cone identity F1) | 467 |
| `test` (_14) | `logBoundUnfold` | a test filtration γ(σ) of constant radius μ, within 3/t of q(σ), with μ(Σ_v(μ − d(a_v, γ(v))) − lo(hi − lo)/(ν − 1)) ≤ ⟨interp(a)(σ), γ(σ)⟩ for every centred family a on k = ⌈t⁷⌉ + 2 nodes | imported, **not understood** (rests on `Ultralimits.distLeMatrix_3`, a pairing bound for the Frobenius-limit interpolation from the mass) | 1,721 |
| `two` (_56) | `algebraicClosureZMod_3` | interpolation through k + 2 nodes is within k·r of z₀ ⊞ z₁ when the other values have radius ≤ r | imported, **paper** modulo two framework facts: two-point interpolation equals ⊞, and interpolation is 1-Lipschitz in each value | 1,188 |
| `lines` | `evalIdentity_9` | the sheared tower filtrations q(σ) = lo·(G_{j+1}(E₁ + σE₂) ⊞ G_j(E₂)) have radius s_j = lo√((2j+1)w), mean 0, and their interpolation over ⌈l⌉ nodes has radius² ≥ (⌈l⌉s_j)² − 2⌈l⌉·lo(hi − lo) and lies within 3l/t of ⌈l⌉·q(σ) | imported, **statement** | 1,965 |
| `cons` (_48) | `submoduleHj` | G_j ≤ G_{j+1}; G_{j+1} ⊞ G_j is centred equivariant and stable under Le | imported, **statement only**: the proof is the tower construction (`GoodRuleTower.step`, `LiftingModel.Lift.box`) | **8,698** |
| `pairing` (_77) | `unfoldCons` | from `cons`: ⟨q(σ), q(0) ⊞ q(−1)⟩ = 2s_j² − lo²w and d(q(0) ⊞ q(−1), 2q(σ))² = 2lo²w | imported, **paper** (read, §3.2) | 1,979 |
| `radiusLoss` (_90) | `htposFactorialBound` | from `test` and `halfDist`: Σ\|a_v\| − \|interp(a)(σ)\| ≤ sumIdentity_36 (the radius lost by the interpolation) | imported, **paper** modulo `test` (pairing with γ plus Cauchy–Schwarz) | 570 |
| `averaging` (_101) | `submoduleEvalIff` | unipotent averaging (b): the normalised weighted interpolation (weights 1, 1, ½, …, ½, normaliser 2 + ⌈t⁷⌉/2) of the ⌈t⁷⌉ + 2 sheared translates is within 3·lo·(t^{−11/2} + t^{−8}) of q(σ) | imported, **structure read**; the numerics (`powLeSubmonoid_2`, `expBound_8`) not re-derived | 809 |
| **(c) globalisation and radius doubling** ||||
| `budget` | `logBoundLtOfLtOfLe` | numerics: s_j ≥ 10, lo·ε + 6 ≤ s_j/5, (s_j + loε + 14)·sumIdentity_36 ≤ (1 + 3/√t)lo²w | imported, arithmetic (**paper**) | 9 |
| `window` (_6) | `arithmeticLeRfl_5` | in the scale regime every window prime gives an admissible window (p, η = t⁻², λ) with n ≤ t, t^20 ≤ λ | imported, **paper** (parameter check) | 12 |
| `onePoint` (_7) | `arithmeticLeRfl_4` | from the induction pair U (lifts y₁ of G_{j+1} and y₂ of G_j), k global translates z_v (finite step, integer steps ≤ λ², \|mean\| ≤ 2, within 2 of the scaled y_v) with Σ D(z_v) ≤ N·lo·(D₁ + D₂ + λ⁵), whose y_v reduce to the local U.x(p, v) | imported, **statement** | 1,201 |
| `red` | `haveILeRfl` | interpolating global z_v at the rational point Q/1 commutes with reduction at all but 2λ⁻¹ of the window primes, error ≤ Σ_v d(red z_v, x_v) + 1 | imported, **not understood** (q-adic continuity of the Frobenius-limit interpolation) | 1,215 |
| `fibreSum` (_98) | `logBoundRed` | glue: `window`, `onePoint`, `red`, `lines`, `radiusLoss`, `budget` ⇒ a global h close to the local interpolation of the scaled U.x at Q (_13) | imported, **structure read**: glue plus numerics, writable | 1,913 |
| `fibre` (_97) | `logBoundPlaceForm` | glue: rescale h by 1/(N·lo), then apply the triangle inequality with `averaging` ⇒ a global w within ε₁ + ε₂ + 3.5u of G_{j+1}(E₁ + QE₂)-tower ⊞ G_j(E₂) (_11) | imported, **paper** (read in full; writable given IsRat.smul and the isometry facts) | 1,072 |
| `doublingStep` (_89) | `fibreWide` | radius doubling (c): from lifts of G_{j+1} at size z/2 + Δ and of G_j at size z − log Q, Q = ⌊e^{z/2}⌋, a lift of G_{j+1} at size z, error ε₁ + ε₂ + 4u, degree D₁ + D₂ + κ log Q + λ^219 | imported, **paper** at the level of §3.3 | 2,538 |
| **(d) base case** ||||
| `num` | `hbaseOrder` | numerology of the two windows (low η = t⁻², high η + 2/b) at every window prime | imported, **statement** | 30 |
| `zero` | `powZeroOneMul` (9 inputs) | column induction, start k = 0: for each j ≤ n a local equivariant rule close to λ·G_j(low) and to λ·G_{j..j}(high), plus a global lift of it at small V | imported, **not understood** | 9,493 |
| `succ` | `lamBound_25` (14 inputs) | column step (k, j+1), (k, j) ⇒ (k+1, j+1), contracting the error by the factor m = mvPolynomialInProof_4 ≥ 202b (the "fixed-point iteration") | imported, **not understood** | 10,054 |
| `small` | `admRound` | diagonal (j, j) ⇒ a global lift of G_j for small V, error t^{−a}, degree λ^256 | imported, **not understood** | 4,469 |
| `baseCase` (_91) | `numSucc` | triangular induction over k ≤ j ≤ n (elementary, read), then conversion of the V-lift into the size-z statement on [Δ, 30Δ] by renaming (`injectiveIdentity_2`) | imported; the induction is **paper**, the conversion is **statement** | 9,595 |
| **(e) levels, and the conclusion** ||||
| `levelZero` | `arithmeticInProof_30` | the zero filtration lifts G₀ = 0 at every size (error t⁻⁶, degree 1) | imported, **paper** (G₀ = 0, red 0 = 0, D(0) bounded) | 842 |
| (level induction) | `leastSymDistinct` | | **ours** (`levelInduction`) | release version: 880 |
| `conclude` (_72) | `sizesResPrimes` | from all levels at all sizes: fix the scale-regime instance (m = maxInProof_18, al = b − 1, be = 530), build the local tower families at every window prime (`combEqAdd_2`), apply the levels | imported; the parameters are **paper**, `combEqAdd_2` is **statement only** | **10,522** |

### Imported inputs of `rootPrimeData_of`

| hypothesis | release | plain math | status | size |
|---|---|---|---|---|
| `PrimesResidueData` | `primesRes` | from the lifts at the scales cardFactorialLinearIndependent(½, t⁻², t^b): per-prime residue data ζ, ζ′ with the large-error bound and the side data at window primes [J¹⁰, 2J¹⁰] | imported, **statement** | 602 |
| `CardSizesCondition` | `castNonnegLog` + 5 inputs (`leTransPrimes`, `hzErr`, `hzCastNonneg`, `logPowBound`, `powBoundLog`, `logTpos`) | root-prime data with prescribed sizes 𝔖: rename, scale and ⊞-sum the lifts (7.6.8 of step7-lift-family.md) | imported, **structure read** (7.6.8), not re-derived | 2,457 (castNonnegLog alone 584) |

Release comparisons: `topSizes` 763 (pure glue: equal to its vocabulary); `arithmeticInProof_60` 11,771;
`arithmeticCondition_10` 2,470 (glue plus the two inputs above).

## 2. Plain math written here (numbered, with Lean names)

Notation. t = `sumIffAeval s`, λ = `s.lam`, J = `s.J`, Δ = `s.logSubIff n 10` = log⌈J^{10(n+4)+20}⌉,
κ = `valuationIdentity_5 s`, R = 2 log J + 4, u = `arithmeticInProof_22 t` = t^{−11/2}, e_a = `erImpl s a` = t^{−a},
L = λ^256. "Lift(j, z, ε, D)" is `IsRatValuationIdentityCondition d 𝒮 (G_j) z ε D`: for every uniform variable of
size z there is a global filtration y with D(y) ≤ D whose reductions at all but an ε-fraction of window primes are
within ε of the local G_j.

### 2.1 Parameters (`params`, `kappa_bounds`, `degBudget`, `cover`)

From T ≤ t, t^al ≤ λ, λ^be ≤ J, log J ≤ t, with T = 10⁶(m+1)³, n ≤ m, al ≥ 2 and be ≥ 530:
1. t ≥ 10⁶ ≥ 16, and t ≤ t^al ≤ λ. Also λ^530 ≤ λ^be ≤ J.
2. Δ ≥ log J ≥ 1, and Δ ≤ log 2 + k log J ≤ 1 + kt with k = 10n + 60. Since n(k + 2) ≤ 72(m+1)² ≤ T ≤ t, we get
   n(Δ + 1) ≤ t² ≤ λ.
3. κ ≤ λ: windowMass(η) = log((1 + η/2)/(1 − η/4)) ≤ (3η/4)/(1 − η/4) ≤ η, and 1 + 3/√t ≤ 2, so
   κ ≤ 2λη ≤ λ/128. Nonnegativity holds because the ratio is ≥ 1.
4. κ·n(Δ + 1) + λ^219 ≤ λ² + λ^219 ≤ L. Also κiw + h ≤ 2λ²J + λ^257 ≤ J²/2, because 8λ^258 ≤ J.
5. N = ⌊2 log J + 3⌋ satisfies N ≤ R − 1 and 2J ≤ 30Δ(5/3)^N, since e^{N/2} ≥ e·J.
6. 2e₆ ≤ u (as 2/√t ≤ 1), e₅ = √t·u, and 5R^i u ≤ e₅ for i ≤ n by the hypothesis 5R^n ≤ √t. Also
   2R^i L ≤ √t·L ≤ λ^257.

### 2.2 Sub-lemma (e): the level induction (`levelInduction`)

**Claim.** For j ≤ n and 10Δ ≤ z ≤ 2J: Lift(j, z, (5R^j − 4)u, κjz + (2R^j − 1)L).

*Inputs.* (Z) Lift(0, z, e₆, 1) for all z ≤ 2J: the zero filtration (`levelZero`). (B) Lift(j, z, 2e₆, L) for
Δ ≤ z ≤ 30Δ (`least` = SubringArithmeticCondition_12). (D) Radius doubling (SubringArithmeticCondition_10): for
30Δ ≤ z ≤ 2J, ε_i ≤ e₅ and D_i ≤ J²/2, Lift(j+1, z/2 + Δ, ε₁, D₁) and Lift(j, z − log Q, ε₂, D₂) give
Lift(j+1, z, ε₁ + ε₂ + 4u, D₁ + D₂ + κ log Q + λ^219).

*Proof.* Induction on j.
1. j = 0: from (Z) by monotonicity (`isRatVal_mono`), since e₆ ≤ u and 1 ≤ L.
2. j → j+1. Fix the level and run a second induction on the size, by dyadic halving (`dyadic`). The statement
   P(r, z) is Lift(j+1, z, 2e₆ + r·5R^j u, κ(j+1)z + L + r·2R^jL), where r counts the halvings.
   - Base, z ∈ [10Δ, 30Δ]: (B), for every r, by monotonicity.
   - Step r → r+1 for z ∈ [30Δ, 2J]. Let q = log Q ∈ [z/2 − 1, z/2] (`floorExpHalf`). Take P(r, z/2 + Δ), and
     take level j at size z − q ∈ [15Δ, 2J] from the outer induction. The hypotheses of (D) hold by §2.1 (6)
     and (4). The error becomes 2e₆ + r·5R^j u + (5R^j − 4)u + 4u = 2e₆ + (r+1)·5R^j u, exactly. The degree
     becomes κ[(j+1)(z/2 + Δ) + j(z − q) + q] + L + r·2R^jL + (2R^j − 1)L + λ^219. The bracket is at most
     (j+1)z + n(Δ + 1), because j(q − z/2) ≥ −j, −(q − z/2) ≥ 0 and (j+1)Δ ≤ nΔ. By (4) this is at most
     κ(j+1)z + L + (r+1)·2R^jL.
   - Reach: every z ≤ 2J is ≤ 30Δ(5/3)^N, so P(N, z) holds (`cover`).
   - Close: 2e₆ + N·5R^j u ≤ (5R^{j+1} − 4)u (`errRec`, using N ≤ R − 1 and 2e₆ ≤ u). Likewise
     L + N·2R^jL ≤ (2R^{j+1} − 1)L (`degRec`). ∎

*Reading.* Each level costs N + 1 ≤ R radius doublings. Each doubling consumes one level-j lift at about half
the size, so the level-j error is paid up to R times: ε_{j+1} ≈ R·5R^j u. This is the source of the factor
(2 log J + 4)^j (Correction 2). The hypothesis 5R^n ≤ √t of `MaxLogCondition` exists exactly to keep the top
level's error below t⁻⁵.

### 2.3 Root-prime data (`logScaleData_of`, `rootPrimeData_of`)

1. With M = max(n, 10, 2000), b = 84n + 94 + M, C = 530b and t ≥ 10⁶(M+1)³, the facts C ≤ t, 11n + 20 ≤ t,
   2000 ≤ t² and 20 ≤ b are linear in M. Then t^{10(b+30)} ≤ t^C ≤ J. Also log J ≤ (2 log J + 4)/2 ≤ √t/10 ≤ t,
   by 5R^n ≤ √t.
2. Since t ≥ 20, 3t⁻² < ½. Apply `PrimesResidueData` to the lifts, get ζ, ζ′, and package them with the parameter
   package. Then `CardSizesCondition` gives the root-prime data S with S.sizes = 𝔖.

### 2.4 The assembly (`liftFamily_of`): the dependency graph

`cons ⇒ pairing(_38)`; `test, halfDist ⇒ radiusLoss(_71)`; `test, halfDist, two, lines, _38 ⇒ averaging(_59)`;
`window, onePoint, red, lines, _71, budget ⇒ fibreSum(_13)`; `window, _13, _59 ⇒ fibre(_11)`;
`_11 ⇒ doubling(_10)`; `num, zero, succ, small ⇒ base(_12)`; `levelZero, _12, _10 ⇒ allLevels(_9)` (ours);
`_9 ⇒ MaxLogCondition`.

## 3. Reading of (a)–(d) below the leaves: where understanding stops

### 3.1 What the objects are
- `hZImpl p c z s` is the **Frobenius-limit interpolation** on the projective line over F̄_p. Given filtrations z_i
  at the nodes c_i ∈ ℤ, it is the filtration at the point s. Every averaging and every doubling is built from it.
- `aevalNeIdeal T j E₁ E₂ σ` = q(σ) is the level-j tower filtration of the sheared variable E₁ + σE₂ relative to
  E₂, scaled by lo = λ(1 − η/4): q(σ) = lo·(G_{j+1}(E₁ + σE₂) ⊞ G_j(E₂)).

### 3.2 (a) Local model geometry: understood on paper, modulo the tower facts
`unfoldCons` (read in full): q(0) ⊞ q(−1) = lo·(U(A_σ) ⊞ U(E₂)) with U = G_{j+1} ⊞ G_j. The proof has three
inputs. (i) Absorption: G_{j+1}(A) ⊞ G_j(E₂) = G_{j+1}(A) ⊞ G_j(B), from Le, the "digit carry". (ii) Translation
invariance: U(A_{t+1}) ⊞ U(E₂) = U(A_t) ⊞ U(E₂), iterated over ℤ. (iii) Pythagoras for filtrations fixed by the
stabilisers of independent variables (`distIdentity_65`). With \|G_j\|² = j·w and d(G_j, G_{j+1})² = w (fields of
the tower), the pairing ⟨q(σ), q(0) ⊞ q(−1)⟩ = 2s_j² − lo²w follows by algebra. **Understanding stops** at the tower
facts themselves (`submoduleHj` → `GoodRuleTower.step`, `LiftingModel.Lift.box`): why G_{j+1} exists with
G_j ≤ G_{j+1}, and why G_{j+1} ⊞ G_j is equivariant. That is the construction of the digit tower.

### 3.3 (b) Unipotent averaging: the structure is understood, one pairing bound is not
The local average of the ⌈t⁷⌉ + 2 sheared translates with weights (1, 1, ½, …) approximates q(σ) (`averaging`).
1. The first two nodes give q(0) ⊞ q(−1), which (a) identifies exactly (`two`).
2. The other nodes are controlled by the radius loss `radiusLoss`. Its proof pairs the interpolation with the test
   filtration γ of `test`, then applies Cauchy–Schwarz (`matrixLeMul_10`).
3. `halfDist` converts radius information into distance.

**Understanding stops** at `test` (`logBoundUnfold`): the lower bound for ⟨interp(a)(σ), γ(σ)⟩ comes from
`Ultralimits.distLeMatrix_3`, which uses the mass of the residue geometry. That is a property of the Frobenius-limit
interpolation that we have not read. It also stops at `lines` (`evalIdentity_9`): the radius of the interpolation
of the q's.

### 3.4 (c) Globalisation and radius doubling: understood at the level of the construction
`fibreWide` (read in full). A uniform variable L of size z is written as E₁ + QE₂ with Q = ⌊e^{z/2}⌋, E₁ uniform of
size z/2 + Δ and E₂ of size z − log Q (`submoduleBound_5`, `addNeLog`). The level-(j+1) filtration at E₁ + QE₂
equals the tower filtration at shear Q ⊞ G_j(E₂). The global construction takes renamed translates g_v·y₁ of the
level-(j+1) lift (`onePoint`), interpolates them globally at the rational point Q/1, and ⊞'s with the level-j lift
y₂. The degree is additive, plus the height of Q (κ log Q) and λ^219. Reduction commutes with the interpolation
except at a few primes (`red`). The local picture is then (b). `logBoundPlaceForm` is the rescaling by 1/(N·lo)
plus the triangle inequality (read in full). **Understanding stops** at `red` (`haveILeRfl`): why the global
Frobenius-limit interpolation at Q/1 reduces mod P to the local one, with Σ-of-distances error, outside 2λ⁻¹ of the
primes. It also stops at `onePoint`'s construction of the k translates.

### 3.5 (d) Base case: only the outer induction is understood
`numSucc` (read): a triangular induction over 0 ≤ k ≤ j ≤ n of `EqvMvPolynomialCondition T k j` (start: `zero`;
step (k, j+1), (k, j) ⇒ (k+1, j+1): `succ`; diagonal ⇒ global lift: `small`), then conversion by renaming. The
condition says: local rules y_p at level j approximate both λ·G_j of the low window (η = t⁻²) and the (j−k..j)
filtration of the high window (η + 2/b), with error m^k·√(t·inlEqOne)·λ that contracts with k, and there is a global
lift of y_p at sizes up to logHeightLeFinrank_2(2n + 50 − k). **Understanding stops** at the three inputs
`zero` (9 sub-inputs), `succ` (14 sub-inputs) and `small` (3 sub-inputs). We have their statements, not their
proofs. These, with the tower, are the bulk of the closure.

## 4. Corrections to earlier memos

**Correction 1 (audit standard; ledger "Ours" definition).** For statements about filtrations, "zero release
theorems in `#audit_ours`" cannot be met. The release definitions that make up the vocabulary (the metric,
`conePairing`, `radius`, `IsRat`, …) contain release theorems in their values: `MaxLogCondition` alone has 573, and
`ArithmeticCondition_76` has 226. The step-5 rows of the ledger met the standard only because their statements
avoid that vocabulary. Proposed refinement (implemented as `#audit_direct` in `LiftFamily.lean`): a proof is ours
if it cites no release theorem when release definitions, instances and projections are treated as vocabulary
leaves. Equivalently, every release theorem in its full closure lies in the closure of its statement, or is a field
projection of a hypothesis. audit-output.txt records both numbers for each of our theorems.

**Correction 2 (step7-lift-family.md §7(e), lift-elimination memo §2).** The recurrences error (5R^j − 4)u and
degree κjz + (2R^j − 1)λ^256 are confirmed. But R = 2 log J + 4 is not a per-step loss factor. It bounds the number
of radius doublings per level: N = ⌊2 log J + 3⌋ ≤ R − 1 halvings take z from 30Δ to 2J, and each doubling consumes
one level-j lift. Also, u = t^{−11/2}, not "t^{−11/2} per step".

**Correction 3 (step7-lift-family.md §7(d)).** `SubringArithmeticCondition_12` ("the base case") is the base of the
*size* induction inside each level: sizes z ∈ [Δ, 30Δ], at every level j ≤ n. The base of the *level* induction is
level 0, where the lift is the zero filtration (`arithmeticInProof_30`, trivial on paper). The dense-geometry
estimates enter only through the size base case.

**Correction 4 (size; step7-lift-family.md Correction 1, ledger row 7).** That memo gave about 1,800 declarations
for the lift family. That was an import-closure count within `P.ResidueGeometry`. The proof closure is 11,771
repository theorems (`arithmeticInProof_60`; ledger 11,772). Its leaves reach `Framework` (tower construction,
Frobenius-limit interpolation, cones, measure theory). The assembly itself is negligible: `topSizes` is 763, equal
to its vocabulary. Replacing the level induction by ours removes only 6 theorems (11,765).

**Correction 5 (ledger row 7, "lift family … ≈1,800 decls").** As Correction 4. Also, "conclusion over window
primes" (`sizesResPrimes`, 10,522) is not small glue: it builds the local tower families at every window prime
(`combEqAdd_2`).

## 5. What remains not understood, ranked

Sizes overlap. The smallest sub-lemmas a human proof would need are given for each.

1. **The digit tower and its local families** (`submoduleHj` 8,698; `combEqAdd_2` inside `sizesResPrimes`
   10,522). Needed: (i) existence of G_{j+1} over G_j in a good rule tower, with \|G_j\|² = jw and
   d(G_j, G_{j+1})² = w (`GoodRuleTower.step`); (ii) the lift box lemma: G_{j+1} ⊞ G_j is centred equivariant and
   Le-stable (`LiftingModel.Lift.box`); (iii) the existence, at each window prime, of the tower family for every
   scale l (`combEqAdd_2`).
2. **The dense-geometry base case** (`dense_succ` 10,054, `dense_zero` 9,493, `numSucc` 9,595, `dense_small`
   4,469). Needed: (i) the k = 0 approximation of the high window by the low one (`powZeroOneMul`'s inputs:
   `insertNameValuePos`, `zModLoc*`, `submoduleZMod_54`, `arithmeticLeRfl_2/3`); (ii) the contraction step by the
   factor m (`lamBound_25`'s inputs: `hyZMod`, `hyZMod_2`, `hGStep_2`, `zModAbel`, `valuationIdentitySize`,
   `succPre`, …); (iii) diagonal to global lift (`admRound`, `tEqSupport`); (iv) the renaming conversion
   (`injectiveIdentity_2`).
3. **The Frobenius-limit interpolation** (`test` 1,721, `lines` 1,965, `red` 1,215, `two` 1,188). Needed:
   (i) interpolation is 1-Lipschitz in each value, and two-point interpolation equals ⊞ (`distBound_19`,
   `offRangeConditionEq`); (ii) the pairing lower bound from the mass (`Ultralimits.distLeMatrix_3`); (iii)
   reduction mod P commutes with interpolation at rational points outside few primes.
4. **Globalisation of the induction pair and the root-prime data** (`onePoint` 1,201, `castNonnegLog` + inputs
   2,457, `primesRes` 602). Needed: renamed translates of lifts with additive degree (F8-type independence); the
   7.6.8 rename/scale/⊞-sum (structure in step7-lift-family.md §7.6.8).
5. **Understood on paper, not yet written by us in Lean** (cheapest next, in order): `fibre`
   (`logBoundPlaceForm`, rescaling plus triangle inequality), `doublingStep` (`fibreWide`, given its four
   scale-regime facts), `fibreSum` (`logBoundRed`, glue plus numerics), `halfDist` (cone identity), `budget`,
   `window`, `levelZero`, `pairing` (given the tower facts).
