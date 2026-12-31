# Step 7, round 24: the Weyl-conjugation block under `stepLePow`, and the Riemann–Roch defect

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R24Weyl/Weyl.lean` (1,317 lines, of which 402 are copied tools; compiles in
18 s with no warnings; axioms of every drop-in: propext, Classical.choice, Quot.sound). Audit:
`S07R24Weyl/audit-output.txt` (runs M0–M6 and A6).*

## Verdict (answer first)

**(a) The Weyl-conjugation block is now ours.** We prove `morGtIdentity_17` (n(t) u(a) n(t)⁻¹ = v(−a/t²)),
`morGtIdentity_13` (n(t) v(b) n(t)⁻¹ = u(−t²b)) and `mulEqTor` (n(t) n(1)⁻¹ = diag(t^{−2i−1})) ourselves. The only
release input is the grading calculus, `GradFacts`. It has 11 statements: block extensionality, diagonal operators,
the image of a graded sum, the range criterion, and three facts about images. None of the 11 mentions u, v, n or SL₂.

Some smaller pieces are now ours as well:
- The SL₂ matrix identity n(t)n(1)⁻¹ = diag(t⁻¹, t) (release `ResidueGeometry.mulEqTor`) is proved **from Mathlib
  alone**.
- Additivity of u and v, u(0) = 1, u(−α) = u(α)⁻¹ and the torus law are read off the structure fields.

So **`stepLePow` now has only two inputs: Steinberg's presentation (`existsSpecialLinearGroup`, 3 outside the
core) and the grading calculus.** Round 23's `ExtendFacts` had 8 fields; 1 of them is still needed.

The classical content is all standard SL₂:
- The torus conjugates root groups: λ(t)⁻¹u(α)λ(t) = u(αt).
- The Weyl element n(t) = u(t)v(−t⁻¹)u(t) swaps the two opposite flags, so it permutes the weight spaces by i ↦ −i−1.
- **Rigidity:** a unipotent that is lower-triangular for one flag and fixes the opposite flag is 1. This is
  U⁻ ∩ B = 1, the uniqueness half of the Bruhat big cell.

Sources: Steinberg, *Lectures on Chevalley groups*, §3 and §6 (w_α(t) = x_α(t)x_{−α}(−t⁻¹)x_α(t) and its conjugation
relations); Springer, *Linear algebraic groups*, ch. 8 (the rank-one groups). Nothing in the block is new, and
understanding does not stop anywhere inside it.

**(b) Riemann–Roch defect, slab comparison and regrading: every `*_of` layer reaches the vocabulary.**
- The window pigeonhole (`algebraicClosureLePow`) is proved from Mathlib alone.
- The defect bound now rests on two things. The first is **Riemann–Roch for the 3-point modification** (`rangeEqPow_3`:
  Σ_e logDet(e+1) = (‖x₁‖² − ‖fibre‖²)/2, 8 outside the core). The second is the **section calculus**
  (`aevalIdentityLeRangeBound`, `addLeRange`, `valBound`, `botIdentity_22`).
- `sumMemNotInPrime`, `algebraMapMemCardIdentity` and `mulIdentityISupCongrEq` are ours down to the grading calculus
  plus one construction, `existsImCIdem` (a complemented monotone family is the flag family of a grading).

**Where it stops.** Round 23's 13 residual leaves had 222 outside the core. **147 remain** in the new residual leaves:
the 6 old leaves not touched here plus the 51 Facts fields of this round.
- **74 of the 147 are one shared base**: the grading calculus of `SubalgebraEndIdemSupportIdentityData_2` (diagonal
  operators, flag cuts, images), plus `existsStepStab`/`stabIff_2`.
- 27 theorems sit under every base leaf. They are **`SubalgebraEndIdemSupportIdentityData_2.existsSpanUniv`** (the
  existence of diag(φ) = Σ φ(i) π_i, 25 outside the core) and its definition equations.
- This is bookkeeping of the release's infinite-rank framework, not mathematics. It is a target for a definitions
  change, and it overlaps the concurrent refactor, which I did not touch.

## Status

How to read the columns:
- **Closure**: the number of repository theorems in the closure.
- **Outside core**: the part outside closure(`massSubgroupZMod`), which has 6,619 theorems.
- **Strict**: the release theorems our local closure cites directly. Equation lemmas, projections and instances are
  not counted.

| piece | before (closure / outside core / own, M0–M1) | now: `*_of` closure / beyond vocabulary (strict) | drop-in (closure / outside core / own) | Facts |
|---|---|---|---|---|
| `SubalgebraEndUZeroStabData.morGtIdentity_17` | 256 / 102 / 0 | `weylU` 197 / 5¹ (0) | `morGtIdentity17'` 217 / **63** / 0 | `GradFacts` 11 |
| `SubalgebraEndUZeroStabData.morGtIdentity_13` | 259 / 105 / 3 | `weylV` 197 / 5¹ (0) | `morGtIdentity13'` 217 / **63** / 0 | `GradFacts` |
| `SubalgebraEndUZeroStabData.mulEqTor` | 250 / 96 / 4 | `torus` 197 / 1 eq-lemma (0) | `mulEqTorS'` 217 / **63** / 0 | `GradFacts` |
| `ResidueGeometry.mulEqTor` (SL₂ matrices) | 1 / 1 / 1 | **`sl2Torus`, Mathlib only**: 0 / 0 (0) | `mulEqTorSL'` | — |
| ↳ rigidity `submonoidInProof_5.cEqOne` | 204 / 53 / 1 | `rigid` 88 / 0 (0) | — | `GradFacts` |
| `SubalgebraEndUZeroStabData.idealBound_2` | — | `idealBound2_of` 197 / 1 eq-lemma (0) | `idealBound2'` | `SteinbergFacts` 1 + `GradFacts` |
| `SubalgebraEndUZeroStabData.stepLePow` | 269 / 115 / 68 (round 23 plugged: 267 / 113) | `stepLePow_of` 197 / 34¹ (0) | `stepLePow'` 219 / **65** / 0 | `SteinbergFacts` 1 + `GradFacts` |
| `ComplIsComplStepRevData.scalarColumnImageStrictBound` | 579 / 36 / 31 | `defectBound_of` 503 / 1 eq-lemma (0) | `scalarColumnImageStrictBound'` 571 / **28** / 0 | `DefectFacts` 8 |
| ↳ `algebraicClosureLePow` (pigeonhole) | 1 / 1 / 1 | **`pigeonhole`, Mathlib only**: 0 / 0 (0) | — | — |
| `SubAddChooseEqTheory.sumMemNotInPrime` | 210 / 63 / 13 | `sumMemNotInPrime_of` 163 / **0** (0) | `sumMemNotInPrime'` 203 / **56** / 0 | `SlabFacts` 10 |
| `IdemStabTheory.algebraMapMemCardIdentity` | 230 / 68 / 11 | `algebraMapMemCardIdentity_of` 164 / 1 eq-lemma (0) | `algebraMapMemCardIdentity'` 228 / **66** / 0 | `BuildFacts` 19 (incl. `CutFacts` 5) |
| `IdemStabTheory.mulIdentityISupCongrEq` | 208 / 57 / 8 | `mulIdentityISupCongrEq_of` 164 / 1 eq-lemma (0) | `mulIdentityISupCongrEq'` 202 / **51** / 0 | `PairFacts` 4 (incl. `CutFacts`) |

¹ Notes on the "beyond vocabulary" counts:
- `weylU`/`weylV`, 5: four come from the *definition* of the torus unit `tor`, whose inverse proof cites
  `mulIdentity_39`, `mulIdentity_91`, `oneIdentity_22` and `instMulIdentityCard.eq_1`. The fifth is
  `addLeMax_2.eq_1`.
- `stepLePow_of`, 34: these belong to the vocabulary of `idealBound_2`'s statement (the definitions of u, v, n(t) and
  `tor`) but not to the vocabulary of `stepLePow`'s shorter statement.
- None of these is cited (strict 0).

Every `*_of` and every outright proof cites **0 release theorems under the strict check** (12 checked, run M5). Each
plug lists every field: `gradFacts`, `steinbergFacts`, `defectFacts`, `slabFacts`, `cutFacts`, `buildFacts`,
`pairFacts`.

**Consumers** (run A6; closure / outside core). The columns:
- **R23**: round 23's 12 drop-ins substituted. This column reproduces round 23's published numbers exactly.
- **R24**: this round's 10 drop-ins substituted.
- **both**: both sets together. Ours replace R23's `stepLePowSL'` and `idealBound2'`.

| consumer | release | R23 | R24 | both |
|---|---|---|---|---|
| `OnePointFlagTheory.stepEqOnePoint` | 1,508 / 283 | 1,471 / 246 | 1,440 / 215 | **1,410 / 185** |
| `hLMonoFibreGt` | 2,854 | 2,819 / 952 | 2,810 / 943 | **2,780 / 913** |
| `LiftingModel.castGtNeSec` | 8,008 | 7,973 / 1,509 | 7,964 / 1,500 | **7,934 / 1,470** |
| `SubalgebraEndUZeroStabData.stepLePow` | 269 / 115 | 267 / 113 | 219 / 65 | **219 / 65** |

**Residual leaves** (run M5). The union of round 23's 13 leaves had 222 outside the core. The new residual set has
two parts:
- the 6 old leaves not touched here: `labLeMul`, `notInPrimeBound_2`, `distBound_21`, `existsStepStab`,
  `existsSpecialLinearGroup` and `stabIff_2`;
- the 51 release statements in this round's Facts.

Its union has **147** outside the core. Run M6 shows where the bulk sits: 74 of these are in the grading-calculus base
{`mulIdentity_39`, `mulIdentity_67`, `isComplLinearMap`, `mulIdentity_142`, `mulIff_40`, `existsStepStab`,
`stabIff_2`}. 27 of them are shared by all seven: `existsSpanUniv` and its definition equations.

## Plain math (numbered; Lean names refer to `S07R24Weyl/Weyl.lean`)

**Setting.**
- V is a finite-mass module with a grading G = (π_i)_{i∈ℤ}: orthogonal idempotents whose images together give V.
- W_{≥i} = ⊕_{l≥i}V_l (`oneLeFinrank`) and W_{<i} (`valuationStrictBound_2`). More generally W_s = ⊕_{l∈s}V_l
  (`oneLeValuation s`).
- diag(φ) = Σφ(i)π_i (`instMulIdentityCard`).
- There are two flags, W₀ = (W_{≥i})_i (`w₀`) and W_∞ = (W_{<−i})_i (`matrixInProof_587`). Units act on flags
  pointwise.
- The datum S (`SubalgebraEndUZeroStabData`) consists of U_l, V_l and u(α), v(β). Its conditions:
  - π_i u(α) π_{i+l} = α^l U_l π_{i+l}, and π_i u(α) π_j = 0 for j < i, so u is upper triangular;
  - the mirror statements for v, which is lower triangular;
  - additivity of u and v;
  - **`join`**: u(1)·W₀ = v(1)·W_∞.
- λ(t) = diag(t^i) (`tor id t`), and n(t) = u(t) v(−t⁻¹) u(t) (`addLeMax_2`).

**The grading calculus (`GradFacts`; the only input of part (a)).**
- G1 `fEqG`/`fEqG_2`: f is determined by the products f·π_i, and also by the π_i·f.
- G2 `mulIdentity_78`/`_39`/`_91`: π_a diag(φ) = φ(a)π_a, diag(φ)π_b = φ(b)π_b, and diag(φψ) = diag(φ)diag(ψ).
- G3 `mulIdentity_284`: f(W_s) = ⨆_{l∈s} im(fπ_l).
- G4 `mulIff_40`: im f ⊂ W_s if and only if π_a f = 0 for every a ∉ s.
- G5 `Stab.sIdentity_19`: a unit u with uS ⊂ S has uS = S.
- G6 the image of a sum, the image of a product, and monotonicity (`Sub.addBound_11`, `Sub.mulIdentity_15`,
  `Sub.monotoneLLe`).

What we prove from these:
- W1 `ext3`, `entryL`, `entryR`: f = g if and only if all blocks π_a f π_b agree, and diagonal operators scale
  blocks.
- W2 **`flagIff`** (release `mulIff_15`): f(W_s) ⊂ W_t if and only if π_a f π_b = 0 for all a ∉ t and b ∈ s.
- W3 `perm` (release `mulIdentity_271`): if f maps V_b into V_{σb}, with σ injective, then fπ_b = π_{σb}f.
- W4 `stabDiag`, `torFix0`, `torFixInf`, `torMul`, `torAdd`: the torus fixes both flags. It is multiplicative in t
  and additive in the weights.
- W5 `uAdd`, `vAdd`, `uZero`, `vZero`, `uNeg`, `vNeg` (release `addEqMul_49`, `morGtIdentity_7`, `oneIdentity_79`,
  `unitsEq`): read off the additivity fields inside the unit group.
- W6 **`uTorus`/`vTorus`** (release `mulEqTor_3`, `morGtEqTor`): λ(t)⁻¹u(α)λ(t) = u(αt) and
  λ(t)⁻¹v(β)λ(t) = v(β/t). The proof compares blocks: t^i(αt)^l = α^l t^{i+l}.
- W7 `uFixInf`, `vFix0`: u fixes W_∞ and v fixes W₀, by triangularity and W2.
- W8 **`joinS`** (release `morGtIdentity_9`): u(s)W₀ = v(1/s)W_∞ for every s ≠ 0. Conjugate `join` by λ(s), using W4
  and W6.
- W9 **`nSwap0`, `nSwapInf`** (release `morGtEqMatrix`, `morGtIdentity_18`): n(t)W₀ = W_∞ and n(t)W_∞ = W₀. The
  first is the chain u(t)v(−1/t)u(t)W₀ = u(t)v(−1/t)v(1/t)W_∞ = u(t)W_∞ = W_∞; the second is symmetric.
- W10 **`swap`** (release `mulIdentity_803`): an element that swaps the two flags satisfies nπ_b = π_{−b−1}n, by W2
  and W3. Then `swapTor` (release `torIdentity_7`): n·λ_c(t) = λ_{c(−·−1)}(t)·n.
- W11 **`nU`** (release `morGtIdentity_10`): n(t)u(a)W₀ = v(−a/t²)W_∞. Apply W8 three times and use
  −1/t + 1/(t+a) = −a/(t(t+a)). The case t + a = 0 is handled separately.
- W12 `vLower` and **`conjLower`** (release `submonoidInProof_25/_26`): v(β) is lower-unitriangular, meaning
  π_a g π_b = π_aπ_b for a ≤ b. By W10, so is n·u(a)·n⁻¹. `lowerIff`, `lowerStab` and **`lowerMul`** (release
  `submonoidInProof_5.mul`) show that these operators form a monoid.
- W13 **`rigid`** (release `submonoidInProof_5.cEqOne`; **U⁻ ∩ Stab(W_<) = 1**): a lower-unitriangular g that fixes
  every W_{<i} is 1. For a > b, π_a g π_b = 0 by W2, because g maps W_{<a} into itself.
- W14 **`weylU`** (= `morGtIdentity_17`): put g = v(−a/t²)⁻¹·n u(a) n⁻¹. It fixes W_∞ (W9 and W11) and is
  lower-unitriangular (W12), so g = 1 by W13. **`weylV`** (= `_13`): n(−t) = n(t)⁻¹ by W5; then apply W14 at −t.
- W15 **`torus`** (= `mulEqTor`): n(t) = λ(t)⁻¹n(1)λ(t) by W6, and n(1)λ(t) = λ_{−i−1}(t)n(1) by W10. Hence
  n(t)n(1)⁻¹ = λ(t)⁻¹λ_{−i−1}(t) = diag(t^{−2i−1}).
- W16 **`sl2Torus`** (release `ResidueGeometry.mulEqTor`, Mathlib only): in SL₂(F),
  [[1,0],[t,1]]·[[1,−1/t],[0,1]]·[[1,0],[t,1]] = [[0,−1/t],[t,0]], so n(t)n(1)⁻¹ = diag(t⁻¹, t).
- W17 `idealBound2_of`, `stepLePow_of`: apply Steinberg's presentation (`SteinbergFacts`, the only input outside the
  grading calculus) to W5, W14, W15 and W4, using W16 to identify the torus.

Classical counterparts: W6 and W15 are the torus action on root groups. W9–W14 are the rank-one Bruhat relations
(n_α(t) = x_α(t)x_{−α}(−t⁻¹)x_α(t) and n_α(t) x_α(u) n_α(t)⁻¹ = x_{−α}(−t⁻²u)). W13 is U⁻ ∩ B = 1. Here B is the
stabiliser of the flag W_<, and "lower unitriangular" plays the role of the opposite unipotent radical.

**(D) The Riemann–Roch defect (`Defect`).**

Setup:
- T is a 3-point datum: filtrations x₀, x′, x₁ at the points 0, ∞, 1, each integral within R, with x₀ and x′
  opposite.
- A(i) = x₀(R−i), A′(i) = x′(R−i), P(l) = x₁(l).
- Val(e, l) is the space of values at (1:1) of the degree-e sections whose Hasse coefficients lie in P.
- The defect is scalarColumnImage(s, d) = rank P(R−s) − rank Val(2R+d, R−s).
- logDet(e) = Σ_{j<e} rank x₁(3R−j) − rank sections(e).

Steps:
- D1 `defectNonneg`: each defect is ≥ 0, because Val ⊂ P (`valBound`).
- D2 `clash` (release `subEqBot_21`, ours): A(i) ⊓ A′(e−1−i) = ⊥ for e ≤ 2R, by opposition. `monoA` and `monoA'` are
  ours too.
- D3 `logDetNonneg`: for e ≤ 2R the lattice of sections is ⊥ (`botIdentity_22` together with D2), and the sections lie
  inside that lattice (`aevalIdentityLeRangeBound`). So logDet(e) ≥ 0.
- D4 `diagLeLogDet` (release `rangeLeLogDet`): Σ_{s<t} defect(s, t−s) ≤ logDet(2R+t). This is the telescoped
  evaluation sequence `addLeRange`: the rank of the degree-(e+t) lattice is at most Σ_s rank Val.
- D5 **Riemann–Roch** (leaf `rangeEqPow_3`): Σ_{e<6R} logDet(e+1) = (‖x₁‖² − ‖fibre at q‖²)/2.
- D6 **`pigeonhole`** (Mathlib only): if the double sum Σ_t Σ_{s≤t} c(s, t+1−s) of nonnegative numbers is at most S,
  then any W×W window has a cell with W²·c ≤ S.
- D7 `defectBound_of`: split the D5 sum at 2R. The first part is ≥ 0 by D3, and the second part dominates the
  diagonals of D4. Then apply D6.

Sources: D5 is Riemann–Roch / Hermite reciprocity for the parabolic modification (round 23, step I2); D6 is
elementary. The leaf D5 rests on `Data.rangeEqSum`, which is **inside the core** (0 outside it). So D5's 8 outside the
core are `rangeEqPow_12`, `addEqZero_13` (the first moments of two opposite filtrations cancel) and `mulIdentity_350`.

**(N) The slab comparison (`Slab`).**

Facts used: f(W_{≥i}) ⊂ S as soon as each im(fπ_l) ⊂ S for l ≥ i (`iSupMem`, and the W_< analogue), the inclusions of
the pieces, W_{≥i} ⊕ W_{<i} = V (`isComplLinearMap`), and membership in a sup.

Steps:
- N1 `piMem`, `piAbove`: π_iw ∈ W_{≥i}, and π_iw = 0 when w ∈ W_{≥i+1}.
- N2 `piSlab`: a slab space S with W_{<i} ≤ S ≤ W_{<i+1} is π_i-stable, because (1−π_i)S ⊂ W_{<i} ⊂ S.
- N3 `outsideWindow` (release `icoMembership_4`, 54 own): (1 − Σ_{i∈[−T,T)}π_i)w ∈ W_{≥T} ⊔ W_{<−T}. Split w along
  V = W_{≥T} ⊕ W_{<T}.
- N4 `memNotInPrime`: if π_iw ∈ I(i) for every i in the window, then w ∈ notInPrime. This follows from N3 plus the
  slab terms.
- N5 **`sumMemNotInPrime_of`**: on slab i, π_i(diag(c)Σf_j − Σb_jf_j) = Σ(c_i − b_j)π_if_j. Each term is 0 or lies in
  I(i), by one of three cases: N1, N2, or b_j = c_i.

**(G′) Regrading (`Regrade`).**

Facts used:
- `existsImCIdem`: build a grading from an antitone family whose complements are monotone, exhausting and vanishing,
  with square-summable jumps;
- the cut idempotents e_s = diag(1_s);
- rank additivity for orthogonal idempotents;
- limits of ranks.

Steps:
- G′1 `cutZero`, `cutZeroLt` (release `mulEqZero_46/_42`): π_a f = 0 when im f lies in a cut that misses a.
- G′2 `jumpRank` (release `addIdentity_554`): rank W_{≥i} − rank W_{≥i+1} = rank V_i.
- G′3 **`algebraMapMemCardIdentity_of`**: P is opposite to W_<, so its ranks equal those of W_≥ (they are both
  complements of W_<). Rank limits then show P is exhausting and vanishing, and G′2 shows it has the same
  square-summable jumps. `existsImCIdem` builds G′.
- G′4 `offZero` (release `mulEqZero_18`): π_aπ′_b = 0 for b < a when the two gradings share W_<. `sandwich` (release
  `mulIdentity_297`): π_iπ′_iπ_i = π_i. `blockOne` (release `mulIdentity_167`).
- G′5 **`mulIdentityISupCongrEq_of`**: if uπ_i = π′_iπ_i, then u(W_{≥i}) = W′_{≥i}. Compare images piece by piece
  using G′4.

Source: G′ is the linear algebra of two gradings that share one flag, related by a unipotent change of splitting (as
with Deligne's splittings of a filtration). `existsImCIdem` is the splitting theorem for a complemented flag in the
release's infinite-rank setting.

## Which open targets in STEP7's ranked residue this closes

Round 23's ranked residue (`STEP7.md`, Round 23 "where it stops", and the memo's ranked list):
1. **Weyl conjugation** `morGtIdentity_17/_13/mulEqTor` (102/105/96 outside the core): **closed.**
   - They are ours modulo `GradFacts` and are no longer residual leaves.
   - `stepLePow`'s part outside the core falls from 115 to 65. The remaining 65 are `GradFacts` plus Steinberg (3).
2. **Riemann–Roch defect** `scalarColumnImageStrictBound` (36 outside the core, 31 own): **opened, not closed.**
   - The pigeonhole is ours (Mathlib).
   - The leaf is now the Riemann–Roch identity `rangeEqPow_3` (8 outside the core, 5 own) plus the section calculus:
     `aevalIdentityLeRangeBound` 8, `addLeRange` 11, `valBound` 7, `botIdentity_22` 3.
   - The drop-in has 28 outside the core.
3. **Slab comparison and regrading**, `sumMemNotInPrime` (63/13), `algebraMapMemCardIdentity` (68/11) and
   `mulIdentityISupCongrEq` (57/8): **closed as specific leaves.** They are ours down to the grading calculus and
   `existsImCIdem`. In the drop-ins their own parts are 0.
4. Small leaves `labLeMul`, `notInPrimeBound_2`, `distBound_21`, `existsStepStab`, `existsSpecialLinearGroup`:
   untouched.

Round 22's item 1 (realisation: `stepLePow` with 68 own): `stepLePow` now has **0 own** left (drop-in 219/65,
own 0).

## Corrections to round 23

1. Round 23 said the Weyl relations are "proved from `join` and the rigidity of unipotents that fix both flags". More
   precisely, the relations use **one fixed flag plus triangularity**.
   - The rigidity used is "lower-unitriangular and fixing W_< ⇒ 1" (W13). The triangularity comes from the flag swap
     (W10, W12).
   - Round 23 attributed the shared ~90 to `stabIff_2`/`existsStepStab`. Actually, the Weyl block cites neither. The
     overlap comes from the base underneath them: **`mulIff_15`** (the flag-image criterion: 50 outside the core;
     `mulIff_40` 48) and **`instMulIdentityCard`** (`existsSpanUniv`, 25).
2. Round 23's `ExtendFacts` treated `addEqMul_49`, `morGtIdentity_7`, `torIdentity_3` and `ResidueGeometry.mulEqTor`
   as release leaves. All four are short. Three follow from the structure fields, and the fourth is a 2×2 matrix
   computation. They are ours now.
3. `algebraMapMemCardIdentity` has 68 outside the core. Most of it is `isComplLinearMap` (45). `existsImCIdem`
   contributes 52 outside the core, almost entirely through `isComplLinearMap` (43 own there). The rest of its
   construction lies inside the core.

## Ranked residue after round 24 (what still resists; smallest sub-lemmas)

1. **The grading-calculus base** (74 of the residual 147; all bookkeeping):
   - `SubalgebraEndIdemSupportIdentityData_2.existsSpanUniv` (diag(φ) exists; 25 outside the core; under all the
     others);
   - the cut idempotents `mulIdentity_67`/`framePreIdentity_3` (~35);
   - `isComplLinearMap` (45), `mulIdentity_142` (36), `mulIff_40` (48);
   - `stabIff_2` (62, with `stabInProof` 14 own) and `existsStepStab` (70, 7 own).

   This is a target for a definitions change: if `instMulIdentityCard` were an explicit sum, `existsSpanUniv` would
   disappear. It overlaps the concurrent definition refactor, so I left it alone.
2. **Riemann–Roch for the 3-point modification**: `rangeEqPow_3` (8 outside the core: `rangeEqPow_12`, the
   first-moment cancellation `addEqZero_13`, and `mulIdentity_350`). Next to it, the section calculus: `addLeRange`
   (11, the evaluation exact sequence) and `aevalIdentityLeRangeBound` (8).
3. Untouched small leaves: `labLeMul` 6 own, `notInPrimeBound_2` 6, `distBound_21` 5, `existsStepStab` 3,
   `existsSpecialLinearGroup` 2 (Steinberg, classical).

Next (if wanted): item 2 could be taken down to the core.
- `rangeEqPow_3_of` would be a 10-line layer over `Data.rangeEqSum`, which is already in the core.
- `addEqZero_13` (Σ first moments of two opposite filtrations = 0) is elementary.
- `addLeRange` (induction over the evaluation exact sequence) is elementary.

## Log
- M0 (4 min): `#r24_deps` of the three Weyl leaves and their sub-lemmas. M1 (4 min): the same for the (b) leaves.
- Drafts were built in /tmp/r24-weyl; each compile took 6–35 s.
  - Weyl block: two rounds of fixes: `include F`, `perm` rewritten, `nU` restructured as in the release, and
    `vNeg` + `group`.
  - `sl2Torus`: simp on `!![…]` works only after the coercions are rewritten by `rfl` lemmas.
  - (b): the `CompleteRankLattice` facts needed universe annotations, and `stabEq`, `mulIff` and `mulBoundInProof_24`
    live in `ResidueGeometry`.
- M4/M5:
  - The strict check found `iioIdentity` cited by `cutZeroLt`. It is now the field `CutFacts.cutFlagLt`.
  - The first `RegradeFacts` bundle made the drop-ins *larger* (68 → 72), because each plug pulled in the whole
    bundle. It is now split into `CutFacts`/`BuildFacts`/`PairFacts`, and the drop-ins are 66 and 51.
- A6 (3 min): measuring the consumers with round 23's drop-ins requires importing `OwnAbc.S07R23Real.Real`. That
  import makes `block` a keyword (the old `add` clash again). The scratch copy therefore:
  - renames the `closure` parameter;
  - makes the `OwnAbc` modules walkable, since otherwise the closure stops at round-23 constants;
  - uses a command with a plain grammar, `#sub24`.

  The R23 column reproduces round 23's published numbers (1,471 / 2,819 / 7,973).
- The final `Weyl.lean` compiles (`lake env lean`, 18 s, no warnings); constant names were checked by `#check`.
