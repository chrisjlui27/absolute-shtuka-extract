# Step 7 round 14: density lemmas of the perfected parabolic cone

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R14Density/Density.lean` (+ `audit-output.txt`) in
/home/user/absolute-shtuka-extract (not committed). Written incrementally; the status block at the top is the latest.*

**Status.** All four targets have hypothesis-only layers (each `_of`: 0 release theorems cited under the strict
`#r14_direct2`; closure = statement vocabulary, 0 beyond). Composites with release leaves plugged in measured. Final
compile of `S07R14Density/Density.lean`: 0 errors (11 min 13 s); audit saved as `S07R14Density/audit-output.txt`.

## Status table (closures without projections; "beyond" = beyond the statement's own vocabulary)

| piece | release closure / beyond | ours, release leaves plugged in | Lean (ours) | leaves left beyond vocabulary |
|---|---|---|---|---|
| `existsIsAlgebraicEval` | 856 / 451 | **488 / 83** | `existsIsAlgebraicEval_of` ← `denseMem_of`, `monoApprox_of`, `compIs_of`, `degSup_of`, `genDeg_of`, `degApprox_of`, `lift_of` | `FinApprox` 70 (truncate+discretise), `PtDist` 5, `DistSupp` 4, `TopBotFib` 2, `GenMeet`/`GenJoin` 1 |
| `distLeAdd_34` | 858 / 444 | **431 / 17** | `distLeAdd34_of` ← `monoFam_of`, `chain_of`, `appEqRel_of`, `toRealBound_of`, `satFilt`, `support_of`, `stepInt_of` | `ConstBounds` 6, `PtDist` 5, `DistSupp` 4, `GenMeet`/`GenJoin` 1 |
| `distLeAdd_24` (+`rangeStrictBound_3`) | 901 / 487 (866 / 461) | **502 / 88** (484 / 79) | `distLeAdd24_of`, `rangeStrictBound3_of`, `degData_of`, `degLsc_of`, `stepFin_of` | `AvgApprox` 71 (truncate + averaged discretisation), rest as above |
| `genBound_4` | 323 / 6 | **322 / 5** | `genBound4_of` ← `liftGen_of`, `pullAt_of`, `genIff_of` | `PtDist` 5 |
| `distBound_134` (eventual density) | 885 / 471 | 500 / 86 | `evDense_of` on `finStepApprox_of`, `finStepLevel_of` | |

Our composites use nothing outside the release's own closure (`#r14_list MonotoneOnToRealTheory.distLeAdd_24 |
distLeAdd24_r14`: outside 0).

**Consumers.**
- `submonoidEnd.isAdmissibleEqRange` (round 7 Lip): release 886 / 472 beyond; round 7 `_imported_deep` 884;
  **ours `isAdmissibleEqRange_r14` 500 / 86**.
- `DegDense` = `submonoidEnd.distLeAdd_15` (round 7 HN, hypothesis of `tendstoBound_9_of`): 902 / 488 → **502 / 88**.
  Inside `eRealSubmonoidEnd_imported` (union of its 40 release leaves): 1,404 → 1,386. Only −18, because the other HN
  leaves (`subLeDist_5`, Frobenius pull theory) already contain the weight/jet theory that our route drops.
- `LatDense` = `genBound_4` (round 8, `Φ' = Φ`): 323 → 322 (`latDense_r14`).
- Round 7 Lip's `subLeDist_7_imported_deepest` with the three density leaves swapped
  (`existsIsAlgebraicEval`/`distLeAdd_34`/`genBound_4` → `finStepApprox_r14`/`finStepLevel_r14`/`latDense_r14`): union of 35
  closures 1,133 → 1,099 (−34).
- Against the 479 vocabulary of the cone (`voc_phiCone`): outside it, `distLeAdd24_r14` 66 (release `distLeAdd_24` 422),
  `existsIsAlgebraicEval_r14` 54 (release 377), `distLeAdd34_r14` 23, `genBound4_r14` 5; leaves `finApprox` 41, `avgApprox` 43.

## Flag: the density lemmas never needed the parabolic weight (this changes the round-7 picture)

Round 7 listed `existsIsAlgebraicEval` (121) and `distLeAdd_34` (120) as density residue outside the cell half ∪
saturated families. Measured against their *own* statement vocabulary (405 / 414) they were 451 / 444 beyond. Almost
all of that came from one lemma: the degree approximation `BiSupAddNonemptyIoiTheory.genEqAeval` (809 closure, 492
beyond its vocabulary) lifts generators to a higher Frobenius level with `exists_liftImpl`, which also proves that the
**parabolic weight** of a generator is unchanged under the lift (`pullIdentity_7`, 687 closure, 513 own: the pull-jet
theory behind `SaturatedFamily.pullEqMul`). Density only needs the lattice element and the degree of the lift. Our
`lift_of` drops the weight clause (lattice element by `PullFib`, degree by `PullDeg`), and the jet theory leaves every
density statement. The same cause inflated the lattice degree's submodularity `submonoidEnd_2.addBound_63` (819, 507
beyond); we only need its half `deg(x ⊔ y) ≤ deg x + deg y` (`degSup_of`, 0 beyond).

So the density residue is now two generic L² facts, not about the cone at all: truncation + discretisation of an
L²-filtration (`FinApprox`/`AvgApprox`, ~70, the same machinery as rounds 11–13's `trunc13`/`disc13`), plus four tiny
lattice facts (`PtDist` 5, `DistSupp` 4, `ConstBounds` 6, `TopBotFib` 2).

## 1. Plain math (numbered; Lean names in brackets)

**Setting.** L = `submonoidEnd_2 Λ M`: functions x : P¹(K) → Sub(M) that are uniform limits of *generators*
gen_f(𝔟) = (s ↦ fibre of the saturated family 𝔟 at the Frobenius-moved point down_f(s)), 𝔟 of finite degree (the
definition of L is exactly "uniformly approximable by generators at some level", `SubmonoidEndOnePointCondition`).
L is a complete modular lattice with rank val and metric rd(x, y) = val(x ⊔ y) − val(x ⊓ y). Its *degree* is the
relaxed degree deg x = sup_{ε>0} inf { deg(𝔟)/q^f : gen_f(𝔟) is ε-close to x } [`submonoidEnd_2.ringHomEqSupport`]:
by definition the lower-semicontinuous envelope of the normalised degree of generators (the Γ-liminf).
The perfected cone 𝒞 = L²-filtrations of L [`submonoidEnd`]; deg ξ = ∫ deg(ξ_a) da. A level-f element is
c_f = (a ↦ gen_f(c_a)) for a saturated filtration c [`SaturatedFiltration.submonoidEnd_3`].

**1.1 Lifting** [`lift_of`, `liftGen_of`, `pullAt_of`; replaces `exists_liftImpl` / `existsReflStep`]. For f ≤ g and
𝔟 of finite degree, 𝔠 = (F*)^{g−f} 𝔟 satisfies gen_g(𝔠) = gen_f(𝔟) and deg 𝔠/q^g = deg 𝔟/q^f. One step:
fibre of F*𝔟 at p is the fibre of 𝔟 at φ(p) [`PullFib`] and down_{f+1} followed by one Frobenius is down_f
(`up_down_of`, Mathlib only); deg F*𝔟 = q·deg 𝔟 [`PullDeg`]; finite degree kept [`PullFin`].

**1.2 Generator density** [`genBound4_of`; release `genBound_4`]: x, y ∈ L have ε-approximants at a common level:
approximants at levels f, g by definition, lift both to max(f, g) (1.1). Pointwise closeness = lattice closeness
[`PtDist`, `genIff_of`]. Classical: the union over levels of the level-f "rational points" is dense in the completed
building — the analogue of density of ℤ[1/p]-points (here: of Frobenius-level points) in the Bruhat–Tits building
/ Tits cone; it holds by the *definition* of the completion, no Dirichlet approximation is needed.

**1.3 Degree approximation** [`degApprox_of`; release `genEqAeval`]: if deg x < ∞ then for every ε and all large g
there is 𝔠 with rd(x, gen_g 𝔠) ≤ ε and deg 𝔠/q^g ≤ deg x + ε. (Definition of deg as sup-inf: some (f, 𝔟) below
deg x + ε at radius ε; lift it to every g ≥ f by 1.1.) Companions, all from the definition: upper bound from
approximants [`degLe_of`], deg gen_f 𝔟 ≤ deg 𝔟/q^f [`genDeg_of`], lower semicontinuity along sequences
[`degLsc_of`, release `cBound_2`], and the quantitative form: generators η-close to x have deg ≥ deg x − ε
[`toRealBound_of`]; deg ⊤ = deg ⊥ = 0 [`degTop_of`, `degBot_of` from `ConstDeg`, `ConstFib`, `TopBotFib`].

**1.4 Joins** [`genSupInf_of`, `degSup_of`]: approximants 𝔞, 𝔟 (level f, radius η) of x, y give approximants
𝔞 ⊔ 𝔟, 𝔞 ⊓ 𝔟 of x ⊔ y, x ⊓ y at radius 2η: the quadrilateral inequality of a modular rank metric
rd(a ⊔ a', b ⊔ b') + rd(a ⊓ a', b ⊓ b') ≤ rd(a, b) + rd(a', b') [`quad_of`, from the class fields: modularity and
monotonicity; Birkhoff, *Lattice theory* X.§2] and gen commutes with ⊔, ⊓ [`GenJoin`, `GenMeet`]. With submodularity
of the family degree deg(𝔞 ⊔ 𝔟) + deg(𝔞 ⊓ 𝔟) ≤ deg 𝔞 + deg 𝔟 [`FamDrop`; classical: for subsheaves of a vector bundle,
deg(F + G) + deg(F ∩ G) ≥ deg F + deg G, here with the opposite sign convention of the "degree" of a saturated family]
and deg ≥ 0 [`DegNonneg`]: deg(x ⊔ y) ≤ deg x + deg y.

**1.5 Generic L² density** [`denseMem_of`, `monoApprox_of`, `compIs_of`; release `denseMembership`, `monotoneEqRel`,
`stepGt_20`]. In an L²-filtration space over a complete rank lattice L, let 𝒟 ⊆ L contain ⊤, ⊥, be ⊔-closed and dense.
Then finite-range filtrations with all steps in 𝒟 are dense: (a) approximate by a finite-range filtration supported
in [−R, R] [`FinApprox`: truncate, then discretise]; (b) its finitely many steps s_1 ≥ … are moved monotonically into
𝒟 by S ↦ ⊔{w(s_j) : s_j ≤ S} (w = a δ-approximant in 𝒟, w(⊤) = ⊤, w(⊥) = ⊥); relative ranks move by ≤ δ in both
directions (`rel_finsetSup_of`: rel(⊔ a_j, c) ≤ Σ rel(a_j, c)); (c) applying a monotone ⊤/⊥-fixing map to the steps of
a finite-range, bounded-support filtration gives an L²-filtration [`compIs_of`, with `stepLeft_of`, `intOn_of`]; (d)
bounded-support filtrations with pointwise δ-close steps are √(16R²δ)-close [`DistSupp`].

**1.6 `existsIsAlgebraicEval`** [`existsIsAlgebraicEval_of`]: 1.5 with 𝒟 = {deg < ∞}: ⊤, ⊥ (1.3), ⊔-closed (1.4),
dense (generators, 1.2–1.3).

**1.7 Chains** [`appEqRel_of`, `chain_of`, `monoFam_of`; release `appEqRel`, `monotoneOnMemValuationCondition`,
`monotoneOnEqConst`]. A finite chain s of finite-degree elements is approximated, at every large level f, by a
*monotone* family F of saturated families with rd(x, gen_f F(x)) ≤ ε and deg F(x)/q^f ≤ deg x + ε, F(⊤) = const ⊤,
F(⊥) = const ⊥. Induction on the chain from the top (smallest rank first is inserted last): given y ≤ x and a good
approximant 𝔠 of x, take a good approximant 𝔟 of y at the same level and use 𝔟 ⊓ 𝔠 ≤ 𝔠: by 1.4 it is 2δ-close to y,
and by submodularity deg(𝔟 ⊓ 𝔠) ≤ deg 𝔟 + deg 𝔠 − deg(𝔟 ⊔ 𝔠), where deg(𝔟 ⊔ 𝔠)/q^f ≥ deg x − ε/3 because gen(𝔟 ⊔ 𝔠) is
close to x ⊔ y = x (1.3, lower semicontinuity). ⊤/⊥ are sent to the constant families, which bound every family
[`ConstBounds`].

**1.8 `distLeAdd_34`** [`distLeAdd34_of`, `satFilt`, `support_of`, `stepMeas_of`, `stepInt_of`]. y finite range,
every step of finite degree. Its steps form a finite chain, ⊤ below −R and ⊥ above R (`support_of`: the extreme
values of a finite chain are attained). Apply 1.7 with δ = min(ε²/(16R²+1), ε/(2R+1)); c_a := F(y_a) is a saturated
filtration [`satFilt`: left-constancy from `stepLeft_of`]. Distance: 1.5(d). Degree: the integrands vanish outside
(−R, R] (deg ⊤ = deg ⊥ = 0) and differ by ≤ δ inside, so deg c/q^f ≤ deg y + 2Rδ ≤ deg y + ε (integrability of
finite-range step functions: level sets are intervals, `stepMeas_of`, Mathlib only).

**1.9 `distLeAdd_24`** [`rangeStrictBound3_of`, `distLeAdd24_of`]: first approximate ξ (deg ξ < ∞) by a finite-range y
with deg y ≤ deg ξ [`AvgApprox` applied to the lower semicontinuous weight deg (`degData_of`): truncate, then
discretise at an offset θ chosen so that the discretised integral does not exceed the original — averaging over θ
(Fubini) gives ∫ over θ of the discretised integral = δ·∫ deg(ξ_a) da]; every step of y then has finite degree
[`stepFin_of`]; then 1.8.

## 2. Classical sources

- 1.2–1.3: density of rational (here Frobenius-level, "ℤ[1/p]") points in the completion of a building / Tits cone
  (cf. the rational building of Bruhat–Tits, and Mumford–Fogarty–Kirwan Ch. 2 for rational one-parameter subgroups);
  in this formalisation it is the *definition* of the completed lattice and of its degree as a lower-semicontinuous
  envelope (De Giorgi's Γ-liminf). No Dirichlet approximation is used anywhere.
- 1.4: Birkhoff's metric lattice (modular valuation; quadrilateral inequality); submodularity of degree of subsheaves.
- 1.5: approximation by step functions in L² (truncation + mesh refinement), order-preserving rounding into a dense
  join-subsemilattice.
- 1.9 averaging: a random shift of the grid does not increase the expected value of a discretised integral (Fubini).

## 3. Overlap with the level-0 agent (`addBound_8`, `constSubmonoidEndEq`, `SaturatedFiltration.subLeDist`, `matrixBound_3`)

Against the union of those four closures: `distLeAdd24_r14` 502 has 26 outside, `existsIsAlgebraicEval_r14` 23,
`distLeAdd34_r14` 10, `genBound4_r14` 5 (release `distLeAdd_24`: 75 outside, `existsIsAlgebraicEval`: 44). Conversely
their closures are mostly outside ours: 425 / 405 / 363 / 353 outside ∪(our two composites, 504). So the density
layer is now essentially a sub-vocabulary of theirs; the weight theory is theirs alone.

## 4. Corrections to rounds 7–8

- Round 7's "density 121 / 120 outside" was measured against the cell half ∪ saturated families; against their own
  vocabulary they were 451 / 444 beyond, and ~430 of that was the weight-lift `pullIdentity_7` riding along in
  `exists_liftImpl`. Density is not where the jet theory is needed.
- Round 7 HN: "density with degree control `distLeAdd_24` (21)" was correct outside the Lipschitz calculus; its whole
  closure drops from 901 to 502.
- Round 8: `genBound_4` "6 outside the Φ' vocabulary" — 5 of the 6 are the lattice fact `PtDist`
  (`iffSubBoundMonotone`: the lattice distance is the sup of fibre distances); the 6th is glue, now ours.

## 5. Ranked: what still resists (smallest sub-lemmas)

1. **Truncation + discretisation** (`FinApprox` 70, `AvgApprox` 71, almost the same set): the release definitions
   `truncate`, `discretize` and their well-definedness (`stepGt_6`, `stepGt_17`), the reparametrisation `comp`
   (`cellGt`, `LeIInfLeISupTheory.*`), the L² metric of a reparametrisation (`distEqMax`, `lipschitzWithGtLam`,
   `distLeMul`, `tendstoGtDist_2`) and the joint-measure identity (`IsUpperSetMeasurableSndTheory.measureIdentity_10`
   = round 13's `JointComp`). Rounds 11–13 own all of this down to the 479 vocabulary of the cone (`trunc13`,
   `disc13`, `distMaxL13_of`, `discDist13_of`, `jointComp_of`) — but `comp`'s well-definedness is *outside* the
   density vocabulary (405/414). Smallest next step: construct the truncated-discretised filtration directly as a
   finite-range step function (as `compIs_of` does), leaving one leaf "dist(x, trunc_n x) → 0" (tail of the second
   moment; dominated convergence) and one "a shift by < δ moves by ≤ δ√rk".
2. `PtDist` 5 (`iffSubBoundMonotone` via `tendstoGt_2`: val(x ⊓ y) is the cofinite limit of fibre ranks) — the
   lattice structure of L; `DistSupp` 4 (`distBound_35` from the metric formula `distEqIoi`: provable from it).
3. `ConstBounds` 6, `TopBotFib` 2, `GenMeet`/`GenJoin` 1 each: facts about constant families and the lattice ⊤/⊥.
