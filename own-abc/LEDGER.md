# Our own abc proof, level 2: the ledger

*Dec 26 2026, updated Dec 27 (steps 5h, 5b and 4 made ours). Thread "Make understood abc steps our own". Lean 4.34.1,
Mathlib d13f23b, the archive tree of this repo.*

**What this is.** abc, compiled along the project's 11-step readable chain, with every step marked **ours** or
**imported**. The top theorem is `OwnAbc.abc_of_datum : Datum → AbcStatement.AbcInequality` (the datum is one
`ArithmeticGaussianGeometry`, the release's object) and `OwnAbc.abc : AbcStatement.AbcInequality` with existence
imported. Both: `propext, Classical.choice, Quot.sound`, no `sorry` (see `check-output.txt`).

**What "ours" means here (the strict standard).** A step is ours only if (1) its proof was written in this thread
from our plain-math understanding (human proof v2/v4, the research memos), not copied or re-cut from Alpöge's
release or Sernau's rewrite; and (2) the closure audit (`OwnAbc/Audit.lean`, `#audit_ours`) finds **zero release
theorems** in its proof term. It may use the release's *definitions*, because the statement it proves is the
release's own proposition (checked to be literally the release's definition by `rfl` in `OwnAbc/Bridge.lean`).
Mathlib is used freely and is not counted as imported. Imported inputs enter our theorems as explicit hypotheses,
so they are visible in the statements, not hidden in the closure.

## Ours (written here; 0 release theorems in each closure)

| step | what it says | Lean | release definitions used |
|---|---|---|---|
| 1 | radical bounds at level `n+2` above a cutoff `B ≤ tower 2 x` give abc with exponent `1 + 1/(n+1)` and constant `tower 3 (x+1)`; then the tower-shaped cutoffs give the release's constant `tower 3 (12n + 90)` | `S01Reduce.abc_of_radicalBound`, `Abc.abc_of_radicalBounds` | none (Mathlib only) |
| 2a | grouping: `x = w ∏ u_e^(e+1)`, `u_e` coprime, `(1 − 2/r) log x − log rad x ≤ Σ e log u_e` (our construction: `k = ⌈v/r⌉`, `d = ⌊v/k⌋`) | `S02Grouping.primePowerGrouping` | none |
| 2b | encoding: a small-radical triple becomes an integer point with two stages of coprime factors whose multiplicities beat the stage budgets | `S02Encoding.smallRadicalEncoding` | none |
| 5c | the encoding polynomials have degree `≤ r² + 1` and coefficients `≤ 3` | `S05Admissible.encodingPolynomialsAdmissible` | none |
| 5d | contradiction: the criterion's good prime `p ∤ bc` kills the certificate at the Witt point, but there it equals `(bc)^(p^m(2κ+1))` | `S05Contradiction.contradiction`, with our lemma `ev_grpOver_wittVector` | vocabulary only (67 defs: the criterion, the Witt-coordinate encoding, `grpOver`, `ev`) |
| 5e | assembly at the level-`j` parameters, and monotonicity of the criterion in its thresholds | `S05Assembly.radicalBound_of_budget`, `criterion_mono` | vocabulary only (69 defs) |
| 5f | the level-`j` parameters are admissible; this is where the depth exponent `4j − ⌊j/11⌋` comes from | `S05Parameters.parametersAdmissible` | none |
| 5g | the Siegel count closes at those parameters: the harmonic Witt gain `T·H_m` pays the `20th` the depth costs | `S05Count.countClosesAtLevel` | none |
| 5h | the geometry's composite cutoffs sit below `tower 2 (12j + 65)` (Mathlib copies of the budget composite, bounded by hand) | `S05Cutoff.cutoff_le_tower`, `Bridge.cutoff_le_tower` | none (Mathlib only; equal to the release's by `rfl`) |
| 5b | the certificate `(X₁(X₀+X₁))^(2κ+1)` lies in the stage-2 null space for every `p > k` | `S05Certificate.certificate` (proves the release's `PrimePlaceCarrierCondition_3`) | vocabulary only (58 defs: Witt coordinates, `D`, `grpOver`, the null spaces) |
| 4 | a coprime-divisor budget gives an integer criterion budget: extend the system by `t` and four gadget variables per stage factor, apply the coprime budget at `J' = 4kJ`, `k' = 1000k⁸`, rescale at the first prime `q` (`L = ⌈J/(c log q)⌉`), then map the original null space into the extended one (`H_E ∘ Φ`) and transfer the vanishing back from `z' ≡ y/q^e (mod p^n)` | `S04Assembly.criterionBudget_of_coprime` (21 files `S04*`) | vocabulary only (32 defs: the criterion, the coprime condition, the null spaces, Witt coordinates, `grpOver`, `ev`) |

Every row above compiles against Mathlib alone except 4, 5b, 5d and 5e, which need the release's definitions to state
their propositions.

**How 5b is proved (ours).** Six files, each audited at 0 release theorems:
* `WittWeight`: a weight calculus for Witt vectors. A filtered ring, polynomials filtered by weighted degree, and
  "digits at level `c`" (`x_i` has weight `≤ c·p^i`); Witt addition, subtraction and multiplication preserve digit
  levels (`c + c'` for products), via the weights of Mathlib's `wittStructureRat`.
* `WittTaylor`: the release's weight filtration is ours (`submoduleDep` = `polyF`); **Taylor along Witt
  addition**, `P(x + y) = Σ_I (D_I P)(x)·y^I`, and `D_I P` has weight `≤ γ − wt I`.
* `S05Encoding`: the substitution `ψ` (`t₀ ↦` the other coordinate, `t₁ ↦ u_{v,e}`, `t₂ ↦ c_v ∏_{e'≠e} u_{v,e'}^(e'+1)`)
  scales weights by `≤ r² + 1` and turns `t₁`-vanishing into divisibility by `u₀^(p^m G)`; the split
  `(a, b) = ψ(sig v (e+1)) + ρ` with `ρ` the place carrier in one slot (exact, up to the digits that are read).
* `S05Stage1`: the Taylor split of `P(a, b)`: terms with `wt I < 1` are divisible by `u₀^(p^m G)`, terms with
  `1 ≤ wt I ≤ N` lie in the place-carrier ideal, terms with `wt I > N` vanish; with the `τ`-weight inequality this
  puts the factor evaluations in the stage-1 null space.
* `S05Binary` (Mathlib only): binary forms. If every monomial of `F` (degree `d`) is divisible by `X₁^a`, `h ≠ 0`
  has degree `δ ≤ a` and `M + δ ≤ d + 1`, then `F ∈ h·Hom + X₁^M·Hom` (triangularity); for `ℓ = X₀ + X₁` by a change
  of coordinates. So `(b(a+b))^(2κ+1) = h·A + ℓ^(3κ+2)·B`.
* `S05Certificate`: Frobenius-lifting commutes with renaming and turns degree into weight; assembly into the
  stage-2 null space.

**How 4 is proved (ours).** Plain math in `research/own-abc-level2/step4-math.md`. Files, each in the audit of
`criterionBudget_of_coprime` (0 release theorems):
* `S04Witt` (Mathlib only): the finite inverse `(1 + T)^(−d)` of a Witt vector with zero first digit, Teichmüller
  scaling, and "integers congruent mod `p^n` have the same first `n` digits".
* `S04Homog`, `S04HomogOne`, `S04Homogenize`: re-homogenization `H_N` at the digit `t₀`, its rules (sum, product,
  shift, the unit `one`), and weighted homogenization of integer polynomials with `ρ(x·u^(−d)) = u^(−D)·ρ̃(x, u)`.
* `S04Transfer`: the substitution `Φ: x_l ↦ x̃_l·t^(−d_l)` and the **transfer**: if `H_N(Φ P)` vanishes at a Witt
  point `y` with `y_t` a unit and `y_{x̃_l} ≡ z_l·y_t^(d_l)`, then `P(z) = 0`.
* `S04Weight`, `S04WittHom`, `S04RelHom`, `S04RelMap`: the weight cost of `Φ`; the relation ideal maps to the
  homogenized relations.
* `S04Ideal`, `S04IdealH`, `S04IdealPhi`: `H_E ∘ Φ` maps the relation part `S` into `S'·W'`.
* `S04Factor`, `S04BezoutW`, `S04Null`, `S04NullMap`: the factor rule (`grpOver(ũ)^g = grpOver(X₀)^g·grpOver(X₁)^g + R·Q`),
  the Bezout division by the `t₀` padding (gadget `X₂t + X₃X₀ = 1`), and the stage induction `null_map`.
* `S04Height`, `S04Sizes` (Mathlib only): integer log heights, the size of a polynomial value, `log q ≤ J/(40k⁶)`
  for `q ≤ 2(4kJ)^10`, and every size check of the extended system.
* `S04System`, `S04Members`, `S04Assembly`: the extended system (`Ext = ι ⊕ {t} ⊕ (Fin s × φ × Fin 4)`), its
  relations vanish at `y/q^e`, their relation pieces lie in `S'`, and the assembly.

**Release proofs read for step 4.** The two-prime plan and the `q`-adic rescaling were ours on paper (human proof
§4, track 38). The Bezout gadget `X₂t + X₃X₀ − 1` (needed to divide out the `t₀` padding) was **learned from the
release**: before writing §4.4 of the memo we read the release's proofs of `mvPolynomialInProof_512`,
`constantTuple_2` and `maxInProof_61`. Everything in the Lean was written here; no release proof is used or
transcribed, and the closure contains none.

## Imported (the to-do list for level 3)

Ordered along the chain. "Understood" says what our plain-math write-ups cover: **paper** = a written proof exists
in our human proof or a memo, but we have not written the Lean; **sketch** = argument with named gaps; **no** =
only the statement and a Lean pointer. Sizes are the number of repository theorems in the imported Lean theorem's
proof closure (`#audit_ours`, `check-output.txt`).

| step | what it says | Lean (imported) | understood | size |
|---|---|---|---|---|
| 3a | Witt interpolation: vanishing on a small integer box gives vanishing at every integer Witt point | `AbsoluteShtuka.Proof.wittInterpolation` | paper (human proof §3) | 288 (shares its closure with 3b) |
| 3b | Witt derivative elimination: a nonzero form of bounded weight has a nonzero homogeneous `h`, degree `≤ κ`, in its derivative ideal; needs Witt carries, not jets | `wittElimination` | paper (§3, track 48, lift-elimination memo) | 288 |
| 5a | Siegel count: a nonzero auxiliary form with the prescribed vanishing exists | `auxiliaryForm` | paper (§5; the closing inequality is now ours, 5g) | 225 |
| 5a+3b | count + elimination give a nonzero `h` in the stage spaces | `stageSpaceNonzero` | paper | 420 |
| 7 | the datum gives the coprime budget (with 3a): Arakelov degree and the bound at 2000, lifts, digit-model pinch, window prime by Markov | `criterionBudget_of_geometry` | partly: window prime, Markov, choice of `p`, recursion **paper**; lift family `MaxLogCondition` (≈1,800 decls), step-function calculus under the pinches, atom closeness (exact Gaussian law), the nine estimates at 2000 **no** | 16,143 (of which lift family 11,772, pinch 4,287, degree bound 2,678; overlapping) |
| 8 | crossings are not cheap (`dualNumber_3`) | `AbsoluteShtuka.Chain.step8_dualNumber` | parity endgame ours (earlier threads, 9 decls); universality (≈3,185 decls) **no** | 2,530 |
| 9–10 | LB ⇔ a flat exists; LB gives a Liouville flat certificate | `step10_flat_of_lowerBound` | TFAE and compactness paper; duality paper given a toolkit; four-point ⇒ flat sketch (gap: CN for valuation metrics); gadget bound sketch (rigidity lemma) | 989 |
| 11 | a flat certificate gives the datum | `step11_existence_of_flat` | ℓ-adic price paper; rank as far-field slope, Gaussian chain law, assembly of the 34 fields (≈5,900 decls) **no** | 7,218 |

Totals (repository theorems in the closure, equation lemmas included): `abc_of_datum` 16,206 (was 16,272 before
step 4 became ours), of which steps 7 and 3a together are 16,077 (`criterionBudget_of_datum`); `Chain.existence` 10,496;
`abc` 24,698 (24,795 before 5h and 5b, 24,764 before 4). Our own steps add none.
(Release counts dropped by a few on Dec 27: auto-generated equation lemmas such as `aevalIdentity.eq_1`, `grpOver.eq_1`,
`ev.eq_1` and `submoduleDep_3.eq_1` used to be created by our own `rw`/`simp` calls and then counted, sometimes only
when every module is loaded; our proofs now state those unfoldings as our own `rfl` lemmas instead.) Steps 3–5's imported pieces together are
under 1,000. So the readable half (steps 1–5) is now almost entirely ours or understood on paper, and the weight sits
in step 7 and in existence. For comparison, the release's own proof of 5g (`countingFits`) has 2 repository
theorems; ours replaces it with 0.

## The pieces we do not understand

This is the list the user asked for: what stands between level 2 and an independent proof, with the parts we have
on paper removed.

1. **Step 7's analytic core.** The lift family (`MaxLogCondition`, ≈1,800 declarations, no ultrafilter; the
   Liouville strength sits in the field `top`, a doubling lemma using the geometry axiom `prod`), the step-function
   calculus under the two pinches (≈5,300 lines), atom closeness through the exact Gaussian law, and the nine
   estimates behind the degree bound at 2000.
2. **Step 8 universality** (C1 ∧ C2 ⇒ a low-rank `½·I` mod ℤ): ≈3,185 declarations of sorting, routing,
   compaction and hashing.
3. **Step 11 assembly**: rank as a regularised far-field slope, the Gaussian chain law, the 34 fields (≈5,900
   declarations).
4. **Step 10's two named gaps**: CN (the EG curvature inequality for valuation metrics, used by four-point ⇒ flat,
   the gadget bound and the Liouville clause) and the rigidity lemma of the gadget bound.

Understood on paper but not yet written by us in Lean (next to make ours, cheapest first): 3a interpolation,
5a count, 3b elimination. (5h, 5b and 4 were made ours on Dec 27.)

## What this does not claim

- It is not an independent proof: the imported rows are Alpöge's (through our extract), and the top theorem's
  closure contains them.
- "Ours" is about who wrote the proof and what its closure contains. Several of our steps are natural and may
  coincide in idea with the release's (the statements are the release's, by design). The release's proofs of steps
  1 and 2 were not opened in this thread; the statement of the release's private lemma behind
  `ev_grpOver_wittVector` was seen before ours was written, and ours uses only Mathlib's `constantCoeff` where the
  release uses its own lemmas.
- Step 5b follows the same plan as the release (Taylor split of the factor evaluations, then the binary-form step).
  The plan was ours on paper (track 38, human proof §5), but before writing it we read the release's statements of
  the intermediate steps (`PrimeSubmoduleDepCondition_3`, `PrimePlaceCarrierCondition`, `PrimeLocalResolutionDataCondition`)
  and, in the previous phase, the top of its proof (`hkLeSelfPow`, `finrankBoundLeMulOfPosLeft`). Every lemma in our
  proof was written here; none of the release's proofs of those steps is used or transcribed. Step 5h copies the
  release's *definitions* of the budget composite (to state it in Mathlib) and bounds them by our own arithmetic.
- The datum is the release's `ArithmeticGaussianGeometry`, not Definition v4's adelic model, which the release does
  not read (v4 §5).

## Build

`lake build OwnAbc.Check` from the repo root (Lean 4.34.1, `lake exe cache get` first). The Mathlib-only modules
(`Statement`, `S01Reduce`, `S02Grouping`, `S02Encoding`, `S05Admissible`, `S05Parameters`, `S05Count`) also check
with `lake env lean` in seconds once Mathlib is fetched.
