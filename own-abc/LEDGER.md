# Our own abc proof, level 2: the ledger

*Dec 26 2026, updated Dec 27–29 (steps 5h, 5b, 4, 5a and the 5a+3b glue made ours; steps 3a and 3b ours, E1 included since Dec 29: all of steps 1–5 are now ours). Thread "Make understood abc steps our own". Lean 4.34.1,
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
| 3a (part) | the root count at level 0 (a level-0 polynomial with `B+1 ≤ p` roots of multiplicity `> θp^m` and degree `≤ Bθp^m` is 0); the one-variable interpolation lemma G(1) from the elimination output, with the rounding done (`e = (2m+3)M+1`, `(1+x)^k ≤ 2` for `2kx ≤ 1`; plain powers replace the Frobenius trick); the iteration of the one-digit removal (E3 from E1 and E2); the slicing G(1) ⇒ G(d) (induction over sets of variables: the low-weight coefficients in the old variables of a shifted polynomial are one-variable polynomials in the new one, killed by G(1); then the coefficients in the new variable are killed by induction); and the composition with `Ξ` (a derivative of `Q` composed with `Ξ` in Witt arithmetic has weight `≤ e₀N` and order `> θ` at each box point, by the digit-weight count for the weights and for the negated weights) | `S03Root.root_count` (= the release's `PrimeCharPCondition_64`), `S03G1.g1_of_elim`, `S03Iter.e3_of`, `S03Slice.slicing`, `S03Xi.xi_comp`, on `S03Taylor`, `S03Ideal` | vocabulary only (≤ 26 defs: Witt coordinates, `D`, the weight and order submodules, `idealDep`, the elimination statements taken as hypotheses) |
| 3a, 3b (input 17) | an irreducible polynomial in the Witt coordinates over an algebraically closed `K` of characteristic `p` has a nonzero level-0 derivative: `D_(l,j)^p = D_(l,j+1)` (perturb the generic point by `p` Teichmüller vectors at digit `j` and read off the coefficient of `ε_0⋯ε_(p−1)` twice: one `ε` at a time gives `D_(l,j)^p`, in one go the digits of `[ε_0]+…+[ε_(p−1)]` are homogeneous of degree `p^i` and the multilinear coefficient of the second is `−(p−1)! = 1` by the ghost equation and Wilson); so all digit derivatives vanish; they are derivations, unitriangular against the partial derivatives; so every exponent is divisible by `p` and `F` is a `p`-th power | `S03I17.input17` (on `S03I17a`, `S03I17b`; replaces the release's `pushNotInProof_2`) | vocabulary only (≤ 14 defs: Witt coordinates, `D`, `ev`) |
| 5a | the auxiliary form: a nonzero `P` of degree `N p^m`, `x`- and `y`-degree `≥ (D+i)p^m`, whose derivatives `D_I P` vanish to order `(e−1)D − (e+m+1)·wt I` at the three charts `σ_v` for every `p ∤ e`. Existence by a weighted Siegel lemma (unknowns and conditions indexed by Witt tails, count closed by `count_lt`); the chart bound becomes `t_0`-divisibility through 1-units (`w^(p^m) ≡ 1`), roots for `p ∤ e` and an injective monomial substitution; derivatives by a Teichmüller perturbation `Y = [t_0^(e+m)]·W` and Taylor | `S05A.auxiliaryForm_own` (= the release's `PrimeCharPCondition_6`; files `S05ACount`, `S05AWitt`, `S05ASiegel`, `S05ATri`, `S05AMono`, `S05AExist`, `S05AUnit`, `S05AChart`, `S05ADeriv`, `S05A`) | vocabulary only (≤ 46 defs: Witt coordinates, `ev`, `D`, the action and chart maps, the weight and chart submodules) |
| 5a+3b | the glue: 5a's `P` and 3b's `h` give `grpOver h ∈ _171 · (weight ≤ δ)`. `grpOver` sends a degree-`δ` form to weight `δ`; the elimination's `R = Σ f_I D_I P` is split into its weight-`δ` part, each `x^b D_I P` being isobaric; each `D_I P` with `wt I ≤ 4m+3` keeps 5a's conditions, because `D_J D_I = Σ_L c_L D_L` with constants `c_L ∈ K` (the coefficients of the Witt sum `y + y'`, defined over `K`) | `Glue.sizeValue_own` (= the release's `CardConditionCondition`, `S05Glue`; uses `Step3.D_D_eq`) | vocabulary only (≤ 46 defs) |
| 4 | a coprime-divisor budget gives an integer criterion budget: extend the system by `t` and four gadget variables per stage factor, apply the coprime budget at `J' = 4kJ`, `k' = 1000k⁸`, rescale at the first prime `q` (`L = ⌈J/(c log q)⌉`), then map the original null space into the extended one (`H_E ∘ Φ`) and transfer the vanishing back from `z' ≡ y/q^e (mod p^n)` | `S04Assembly.criterionBudget_of_coprime` (21 files `S04*`) | vocabulary only (32 defs: the criterion, the coprime condition, the null spaces, Witt coordinates, `grpOver`, `ev`) |
| 3a, 3b (E1) | the quantitative elimination: from a box of weights `a_v w(f v) = g` and polynomials `U` of weight `< g` whose ideal holds a nonzero kept-digit `R`, a nonzero kept-digit `R'` in `J^ρ` of bounded weight. The Taylor map `τ` (`x_{f v} ↦ T_v + lower`); box division by triangularity (the products `G^e x^β` have top monomial `ae + β`, injective by division with remainder) and its weighted form; the norm E1b on the free box quotient (determinant terms lie in `J^ρ`, weights cancel over permutations); the monic equation E1a (base change to `Frac K[S]`, the generic projection, transport of the reduction into a weight filtration that collapses modulo `I`, so `X` is integral; clear denominators); the wiring, with our own simplex lattice count | `Step3.e1_own` = `e1_of (Box.e1b …) tau_own`, files `S03Tau`, `S03Box`, `S03BoxW`, `S03E1b`, `S03E1aWt`, `S03E1aDen`, `S03E1aProj`, `S03E1a`, `S03E1Wire`; 0 release theorems | vocabulary only (the statements `ArithmeticCondition_*`, `MvPolynomialSubmoduleShiftData`, `ExpCardCondition`, `mvPolynomialPolynomial_4`) |
| 10 (CN, part) | the diagonal splits into odd-graded rank-one pieces: `δ_ab X^(2a+1) ≡ Σ_{r<N} (1−X²) X^(2r+1) H_r(a+1) H_r(b+1)  (mod X^(2N+1))`, the one new idea inside CN's quadratic inequality (generating function `t(1+t)^r/(1+X²t)^(r+1)`; stronger than the release's mod `X^N`). Release proof read: `Isomorphic.lean` | `S10Split.diag_split`, `diag_split_weak` | none (Mathlib only; our own `H`) |
| 10 (rigidity) | the rigidity lemma of the gadget bound (release `distBound_156`) for any `GeoSpace` (a pseudometric with interpolation satisfying CN, the quadrilateral inequality and Busemann convexity): a square with Euclidean diagonals spans a flat bilinear square (`Sq.dist_S_eq`); `GeoSpace`s are closed under ultralimits (`ultra`); compactness gives `γ > 0` (`rigidity`). The release statement follows in `S10Bridge.distBound_156_ours`, whose closure (261 release theorems, against 319 for the release proof) is exactly CN and the metric basics for valuation metrics | `S10Geo`, `S10Rigid.rigidity` (0); bridge `S10Bridge` | none (Mathlib only); the bridge uses `IccMaxData` |
| 10 (CN, splitting) | the unit matrix on `P(m,l)² × P(m′,l′)²` is `Σ_{j ≤ 4(m+m′)} Ψ_j`, each `Ψ_j` of rank `≤ |pairsLe|·(j+1)` across `x | y` and its partial transpose of rank budget `4(m+m′) − j` (release `mvPolynomialGtBit`). Follows the structure of the release's `Isomorphic.lean` (read in full; plain math in `step10-cn-math.md` §3.1 (b)–(e)), with the diagonal congruence replaced by our `diag_split_weak` and our own `H` | `S10SplitSym.unit_split` (0) | none (Mathlib only) |

Every row above compiles against Mathlib alone except 3a, input 17, 4, 5a, 5b, 5d and 5e, which need the release's definitions to state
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

**How 5a is proved (ours).** Plain math in `research/own-abc-level2/step5a-math.md`. Each file audited at 0:
* `S05ACount` (Mathlib only): the count. Unknowns are monomials `x_0^c₀ y_0^c₁` times Witt tails `α, β` (`ht`, `wt`);
  conditions are the low-`x`-degree monomials and the chart monomials; `count_lt` is the weighted inequality
  `q·(Σ_conditions x^wt) < Σ_unknowns x^wt` (geometric tails, `Σ_g x^g` against `exp(log)`).
* `S05ASiegel`: a weighted Siegel lemma: conditions triangular against unknowns in a weight, with fewer conditions
  than unknowns counted by `x^weight`, have a nonzero common solution.
* `S05AWitt`, `S05ATri`: digits at arbitrary levels `L n`; in characteristic `p` the index weight `j p^j` survives
  Witt products (`V^i[a]·V^k[b] = V^(i+k)[a^(p^k) b^(p^i)]`; false over `ℤ`). So the matrix action and the chart
  are triangular (`frame_own` = `_98`, `chartImpl_own` = `_97`).
* `S05AMono`, `S05AExist`: monomials from tails, and existence (`existence_own` = `_141`).
* `S05AUnit`: 1-units in characteristic `p`: `(1 + x)^p − 1 ∈ V^(k+1)` for `x ∈ V^k`, so `w^(p^m) ≡ 1` on digits `≤ m`
  and `w ≡ (w^f)^e` when `e f ≡ 1 (mod p^m)`; `[c]·w` has digits `c^(p^n) w_n`.
* `S05AChart`: chart bound ⇒ `t_0^g ∣ Q(t^e u, s)` (`chartDiv_own` = `_126`): the substitution
  `t_j ↦ t_0^(p^j) t_j`, `u_j ↦ u_0^(p^j) u_j` is injective on exponents and turns `Q(t^e u, s)` into the chart
  evaluated at `x_0 = t_0^e u_0`, `x_j = ρ_j`, `ρ = τ υ^f`; a weight `W(t_0) = −1`, `W(t_j) = p^j` finishes.
* `S05ADeriv`: derivatives (`deriv_own` = `_78`). `t^e` divides `[t_0]^(e+m)` up to digit `m` by the ring identity
  `a^(e+m) ∈ ((a+x)^e, x^(m+1))` (`x = t − [t_0] ∈ VW`); the perturbation `Y = [t_0^(e+m)]·W` is a substitution
  fixing `t`, and Taylor reads off `λ^(mdeg I)·(D_I P)(Z)` as the coefficient of `W^I`. (This replaces the memo's
  substitution argument for this step.)
* `S05A`: assembly with `B'_v = 1, swap, [[1,−1],[0,1]]` (`auxiliaryForm_own` = `_6`).

**Release proofs read for step 5a.** None while writing it: only statements (`Chart.lean`, the definitions in
`DisjointUnion.lean` and `Submodule.lean`, `TightAtom.sig`) and the file and lemma names of `DiteTrueWittVector.lean`
(which show the release also uses `e f ≡ 1 (mod p^m)` and a monomial map). After 5a was done we read
`SizeValue.lean` (the 5a+3b glue, `sizeValue`).

**How the 5a+3b glue is proved (ours).** Plain math in `research/own-abc-level2/step5a-math.md` §7; Lean in `S05Glue`,
each piece at 0 release theorems: `grpOver_mem` (weights of `grpOver`), `split_mem` (homogeneous split, through
Mathlib's weighted homogeneous components), `D_D_span` (Taylor of Taylor with constant coefficients: `(y + y')^L` is
base-changed from `K`), `D_mem_122` (the chart conditions pass to `D_I P`), `D_mem_171`, `sizeValue_own`. Release
proofs read: `SizeValue.lean` (the wiring, same as ours) and the statements of its helpers (`rMemSubmodule`,
`grpOverMemSubmoduleDep`, `depMembership`, `submoduleMembership_31`), not their proofs.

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

**How 3a's pieces are proved (ours).** Plain math in `research/own-abc-level2/step3-math.md` (§2.3, §3, §5). The
release's 3a is `Ξ-composition (slicing (G(1) from (E3 from (E1, E2))))`; we replaced G(1), E3, the root count, the slicing and the composition with `Ξ`, and then E2 and E1: nothing in 3a is imported.
`S03Taylor`/`S03Ideal`: Taylor of Taylor, Leibniz, the derivative ideals and their powers, order of vanishing via
Taylor coefficients, orders add, derivatives cost their weight. `S03Root`: the root count. `S03G1`: G(1); it needs no
ideal-power step, only orders of products. `S03Iter`: `D_0 = id`, our own count of the `rm` higher digits and our own
finiteness instance (the release's goes through a release theorem), and the induction removing a highest digit at a
time. `S03Assembly`: the wiring.

**Release proofs read for step 3.** `HGGHspan` (the `Ξ` composition); `MvPolynomialPolynomial` (E1b, the norm on the
box quotient), all of it; `HnormHcomapEq`, all of it (E1a's assembly; read Dec 28–29 before our `S03E1a`, which keeps its shape: transport, weight count, clearing denominators); `SubmoduleMvPolynomial`, `SubmodulePolynomial` (the weight count, `monicMemI`); `MvPolynomialPolynomial2`, `HshiftHcoeff` (E1's wiring), `CoeffCMapDomainZero` (the Taylor map); `MvPolynomialMvPolynomial` (structure only) and `AsSumSumMembership` (lemma list) for box division, whose proofs here are our own (triangularity); `EvalEqZero` (statements only); `PushNot` (input 17's outline; our proof of
`D^p = D_next` is different, see the input 17 row);
`EvalGtLow` and `Slice` (3b's assembly and descent); `Elim` (`detRem`, the wiring of the elimination chain). Our
Lean for 3a's pieces was written from our memo; the wiring in `S03Assembly` follows `detRem`'s, which is the point
of it.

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
| 3a | Witt interpolation | **now ours** (Dec 29; E1 was the last import): `Step3.wittInterpolation_own`, 0 release theorems (was 288) | paper and Lean | 0 |
| 3b | Witt derivative elimination | **now ours** (Dec 29): `Step3.wittElimination_own`, 0 release theorems (was 288) | paper and Lean | 0 |
| 6 | the geometry and its degree: 6.A a degree exists, 6.B submodularity with defect, the nine estimates at 2000 (added Dec 30; details and the new step 6 → gln map in `STEP6.md`; Dec 30 evening: the image-defect rules E1, E2 (subadditive form), the Schmidt law and 6.B submodularity are **ours**, `Step6Map.Own.*`, 0 beyond the vocabulary; Dec 31: 6.A's Zorn and invariant-solution layers ours, 0) | `nonempty_arakelovDegree`, `MatrixDegreeCalculus.degBoundInProof` | 6.B and the Zorn layer **paper**; no cycle gains **sketch**; nine estimates **no** | 6.A 1,340, 6.B 879 (inside step 7's closure) |
| 7 | the datum gives the coprime budget (with 3a): Arakelov degree and the bound at 2000, lifts, digit-model pinch, window prime by Markov | `criterionBudget_of_geometry` | partly: window prime, Markov, choice of `p`, recursion **paper**; lift family `MaxLogCondition` (≈1,800 decls), step-function calculus under the pinches, atom closeness (exact Gaussian law), the nine estimates at 2000 **no** | 16,143 (of which lift family 11,772, pinch 4,287, degree bound 2,678; overlapping) |
| 8 | crossings are not cheap (`dualNumber_3`) | `AbsoluteShtuka.Chain.step8_dualNumber` | parity endgame ours (earlier threads, 9 decls); **Dec 31: in own-abc** as `S08ParityRank`, `S08Endgame`, and `S08Step.step8_own : Compression → (PermCondition_2 → SubmoduleSpanCondition_8 → False)` (0); `step9_own''''` = LB from `Compression` + four-point ⇒ flat only (0). Universality / compression (≈3,185 decls) **no** | 2,530 |
| 9–10 | LB ⇔ a flat exists; LB gives a Liouville flat certificate | `step10_flat_of_lowerBound` | TFAE and compactness paper; duality paper given a toolkit; four-point ⇒ flat sketch (gap: CN for valuation metrics); gadget bound sketch (rigidity lemma) | 989 |
| 9 (inside 9–10) | LB by contradiction: no LB ⇒ cheap crossing (C1) and cheap routing (C2), against step 8 | **partly ours** (Dec 30): `OwnAbc.S09Step.step9_own` (the contradiction, 0) and `cheapCrossing_own` (C1 from duality, 0: tree inequality ⇒ crossT ≤ sumT, unpacking of sumT^⊗l into square networks, dyadic format, counting); bridge `S09Bridge.lowerBound_own` imports duality (`expBound_12`, 247), four-point ⇒ flat (`finsuppEqAdd`, 595), rerouting (`notPosHdiam`, 271). **Dec 31: cheap routing (C2) ours too**: `S09Routing.routing_own` (from duality, 0; was release `hspanCond`, 333) and `step9_own'` (LB from step 8 with only duality, four-point ⇒ flat, rerouting as inputs, 0). **Dec 31: duality ours** (`S09DualFinal.duality_own`, 0; was `expBound_12`, 247) **and rerouting ours** (`S09RerMain.rerouting_own`, 0; was `notPosHdiam`, 271); `step9_own'''` = LB from step 8 with only four-point ⇒ flat (step 10) as input, 0 | C1 and C2 paper and Lean (`existence-memos/step9-math.md` §2–6); duality, rerouting paper | 0 for the two own theorems; bridge 3,309 |
| 11 | a flat certificate gives the datum | `step11_existence_of_flat` | ℓ-adic price paper; rank as far-field slope, Gaussian chain law, assembly of the 34 fields (≈5,900 decls) **no** | 7,218 |

Totals (repository theorems in the closure, equation lemmas included): `abc_of_datum` 15,974 (16,024 before E1, 16,027 before the reduction lemma, 16,039 before the 5a+3b glue, 16,160 before 5a, 16,166 before input 17, 16,174 before E2, 16,177 before 3b's descents, 16,179 before 3b's graded part, 16,204 before 3b's extraction, 16,206 before 3a's
pieces, 16,272 before step 4 became ours), of which step 7 is 15,974 (`criterionBudget_of_datum`, 16,024 before E1, 16,032 before input 17, 16,040 before E2,
16,043 before the slicing and `Ξ`, 16,077 before 3a's pieces); `Chain.existence` 10,496; `abc` 24,466 (24,516 before E1, 24,519 before the reduction lemma, 24,531 before the 5a+3b glue, 24,652 before 5a, 24,658 before input 17, 24,666 before E2, 24,669 before 3b's descents, 24,671 before 3b's graded part, 24,696 before 3b's extraction, 24,795 before 5h and 5b, 24,764 before 4, 24,698 before 3a's
pieces). 3a's and 3b's own counts fell from 288 to 0, but `abc_of_datum` only by about 45, because
step 7's closure (still imported) overlaps most of what they used; 5a (225 on its own) took `abc_of_datum` down by 121. Our own steps add none.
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
   the gadget bound and the Liouville clause) and the rigidity lemma of the gadget bound. *Dec 29, on paper:*
   the **rigidity lemma is understood** (`step10-rigidity-math.md`, all [W] given CN, the quadrilateral inequality,
   Busemann convexity and closure under ultralimits: a square with Euclidean diagonals spans a flat bilinear square,
   then compactness). For **CN**, the metric chain from three tensor inequalities to CN is understood
   (`step10-cn-math.md` §2). *Dec 30:* the one new idea inside the quadratic inequality (I3), the polynomial-matrix identity that splits
   the unit matrix on odd partitions into pieces of complementary square-root rank, is now **understood**
   (`step10-cn-math.md` §3.1, derived in closed form and machine-checked). Its core congruence is ours in Lean
   (`S10Split.diag_split`, 0). What is left of CN is bookkeeping marked [S]. *Dec 31:* the **rigidity lemma is
   ours in Lean modulo CN** (`S10Rigid.rigidity`, 0, for abstract spaces; `S10Bridge.distBound_156_ours` re-derives
   the release statement with only CN and metric basics imported). The splitting itself (`mvPolynomialGtBit`) is
   ours too (`S10SplitSym.unit_split`, 0). What remains for CN in Lean is the rest of its release closure: 231
   release theorems in 24 files (about 4,000 lines), the largest being `SubIsClosedIInter`, `CommConv`,
   `ComapSubmodule`, `SymMul` and `ValuationSubringCondition`. Release proofs read for step 10: in `src/Q/WittVectorsAndTensors/TensorValuationMetrics/`,
   `CommConv`, `CommIcc`, `Spec`, `ValuationSubringCondition` (all), `CommProdSum` (`uniformPoints_8`,
   `powBoundInProof_300`), `Isomorphic` (all), `SymMul` 130–238, `Base` 30–99, structures of `SubIsClosedIInter`;
   in `src/P/Framework/TensorValuations/LiouvilleFlats/`, `DistBound2`, `Bound`, `CondSuccCondition`, `SideData`
   (all), and the statements of `distBound_4`, `distBound_5`, `mulIdentity_52`, `addBound_94`. In the release, CN
   (`TensorValuation.distBound_5`) has 231 release theorems in its closure, and the rigidity lemma (`distBound_156`) has 319.
5. ~~**E1a's weight count**~~ understood Dec 28 (`step3-math.md` §7): `B/I` is a finite `O`-module because a
   weight filtration `F(y)` collapses to `F(N)` modulo `I` (divide exponents by the box; the transported reduction
   drops the weight), so `X` is integral and a monic relation lies in `I`. Release proofs read to close it:
   `SubmoduleMvPolynomial.lean` (`monicMemI` and its helpers) and the main theorem of `HnormHcomapEq.lean`. The
   generic-projection lemma it rests on is ours (`S03Proj.proj_own`, release proof not read), and so is the reduction
   lemma (`S03Red.reduction_own`). So steps 3–5 have no piece left that we do not understand.

Outside step 7 (which has its own thread), nothing in steps 1–5 is imported any more: E1, the last piece, became
ours on Dec 29 (`Step3.e1_own`, 0). (5h, 5b, 4 and 5a were made ours on Dec 27, and the 5a+3b glue, the generic-projection lemma and the reduction lemma on Dec 28; so were all of 3a and 3b except E1, input 17 included.)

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

## Status at the Dec 31 pause (added by the handoff thread)

The project paused on Dec 31 until Tuesday 5 Jan (handoff: `HANDOFF.md` at the repo root). Rows above may lag the
PRs below; all five were merged on Dec 31 (~17:00 UTC), but the rows above were not all rewritten:

- **PR 120** (step 6): 6.A's Zorn and invariant-solution layers ours (`Own.exists_addMonoidHom_of_noFreeGain`,
  `Own.exists_invariant_solution`, 0); layer 3 beyond vocabulary 802 (no cycle gains 717, span 309).
- **PR 119** (step 10): rigidity lemma ours modulo CN (`S10Rigid.rigidity`, 0; bridge `distBound_156_ours` 261 =
  CN + metric basics); CN's unit-matrix splitting `S10SplitSym.unit_split` 0. CN for valuation metrics still imported
  (231 release theorems).
- **PR 121** (steps 8, 9, 11): step 9's C2, duality and rerouting ours; `step9_own'''` needs only four-point ⇒ flat;
  step 8 = `Compression → False` (`step8_own`, 0); step 11 measured (`existence-memos/step11-closures.md`).
- **PR 118** (step 7 rounds 7–24) and **PR 122** (Gaussian groundwork handoff): see `STEP7.md`; Pythagoras 469.

The totals above (`abc_of_datum` 15,974, `abc` 24,466) date from Dec 29 and should be re-measured (the PRs are now merged).
