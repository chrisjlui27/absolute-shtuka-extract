# Step 7, round 18: the 10-part bundle `PrimesStepTheory.sumCongrMatrixBound` (residue item 3 of round 3)

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R18Bundle/`. Written incrementally.*

## Log

- Start. Read STEP7.md rounds 2–3, the round-3 level-condition memo, `S07R3Level/Level.lean`, round-17 audit macros.
- Bundle structure read (`LipschitzStepBounds/StepConditionEvalIdentityLipschitz.lean:118`): 10 fields; every reader
  in the release (11 theorems in 8 files) uses it only through a structure projection `sumCongrMatrixBound.<field>`
  (grep: no `obtain`, no whole-bundle use). So a projection-aware closure is exact here.
- Tool (`Bundle.lean`, section `Tools`): closure pruned at non-repository modules (round 3 walked all of Mathlib, hence
  its 30–60 min runs), children cached, substitutions type-checked, and *projection-aware* bundles: in a constant whose
  proof names a bundle, `S.fᵢ bundle` contributes only the field proof `fᵢ` (traversal memoized on subterms — the fix
  for round 3's killed run 5). **Validated:** with round 3's (D) substitutions it reproduces round 3 exactly:
  `fieldIdentity_11` 1,653, `fieldIdentity_15` 1,461, `levelLog` 864, `logLeLogFinrank` 852.
- Run 1 (Ren layers, `#b18_p`/`#b18_direct2`), run 2 (consumers, (D)+bundle-aware, (E)); 12 min, peak RSS 7.7 GB.

## The bundle: 10 fields, sizes (closure / beyond own vocabulary), who reads them

`ExplicitBounds.PrimesStepTheory.sumCongrMatrixBound : StepConditionEvalIdentityLipschitz` (closure 2,037; 1,277
beyond its own vocabulary). Notation: `degLog_{q,n}(T) = deg T + log q · grpOverPrimes_q(T,n)` (degree of a step lattice
twisted by the local weight at the point `n` over `q`); `λ_{q,n}(y) = D(y) − log q · b_q(y,n)` (`logInProof_34`: Arakelov
degree of a filtration minus `log q` times its local Busemann pairing at `n`).

| # | field (type) | release proof | closure / beyond | plain math | content? |
|---|---|---|---|---|---|
| 1 | `stepCondition_20` (`StepCondition_10`) | `stepCondition_23` | 1,757 / 1,043 | for a k-tuple step datum `E` (k ≥ 2), a shift `s ≠ 0`, `u ∣ s`, window length `L`: some integer `a ∈ (a₀, a₀+L]` has `L · logFactorization(u,G; E(0,1)_a, E(s,1)_{a−Gk}) ≤ Σ_v D(z_v) − D(E(0,1)) + 186 R² log(2HR)` | **real**: averaging (pigeonhole over a window) of the `u`-factorization defect against the degree budget; Liouville/Thue-type counting |
| 2 | `evalIdentity_25` (`PrimesSubgroupEquivCondition_4`) | `degLogAct` | 632 / 113 | `grpOverPrimes`, `degLog`, `λ`, `scalarColumnImage` are invariant under the renaming group acting on both arguments | bookkeeping (naturality) |
| 3 | `lipschitz` (`PrimesIntegralIdentityCondition_5`) | `hnPolynomialLog` (round 2's L-leaf) | 966 / 444 | `degLog`, `λ` are `log q`-Lipschitz in the point `n`; `grpOverPrimes` is Lipschitz in `T` for the rank distance; `−λ ≤ log q · dist(n,o) · radius`; `λ` at `n = isUnitIffEval w` is bounded by `D − log q ⟨y,w⟩` | **real but classical**: Busemann functions are 1-Lipschitz; Cauchy–Schwarz in the CAT(0) cone |
| 4 | `succBoxMem` (`PrimesIntegralIdentityCondition_9`) | `logLogNatCastNonneg_3` | 1,323 / 786 | homogeneity `λ(c·T) = −c·degLog T`; **box-sum subadditivity** `λ(y ⊞ z) ≤ λ y + λ z + C R log(2R)` | **real**: the box-sum degree estimate (`logBound_30` / box lemma `stepBoundInProof_10`), the same one as round 3's S-side `succBoxMem` and piece 5 |
| 5 | `primesInProof_12` (`PrimesSubCondition_3`) | `finSummableHSClosed` | 938 / 511 | join defect ≥ 0 and `degLog S + degLog T + defect ≤ degLog(S⊔T) + degLog(S⊓T) + 4` | **real, classical**: submodularity of (twisted) degree of lattices |
| 6 | `stepIdentityDeg` (`PrimesIntegralIdentityCondition_8`) | `stepIdentityDeg` | 1,230 / 685 | the window-averaging operator `sumMemSubmodule_2(a,L,·)` keeps finite generation, integer steps (`R+L`), does not raise `D` or radius, commutes with reduction, and some step `c ∈ (a,a+L]` has `Δλ ≤ L·degLog(y_c)` | **real**: pigeonhole over a window again (same shape as field 1) |
| 7 | `logFactorization_2` (`PrimesSubCondition_20`) | `hULogBound` | 179 / 106 | monotone in φ; sub-additive over join/meet up to the defect; for pairwise coprime `m_f` prime to `q`: `Σ_f (log m_f φ_f rel − logFact(m_f,φ_f)) ≤ defect_q` | real, small: CRT/product-formula bookkeeping |
| 8 | `sumCongrInProof_2` (`SubgroupEquivSubCondition_2`) | `sumCongrInProof_2` | 89 / 3 | `logFactorization` is renaming-invariant | bookkeeping |
| 9 | `mvPolynomialEqLam` (`PrimesMatrixCondition_12`) | `matrixBound_148` | 830 / 309 | `b_q(T, ι(x ⊞ Θ)) ≥ b_q(T, ι x) + ⟨T,Θ⟩ − |T|·√(2 M(Θ,x))` | real, classical in form: second-order (law-of-cosines) lower bound for a Busemann function at a box sum |
| 10 | `matrixSupportMonomial` (`PrimesSupportMonomialCondition_8`) | `submoduleHN_4` | 1,117 / 595 | `M(mΘ, mw) ≤ m(scalarColumnImage(Nw,Θ) + m|Θ|²/(2N))` | real: quadratic (AM–GM with parameter N) bound, via HN of the column image |

Readers (all by projection; source grep): `valuationIdentity_5` {4,2,3}; `fieldIdentity_15` {9,10}; `levelInProof_10` {1};
`bLeLogFinrank` {6}; `degLogLeLog` {4,3}; IndRen `logLeLevel` {5,2,3}; LogFinrankLeDegLog (`degLogBound`,
`degLogLeLogFinrank`, `logFinrankLeDegLog`) {3,2,4}; `submoduleEqAevalDistinct` {5,7}; ZModMembership `logLeLevel` {4}.
**The bundle itself is pure bookkeeping**: it is a constructor of ten independent theorems, and every reader takes one to
three fields. What is real is the fields; of these, 2 and 8 are bookkeeping, 1 and 6 are window pigeonholes, 4 is the box-sum
degree estimate, 3/5/9/10 are classical-shaped inequalities of CAT(0)/lattice type.

## Consumers, counterfactual closures (beyond statement vocabulary)

(D) = round 3's last state. (D+P) = (D) + projection-aware bundle. (E) = (D+P) + `lawLocSubMass ↦ Ren.lawLocSubMass''`
(ignores its window *and* residue-bundle arguments) with `leRflHyPrimes'` blocked (justified: in (D) the only constants
naming it are `fieldIdentity_11` and `levelFieldIdentity`, both passing it as `hR` to `lawLocSubMass`; source
FieldIdentity.lean:37–38, RelativeInequalityAtGtInl.lean:37–38).

| consumer | release | (D) round 3 | (D+P) | (E) | bundle fields actually read |
|---|---|---|---|---|---|
| `fieldIdentity_11` | 2,398 | 1,653 | 1,288 | **1,229** | 2, 3, 4 (via `valuationIdentity_5`) |
| `fieldIdentity_15` | 2,270 | 1,461 | **1,067** | 1,067 | 9, 10 (directly) |
| `levelLog` | 1,787 | 864 | 864 | 864 | **none** |
| `logLeLogFinrank` | 1,980 | 852 | 852 | 852 | **none** |

**Flag (correction to round 3):** `levelLog` and `logLeLogFinrank` do not reach `sumCongrMatrixBound` at all in (D); round 3's
"what stops them" list put the bundle among their stoppers. Their remainder is round 3's other items (S-side box-sum degree
569/281, `distLevel'` 220, place geometry 213/221, equidistribution 186).

What is left (E), largest constituents (overlapping): `fieldIdentity_11`: `valuationIdentity_5` 1,075 (fields 2/3/4 + its own),
`levelFieldIdentity` 935, `lawLocSubMass''` 773, `locCastNonneg` 606, field 3 `hnPolynomialLog` 378, place geometry 213,
`submoduleConditionLocMeasure` 179. `fieldIdentity_15`: fields 9 ∪ 10 = 802, `valuationLeSize'` 289, `distLevel'` 220, place
geometry 213, `levelInProof3'` 186.

## The renaming bundle's readers of `leRflHyPrimes` (round 3's suggested next step), done

Source: `subgroupEquiv_16` destructures only residue-bundle parts 4 (`ScalarColumnImageDistCondition`, release `hyPrimes`
171) and 32 (`SubgroupEquivSupportMonomial_2`, `explicitBounds_78` 23); `logBoundLtOfLtOfLe` reads `hR` only through
`subgroupEquiv_16 hR`; `hyHB_3` reads only part 4. Plain math:
1. `subgroupEquiv_16` (`RootAckCardCondition`): given `y` of bounded height that is `e`-close at all but `m` window primes to a
   renaming-invariant residue law, there is a renaming `g` disjoint from the frame indices with
   `|y ⊞ g·y| ≤ √2|y| + 4e + dim₂` (parallelogram identity `|y⊞gy|² = 4|y|² − d(y,gy)²` + a far renaming `g'` with
   `d(y,g'y) ≥ √2|y|` from `subMass_2`, transported through one good prime by `lawLoc`), and `y ⊞ g·y` again satisfies the
   residue condition with `(2e + dim₂, m + rootAck₂)`. Part 4 gives reduction-compatibility of `⊞` and distances at all but
   `rootAck₂` primes; part 32 says renaming keeps the height data.
2. `logBoundLtOfLtOfLe` (`SumIdentityCondition`): induction on `j`: apply 1 and the box-sum degree bound `logBound_70`
   (`D(y⊞z) ≤ D y + D z + 2C r²`) to get the `√2^{-j}` decay `Φ y ≤ (a/√2^j + 2a')|y| + 4j(a+2a')(e+dim₂) + μ`.
3. `hyHB_3` (`RootAckCondition_2`): the residue condition is additive under `⊞` (union of exceptional sets + part 4 + the
   CAT(0) box-distance bound).

| lemma | release | `*_of` (parts 4/32 as hyps) | strict `*_strict` (all citations as hyps) | drop-in `'` |
|---|---|---|---|---|
| `subgroupEquiv_16` | 271 (+ the 727 bundle through `hR`) | 269 | **0 cited**; 6 beyond (instances: `IsIsometricSMul` of the renaming action, reached via Mathlib's `dist_smul`) | 395 |
| `logBoundLtOfLtOfLe` | 735 (+ bundle) | 514 (`logBound_70`) | **0 cited, 0 beyond** | 762 |
| `hyHB_3` | 43 (+ bundle) | 41 | **0 cited, 0 beyond** | 193 |
| `lawLocSubMass` (as applied) | 750 + 727 | — | — | `lawLocSubMass''` 773, reads neither `hW` nor `hR` |

Strict hypotheses are structures `SEFacts` (17 framework facts) and `LBFacts` (9, one real: `logBound_70`), stated with
`type_of%`. Note: the strict drop-in `hyHB3''` (387) is worse than `hyHB3'` (193) because it discharges all of `SEFacts` at
once — the same bundle effect we are removing; the per-lemma drop-ins are the right ones to substitute.

(F) `fieldIdentity_11` with the renaming bundle read by parts (source: `fieldIdentity_11` takes parts 5, 8; `levelFieldIdentity`
part 7 `existsDisjointRenaming`; `lawLocSubMass` blocked, those parts added as roots): **1,104**. (G) = (F) with
`valuationIdentity_5` replaced by the Lean drop-in below: **1,103** (bundle named nowhere).

## Lean consumer layers (`Cons`)

- `valuationIdentity5_of` (fields 2, 3, 4 as hypotheses; release proof copied): 655 beyond vocabulary in (D) (left:
  `distLeLogFinrank`/`levelLevelCondition` 560 — `distLevel'`, place geometry, equidistribution — and K-package arithmetic;
  9 release theorems cited, none from the bundle). Drop-in `valuationIdentity5'` with `degLogAct`, `hnPolynomialLog`,
  `logLogNatCastNonneg_3`: 1,074 as a constituent of `fieldIdentity_11`.
- `fieldIdentity15_of` (fields 9, 10 as hypotheses): **865** in (D); drop-in `fieldIdentity15'` (release statement,
  `matrixBound_148`, `submoduleHN_4`): **1,066** in (D) — equal to the projection-aware counterfactual (1,067), so the
  counterfactual is confirmed by an actual Lean proof. Left in `fieldIdentity15_of`: `valuationLeSize'` 289, `distLevel'` 220,
  place geometry `integralIdentityIdentity` 213, `levelInProof3'` 186; 36 release theorems cited, mostly K-package arithmetic
  (`powBoundInProof_*`, `logFinrank*`) and CAT(0) identities — not made strict this round.

## (3) The box-sum degree estimate

Shared core: `ArakelovDegree.logBound_30` (532 beyond): `suppLog(y⊞z) ≤ suppLog y + suppLog z + C R log(2R/δ)` given the
box hypothesis `LogPrimesLogCondition C`. With `scalarColumnImageBound_3` and `summableGtLog_2` blocked it is **2**; our
`BoxDeg.logBound30_of` (those two + `scalarColumnImageNonneg` as hypotheses) is **0 cited, 0 beyond**; drop-in 531.
The weight is the local box lemma `scalarColumnImageBound_3` (529): `b_ℓ(y,n) + b_ℓ(z,n) − colImage_ℓ(y,z) ≤ b_ℓ(y⊞z,n)`.
Its constituents: the layer-cake representation `b_ℓ(y,n) = Σ_steps grpOverPrimes_ℓ(y_a, n)` (`stepIdentity_5`, 371), local
submodularity of `grpOverPrimes` up to the join defect (`addBound_86`, 144), boundary values (`subEqZero_4/5`, 144/115), and
the integrated box lemma `stepBoundInProof_10` (116). Classical shape: submodularity of a (local) degree on a modular lattice,
integrated over a filtration (cf. slope/Harder–Narasimhan convexity, Grayson/Stuhler; Bost–Chen for Arakelov filtrations).
`summableGtLog_2` (83) is summability of the column-image defects.

Who uses it: bundle field 4 (`logLogNatCastNonneg_3`, 786; 663 outside the two inputs — the homogeneity half
`natAbsEqMul*`/`stepIocEq_3`), `logBound_70` (549; 254 outside), S-side `SupportMonomialCondition_6.succBoxMem` (496; 247 outside).
**Correction to round 3:** `SupportMonomialCondition_6.valuationLeSize` (275) and `SupportMonomialCondition_5.smulMonoGe` (276)
do **not** use the box-sum estimate; they are scaling lemmas (`IsFiniteStepGenerated.smul`, `IsIntegerStepWithin.smul`,
`D(N·y) = N·D(y)` via `mulIdentity_918`/`natAbsEqMul_2`). Only `succBoxMem` (and field 4, `logBound_70`) share the box estimate.

## Summary status table (piece | before | now | Lean | size)

| piece | before | now | Lean | size |
|---|---|---|---|---|
| bundle `sumCongrMatrixBound` as charged to consumers | 1,196 (whole bundle) | read by fields only | tool `#b18` (projection-aware) | fields read: `fieldIdentity_11` {2,3,4}, `fieldIdentity_15` {9,10}, `levelLog`/`logLeLogFinrank` none |
| `subgroupEquiv_16` | 271 + bundle 727 | strict, parts 4/32 | `Ren.subgroupEquiv16_strict` / `'` | 0 cited (6 instance) / 395 |
| `logBoundLtOfLtOfLe` | 735 + bundle | strict | `Ren.logBoundLtOfLtOfLe_strict` / `'` | 0 / 762 |
| `hyHB_3` | 43 + bundle | strict | `Ren.hyHB3_strict` / `'` | 0 / 193 |
| renaming bundle `lawLocSubMass` | 750 (+727 via `hR`) | reads neither window nor residue bundle | `Ren.lawLocSubMass''` | 773 |
| `valuationIdentity_5` | (in 1,075) | fields as hyps | `Cons.valuationIdentity5_of` / `'` | 655 (D) / 1,074 |
| `fieldIdentity_15` | 2,270 → 1,461 (r3) | fields as hyps | `Cons.fieldIdentity15_of` / `'` | **865** / **1,066** |
| `fieldIdentity_11` | 2,398 → 1,653 (r3) | (E) 1,229, (F) 1,104 | substitution + `Cons.valuationIdentity5'` (G) | **1,103** |
| `levelLog` | 864 (r3) | bundle not read | — | 864 |
| `logLeLogFinrank` | 852 (r3) | bundle not read | — | 852 |
| box-sum degree `logBound_30` | 532 | inputs as hyps | `BoxDeg.logBound30_of` / `'` | 0 / 531 |

## Ranked: what still resists

1. `fieldIdentity_11` (1,103): `valuationIdentity_5` drop-in 1,074 = field 3 `hnPolynomialLog` 378 + field 4 (box estimate) +
   `distLeLogFinrank/levelLevelCondition` 560; `locCastNonneg` 606 (reads `levelLevelCondition`); `levelFieldIdentity` 197.
   Smallest next step: `locCastNonneg_of` and `levelLevelCondition_of` (round 3: 560 = `distLevel'` 220 + equidistribution 186 +
   place geometry 139).
2. The local box lemma `scalarColumnImageBound_3` (529): the layer-cake identity `stepIdentity_5` (371) is the biggest piece —
   next: read it (it should be the integral representation of a Busemann function over the steps of a filtration).
3. `fieldIdentity_15` (865 with fields as hypotheses): `valuationLeSize'` (scaling, 289), `distLevel'` 220, place geometry 213,
   equidistribution 186.
4. Bundle field 1 `stepCondition_23` (1,757 closure, the biggest field) is read only by `levelInProof_10` — not on the
   `fieldIdentity` path; field 6 `stepIdentityDeg` (1,230) only by `bLeLogFinrank`. Both are window pigeonholes.

## Flags (changes to the picture)

- The 1,196 "bundle" was never one obstacle: it is a constructor of ten independent theorems, and each consumer reads 0–3
  fields. `levelLog`/`logLeLogFinrank` read none (round 3 listed the bundle among their stoppers — corrected).
- `lawLocSubMass` is the same kind of bundle a third time (14 parts; `fieldIdentity_11` reads parts 5 and 8,
  `levelFieldIdentity` part 7). Every "~1,500" in this region has turned out to be a bundle being destructured.
- The box-sum degree estimate is reached from three places (field 4, `logBound_70` inside `logBoundLtOfLtOfLe`, S-side
  `succBoxMem`), and its glue is now ours; its weight is one local inequality (`scalarColumnImageBound_3`).
- Tool fix: closures pruned at non-repository modules and children cached — measurements take 1–4 min instead of 30–60;
  projection-aware walking is now memoized (round 3's run 5 died of this). Peak RSS ~7.7 GB with attribution on four targets.

## Files

`own-abc/OwnAbc/S07R18Bundle/Bundle.lean` (1,643 lines; ~520 are round 3's mathematics copied because only `OwnAbc.Audit`
may be imported; compiles, no sorry, axioms propext/choice/Quot.sound; audit commands kept as comments by run);
`own-abc/OwnAbc/S07R18Bundle/audit-output.txt`.
