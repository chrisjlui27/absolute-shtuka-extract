# release-graphs: existence census of the release edition, all 56 parts (explorer graphs)

Agent: `release-graphs`. Date: 2026-12-26. Source: `~/src/alpoge-anon-claude` @ d4095ec, `explorer/data/views/<Part>/graph.json.gz` (56 views) plus `explorer/data/<project>/ext.json.gz`. No Lean was built. Paths below are relative to `projects/<NN>/src/` unless a project is named; the same module has the same path in every project, but line numbers can differ by a few lines between projects.

Tags: **CHECKED** = I read the source or ran the query. **INFERRED** = follows from graph reachability or names, source not read.

## 0. Verdict in one paragraph

The frozen prediction P1 ("exactly one existence site per part") does **not** survive as worded. The geometry existence is in all 56 closures, but (a) four parts (ERH, Artin, Dedekind ×2) reach it only through a *strengthened* statement `∃ A, PreservesStepJoinsAtPrimes A ∧ IsFrobeniusRankInvariant A`, whose extra clauses are proved from the construction, not from an arbitrary `A`; (b) every one of the 56 parts also uses `nonempty_arakelovDegree (A) : Nonempty (ArakelovDegree A)`, a second `Nonempty` of an axiom-carrying structure, proved by Zorn (Hahn–Banach style) and consumed through its fields; (c) every part uses a family of `∀ W, Nonempty (S W)` theorems over residue geometries, proved with ultraproducts and Zorn, on the consumer side; (d) the two Zilber–Pink parts have one closed `Nonempty` statement with no geometry parameter. Nothing found is an *independent geometry-like hypothesis object* except possibly (d). Details and exact citations follow.

## 1. Method (what the numbers mean)

- Closure = down-closure of the view's root in the graph (`deps`, all edge types). CHECKED equal to `summary.json: used` for rational abc (30,576).
- **Mathlib names are not graph nodes**, but each project's `ext.json.gz` lists, per declaration, the Mathlib/Batteries/core constants it refers to directly (`refs[pidx[i]]`). I used that for soft-device detection, so it is exact for *direct* references and blind to soft devices hidden inside a Mathlib lemma that is not itself on my list. CHECKED.
- Soft-device seed = a declaration in the closure with a direct reference to: Zorn (`zorn_*`, `IsChain*`, `exists_maximal_of_chains_bounded`, `Order.Ideal.IsProper.exists_le_maximal`, `WellOrderingRel*`, `Module.Baer.extension_property*`); ultrafilter (`Ultrafilter*`, `*hyperfilter*`, `*ultrafilter*`); `Filter.Germ*`; Hahn–Banach (`exists_extension_norm_eq`, `exists_dual_vector*`, `riesz_extension`); Tychonoff (`isCompact_univ_pi`, `isCompact_pi_infinite`, `Pi.compactSpace`, `Function.compactSpace`); Baire (`BaireSpace*`, `dense_iInter*`, `dense_sInter*`, `*residual*`). No Banach-limit, invariant-mean or Alaoglu constant occurs in any project's `ext` table. CHECKED (pattern search over the union of all 25 `ext` name tables, 48,992 names).
  - Caveat: `Filter.Germ` is also used for germs of analytic functions, so "germ" is not always an ultrapower. `Classical.choice/choose/Nonempty.some` are too common to be informative and are only counted.
- Existence-shaped theorem = declaration whose conclusion (text after the first top-level colon of its signature) is `Nonempty …`, or `∃ x : S, …` with `S` a structure of the project, possibly under `∀`; one level of `def X : Prop := Nonempty …/∃ …` aliases is resolved through the theorem's real statement edges.
  - An earlier version resolved aliases by short name and produced false hits (short names clash across namespaces); fixed, all figures here are from the fixed run.
  - Blind spots: variables declared by `variable` are not in the signature; `∃` hidden under more than one definitional layer; structures passed as explicit hypotheses of the root.
- Geometry-existence set E = theorems concluding `Nonempty ArithmeticGaussianGeometry`, `∃ A : ArithmeticGaussianGeometry, …`, or `HasBinaryGaussianModel` (= `Nonempty BinaryGaussianModel`).
- **Chain side** = closure nodes not reachable from the root once E is removed. **Consumer side** = the rest. (The graph's own `idom` field agrees on spot checks.)
- "Soft device in down-closure" is an over-approximation of "the proof needs it": I traced the actual seed for the sites named in §3, not for all 2,071 catalogued theorems.

Scripts: `~/census/release-graphs/` (`lib.py`, `main.py`, `report.py`, `why.py`, `path.py`; copies in this folder). Run time ≈ 2.5 min for all 56 views.

## 2. The geometry existence, per part (task items 1 and 3)

Files: `parts_table.csv` (56 rows), `calls.txt` (parts grouped by call-site signature).

- `ArithmeticGaussianGeometry` (the structure) is in all 56 closures. CHECKED (query).
- Theorems named `nonempty_arithmeticGaussianGeometry_*` are in **52** closures, not 56. Absent in ArtinHolomorphy, DedekindConjecture.Compositum, DedekindConjecture.Quotient, ExtendedRiemannHypothesis (project 14). CHECKED. So the earlier claim "AGG + its existence theorem in all 56" is true for the structure and false for the named theorem.
- Project 14 uses instead (CHECKED, source read):
  - `ZeroFreeHalfPlane.cMemAsIdeal : ∃ A : ArithmeticGaussianGeometry, PreservesStepJoinsAtPrimes A` — `P/GaussianGeometryExistence/Analytic/BinaryGaussianModel.lean:21`
  - `exists_arithmeticGeometry_with_frobenius_and_stepJoins : ∃ A, PreservesStepJoinsAtPrimes A ∧ Field.IsFrobeniusRankInvariant A` — `P/GaloisGaussianGeometry/BaseGeometryExistence/ExistsArithmeticGeometryWithFrobeniusAndStepJoins.lean:13`
  - Both run the same chain (binary model → mixed seed → represented model → power-invariant model `Z`) and then take `Z.primesEqGrpOver` / `Z.primesEqRed`. The two extra properties come from `Z`, i.e. from the construction. They are not derived for an arbitrary `A`. Definitions: `PreservesStepJoinsAtPrimes` at `P/GaloisReductionEstimates/PrimeDigitCones/DigitsCore.lean:28`; `IsFrobeniusRankInvariant` at `P/GaloisGaussianGeometry/BaseGeometryExistence/Pair.lean:52` (rank of `red P S` unchanged when a matrix is replaced by its entrywise `P`-th power).
  - The two Zilber–Pink parts contain both forms (the plain one and the project-14 one).
- The existence theorem's shape (project 11, CHECKED): `nonempty_arithmeticGaussianGeometry_of_binaryModel (m : BinaryGaussianModel) : Nonempty ArithmeticGaussianGeometry`, `P/Framework/GaussianModels/StepRankIntegrals/SurjectiveIffValuation.lean:64`. Its argument is supplied by a separate closed theorem `Arithmetic.G.nonempty_binaryGaussianModel : HasBinaryGaussianModel`, `P/GaussianGeometryExistence/Diophantine/BinaryGaussianModel.lean:8`, itself from `nonempty_liouvilleFlatCertificate` and `nonempty_binaryGaussianModel_of_liouvilleFlat`. So "the one existence statement" is a chain of at least six `Nonempty` theorems: LiouvilleFlatCertificate → BinaryGaussianModel → GaussianSeedModel MixedAlphabetIndex → RepresentedGaussianModel → PowerInvariantGaussianModel → ArithmeticGaussianGeometry.
- Call sites of the geometry existence (distinct consumer declarations that invoke a theorem of E from outside E): 1 in 40 parts, 2 in 12 parts, 3 in 4 parts (LangSilverman, SharpMordell, ZilberPink ×2). CHECKED (query). The distinct sites over the whole release:

| parts | consumer decl | file:line (call line) |
|---|---|---|
| 23 | `arithmeticConditionAuxiliary` | `P/GaussianGeometryMethod/LiftsAndGenerators/ArithmeticConditionAuxiliary.lean:105` (107) |
| 14 | `arithmeticCondition_19` | `P/AbcPolynomialMethod/TowerConstants/ArithmeticCondition2.lean:8` (11) |
| 5 | `maxIdentity_39` (rational abc, Roth, Subspace, ClassGroups, MordellPlaneCurves) | `P/AbcPolynomialMethod/TowerConstants/ArithmeticCondition2.lean:10` (14) |
| 8 + 2 | `boundedDegreeCardIdentity` | `P/NumberFieldHouses/RestrictionOfScalars/BoundedDegreeCardIdentity.lean:20` (21); project 13: `P/NumberFieldAbc/NumberFieldGaussianGeometry/BoundedDegreeCardIdentity.lean:15` (17) |
| 5 | `matrixInProof_461` (BMY, LangVojta, FromEquations, Shafarevich ×2) | `P/ResidueGeometry/PrimeErrorTerms/Matrix.lean:9` (11) |
| 3 | `maxIdentity_45` | `P/ResidueGeometry/ResidueBoundAssembly/ArithmeticCurveHeights.lean:63` (67) |
| 4 + 2 | `galoisPrimeEstimateInputs` | `P/GaloisGaussianGeometry/BaseGeometryExistence/GaloisPrimeEstimateInputs.lean:13` (14) |
| 4 + 2 | `bGtIooCondition` | `P/GaussianGeometryExistence/Analytic/BinaryGaussianModel.lean:31` (32) |
| 1 each | `boundedDegreeResRed_2`, `boundedDegreeResRed`, `subDep_5` ×2 | see `parts_table.csv` |

- Chain-side size ("existence-only side"): 9,797 to 10,391 declarations depending on the part; **10,391 for rational abc**, confirming the earlier figure. CHECKED. It is smaller (9,797–9,906) in BMY, LangVojtaFiniteness, FromEquations and the two Shafarevich parts, because their consumers call into the chain's internals (see §3.4). If only the AGG-named theorems are cut (not the binary-model existence), the figure for rational abc is 1,816.

## 3. Other existence sites (task item 2)

Catalogues: `existence_sites_catalog.csv` (2,071 existence-shaped theorems, with conclusion, soft devices below, parts, direct users), `soft_device_seeds_catalog.csv` (2,529 declarations with a direct soft-device reference, with parts), `groups.txt` (181 groups by produced structure).

Counts, consumer side: each part has 17–40 `Nonempty`-shaped and 76–131 `∃ structure`-shaped theorems with a soft device somewhere below (see columns `n_other_*` of the table). Consumer-side soft-device seeds: Zorn and ultrafilter in all 56 parts, Tychonoff in 52, Baire in 9, `Filter.Germ` in 9, Hahn–Banach constants in 7.

### 3.1 `Nonempty (ArakelovDegree A)` — all 56 parts — a genuine second site, dependent on the first

- `ArithmeticProofFramework.nonempty_arakelovDegree (A : ArithmeticGaussianGeometry) : Nonempty (ArakelovDegree A)`, `P/Framework/SubmoduleSystems/LatticeSystemsAndDegrees/NonemptyArakelovDegree.lean:14`. CHECKED (source).
- Structure `ArakelovDegree A` (`…/ArakelovDegree.lean:45`): a function `deg : A.M.Sub ι → ℝ` with nine axioms (nonpositivity, additivity on direct sums, reindex and group invariance, entropy lower bound on steps, image and cut inequalities). CHECKED.
- Proof: `aevalIdentity_30` (`…/FinsuppLinearCombinationsInCompletion.lean:131`) gives an invariant `f` and an additive `φ` bounded below on a cone; underneath, `AddSubmonoidCondition_3.indepNotMem` (`…/AddSubmonoidMaximal.lean:13`) takes a maximal additive submonoid of `V × ℝ` by `zorn_le_nonempty₀`. This is a Hahn–Banach-type extension by Zorn. CHECKED (source of the Zorn lemma and of the statement of `aevalIdentity_30`; the middle of the chain `sumIdentity_166` → `existsLogLogPos` read only at statement level).
- Use: `obtain ⟨d⟩ := nonempty_arakelovDegree A` directly after the geometry is obtained, e.g. `ArithmeticCondition2.lean:15` (project 11); in project 14 it is packaged as the field `degree : ∀ A, Nonempty (ArakelovDegree A)` of `GaloisPrimeEstimateInputs` (`P/GaloisPrimeEstimates/ArithmeticDegree/GaloisPrimeEstimateInputs.lean:14-19`). The witness is used only through its fields. CHECKED for these two sites; 14 direct users in all (list in the catalogue).
- Classification: meets the brief's definition of an existence site. It holds for every `A`, so it adds no hypothesis beyond the geometry, but the degree function is a second non-constructed, non-unique object. Earlier notes that treat the degree as "a field of the geometry" are not accurate for the release.

### 3.2 Residue-geometry models — all 56 parts — derived sites, `∀ W`

All of these are on the consumer side in every part and are stated for an arbitrary `W : ResidueGaussianGeometry p` (`= GaussianGeometry (AlgebraicClosure (ZMod p))`, `P/Framework/GaussianModelRealization/PartitionPaths/ResidueGaussianGeometry.lean:16`). The geometry supplies such `W` as the field `res P` (`ArithmeticGaussianGeometry.lean`, field `res : ∀ P : Nat.Primes, GaussianGeometry (AlgebraicClosureZMod P)`). In rational abc they enter through `E.WidthExponentTheory.arithmeticInProof_60`, passed as a universally quantified lemma at `P/AbcPolynomialMethod/AbcOverRationals/RationalAbcTheorem.lean:26`. CHECKED.

The `Nonempty`-shaped ones present in all 56 closures (by name):

| theorem | statement | file:line (project 11) | devices below |
|---|---|---|---|
| `nonempty_primeDigitModel` | `[W.IsDense] : Nonempty (PrimeDigitModel W)` | `P/Framework/PrimePowerFiltrations/StableGLAndDigitModels/PrimeDigitModel.lean:32` | ultrafilter, Zorn |
| `nonempty_primePowerFiltrationSystem_of_seven_le` | `Nonempty (PrimePowerFiltrationSystem D)` | `…/GoodRuleTowers/PrimePowerFiltrationSystem.lean:31` | ultrafilter, Zorn |
| `strictMonoEqUniv` | `Nonempty (GoodRuleTower D η l)` | `…/GoodRuleTowers/GoodRuleTower.lean:37` | ultrafilter, Zorn |
| `matrixPosOneDivPosOfNat` | `Nonempty (BaseFamLimHjData D γ)` | `…/GoodRuleTowers/HjTendstoIffDistTendstoZero.lean:49` | ultrafilter, Zorn |
| `massSubgroupZMod` | `Nonempty (LiftingModel D η l G)` | `…/LiftingModels/MassSubgroupZMod.lean:17` | ultrafilter, Zorn |
| `subgroupMulAction` | `Nonempty (DirectionalUltralimit a V)` | `…/AsymptoticGeometry/DirectionalUltralimit.lean:42` | hyperfilter on ℕ, in its own proof |
| `measurableSetEqIoc`, `outPrime`, `sizeBound` | `Nonempty (SpectralRepresentation X)` | `P/Framework/PointHyperplaneModels/ModelConstruction/MeasurableSetEqIoc.lean:16` etc. | ultrafilter, Zorn |
| `rangeNNRat` | `Nonempty (DenseDenseBaseToNNRealCoeData X)` | `…/ModelConstruction/ExistsNullCondition.lean:75` | Zorn |
| `subgroupEquivEqApp` | `Nonempty (MeasureSubgroupEquivCondition …)` | `…/SpectralRepresentations/SubgroupEquivEqApp.lean:37` | Zorn |
| `existsWittVectorTruncate` | `Nonempty (TowerConstantsImpl O Q)` | `…/ModelConstruction/TowerConstants.lean:51` | ultrafilter |

- Call site read (CHECKED): `combEqAdd_2`, `P/ResidueGeometry/ResidueApproximation/CoeffConditionCondition.lean:107`. Given any `W`, it does `obtain ⟨c⟩ := coreInProof_6 …` (a dense core `c.W'`; no soft device below it), `obtain ⟨D⟩ := nonempty_primeDigitModel`, `obtain ⟨S⟩ := nonempty_primePowerFiltrationSystem_of_seven_le D hp`, and `(strictMonoEqUniv …).some` for the towers.
- How the ultrafilter enters `PrimeDigitModel` (CHECKED by trace, 256 soft seeds below): through `outPrime W` → `measurableSetEqIoc` → `existsSubgroupZModExt` → … in `P/Framework/PointHyperplaneModels/ModelConstruction/` (ultraproducts of submodule systems: `UltrafilterSubmoduleSystemProduct`, 268 ultrafilter seeds in that directory, 259 in `P/Framework/SubmoduleSystems`).
- Classification: existence sites by the letter of the definition (structure with axioms, soft device, witness used through fields), each universally quantified over the residue geometry. They are "theorems about any `W`" and so consistent with P2, but they are not constructions: P1's "exactly one site" is false if these are counted. I list them as **derived sites** and leave the scoring to the coordinator.
- Borderline in the same family: `isHomogeneousUnitsGt : Nonempty (PrimeZModWittVectorStabData …)` (`P/AbcPolynomialMethod/WittExtensionAxioms/ExistsAtTop.lean:15`, 43–52 parts), whose only soft seed is `Order.Ideal.IsProper.exists_le_maximal` (a maximal order ideal); `submonoidEndAckMembership : Nonempty (SubBoundedLatticeHomData M hM)` (`P/ResidueGeometry/SplittingSteps/Push.lean:62`, 45 parts, Zorn). Borderline because a maximal ideal is the brief's "routine choice", but here it is of a lattice, not a ring, and the result is a structure.

### 3.3 Project 14 (ERH, Artin, Dedekind ×2) and Zilber–Pink: extra derived sites

Additional consumer-side `Nonempty` theorems with soft devices below, in these parts only (INFERRED from graph and names unless stated): `Nonempty (SubmoduleZModLamLamData …)` (`P/LogMeasureWeights/WeightFamilyBounds`), `Nonempty (SubmoduleZModFinLamData …)`, `Nonempty (IdealPrimesAlgebraMapAbsNormEqData …)` (`P/LogMeasureWeights/LatticeResidueCounting`), six `Nonempty (NeZeroSubmoduleZModDigitsData …)` (`P/ResidueConePoints/PrimewiseSpans`), and for Artin/Dedekind about 15 more in `P/ResidueBoxFamilies/*` and `P/GaloisPrimeEstimates/*`. Most have only 3 ultrafilter seeds below (the shared `Ultrafilter`-typed parameters), so the soft device is probably not essential to them; the ones with 125–282 seeds inherit the §3.2 machinery. Full list: filter the catalogue on these parts.

### 3.4 The five CAT(0) parts (BMY, LangVojtaFiniteness, FromEquations, Shafarevich ×2)

- These have about 1,130–1,260 consumer-side ultrafilter seeds, against about 280 elsewhere. The extra ones are in `P/GaussianGeometryEstimates/Ultralimits` (343), `P/LocalDegreesAtPrimes/WordMatrices` (157), `P/GaussianGeometryMethod/UltralimitSequences` (125), `P/GaussianGeometryMethod/RandomIntegerVariables` (62), `P/MetricUltralimits/CAT0Ultralimits` (31). CHECKED (query).
- Consumer-side existence theorems specific to them: `lamInProof_34 : Nonempty (d.UltrafilterLamPlaceClsData 𝒰 u lam)` (`P/LocalDegreesAtPrimes/FinrankAndSaturationBounds/LamTendstoAtTopMono.lean:30`, depends on a geometry and its Arakelov degree), `logBoundRep : Nonempty (S.ProjectiveVarietiesRealConditionData …)` (`P/GaussianGeometryEstimates/Ultralimits/ProjectiveVarietiesRealConditionData.lean:59`), `matrixInProof_461 : Nonempty (MatrixIndepConditionFilterPrimesData …)` (`P/ResidueGeometry/PrimeErrorTerms/Matrix.lean:9`, CHECKED: it takes `HasBinaryGaussianModel` and an ultrafilter datum `R` as hypotheses and calls the geometry and degree existence inside).
- In these parts four chain theorems are reachable from the consumer side: `Nonempty τ.Real` (`P/Framework/GaussianModels/StepRankIntegrals/LocalResolutionDataNeZero.lean:19`, used by `lamInProof_34`), `Nonempty τ.SubMonoMonotoneShiftData`, `Nonempty τ.LamSubMonoShiftData`, `Nonempty (InlCondition M P)`. So these parts read per-prime realisation data that is *not* a field of `ArithmeticGaussianGeometry`; it is an ingredient of the construction, re-derived over a given datum `τ`. INFERRED (graph); I did not read `τ`'s type. This bears on K4 in the predictions file: "fields of the same geometry object" is not exact.

### 3.5 Zilber–Pink only: one closed `Nonempty` with no geometry parameter

- `GivenLeafTheory.MatrixSubmoduleCondition_2 : Prop := Nonempty EvenAevalIdentityValuationData` (`P/SiegelModularVarieties/PureShimuraAssembly/SumsTailGt.lean:8`), proved as `subgroupSubalgebraSubring` (`P/SiegelModularVarieties/PureShimuraAssembly/LieBoth.lean:572`, re-exported at `P/PureShimuraBounds/ComplexityPropagation/UseExit.lean:1594`). CHECKED (source).
- The structure is `PureShimura.EvenAevalIdentityValuationData` with one field `C : ∀ D : Dt, D.BaseBaseIsAlgebraicYData` (`P/PureShimuraVarieties/AdicGaloisImages/YExt.lean:126`); `BaseBaseIsAlgebraicYData` (`YExt.lean:104`) carries theta-coordinate functions `θ M`, algebraic numbers `ζ M`, and a relation indexed by `ℂ ≃+* ℂ` on points of `D.X` with level components `u N`, with group-law axioms (`one`, `inv`, `mul`). By its content this is an action of field automorphisms of ℂ on a uniformised family: a canonical-model datum. CHECKED (fields read); the interpretation is mine.
- It is consumed as a hypothesis-like object: `(S : PureShimura.EvenAevalIdentityValuationData) (n : GaussianRealDistCondition S)` at `UseExit.lean:1906` and `:1916`, with `GaussianRealDistCondition S` using `S.C D` (`P/PureShimuraBounds/EffectiveWitnesses/AckMonoLeftIterateSuccApply.lean:37`). CHECKED.
- Soft seeds below its proof (18, traced): `Filter.Germ` (`P/PureShimuraVarieties/GaloisActionOnPoints/CoeEqGerm.lean:38-52`), Baire (`P/PureShimuraVarieties/SymplecticEmbeddings/TopologicalClosureCosSqArctan.lean:99`, `P/SiegelModularVarieties/BoundedRealizations/HsurjHball.lean:15`), `isCompact_univ_pi`, a few ultrafilter-as-compactness uses. Whether any of them is essential, I did not establish.
- Classification: **borderline, and the best candidate in the release for a site independent of the geometry**. Reasons for borderline: it may be an explicit (if non-canonical) construction that merely passes through Baire/compactness lemmas; `Aut(ℂ)` already forces choice in the classical theory of canonical models. It is in both Zilber–Pink closures and no other.

### 3.6 Consumer-side soft devices that are proof techniques, not existence sites (by name)

These produce numbers, bounds or contradictions, not a structure used through fields. INFERRED from names and directory unless stated; each is listed with file and parts in `soft_device_seeds_catalog.csv`.

- Hahn–Banach constants (CHECKED by query, 4 declarations): `exists_dual_vector''` at `P/MilnorWoodMethod/BoundedCocycles/HrootsAevalIdentity.lean:46` and `exists_extension_norm_eq` at `P/MilnorWoodMethod/L2SliceExtension/OrIffNotImpLeftOutMap.lean:24` (FromEquations, BombieriLangHypersurface, SharpMordell, UniformBombieriLang); `riesz_extension` at `P/TranscendenceValuations/SmoothHypersurfaceCharts/LinearPMapSmulLeSmulOfNonnegLeft.lean:119` (Shafarevich.Varieties); `exists_extension_norm_eq` at `P/InvariantKernelsAndNorms/FixedLocusForms/FiniteDimensionalRankLtAleph0Iff.lean:84` (Zilber–Pink ×2).
- Ultraproducts of function fields and curves: `P/CurvesOverFunctionFields/CurveUltraproducts` (64 seeds), `P/FunctionFieldValuations/UltraproductFunctionFields`, `…/LaurentExpansions`, `P/TranscendenceValuations/*` (one part each, mostly FourTermEquation, Shafarevich.Varieties, SharpMordell, LangSilverman).
- Nonstandard point counting: `P/EllipticTranscendence/NonstandardPointCounting` (23 seeds; 2 parts).
- Shimura side (Zilber–Pink ×2, some also Torsion and LangSilverman): `P/SiegelModularVarieties/TangentSpaceHeights` (93 `Filter.Germ` declarations), `…/AnalyticGerms`, `…/AnalyticZeroLoci`, `…/PureShimuraAssembly`, `P/PureShimuraVarieties/*`, with Baire in about a dozen places.
- Baire in `P/FaltingsHeightBounds/GaussValuationResidues` and neighbours (HeightConjecture, LangSilverman), `P/EffectiveAbelianVarieties/SectionEvaluation`.
- Tychonoff (`isCompact_univ_pi`) in theta/Siegel reduction files: compactness of explicit boxes, routine.
- Well-ordering (`WellOrderingRel`) in three files (one part each).

## 4. Does the existence theorem carry a number field K? (task item 4)

- **No.** `structure ArithmeticGaussianGeometry extends GaussianGeometry ℚ` (`P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry.lean:26`); `GaussianGeometry (K : Type) [Field K]` has a field parameter (`P/Framework/GaussianModelRealization/GaussianModels/GaussianGeometry.lean:23`) but the arithmetic object fixes `K = ℚ`, and uses the parameter again only for residue fields (`res P : GaussianGeometry (AlgebraicClosureZMod P)`). The existence theorem's only argument is a `BinaryGaussianModel`, itself existing by a closed theorem. One object, no `K`. CHECKED. This confirms guess G1.
- How number-field parts reach K:
  1. **Projects 13, 01, 02, 06, 15 (AbcInequalityFields, AbcInequalityRelative ×2, SzpiroConjectureSharp.OverField, Torsion, LangSilverman, Shafarevich ×2, EffectiveMordellSharp.AllDegrees, LargeImageAbove, Vojta, ZilberPink ×2; 13 parts).** `resRed_2 : DegCondition`, where `DegCondition` unfolds to `Nonempty ArithmeticGaussianGeometry → ∃ A, PrimesMatrixCondition A` (project 13: `P/NumberFieldAbc/NumberFieldGaussianGeometry/Closed.lean:40`; elsewhere `P/NumberFieldHouses/RestrictionOfScalars/ResRed.lean:34`). It replaces the residue fields of *any* `A` (`A.resRed_7`, same file lines 25–32, using `(existsMatrixSub_3 A P).choose_spec`) and is then fed to `GaussianGeometryMethod.BoundedDegreeImpl.transferHeightTransfer` at `BoundedDegreeCardIdentity.lean:17` (project 13). So K is reached by a bounded-degree / restriction-of-scalars transfer on top of the one object over ℚ; the existence theorem is called once, with no K. CHECKED for project 13 (source of `resRed_2` and of the call); the content of `transferHeightTransfer` not read.
  2. **Project 14 (ERH, Artin, Dedekind ×2).** For `L` Galois over ℚ: `structure Ext L` (`P/GaloisGeometryBaseChange/BaseChangeData/Ext.lean:18`, fields at 29-35) contains `W : GaussianGeometry L` and a rank-scaling lattice embedding `e : W.M.Sub κ → A.M.Sub (κ × D)`; the theorem `∃ h : Ext L, h.A = A ∧ HEq h.deg deg` (`P/GaloisGeometryBaseChange/RestrictionOfScalars/DegIdentity2.lean:12-14`) builds it from a given `A`, its degree, `PreservesStepJoinsAtPrimes A`, `IsFrobeniusRankInvariant A` and an integral basis of `𝓞 L` (`Module.finBasisOfFinrankEq`, line 16–17). No soft device below these two theorems (catalogue: empty device set). So a geometry over `L` is **constructed** from the one over ℚ, for each `L`, and this is exactly where the two extra properties of §2 are consumed. CHECKED (statements and first lines of proof). The top-level consumer is quantified `∀ (L) [NumberField L] [IsGalois ℚ L]` (`P/ArtinLFunctions/ArtinHolomorphy/ArtinHolomorphy.lean:7`).
  3. **SzpiroConjecture.OverField (project 05).** Single call site `arithmeticConditionAuxiliary`, no `resRed_2`, no `Ext`. So K is not reached through the geometry at all in this part; the number-field statement must be reduced to consequences over ℚ before the geometry is used. INFERRED (graph only).
- No part calls existence at more than one base or at a base depending on the input. CHECKED (all members of E are closed statements or take only a `BinaryGaussianModel`/model argument). This confirms guess G3 for the release.

## 5. Special-attention parts (task item 5)

Keyword search on structure names is unreliable in this edition (names are machine-made and clash), so this section is partial. What I can say with evidence:

| object | where | constructed or not | tag |
|---|---|---|---|
| `Frobenius K` (q, `φ : K ≃+* K`, `φ x = x^q`) | `P/Framework/BinaryFormFiltrations/SaturatedFamilies/Frobenius.lean:51`; instances `ackMembership`, `ofPerfectRing` just below | **constructed** (explicit, from `frobeniusEquiv`) | CHECKED |
| Frobenius rank invariance of the geometry | `Pair.lean:52`, proved in `Z.primesEqRed`, `P/GaloisGaussianGeometry/BaseGeometryExistence/PrimesEqRed.lean:70` | property of the **non-constructive** witness; part of the existence statement in ERH, Artin, Dedekind ×2, ZilberPink ×2 | CHECKED |
| `GaussianGeometry L` for Galois `L` (`Ext L`) | §4.2 | **constructed** from `A` | CHECKED |
| `ArakelovDegree A` | §3.1 | **non-constructive** (Zorn) | CHECKED |
| `PrimeDigitModel W`, `PrimePowerFiltrationSystem D`, `GoodRuleTower`, `LiftingModel`, `SpectralRepresentation`, `DirectionalUltralimit` | §3.2 | **non-constructive** (ultraproducts, Zorn), for every `W` | CHECKED for the first two and the last; others INFERRED |
| `PrimeZModWittVectorStabData` | `P/ResidueGeometry/AdaptedBases/PrimeZModWittVectorStabData.lean:39-44`; producers `isHomogeneousUnitsGt`, `existsIsHomogeneousUnits` | existence via a maximal order ideal; borderline | INFERRED |
| Witt-vector objects (`WittVectorData`, `WittVectorRangeCoeffToZModData`, `SignIdentityWittVectorCondition`, …) | several files, in Torsion, Serre ×4, ZilberPink ×2 | no existence-shaped producer with a soft device found; most are `Prop`-valued condition bundles on Mathlib's `WittVector` | INFERRED |
| Period data (`MatrixPeriodPeriodData`, `PeriodPairMatrixPrimData`, `OrderCountThetaPeriodPairData`) | `P/EffectiveAbelianVarieties/…`, `P/EllipticTranscendence/…`, `P/SerreUniformityBounds/…` | no soft-device existence producer found | INFERRED |
| `EvenAevalIdentityValuationData` (Galois action on uniformised points, all data `D`) | §3.5, Zilber–Pink ×2 | `Nonempty`, closed, consumed as hypothesis; **undetermined** | CHECKED statement, proof not read |
| A_inf / crystalline / Kisin-type structures | — | **no structure with such a name** in any of these closures; I cannot say from names alone whether Zilber–Pink "step 16" is present under another name | CHECKED (name search only) |

- TorsionConjecture and the four Serre parts: beyond the all-56 list they add only `resRed_2` (Torsion, LargeImageAbove) and `submonoidEndAckMembership`. No part-specific soft-device existence site found. CHECKED (query), subject to the blind spots of §1.
- ERH: beyond the all-56 list, seven `Nonempty` theorems of §3.3; the only one I would look at first is `lamCard : Nonempty (SubmoduleZModLamLamData …)` (282 ultrafilter seeds below, i.e. it sits on the §3.2 machinery).
- Prediction P4 (Zilber–Pink reads non-constructive structure beyond the one existence statement): not confirmed as stated (no A_inf object found), but §3.5 is a Zilber–Pink-only closed existence statement that needs a reader.

## 6. Scoring against the frozen predictions (my reading; the coordinator decides)

- K1: true for the structure, false for the named theorem (4 parts use a strengthened variant).
- P1: **false as worded**. Every part has at least the geometry chain, `Nonempty (ArakelovDegree A)`, and the `∀ W` residue-model sites. If "independent of the one object" is required, the count is one in 54 parts and one-or-two in Zilber–Pink ×2 (§3.5 undetermined).
- P2: holds for Frobenius structures and for `GaussianGeometry L` (constructed). Does not hold for the Arakelov degree (non-constructed, though a theorem about any `A`). Open for §3.5.
- Outcome label: closest to **Partial**: the pruned datum read off abc misses (i) the degree function, (ii) step-join preservation and Frobenius rank invariance needed by ERH/Artin/Dedekind, (iii) per-prime realisation data read by the five CAT(0) parts.
- G1 confirmed, G3 confirmed, G2 not in my slice.

## 7. Not done / limits

- I did not read the proofs of the 2,071 catalogued theorems; device attribution is by down-closure except where a trace is cited.
- Soft devices inside Mathlib lemmas outside my constant list are invisible.
- §3.4 `τ` and §3.5 proof body unread; §4.1 `transferHeightTransfer` and §4.3 unread.
- Lines cited for a module are from the project named or from project 11/14/15 as read; other projects may differ by a few lines.

## Files in this folder

- `parts_table.csv` — 56 rows: closure size, AGG existence present/form, theorems, call sites (count and list), binary-model call sites, `resRed_2` calls, chain-side size, other `Nonempty` sites by name, other `∃ structure` heads, consumer-side seed counts per device.
- `existence_sites_catalog.csv` — every existence-shaped theorem: conclusion, devices below, parts on each side, direct users.
- `soft_device_seeds_catalog.csv` — every declaration with a direct soft-device reference: Mathlib constants, parts.
- `groups.txt`, `calls.txt` — grouped views of the above.
- `lib.py`, `main.py`, `report.py`, `why.py`, `path.py` — scripts (originals in `~/census/release-graphs/`).
