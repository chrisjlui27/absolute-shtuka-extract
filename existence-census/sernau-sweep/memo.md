# sernau-sweep: consumer-side sweep of lsernau/abc-lean @ 6b1a33c (26 Dec 2026)

Scope: `src/New` except `New/Model`, plus `src/Lib`, `src/Definitions`, `src/Theorems`. No Lean build.
Tags: **CHECKED** = I read the code or ran the query; **INFERRED** = from heuristics / first lines of a proof.

## 0. Method and its limits (read first)

- Text greps over the tree (outputs: `soft_hits.txt`, `s2.txt`).
- Import closure with `~/census/imp.py` (sound over-approximation; output `imports.out`).
- A **name-level reference graph** I built (`graph.py`, `reach.py`): each declaration → identifier tokens of its
  statement and body, resolved by last name component inside the import closure; ambiguous unqualified names
  (more than 4 candidates) are dropped. It is neither sound nor complete: dot-notation on a common name
  (`.mono`, `.le`) can be dropped or mis-resolved. So: "reaches X" is CHECKED only where I print the path and
  each link shows the calling source line (`verify.txt`, section 3); "does not reach X" is CHECKED only where
  the import closure excludes X, otherwise INFERRED.
- 32,929 declarations parsed; 828 structures/classes.

## 1. Headline

The prediction "exactly one non-constructed input" holds **only if** "input" means the novel object
(`AdelicModel K`). By the letter of the brief's definition it does **not** hold for Sernau's tree:

1. `AdelicModel.nonempty` is called at exactly two places (CHECKED, grep over all of `src`):
   `New/WittVanishing/DigitHeight/Scales.lean:82` and `New/Zeta/CastelnuovoSeveri.lean:122`.
   `Gaussian.LocalLogVolumeFamily.nonempty` is called only at `New/Model/Adelic/Main.lean:85`.
2. **A second family that fits the definition**: `Cartier.nonempty_reductionOfConstants`
   (`Lib/Cartier/Reduction.lean:73`), `Cartier.exists_reduction` (:365), `Cartier.nonempty_reduction` (:394),
   `Cartier.exists_reductionOfConstants_onto` (:321). Statement: `Nonempty (Reduction k L)`, a structure with
   fields (`κ`, `Λ`, `red`, `hom`, `exists_isSeparable`); proof: ultraproduct over the primes along
   `primeUltrafilter` (`Lib/Cartier/Ultraproduct.lean:43`, `:= exists_primeUltrafilter.choose`, built from
   `hyperfilter ℕ`); consumers use the witness through its fields. It is independent of `AdelicModel`
   (CHECKED: `Lib/Cartier/*` does not import `New.Model`). It is the standard "reduce a characteristic-zero
   function field modulo almost all primes" device (Schoutens), not a new object, but it is not constructed.
   Reached at reference level by Mordell, BombieriLang, BogomolovMiyaokaYau, Shafarevich, SharpMordell
   (paths in section 3), and at name level also by LangVojta, UniformBombieriLang, ShafarevichVarieties, Sanity.
3. **A second soft device on every proof path, used as a definition, not as an existence statement**:
   ultralimits. `FiltrationCone F` is a synonym of `AdelicModel F` whose points are
   `Ultrapower M.Filtration` along `hyperfilter ℕ` (`New/Lift/FiltrationCone/Defs.lean:133-137`,
   `Lib/CatZero/Ultralimit.lean:75-79`), and reduction modulo primes goes through
   `stageUltrafilter F : Ultrafilter (Stage F)` (`New/Lift/FiltrationCone/GenericReduction.lean:51`).
   Every top-level file's import closure contains these (CHECKED, `imports.out`). Not an existence site by
   the brief's definition (no `Nonempty S`), but it is a non-constructed ultrafilter that all 36 theorem files use.
4. Inside the model chain the existence is a **tower of four soft steps**, of which `New/Seed` (outside
   `New/Model`, so in my slice) is the first: section 2.3.
5. No `axiom`, `sorry`, `opaque`, `native_decide`, `implemented_by` in `src` (CHECKED, grep). No top-level
   theorem takes a model-like structure as a hypothesis (section 4).

## 2. Soft devices outside `New/Model`

### 2.1 Existence-shaped (Nonempty/∃ of a structure, soft proof, witness used through fields)

| file:line | object | device | class | consumers |
|---|---|---|---|---|
| `Lib/Cartier/Reduction.lean:59,73` | `ReductionOfConstants k` (fields `κ p`, `constHom : k →+* primeUltrafilter.Product κ`) | ultraproduct over primes | **site by the letter** (standard technique) CHECKED | `Lib/GeometricField/Reduction.lean:33` (`constants := (nonempty_reductionOfConstants ℂ).some`), `Lib/Birational/Effective/AdjointDivisor.lean:253` |
| `Lib/Cartier/Reduction.lean:321` | `ReductionOfConstants k` with `constHom` onto (Lefschetz principle; Steinitz + cardinality) | ultraproduct + `IsAlgClosed.ringEquiv_of_equiv_of_charZero` | **site by the letter** CHECKED | `New/Curves/SharpMordell/MilnorWood/Halving.lean:464` only |
| `Lib/Cartier/Reduction.lean:365,394` | `Reduction k L` | ultraproduct (algebraically closed, `exists_isAlmostAlgHom_apply_eq`) | **site by the letter** CHECKED | `Lib/Cartier/Generation.lean:120`, `Lib/Cartier/WeakPositivity.lean:106`, `Lib/Pluricanonical/Moduli/Theorem.lean:114`, `Lib/Birational/Effective/AdjointDivisor.lean:254`, `Halving.lean:465` |
| `Lib/GeometricField/Reduction.lean:39,50` | `red : ∀ p, Ω → Ω (ConstantsMod p)` for `Ω = ℂ(t)^alg`, a `def` by `.choose` | same | borderline: a chosen almost-homomorphism, not a structure CHECKED | `New/Curves/CanonicalClass/FunctionField/*` (BMY, Shafarevich) |
| `Lib/Cartier/Period/Lift.lean:137,175` | `PDerivation φ` for `φ : L →+* primeUltrafilter.Product Λ` | none new: lifting through a square-zero extension of length-2 Witt vectors in the ultraproduct | borderline: constructed given the ultraproduct; the type itself mentions the ultrafilter CHECKED (first 15 lines) | `Lib/Cartier/Period/*`, `New/Curves/CanonicalClass/FunctionField/FrobeniusLift.lean:37` |
| `Lib/Padic/Field/Complete.lean:294` | `∃ (L : CompleteField p) (π : Limit 𝒰 K L)`: metric ultraproduct of `ℂ_p`-like fields | ultrafilter | **site by the letter** CHECKED (statement) | `New/Period/Crystalline/MaximumPrinciple*.lean`, `Lib/Padic/Field/Generic.lean:145` (Zilber–Pink side; other agent) |
| `Lib/NumberField/Place/Limit.lean:38` | `∃ W : ValuationSubring (𝒰.Product K)` | ultraproduct of places | borderline: a Mathlib structure, used for a uniform bound by contradiction CHECKED | `Lib/Scheme/SmoothProper/Weil.lean:79` (→ Vojta, section 3), SharpMordell |
| `Lib/Complex/Germ/Ultrapower.lean:113` | ring hom from meromorphic germs to an ultrapower of `ℂ` | ultrapower | borderline (a map, not a structure) CHECKED (docstring) | SharpMordell only (name level) |
| `New/Seed/Tensor/Duality.lean:163` | `∃ F : Functional K P` (multiplicative monotone functional; a point of an asymptotic spectrum) | Hahn–Banach type: compact `Icc` in a function space + minimal element via `IsCompact.exists_le_minimal` (`Lib/Topology/CompactMinimal.lean:20`, Zorn) | **site-shaped, but inside the model chain**: `New/Seed` is imported only by `New/Model/Geodesic/{Compactness,Main,RandomPoint}` (CHECKED, grep of imports) | `rel_of_forall_lt` (:244, duality, used contrapositively) in `New/Seed/Uncrossing/ThinCycles.lean:104`, `New/Model/Geodesic/ValuedPoints/Segments.lean:389`; `Functional.exists_comp_eq` (:252) in `New/Model/Geodesic/RandomPoint.lean:203`, `New/Model/Gaussian/ProductFormula/LocalFunctional.lean:90,180` |

### 2.2 Soft device, conclusion is not a structure (NOT existence sites; listed so they are not dropped)

- Ultralimit/ultrafilter as limit device (98 files use `Ultrafilter`/`hyperfilter` directly; list in `uf_files.txt`).
  Main chain: `Lib/CatZero/Ultralimit.lean` (def `Ultralimit`, `Ultrapower := Ultralimit (hyperfilter ℕ)`),
  `Lib/Topology/Ultralimit.lean:17`, `Lib/ValuedLattice/RealFiltration/Limit{Lattice,Map}.lean`,
  `New/Foundations/Filtration/*`, `New/Lift/*`, `New/ModP/ParabolicBundle/*`, `New/WittVanishing/*`.
  Class: borderline, "soft device as a definition". CHECKED.
- `Lib/Field/Hyperrat.lean:102` (ultrapower of ℚ with rescaled heights) and
  `New/Corollaries/RationalValues/NoBijection.lean:336` (`∃ U : Ultrafilter (ℕ × ℕ)`): PolynomialMaps only (name level). Not a site (definition / bound).
- `Lib/Scheme/LimitPoint.lean:79` (`limitPoint`, Łoś for points of a scheme), `Lib/Field/Ultraproduct.lean`,
  `Lib/Valuation/ZariskiRiemann/Ultraproduct.lean`, `Lib/Complex/Holomorphic/{Montel,Brody}.lean`,
  `Lib/Complex/Uniformization/*`: compactness arguments giving bounds or limit points. Not sites.
- Zorn (CHECKED, all five direct uses): `Lib/Topology/CompactMinimal.lean:20` (minimal element of a compact set; users are
  only Seed and Model); `Lib/ValuedLattice/Closure.lean:46` (minimal element of a closed subset of a complete metric
  lattice; `New.ModP.Arc.ArcPart`; all theorems); `Lib/CatZero/Flat.lean:72` (`IsFlat.exists_maximal`, maximal flat set;
  `New/Foundations/Filtration/Split.lean:65`; 34/36 files, not Riemann/Artin, name level);
  `Lib/Valuation/Place/Chevalley.lean:34` (minimal valuation ring over a subring; routine, Chevalley);
  `Lib/Field/MonicRoots.lean:54` (extension of a ring hom; routine). None concludes a structure with axioms
  other than a valuation ring. Not sites; Flat and Closure are borderline (maximal/minimal element used by the main chain).
- Hahn–Banach (Mathlib): `Lib/Convex/Alexandrov.lean:104` (`geometric_hahn_banach_point_open`, supporting hyperplane of a convex function),
  `Lib/Hodge/Variation/Elliptic.lean:95` (`exists_extension_norm_eq`, then Riesz), `Lib/Complex/Plurisubharmonic/Basic.lean:245`
  (`exists_dual_vector''`), `Lib/Complex/Plurisubharmonic/MongeAmpere.lean:162`, `Lib/Complex/Holomorphic/ZeroSet.lean:110`,
  `Lib/Khovanskii/Curve.lean:108` (`SeparatingDual`). All produce one functional for an estimate. Not sites. CHECKED (grep lines only).
- Tychonoff: `Lib/Complex/Variety/Point.lean:75-79` (infinite product of discs: compactness of point sets; Faltings-height, Lang–Silverman, LangVojta,
  ShafarevichVarieties, SharpMordell, Torsion, ZilberPink at name level); the other `isCompact_univ_pi` uses are finite products. Not sites.
- Baire: `New/GeneralType/Hyperbolic/Bigness.lean:37` (LangVojta), `Lib/Complex/Variety/{Generic,Finite,ZeroLocus}.lean`,
  `Lib/Hermitian/Slice/Irreducible.lean:57`, `Lib/Hermitian/HodgeSystem/CoverLift.lean:73`. All produce points. Not sites.
- Markov–Kakutani / generalized limits (`Lib/Analysis/Normed/MarkovKakutani.lean`, `Lib/Analysis/RealVariable/FilterMean.lean`): the files are in `Lib`
  but every caller is in `New/Model` (CHECKED, grep): `New/Model/Gaussian/Spreading/Main.lean:155`,
  `New/Model/Gaussian/ProductFormula/InvariantMean.lean:132`, `New/Model/Adelic/Degree/Existence.lean:100-101`.
  No Banach limit / invariant mean is used on the consumer side.
- `Classical.choice`/`.some` on structure existence (CHECKED, grep): `Lib/GeometricField/Reduction.lean:33` (soft, above);
  `New/WittVanishing/FiltrationLiouville/ReductionWithNoise.lean:76` (`noise := nonempty_noise.some`; constructed, finite probability);
  `New/WittVanishing/Gluing/Defs.lean:442` (`partition`), `Lib/Abelian/Points.lean:451` (`originChart`), `Lib/Abelian/Galois/Action.lean:64`
  (Zarhin model), `Lib/LinearAlgebra/Subspace/Tensor.lean:69,180` (echelon bases): constructed. The many `Classical.arbitrary` are routine
  (an infinite place, an embedding `K →+* ℂ`, a p-adic place).

### 2.3 The model chain is a tower of soft existence statements (CHECKED by reading the proofs' first lines and greps)

`New/Seed` (step 1) → `New/Model/Geodesic` (step 2) → `New/Model/Gaussian` (step 3) → `New/Model/Adelic` (step 4):

1. `Tensor.IsSubfunctional.exists_functional` (`New/Seed/Tensor/Duality.lean:163`; compactness + Zorn) gives the duality
   `rel_of_forall_lt`; `PlaneNet.hasNonTreeFunctional` (`New/Seed/Main.lean:116`) is proved by contradiction from it.
2. `HasNonTreeFunctional.nonempty_geodesicFunctional` (`New/Model/Geodesic/NormedPlane/Existence.lean:303`; compactness
   `isCompact_of_dist_le` at :153) → `exists_isCurved_isMinimal` (`NormedPlane/Minimal.lean:86`, minimal element at :46 via Zorn)
   → `exists_obeysLiouville` (`New/Model/Geodesic/Main.lean:133`).
3. `LocalLogVolumeFamily.nonempty` (`New/Model/Gaussian/Main.lean:134`; generalized limit `exists_isGeneralizedLimit_weightedLoss_le`).
4. `AdelicModel.nonempty` (`New/Model/Adelic/Main.lean:83`; `exists_invariant_height`, Hahn–Banach type + Markov–Kakutani).

Answer to the question on `New/Model/Geodesic`: the geodesic-functional statements are **not** derived from `AdelicModel` or
`LocalLogVolumeFamily`; they are upstream of both, soft (not constructions), and consumed only inside `New/Model/Gaussian`
(`GeodesicFunctional` occurs in no file outside `New/Model`, CHECKED by grep). They reach the top-level theorems only through `AdelicModel.nonempty`.

Files outside `New/Model` that import it (13, CHECKED): `New/Lift/{Adelic/FiltrationHeight,Adelic/GoodReduction,FibreHeight/Poles,FiltrationCone/Defs,
FiltrationCone/LocalPairing,Height/Limit,Pencil/DiscPairing}`, `New/ModP/{CenteredPoint/SelfSimilar,Family/EntropyCone}`,
`New/WittVanishing/{DigitHeight/FarPencilLaw,DigitHeight/Scales,Interpolant/Defs,OneDenominator/SolutionAtPrime}`. They import definitions and
lemmas about a given model (`Adelic.LocalPairing`, `Adelic.Reduction`, `Adelic.Pencil.*`, `Gaussian.Model.{ConditionalProjection,Rotation}`), and
`Adelic.Main` only in `FiltrationCone/Defs` and `Scales`. None of the imported files other than `Adelic.Main` contains a structure-existence theorem
(list of Model existence theorems in `exist.txt`).

## 3. Which existence sites each top-level file reaches

Import closure (sound, `imports.out`): every file reaches `Scales.lean` except Riemann and Artin, which reach `CastelnuovoSeveri.lean`;
ZilberPink and Examples (and All) reach both. `Lib.Cartier.Reduction` is in the closure of BogomolovMiyaokaYau, BombieriLang, Examples, FourTerm,
LangVojta, Mordell, PolynomialMaps, Sanity, Shafarevich, ShafarevichVarieties, SharpMordell, Siegel, UniformBombieriLang (13) and of no other file;
`Lib.Padic.Field.Complete` only of ZilberPink.

Reference level (name graph, each link checked against its source line; full paths in `verify.txt`):

| file | via `exists_heightScales` | via `exists_castelnuovoSeveri` | other soft existence reached |
|---|---|---|---|
| Abc | yes, 4/4 theorems. `abc` → `Abc.le_exp_mul_radical_rpow` → … → `WittVanishing.Atlas.affineAbsLogHeight_lt` → `exists_vanishingChain` → `Gluing.hasVanishing` → `InVanishingRange.exists_hasVanishing` (`Range.lean:266`) → `Range.lean:203` → `Scales.lean:82`. CHECKED | no (import closure excludes it) CHECKED | none found |
| AbcNumberField | yes, 7/7 (`abc_numberField_all_degrees` by the Abc route; the relative ones by `Abc.absLogHeight₁_le_relative`, whose printed path has one doubtful link, `Minima.lean:464 → Gluing.log_mem`; INFERRED for those) | no CHECKED | none found |
| Riemann | no (import closure) CHECKED | yes, 5/5: `Bridge/CyclotomicZeta.lean:50` → `NumberField.riemannHypothesis` (`New/Zeta/RiemannHypothesis/Main.lean:38`) → `exists_hasLadderBound` (`ErrorTerms.lean:68`) → `CastelnuovoSeveri.lean:122`. CHECKED | none found |
| Artin | no CHECKED | yes for 4/5 (`artin_holomorphy` → `Holomorphy.lean:71` → `Positivity.lean:303/341` → as Riemann). `exists_isArtinEulerFactor` (:63) does not reach it at name level, INFERRED | none found |
| SerreUniformity | yes, 3/3: `Serre.hasLargeImage` → `Serre.abcBound` (`Explicit.lean:35`) → `Abc.abc_inequality_slope_two` → Abc route. CHECKED | no CHECKED | none found |
| Vojta | yes, 4/4: `Presentation.vojta_inequality` → `exists_abs_logJacobian_le` → `Vojta.exists_arithmeticDerivations` → `Foliation.*` → `WittVanishing.Gluing.*` → `exists_hasVanishing`. Last links through `Gluing.relation/chartProduct/denomBase` are name matches, INFERRED | no CHECKED | ultraproduct of places: `vojta` → `exists_vojta_inequality` → `Constants.lean:104,75` → `Lib/Scheme/SmoothProper/Weil.lean:150,138,98,79` → `exists_valuationSubring_of_isPlace`. CHECKED. Borderline (bound, not structure) |
| BogomolovMiyaokaYau | yes, 5/5: `CanonicalClass.max_le_weighted` → `canonical_class_inequality_of_isSmall` → `exists_isSmallVelocityFamily` → `Vojta.exists_arithmeticDerivations` → as Vojta. INFERRED on the last links | no CHECKED | Cartier reduction of `ℂ(t)^alg`: `max_le_weighted` → `Bounds.lean:50` → `NumberField/KappaBound.lean:260` → `FunctionField/KappaBound.lean:215` uses `GeometricField.red` (from `nonempty_reductionOfConstants ℂ`). CHECKED |
| ShafarevichVarieties | yes, 10/10, via `Vojta.relationTangentSpace_le_span_isShort` → as Vojta. INFERRED on the last links | no CHECKED | `Cartier.nonempty_reduction` at name level (INFERRED); `Lib/Hodge/Variation/Elliptic.lean:95` Hahn–Banach (not a site) |
| Torsion | 3/5 (`torsion_conjecture*`), via `Siegel.hasSzpiroBound` → `Vojta.canonicalClassHeightLE_of_not_hasSmallRelation` → as Vojta, INFERRED on the last links. `mem_cmNumbers_*` (:60, :68) do not reach it at name level, INFERRED | no CHECKED | none found |
| ZilberPink | name level: 16/19 theorems; not `zilber_pink_effective`, `zilber_pink_mixed_effective`, `shimura_congruence_subgroup`. The printed path uses `.mono`/`log_mem` matches; INFERRED, left to the Zilber–Pink agent | name level: 14/19; the path through `New/Period/SplitPrimes/FrobeniusDensity.lean:134` (`riemannHypothesis F` as an argument) → RH → Castelnuovo–Severi is CHECKED link by link from `exists_isRegularFrobenius` on | `CompleteField.exists_limit` (name level) |

Other files, name level only (`step3.out`, `matrix.out`): all 34 files other than Riemann/Artin reach `exists_heightScales`; only Riemann, Artin, ZilberPink
reach `exists_castelnuovoSeveri`. `Cartier.nonempty_reduction`: Mordell (CHECKED path: `mordell` → `Bridge/Curves.lean:36` → `UniformBounds/Curve.lean:119`
→ `Cover.lean:202,181,144` → `Lib/Pluricanonical/FibrePower/CanonicalPoint.lean:167` → `Birational.lean:39` → `Lib/Cartier/Generation.lean:149,120`),
BombieriLang (CHECKED path: `Heights/Projective.lean:275,204` → `Lib/Birational/Effective/{Theorem:38,Cone:260,BigLevel:203,168,AdjointDivisor:123}` →
`Generation.lean:120`), LangVojta, UniformBombieriLang, ShafarevichVarieties, Sanity (INFERRED). `exists_reductionOfConstants_onto`: SharpMordell only
(CHECKED path ending at `MilnorWood/Halving.lean:464`). `GeometricField.red`: BMY, Shafarevich (CHECKED paths), SharpMordell (INFERRED).
Abc, AbcManyTerms, AbcNumberField, Fermat, PerfectPowers, PrimeFactors, Roth, Subspace, Thue, Szpiro, SerreUniformity, NumberFields, SumProduct, Skolem,
Positivity, Riemann, Artin, Faltings, FaltingsHeight, GroupsWithLogForms, LangSilverman, Torsion, Vojta do not have `Lib.Cartier.Reduction` in their import closure (CHECKED).

## 4. Hidden hypotheses

- `axiom` / `sorry` / `opaque` / `native_decide` / `implemented_by` / `unsafe`: none in `src` (CHECKED, grep). `sorry` occurs only in `Challenge.lean`
  (statement list for the comparator; nothing imports it). `Check.lean` asserts `[propext, Classical.choice, Quot.sound]` per theorem (not run here).
- `Fact` in `src/Theorems` (non-Bridge): only `[Fact p.Prime]` (`Szpiro.lean:34…145`, `Shafarevich.lean:63,79`). Global `Fact` instances:
  `Lib/Cartier/Ultraproduct.lean:30` (`Fact p.Prime` for `p : Nat.Primes`), `New/Corollaries/FourTerm/FermatSeptic/Derivatives.lean:57`
  (`Fact (trdeg = 1)` from `IsFunctionField`). `[Fact (IsSquare (-1 : L))]` is a hypothesis of `exists_castelnuovoSeveri` and is discharged at
  `New/Zeta/RiemannHypothesis/Main.lean:37` by `exists_isGalois_isSquare`. `[Fact (#k = 𝔠)]`, `[Fact (ℵ₀ ≤ trdeg k ℂ)]` in
  `New/Curves/SharpMordell/MilnorWood/*` are internal (not checked where discharged).
- Instance binders in top-level statements (CHECKED by script over all theorem statements in `src/Theorems`): `Field`, `NumberField`, `Algebra`,
  `CharZero`, `IsAlgClosure`, `IsAlgClosed`, `IsGalois`, `Finite`, `Fintype`, `Countable`, `NeZero`, `IsDedekindDomain`, `IsFractionRing`,
  `Algebra.EssFiniteType`, `Module`, `AddCommGroup`, `IsScalarTower`, `DecidableEq`, `Fact p.Prime`, `E.IsElliptic`. All Mathlib classes. The
  lakefile's remark "some files fix an embedding of the algebraic numbers into ℂ as an instance assumption" is an `[Algebra _ ℂ]` binder.
- Structures taken as explicit arguments by top-level theorems (CHECKED by script): only objects of study from `src/Definitions`:
  `SmoothCurve`, `IsPlaneModel`, `IsModel`, `SmoothProperVariety`, `Divisor`, `Point`, `Presentation`, `ProjVariety`, `IsSmoothVariety`,
  `IsGenericPointOfSize`, `AbelianVariety`, `Embedding`, `ClosedEmbedding`, `CutsOut`, `SmoothModel`, `TopFormModel`, `GroupWithLogForms`,
  `WeilFamily`, `Pair`, `HermitianDatum`, `IsArithmetic`, `SizeLE`, `MixedShimuraDatum`; and predicates `IsStable`, `HasGoodReduction`,
  `IsCanonical`, `IsHomogeneous`, `IsSolution`. No theorem has the form "given a model M with axioms". `Theorems/Sanity.lean` proves inhabitation for
  several (`exists_presentation` :342, `exists_smoothCurve_isPlaneModel` :40, `exists_isStable` :296); I did not check that every one of the
  listed structures is shown inhabited.

## 5. The `nonempty_*` / `exists_*` theorems whose conclusion is a structure

Script count (`exist2.json`): 470 theorems in the tree conclude `Nonempty S` or `∃ x : S` for a tree-defined structure S (451 outside `New/Model`),
72 of them `Nonempty S` outside Model (`nonempty_list.txt`, with the first proof lines). Of the 451, 17 mention a soft primitive directly; after
reading, the ones that are soft are exactly those in table 2.1. Classification of the named ones:

| theorem | class | witness inspectable? |
|---|---|---|
| `Lib/Cartier/Reduction.lean:73,365,394,321` | soft (ultraproduct) | no: depends on `primeUltrafilter` and chosen representatives. CHECKED |
| `Lib/Cartier/Period/Lift.lean:137` `nonempty_pDerivation` | constructed over an ultraproduct (borderline) | algebraic given the ultraproduct. CHECKED |
| `New/Curves/SharpMordell/PointedCurve/Monodromy/Main.lean:121` `exists_orderedMonodromy` | constructed (monodromy of Fuchsian groups); ultrafilter limits used for a property | INFERRED |
| `New/WittVanishing/FiltrationLiouville/ModPrimes.lean:69` | constructed; statement quantifies `∀ᶠ k in stageUltrafilter` | CHECKED (first 10 lines) |
| `New/Curves/CanonicalClass/LogTangent.lean:201` `nonempty_localKodairaSpencerBound` | constructed (finite maximum) | yes. CHECKED |
| `New/Lift/DigitPoint/DigitFiltration.lean:589` `nonempty_noise` | constructed | yes. CHECKED |
| `New/WittVanishing/JetDuality/Main.lean:115` `exists_jetDuality`, `New/ModP/SpectralMeasure/Main.lean:105` | constructed (anonymous constructor) | INFERRED |
| `Lib/StableReduction/Families/{Atlas:162,Realization:136,WeilFamily:325,Polarization:455}`, `Lib/StableReduction/Stability/Existence.lean:104,239,267` | constructed (algebraic geometry: finite covers, charts) | INFERRED (no soft token in the bodies) |
| `Lib/Abelian/*` (`nonempty_etaleChart`, `nonempty_closedEmbedding`, `exists_finiteMorphismToProj`, `nonempty_zarhinModel`), `Lib/CommAlg/Etale/Presentation.lean:217-254`, `Lib/NodalModel/*`, `Lib/NumberField/Ideal/ModuleIndex.lean:241`, `Lib/LinearAlgebra/Subspace/EchelonBasis.lean:98`, `Lib/Ramification/Arc.lean:213`, `Lib/Scheme/SmoothProper/Presentation.lean:102`, `Lib/Circuit/Local.lean:115`, `Lib/Complex/Multivalued/Galois.lean:197`, `Lib/GradedDatum/EmbeddingExistence.lean:205`, `Lib/Hermitian/BoundedDomain/Holomorphic.lean:184`, `Lib/Lie/ShortGrading/PeriodDomain.lean:355` | constructed | INFERRED (first lines; no soft token) |
| `New/Corollaries/FourTerm/FermatSeptic/{Derivatives:345,Main:740}`, `New/Corollaries/Serre/Abel/HeckeRelation.lean:385`, `New/Curves/CanonicalClass/NodeValue/Scheme.lean:282`, `New/Curves/SharpMordell/MilnorWood/AlgebraicTower.lean:138,177`, `New/Curves/SharpMordell/PointedCurve/HeightBound/Main.lean:307`, `New/GeneralType/UniformBounds/SpreadOutFamily.lean:253,479`, `New/Lift/FibreHeight/Poles.lean:246`, `New/Zeta/HeightUpperBound/QuadrantDiscs.lean:186` | constructed | INFERRED |
| `New/WittVanishing/DigitHeight/Scales.lean:62`, `New/WittVanishing/Range.lean:173` | the known site (wraps `AdelicModel.nonempty`) | CHECKED |

Listed only, not studied (Zilber–Pink / Shimura / Period / Mixed; other agent): `New/Period/Display/Line.lean:175,258`, `Display/FrobeniusIsogeny.lean:190`,
`Display/DeRhamPrime/Existence.lean:95`, `Period/GaloisImage/AdjointCover.lean:89`, `Period/IntegralModel/GoodPrimes/Main.lean:242`,
`Period/ToralLift/{RationalLift:277,SelfIsogeny:103,Main:89,116,159,SmallLift:191}`, `Period/Denominator/Torus/Existence.lean:223`,
`Period/Translates/AuxiliaryForms/ProductChart.lean:91`, `Period/Crystalline/{Gauss,Igusa,Isogeny,Main,PeriodPoint}.lean` (many `∃ Chart/PeriodPoint`),
`Shimura/GaloisOrbit/Families/{SpreadingOut:146,FamilyThroughPair:219,FewBranches:255,MonomialCurves:193}`, `Shimura/SmallForms/Main.lean:61`,
`Shimura/CanonicalTower/Existence.lean:76,171`, `Mixed/Quotient/{Model:170,Weight:185,243,262}`. Soft-keyword hits there:
`New/Period/Crystalline/MaximumPrinciple.lean` (18; ultrafilter, uses `CompleteField.exists_limit` at :206,:270), `MaximumPrincipleBdR.lean` (8; :234),
`Period/Crystalline/Main.lean` (5), `New/Mixed/Heights/LogKodaira.lean` (10; meromorphic germs, not `Filter.Germ` as a soft device),
`New/Shimura/GaloisOrbit/Families/VanishingFunction.lean` (6; Hahn series), `Period/IntegralModel/Frobenius/Differential.lean` (3; `IsMaximalDifferentStep`, a finite maximum).

## 6. Files

Scripts: `~/census/sernau-sweep/{decls,exist,graph,reach,step3,verify,matrix,exist2,show}.py`.
Outputs here: `soft_hits.txt`, `s2.txt`, `uf_files.txt`, `exist.txt`, `exist2.out`, `exist2.json`, `nonempty_list.txt`, `imports.out`, `step3.out`,
`matrix.out`, `verify.txt`.
