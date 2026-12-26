# k-functoriality: one object for all number fields, or one per field?

Agent `k-functoriality`, Dec 26 2026. Sernau tree @ ~/src/abc-lean/src (paths below relative to it), release @ ~/src/alpoge-anon-claude.
Method: reading source + grep. A declaration-level token graph (scripts dg.py, dg2.py) was tried and discarded: it over-approximates so badly that every top-level theorem "reaches" every gateway (toplevel_reach.txt is kept only as a record of that failure; do not use it). Release claims use the exact explorer graphs (rel2.py, rel3.py; outputs release_nonempty.txt, release_sites.txt).
CHECKED = I read the lines or ran the query. INFERRED = not read end to end.

## Answer in one paragraph

Sernau: one NON-CONSTRUCTIVE object PER FIELD. `AdelicModel.nonempty K` is proved separately for each number field K, and the proofs take it at many different fields: ℚ, the field of the statement, a subfield k₀, the field of each point (so infinitely many fields inside one top-level proof), a field built from the input (splitting field, ℚ(x_i)), and in the zeta chain the Galois closure over ℚ of K(√−1). No compatibility between models over different fields is proved or used anywhere, and none is needed: a model is in scope in exactly two proofs, each obtains exactly one, and both conclusions are model-free Props.
Release: one parameter-free object over ℚ (`ArithmeticGaussianGeometry extends GaussianGeometry ℚ`); number fields are reached by constructions over it (restriction of scalars along a ℚ-basis of L). So the two editions differ exactly on this point.

## 1. Where the model lives (Sernau)

Scope of a model. CHECKED.
- `AdelicModel.nonempty` (New/Model/Adelic/Main.lean:83) has two callers: New/WittVanishing/DigitHeight/Scales.lean:82 and New/Zeta/CastelnuovoSeveri.lean:122 (grep over src).
- `DigitHeight.exists_heightScales` (Scales.lean:62) is called only at New/WittVanishing/Range.lean:203, inside `InVanishingRange.exists_heightScales` (Range.lean:173), which is called only at Range.lean:266 inside `InVanishingRange.exists_hasVanishing` (Range.lean:238-274). Its conclusion `∃ t, … HasVanishing R a s n (Y^20) Λ M t` does not mention the model (`HasVanishing`, New/WittVanishing/OneDenominator/Defs.lean:235).
- So a model is in scope only inside (i) Range.lean:238-274, field F = the field of `InVanishingRange R …` (R an order of F), and (ii) CastelnuovoSeveri.lean:111-end, field L.
- `exists_hasVanishing` feeds `Atlas.exists_vanishingChain` (New/WittVanishing/Main.lean:166), with `x : ι ⊕ δ → F`: the model is over the field F of the point x.

Four gateways call the Witt vanishing theorem (grep for `exists_vanishingChain` / `affineAbsLogHeight_lt`). CHECKED:
- M: New/Corollaries/Mordell/Height.lean:309 (`IsOrbifoldHyperbolic.affineAbsLogHeight_le`, :272), F = field of the curve and of the point z.
- S: New/Corollaries/Subspace/BoxInequality.lean:832 (`height_col_le_of_gap`, :782), F = field of the forms.
- A: New/Vojta/Abc/WittVanishingOnLine.lean:582 (`FormBounds.mul_absLogHeight₁_lt`, :559), over an order R of F = field of x.
- T: New/Vojta/TangentVectors/Hypersurface.lean:372 (`Atlas.hasBoundedHeightRelation`, :333), F = field of the point; this is the short tangent theorem (`hasBoundedHeightRelation_or_hasShortFamily`, `exists_ne_zero_isShort`, TangentVectors/Main.lean) that the whole Vojta chain uses.
- Z: New/Zeta/CastelnuovoSeveri.lean:122 → `exists_hasLadderBound L` (New/Zeta/RiemannHypothesis/ErrorTerms.lean:62-68).

Caveat on tracing: `HasSmallInterpolants F` has a global instance for every F (Range.lean:75) and one for ℚ (:88), so the class hypotheses do not by themselves pin the field; I read the call lines.

| Theorem group | Field(s) where existence is called | Models in scope at once | Compatibility needed | Evidence |
|---|---|---|---|---|
| abc over ℚ (`Theorems.abc*`; INFERRED for its corollaries Fermat, PerfectPowers, PrimeFactors, Szpiro over ℚ) | ℚ | 1 | no | New/Vojta/Abc/Rational.lean:22-25 (`abc_inequality_slope_one` at x : ℚ). CHECKED for that lemma |
| `abc_numberField`, `_of_finrank_le`, `_explicit`, `unit_equation_finite` | ℚ only, although the statement is over K (and over all K of degree ≤ d) | 1 | no | Theorems/Bridge/AbcNumberField.lean:23 (`absLogHeight₁_le_relative n ℚ`); New/Vojta/RelativeAbc.lean:139-141 (short vector at z over k). CHECKED |
| `szpiro_numberField*` | ℚ | 1 | no | New/Corollaries/Szpiro.lean:35 (`… (36*m+40) ℚ`). CHECKED |
| `abc_numberField_relative` | the given subfield k of K | 1 | no | Theorems/AbcNumberField.lean:85; RelativeAbc.lean:94, 184-186. CHECKED |
| `abc_numberField_all_degrees`, `_two`; Serre uniformity's `abcBound` | F = the field of x; under ∀ F, so one model per field, infinitely many fields | 1 per application | no | Theorems/AbcNumberField.lean:97, 109; New/Vojta/Abc/SlopeOne.lean:116-140, 175; New/Corollaries/Serre/Explicit.lean:30-35. CHECKED |
| `vojta`, `vojta_truncated` (points of degree ≤ r over k) | ℚ (k₀ = ℚ) | 1 | no | Theorems/Vojta.lean:49, 70 (`bound F ℚ …`). CHECKED at the call; that k₀ is the model's field: New/Vojta/Inequality/Scheme/Main.lean:36-38 (doc), Derivations/Main.lean:78, 120 (INFERRED for the interior of the chain) |
| `vojta_all_degrees` | F = field of each point (k₀ = F); infinitely many fields | 1 per point | no | Theorems/Vojta.lean:91 (`bound F F`). CHECKED |
| `vojta_explicit` | any subfield k₀ of F chosen by the user | 1 | no | Theorems/Vojta.lean:126. CHECKED |
| Sharp Mordell (`sharp_mordell*`, all F of degree ≤ d) | ℚ | 1 | no | New/Curves/SharpMordell/PointedCurve/HeightBound/Main.lean:718 (`exists_abs_logJacobian_le F ℚ`). CHECKED; which Theorems.sharp_mordell_* pass through it INFERRED |
| Canonical class / BMY frames | ℚ | 1 | no | New/Curves/CanonicalClass/Frame/Existence.lean:174 (`exists_arithmeticDerivations ℚ`). CHECKED line only |
| Mordell, plane-curve route (effective Mordell, superelliptic, Siegel INFERRED) | F = field of the curve and point | 1 | no | New/Corollaries/Mordell/Height.lean:272-309; PlaneCurve.lean:225. CHECKED; assignment of each Theorems.mordell_* to this route vs. sharp Mordell not traced |
| Subspace over K, Roth, Ridout, Thue | K = field of the forms | 1 | no | New/Corollaries/Subspace/Main.lean:150; BoxInequality.lean:782-832; RothRidout.lean:242, 426. CHECKED |
| `schmidt_subspace` (forms over ℂ with algebraic coefficients) | K chosen from the input: splitting field of the product of minimal polynomials | 1 | no | Theorems/Subspace.lean:34; Theorems/Bridge/Subspace.lean:139. CHECKED |
| Sum-product (Erdős–Szemerédi) | ℚ (k₀ = ℚ), applied over F = ℚ(x_i) built from the input | 1 | no | New/Corollaries/SumProduct/FewUnits.lean:126, 193-205. CHECKED |
| Number-field counts (NumberFields.lean), integer values (PolynomialMaps) | ℚ | 1 | no | New/Corollaries/FieldCount/RigidPoints.lean:149-154; New/Corollaries/IntegerValues/Frames.lean:164-180 (`degreeDiscrError ℚ`, constants in 𝓞 ℚ). CHECKED lines |
| Many-term abc | F of the statement (INFERRED from context) | 1 | no | New/Corollaries/ManyTermAbc/Main.lean:86 |
| General type / Bombieri–Lang / Lang–Vojta (BigPairs) | F = field of the specialised point | 1 | no | New/GeneralType/BigPairs/LogTensorBound.lean:563-585 (`degreeDiscrError F`). CHECKED lemma; top-level assignment INFERRED |
| `NumberField.riemannHypothesis K`, `extendedRiemannHypothesis*` (Dedekind zeta of K) | L = normal closure over ℚ of K(√−1), chosen from K | 1 | no | New/Zeta/RiemannHypothesis/Main.lean:35-39; Lib/NumberField/Place/ValuationRing.lean:62-68. CHECKED |
| `riemannHypothesis` (Riemann ζ) | K = CyclotomicField 1 ℚ, so L = its Galois closure with √−1 (≅ ℚ(i)) | 1 | no | Theorems/Riemann.lean:26 (N := 1); Theorems/Bridge/CyclotomicZeta.lean:138, 149. CHECKED |
| `generalizedRiemannHypothesis` (Dirichlet mod N) | K = ℚ(ζ_N), L = Galois closure of K(√−1) | 1 | no | Theorems/Bridge/CyclotomicZeta.lean:134-149. CHECKED |
| `artin_holomorphy*` for ρ of Gal(E/K) | L = Galois closure over ℚ of E(√−1) (direct call), and in the same proof `riemannHypothesis F` for every number field F whose ξ has the zero in question, each with its own L_F | 1 in scope at a time (each call is a closed Prop) | no | New/Zeta/Artin/Holomorphy.lean:45; Positivity.lean:290, 303 (`exists_hasLadderBound L`), 341 (`riemannHypothesis F`). CHECKED |
| `dedekind_conjecture`, `brauer_conjecture` | N = Galois closure of E(√−1) | 1 | no | New/Zeta/Artin/Dedekind.lean:39. CHECKED line; route to the model through Artin holomorphy INFERRED |
| Users of RH outside Zeta (Period/SplitPrimes → Shimura / Zilber–Pink) | `fun F ↦ riemannHypothesis F` for all F: one L_F per F | 1 per call | no | New/Period/SplitPrimes/FrobeniusDensity.lean:134. CHECKED line; consumers INFERRED from grep of the lemma name |

Not done: a theorem-by-theorem trace of all ~250 statements in src/Theorems. The table is by gateway and by the instantiation lines found; rows marked INFERRED are where I did not read the chain to the top.

## 2. Two models together?

No. CHECKED by search:
- No lemma has two models in its context: grep for binders `(A B : AdelicModel|FiltrationCone|GaussianModel|HeightScales …)` over src/New returns nothing.
- No file that mentions `AdelicModel|FiltrationCone|HeightScales|JetScales|GaussianModel|LocalLogVolumeFamily|RankFamily` has more than one `[NumberField _]` binder (script loop over those ~120 files; empty output).
- No `IsGalois|Gal(|≃ₐ|AlgEquiv|IntermediateField` in New/Model, New/ModP, New/Foundations, New/WittVanishing; in New/Lift only DigitPoint/Sheets.lean:66-80 and DigitPoint/Frobenius.lean:86-101 (see 3).
- No function produces a model from a model over another number field. The only model-to-model construction is `AdelicModel.fibre : GaussianModel 𝔽̄_[v.p]` (New/Model/Adelic/Reduction.lean:63), reduction at a prime to the residue field, not a number field.
- Where a model is obtained under a ∀ (per point, per field F, per N in `exists_vanishingChain … (N : ℕ)`), each application ends in a model-free Prop, so no compatibility is needed. In (ii) the single cone X is used for both the upper and the lower bound (CastelnuovoSeveri.lean:122, 126, 130), which is why one `obtain` serves; same in (i) with S (Range.lean:266-273).

## 3. Functoriality in K of any layer; the Galois action

None found for LocalLogVolumeFamily, GaussianModel, AdelicModel, FiltrationCone, RankFamily, WeightedValuedPoints, GaussianLogVolume (grep for `map|comap|restrictScalars|baseChange|pullback` on these names in New and Lib: only matrix `comap`s inside one module, e.g. New/Foundations/RankModule/Defs.lean:137). CHECKED.
Things that look like base change but are not functoriality in K:
- New/Model/Geodesic/ValuedPoints/BaseChange.lean: extension of scalars from O to the ring of one valued point (a place), same K.
- `LocalLogVolumeFamily.Δ 𝔭 : ConvexLogVolume (𝓞 (AlgebraicClosure K))` and `RankFamily.rankAt` (New/Model/Gaussian/ProductFormula/Defs.lean:137-140, 52-54): the local parts are defined on matrices over all algebraic integers, so that the special fibre is a module over 𝔽̄_p. The global `J` and Hadamard's bound are for matrices over 𝓞 K only (Defs.lean:150-155). `exists_valuedPoint_val_eq_exp_ord (E) [Algebra K E]` (LocalFunctional.lean:254) extends ord_𝔭 to 𝓞 E, used for E = AlgebraicClosure K.

Galois group in the RH chain: it acts on something built OUTSIDE the model. CHECKED.
- The symmetries that are data of a model are `Symmetry` = local permutations and rotations (`GaussianModel.action`, `filtration_smul`, New/Model/Gaussian/Model/Basic.lean:66-76) and `η_smul` for `LocalPerm` (New/Model/Adelic/Defs.lean, last field). No field mentions a field automorphism.
- Gal(L/ℚ) enters through `SplittingHoms L R κ` (New/Lift/DigitPoint/Sheets.lean:35-41): a family of ring maps R → 𝓞 L. `conjugates ω ι : SplittingHoms L (ι → 𝓞 L) (ι × Gal(L/ℚ))` sends x to τ(x i) (Sheets.lean:79-88). The group permutes the index set of sheets; the digit point is that of the vector of images in 𝓞 L. `eventually_isFrobenius` (Frobenius.lean:86) is a statement about residues of these ring maps at 𝔭, not about the model.
- So: not a field of the model, not a theorem about models; an action on the inputs (tuples of integers of L). No equivariance datum.

## 4. Canonical or unique?

No uniqueness, `Subsingleton`, or comparison lemma between two models over one K (grep; CHECKED). The docstring of `AdelicModel` says bounds that the construction has are deliberately not kept as fields (Defs.lean:44-51).
Consumers do not depend on the choice: everything in Lift, WittVanishing C–D and Zeta/HeightUpperBound is stated for an arbitrary `A : AdelicModel F` / `X : FiltrationCone L` / `S : HeightScales F n` (variable lines listed in the grep, e.g. New/Lift/Adelic/FiltrationHeight.lean:37, New/Model/Adelic/Reduction.lean:33); `SmallInterpolantsAbove` quantifies over all scales `∀ S : HeightScales F n` (New/WittVanishing/Interpolant/Subrings.lean:44). After the two `obtain`s the conclusions are model-free.
Borderline: `AdelicModel.fibre` uses `Exists.choose_spec` for the action of 𝔽̄_p on o/πo (Reduction.lean:55-56, 63); routine choice inside a definition, noted "on residues of 𝓞 K there is no choice".

## 5. Restriction from ℚ(i) to ℚ

No lemma. Nothing in the tree turns a model, a log volume family, a rank family or a cone over K' into one over a subfield K.
Opinion (not from the tree): the module and the global log volume would restrict along 𝓞 K → 𝓞 K' with no trouble, since they are functions of matrices. The obstruction is local: a prime p of ℚ needs ONE `Δ p` / one lattice system with `hasOrderGE` and a share `log p` in Hadamard's bound, while the model over ℚ(i) gives one per prime 𝔭 | p with weight log N𝔭 / 2, over `𝓞 (AlgebraicClosure ℚ(i))`, a different type from `𝓞 (AlgebraicClosure ℚ)`. One would have to merge the 𝔭 | p (a weighted mean of convex log volumes, if that class is closed under means) and re-derive `lattice_step_mem_uIcc` and the price law for η at the merged lattices; the last two are not linear in the lattices, so I do not see them following formally.

## 6. Release edition (short)

- `structure ArithmeticGaussianGeometry extends GaussianGeometry ℚ` (projects/06-vojta/src/P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry.lean:26): no field parameter; local data indexed by `Nat.Primes`; residue geometries over `AlgebraicClosureZMod P`. `nonempty_arithmeticGaussianGeometry_of_binaryModel : Nonempty ArithmeticGaussianGeometry` (…/SurjectiveIffValuation.lean:64). Parameter-free. CHECKED.
- AbcInequalityFields, AbcInequalityRelative.AllDegrees, VojtaConjecture, EffectiveMordellSharp.AllDegrees, SzpiroConjecture.OverField: the only `nonempty_*` declarations in the root closure are the parameter-free chain (liouvilleFlatCertificate → binaryGaussianModel → mixedAlphabetSeed → representedGaussianModel → powerInvariantGaussianModel → arithmeticGaussianGeometry), plus `nonempty_arakelovDegree`, `nonempty_primeDigitModel`, `nonempty_primePowerFiltrationSystem_of_seven_le`, two `nonempty_of_isPushforward` (release_nonempty.txt; I did not classify these others, only checked none takes a number field). K is reached by a construction over the one object: `resRed_2 : DegCondition := fun ⟨A⟩ => ⟨A.resRed_7, resRed_6 A⟩` (projects/06-vojta/src/P/NumberFieldHouses/RestrictionOfScalars/ResRed.lean:34), consumed as `fun F _ _ T s m J … => transferHeightTransfer (resRed_2 (… nonempty_arithmeticGaussianGeometry_of_binaryModel)) …` (…/RestrictionOfScalars/AllDegreesFormBoundedDegree.lean:20-24). In the AbcInequalityFields graph `resRed_2`, `transferHeightTransfer` and the nonempty theorem are in the root closure with the same two callers (release_sites.txt). For SzpiroConjecture.OverField the consumer is `Arithmetic.E.RuleSystemTransfer.arithmeticConditionAuxiliary`; route to K not read.
- ExtendedRiemannHypothesis, ArtinHolomorphy, DedekindConjecture.*: `nonempty_arithmeticGaussianGeometry_of_binaryModel` is NOT in the root closure (release_sites.txt). The existence statements used are different and stronger:
  - `ZeroFreeHalfPlane.exists_arithmeticGeometry_with_frobenius_and_stepJoins : ∃ A : ArithmeticGaussianGeometry, PreservesStepJoinsAtPrimes A ∧ Field.IsFrobeniusRankInvariant A` (projects/14-l-function-zeros/src/P/GaloisGaussianGeometry/BaseGeometryExistence/ExistsArithmeticGeometryWithFrobeniusAndStepJoins.lean:13), via `Z.primesEqRed`;
  - `ZeroFreeHalfPlane.cMemAsIdeal : ∃ A : ArithmeticGaussianGeometry, PreservesStepJoinsAtPrimes A` (…/GaussianGeometryExistence/Analytic/BinaryGaussianModel.lean:21), via `Z.primesEqGrpOver`.
  Both are in the root closure of ExtendedRiemannHypothesis and ArtinHolomorphy, with different callers (`galoisPrimeEstimateInputs`, `bGtIooCondition`). So in these views the witness is not used only through the structure fields: two extra Props about the particular witness are carried (definitions: …/GaloisReductionEstimates/PrimeDigitCones/DigitsCore.lean:28; …/GaloisGaussianGeometry/BaseGeometryExistence/Pair.lean:52), and there are two ∃-statements, hence possibly two different A in one view. I did not check whether the two consumers need the same A. This is a candidate against "exactly one site, used only through its fields"; the same upstream chain (binary model → … → PowerInvariantGaussianModel Z) feeds both.
  - The object is still over ℚ. L is reached by restriction of scalars along a ℚ-basis b of L: `NumberFieldBasisFinrankActData.nonempty_of_isPushforward (L) (b : Module.Basis D ℚ L) (A : ArithmeticGaussianGeometry) : Nonempty (NumberFieldBasisFinrankActData L b A)` (projects/14-l-function-zeros/src/P/GaloisGeometryBaseChange/RestrictionOfScalars/NonemptyOfIsPushforward.lean:155) and `AlgebraicClosureCondition.nonempty_of_isPushforward` (…/NonemptyOfIsPushforward2.lean:26). Both are parametrised by (L, b, A), stated as `Nonempty`, and proved by an anonymous constructor from lemmas `BasisRestrictScalarsLatticeHomTheory.*` about A: explicit constructions, not soft existence. Borderline only in form (a `Nonempty` of a structure with fields, parametrised by the field).
  - The Frobenius property there is rank-invariance of residue subspaces under entrywise x ↦ x^P on matrices over 𝔽̄_P; it is a Prop proved of the witness, not a field and not an action of Gal(L/ℚ).

## Files here
- memo.md (this file); release_nonempty.txt, release_sites.txt (graph queries); toplevel_reach.txt (failed crude graph, ignore).
- Scripts: ~/census/k-functoriality/{dg.py, dg2.py, q.py, rel.py, rel2.py, rel3.py}.
