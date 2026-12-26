# Census slice `zilber-pink`: Zilber–Pink / André–Oort / Shimura / period part

Dec 26 2026. Adversarial read of the prediction "one existence statement" for the Zilber–Pink part.
Sources: Sernau tree `~/src/abc-lean/src` (import closure via `~/census/imp.py`, an over-approximation, plus text references that I read; no declaration graph exists for this tree), release `~/src/alpoge-anon-claude` views `ZilberPinkConjecture`, `ZilberPinkHeights` (declaration graphs, plus text search of the bodies of closure declarations).
Marks: **[C]** = I read the code or ran the query. **[I]** = inferred.

## Verdict

**CONFIRM, with three borderline devices that the coordinator must classify, and one PARTIAL flag inherited from the RH slice of the release.**

- No second AdelicModel-like object. Zilber–Pink reaches the geometry only through the two known call sites, and no ZP-only file mentions the model types. **[C]**
- "Step 16, A_inf" is real but is not data: A_inf, A_cris, B_dR⁺ are explicit rings; the Frobenius structure, the canonical tower, the de Rham primes are constructed or proved. **[C for the rings and the statements; I for the full proofs]**
- The strongest borderline is exactly where the suspicion pointed: the crystalline period frame over A_inf is chosen by a compactness argument (finite intersection property in `G(ℤ_p) × ∏ G(ℤ_p)`), `New/Period/Crystalline/Main.lean:383-405`. Under a literal reading of the brief's definition this is an existence site. I class it as borderline (a point of a compact p-adic group, the same kind of choice as a Frobenius element in a profinite Galois group), not as a kill. If the coordinator reads the definition literally, P1 fails here and the verdict becomes KILL (mild).
- The release has no A_inf, B_dR or crystalline comparison at all in project 15. The A_inf layer is Sernau's route, not Alpöge's. **[C]**

## 1. Outline of the proof in Sernau's tree

"Step 16" is the README numbering (`README.md:121`): *Large orbits*, file `src/New/Period/Main.lean`. The earlier note "A_inf appears in Zilber–Pink step 16" comes from `research/grh-withheld-layer/grh-withheld-layer-memo.md:23`. **[C]**

1. Statement (`Theorems/ZilberPink.lean`): finitely many optimal subvarieties; all other forms follow formally. **[C]**
2. Pila–Zannier plan (`New/Shimura/ZilberPink/Main.lean:1-60`): reduce to optimal points by linear sections; points of complexity ≤ T number (log T)^O(1) (point counting "without o-minimality", `Counting/`); a point of large complexity has many Galois conjugates. **[C header]**
3. Small canonical tower (`New/Shimura/CanonicalTower/`): a weak, bounded form of canonical models, constructed from automorphic forms; pass to a quasi-split Weil restriction (`QuasiSplit.lean`). **[C headers]**
4. Szpiro-type bound for heights on the tower (`CanonicalTower/Szpiro.lean:320`, `Model.SizeLE.hasSzpiroBound`), from the general-type height bound (step 13), which rests on Witt vanishing (step 8). **[C for the import and the docstring at Szpiro.lean:316; I for the full chain]**
5. Step 15, Dichotomy (`New/Shimura/GaloisOrbit/Families/Main.lean`): given `HasSzpiroBound`, a point has small height or a Galois degeneration. **[C header]**
6. Step 16, Large orbits (`New/Period/Main.lean`): induction on dim of the Mumford–Tate algebra; small slice ⇒ descend; else small height ⇒ period bound (`Denominator/Main.lean`), an analogue of Masser–Wüstholz. **[C]**
7. Inside the period bound: effective Frobenius density from RH for number fields (`SplitPrimes/FrobeniusDensity.lean:133-134`); regular Frobenius at a small prime (`GaloisImage/Frobenius.lean`); reduction mod p (`Display/HasReductionAt.lean`); displays, a constructed Frobenius structure on the adjoint de Rham bundle (`Display/FrobeniusStructure.lean`); crystalline comparison for the tower at p over A_inf (`Crystalline/`); toral lifts in isogeny classes (`ToralLift/Main.lean`); two-translates transcendence lemma (`Translates/`). **[C headers]**
8. Mixed case (`New/Mixed/`): Gao-type reduction to the pure orbit bound. **[C docstring only]**

## 2. What the statement quantifies over

`zilber_pink {n} {D : HermitianDatum n} {Γ : Subgroup (GL (Fin n) ℤ)} (arithmetic : D.IsArithmetic Γ) {V} (subvariety : D.IsSubvariety Γ V) : {W | D.IsOptimal Γ V W}.Finite` (`Theorems/ZilberPink.lean:29`). **[C]**

- `HermitianDatum n` (`Definitions/Shimura/Pure.lean:30`) is a Lie algebra on ℤⁿ with a base point; the domain X is the connected component of the period points. It is plain finite data, universally quantified. No Shimura datum in Deligne's sense, no canonical model, no variation of Hodge structure, no p-adic structure appears in any statement.
- The models `θ` in `zilber_pink_heights` and `zilber_pink_polynomial` are hypotheses (`D.IsModel Λ θ s ζ`); `shimura_exists_model` proves one exists.
- So nothing in the statement is an existence site. The comparison with Deligne–Pink data is not formalised (file header, lines 11-15).

## 3. Classification of the p-adic / Frobenius objects (Sernau)

| object | where | class |
|---|---|---|
| A_inf = `WittVector p (PreTilt O p)`, θ, ξ, τ | `Lib/Padic/Period/Tilt.lean:64, 195-205` | (a) explicit **[C]** |
| `Cris` (variant of A_cris), `DeRhamPlus`, `DeRham` | `Lib/Padic/Period/Cris.lean:49, 180, 372` | (a) explicit quotients of power series **[C]** |
| W(𝔽̄_p), displays, isocrystals, Hodge frames | `Lib/Padic/Display/`, `New/Period/Display/Line.lean` | (a) definitions; `nonempty_line` (Line.lean:175, 258; FrobeniusIsogeny.lean:190) is built from a Bruhat–Tits apartment **[C]** |
| Frobenius structure on the de Rham bundle | `Display/FrobeniusStructure.lean` (`exists_frobeniusStructure`) | (a)/(b): built from a Hecke map `frobeniusStep` on the ordinary locus plus Dwork's trick **[C header, I proof]** |
| canonical tower with Galois action on level structures (`CongruenceTower`, a structure with a `Marking` relation, `Lib/Hermitian/Model/Basic.lean:111`) | `CanonicalTower/Existence.lean` | (a)/(b): constructed from automorphic forms; no soft device found by keyword **[C header, I proof]** |
| de Rham primes | `Display/DeRhamPrime/Existence.lean` | (b) explicit sufficient condition on p **[C header]** |
| small split primes with prescribed Frobenius power | `SplitPrimes/FrobeniusDensity.lean:133` | (c) from `riemannHypothesis F`, so from `AdelicModel.nonempty L` via `CastelnuovoSeveri.lean:122` **[C]** |
| `nonempty_adjointCover` (`GaloisImage/AdjointCover.lean:89`), `nonempty_rationalLift` (`ToralLift/RationalLift.lean:277`), `nonempty_adaptedLift` (`Denominator/Torus/Existence.lean:223`), `nonempty_primeFieldPoint` (`ToralLift/SelfIsogeny.lean:103`), `nonempty_productChart` (`Translates/AuxiliaryForms/ProductChart.lean:91`), `nonempty_genericMember` (`Families/FamilyThroughPair.lean:219`), `nonempty_familyThroughPair` (`Families/SpreadingOut.lean:146`) | | (a)/(b): each assembles a record from earlier `∃` results; no soft device in the proofs I read **[C]** |
| `nonempty_pDerivation` (`Lib/Cartier/Period/Lift.lean:137`) | | **not in ZP's import closure**: 0 `Lib.Cartier` modules. The brief is wrong on this point. Also `New/Extras/MumfordTate.lean` is not in the closure. **[C]** |
| crystalline period frame | `Crystalline/Main.lean:383` | **borderline B1** below |
| ultraproducts of complete p-adic fields | `Lib/Padic/Field/Complete.lean:294`, `Generic.lean:135` | **borderline B2** below |
| place of ℂ over p | `Lib/Padic/Place/Basic.lean:198` | **borderline B3** below |

No case (d) of the AdelicModel kind (Zorn / Hahn–Banach / invariant mean producing a structure that is then read by its fields and that enters the main line as data).

### Borderlines

- **B1. Crystalline period frame by compactness.** `Chart.PeriodPoint.exists_isCrystalline` (`New/Period/Crystalline/Main.lean:383-405`): `∃ P : c.PeriodPoint L.ring, P.value = x ∧ P.IsCrystalline η`. `PeriodPoint` is a structure (PeriodPoint.lean:59): a lift of the point to A_inf with a basis of the Fontaine–Laffaille lattice. The proof takes any period point and changes its frame by a `k ∈ G(ℤ_p)` obtained from `CompactSpace.iInter_nonempty` (line 401) on `𝒢 × (isogenyGroup → 𝒢)`, an infinite product (Tychonoff). Consumer: `Crystalline/Isogeny.lean:308`, through `IsCrystalline` only. It matches the letter of the site definition. Why borderline: the witness is one point of a compact p-adic group, and the nonconstructivity is of profinite type (like choosing a Frobenius element, which the brief classes as routine); in the literature the frame is canonical (Esnault–Groechenig). **[C]**
- **B2. Ultraproducts of complete algebraically closed p-adic fields.** `CompleteField.exists_limit` (`Lib/Padic/Field/Complete.lean:294`): `∃ (L : CompleteField p) (π : Limit 𝒰 K L), …`; Gauss points from `Ultrafilter.of` (`Generic.lean:135-150`). Used for a p-adic maximum principle "for constructions that commute with ultraproducts" (`Crystalline/MaximumPrinciple.lean`, `MaximumPrincipleBdR.lean:237`), which feeds B1. Given the ultrafilter the field is an explicit quotient and completion; the only choice is the ultrafilter lemma. The ultraproduct does not survive into the statement of `exists_mul_hodgeComponent_mul_eq` (Main.lean:340). Proof device, not data. **[C]**
- **B3. `Nonempty (PadicPlace p)`, where `PadicPlace p := ℂ ≃+* ℂ_[p]`** (`Lib/Padic/Place/Basic.lean:82, 198`), by `IsAlgClosed.ringEquiv_of_equiv_of_charZero` (Steinitz: transcendence bases, so Zorn inside Mathlib). Used throughout `New/Period` (about 20 `obtain ⟨v⟩ : Nonempty (PadicPlace l)` sites). The brief classes this as routine Mathlib choice; I list it because it is a wild isomorphism whose witness is used only through its properties. Also in the closures of FaltingsHeight, LangSilverman, NumberFields, Torsion; not in Abc or Riemann. **[C]**
- **B4. Other consumer-side soft tools in ZP-only library files**, all producing plain statements: Baire for generic points (`Lib/Complex/Variety/Generic.lean`, `Lib/Hermitian/Slice/Irreducible.lean:57`), ultrafilter limits (`Lib/Chevalley/Building/Contraction.lean:67`, `Lib/Hermitian/ArithmeticGroup/NearAction.lean:320-342`, `Lib/Elimination/Specialization/Moved.lean:250`, `Lib/Complex/Holomorphic/Montel.lean:129`), ultrapower of ℂ (`Lib/Complex/Germ/Ultrapower.lean`), Tychonoff (`Lib/Complex/Variety/Point.lean:78`), Hahn–Banach dual vector (`Lib/Complex/Plurisubharmonic/Basic.lean:245`). I read only the hit lines and headers. **[C for presence, I for "plain statements"]** Full list: `soft_zponly.txt` (52 files).

## 4. How ZP consumes the geometry object: both chains

- **Witt vanishing chain.** `exists_heightScales` (`WittVanishing/DigitHeight/Scales.lean:62-83`, model at the number field `F` of the point) → `WittVanishing/Range.lean:173` → Witt vanishing (step 8) → general-type height bound (`GeneralType/BigPairs/Main.lean:236-258`) → `Model.SizeLE.hasSzpiroBound` (`CanonicalTower/Szpiro.lean:320`) → Dichotomy (step 15) and `Period/AlgebraicPoint/Height.lean`. **[C for each link's file and docstring; I that no link is bypassed]**
- **Zeta chain.** `exists_castelnuovoSeveri L` (`Zeta/CastelnuovoSeveri.lean:111-122`, model at `L` Galois over ℚ with √−1) → `NumberField.riemannHypothesis K` (`Zeta/RiemannHypothesis/Main.lean:35-39`, `L` chosen from `K`) → `exists_small_prime_actsAsPow … (fun F ↦ riemannHypothesis F)` (`Period/SplitPrimes/FrobeniusDensity.lean:133-134`; `Lib/LFunction/Artin/Chebotarev.lean:290`). Why ZP needs it: an effective Frobenius density theorem (Lagarias–Odlyzko under GRH) to get small primes at which a prescribed power of Frobenius occurs, for Serre-type Frobenius tori. **[C]**
- **Fields.** The model is taken at number fields that depend on the input point (its field of definition, the fields `L` of level covers, their Galois closures with √−1). Infinitely many fields across the proof; each call returns a plain statement (a height bound, RH for F), so no compatibility between models at different fields is used. **[C for the call shapes, I for "no compatibility"]**

## 5. Does ZP read more of the model than abc and RH?

No. No file in ZP's closure outside the closures of Abc and Riemann (1,118 of 1,757 modules) mentions `AdelicModel`, `GaussianModel`, `FiltrationCone`, `HeightScales`, `CatZeroCone`, `lipschitzHeight` or `digitPoint` (grep, 0 hits). ZP uses the model only through (i) the Witt vanishing criterion and its corollaries (general-type bound, Szpiro-type bound) and (ii) RH for number fields. **[C]**

## 6. Release edition

Views `ZilberPinkConjecture` (closure 117,679 declarations, 10,331 files) and `ZilberPinkHeights` (10,273 files); the answers below are the same for both. **[C]**

- **Existence theorems in the closure:** `nonempty_arithmeticGaussianGeometry_of_binaryModel` and `…_of_powerInvariantModel` (`P/Framework/GaussianModels/StepRankIntegrals/SurjectiveIffValuation.lean:35, 65`). Text search of all closure declaration bodies for `Nonempty ArithmeticGaussianGeometry | nonempty_arithmeticGaussianGeometry` finds one consumer: `Arithmetic.RelativeForm.boundedDegreeCardIdentity` (`P/NumberFieldHouses/RestrictionOfScalars/BoundedDegreeCardIdentity.lean:20-24`).
- **PARTIAL flag (belongs to the RH slice, inherited here).** The zeta side does not go through `Nonempty ArithmeticGaussianGeometry`. `ZeroFreeHalfPlane.exists_arithmeticGeometry_with_frobenius_and_stepJoins` (`P/GaloisGaussianGeometry/BaseGeometryExistence/ExistsArithmeticGeometryWithFrobeniusAndStepJoins.lean:17`) proves `∃ A : ArithmeticGaussianGeometry, PreservesStepJoinsAtPrimes A ∧ Field.IsFrobeniusRankInvariant A` from the same chain (`nonempty_binaryGaussianModel` → seed → represented → power-invariant model → `Z.primesEqRed`). So one existence chain, but the RH consumer reads two properties that are not fields of `ArithmeticGaussianGeometry`. There are two wrappers named `nonempty_binaryGaussianModel` (`ZeroFreeHalfPlane.`, `Arithmetic.G.`); both come from the same `nonempty_liouvilleFlatCertificate`.
- **A_inf / prismatic / crystalline:** none. In all of project 15: 0 files with `DeRhamPlus|BdR|Cris|crystalline|HodgeTate|Display|Dieudonné`; one use of `PreTilt` and `fontaineTheta`, in `PureShimura.PadicPlaces.U.surjectiveEqCoeff` (`P/PureShimuraVarieties/AdelicGaloisAction/ModPExistsEqPowPMul.lean:84-99`), which only builds a map `W(k) → A` for a p-adically complete `A`. The release route is Sen theory and Frobenius lifts (`P/PadicFrobeniusMethod/{SenTheory, FrobeniusDeformations, FrobeniusLiftConnections, …}`). So B1 and B2 have no release counterpart that I could find.
- **Soft devices on the consumer side (Shimura folders):** `Nonempty (ℂ ≃+* ℂ_[p])` (`P/PureShimuraVarieties/AdelicGaloisAction/PadicAlgClCompletion.lean:14`, and 6 more uses of `ringEquiv_of_equiv_of_charZero`), same as B3; ultrapowers `Germ (hyperfilter ℕ)` used by contradiction to get uniform constants (for example `P/PureShimuraBounds/ZariskiClosureBounds/term.lean:136-146`, statement `∃ c : ℕ, ∀ O β U …`); `Ultrafilter.exists_le` in Sen theory (`P/PadicFrobeniusMethod/SenTheory/AlgMemSingletonSelf.lean:15-55`); one Zorn for a derivation on a field of characteristic p (`P/IntegralShimuraModels/MaximalSpecialFiniteness/TrivSqZeroExt.lean:352-373`, `∃ E : Derivation ℤ κ κ, E x = 1`, a p-basis argument); geometric Hahn–Banach for convexity (3 uses); Baire for generic points (7 uses). The statements I read are existence of numbers, points or maps, not of axiomatised structures. Counts by folder: output of `rel3.py`.

## What I did not check

- Sernau: no declaration-level graph. Membership is by import closure; "used" is by text reference in the files named. I read headers and the proofs cited with line numbers; I did not read the proofs under `Lib/Hermitian`, `Lib/Automorphic` (in particular `exists_isMarking`, the core of the canonical tower), `Lib/Chevalley`, `New/Period/Translates`, `New/Period/Denominator`, `New/Mixed`, `New/Shimura/ZilberPink/Counting`.
- The soft-device search is a keyword list (`soft_zponly.txt`). A device under another name (a bare `Classical.choice` on a filter, sequential compactness lemmas not in my pattern) would be missed.
- The 75 closure files with ultrafilters that are shared with Abc or Riemann (Lift, ModP, WittVanishing, Zeta) are outside this slice.
- Release: names are machine-made, so I searched declaration bodies by text; soft devices hidden inside Mathlib lemmas with other names are invisible; I did not trace which Shimura-side declarations lead to `boundedDegreeCardIdentity` and to the zeta consumer.
- Whether B1 can be removed (a canonical frame) is my opinion, not checked.

## Files

Scripts and outputs in this folder: `cl.py`, `path.py`, `zp_closure.txt`, `zp_only.txt`, `soft_zponly.txt`, `ultra_files.txt`, `nonempty_zponly.txt`, `rel*.py`, `rel_files_*.txt`.
