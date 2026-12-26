# Census row 6: the Zilber–Pink existence statement, read

Dec 26 2026. Follow-up to census-report.md (row 6, "UNDETERMINED"). Sources: release @ d4095ec (explorer graph `ZilberPinkConjecture`, project 15 source), Sernau's tree @ 6b1a33c. Nothing built. Marks: **[C]** read or queried, **[I]** inferred.

## Answer in one paragraph

The release's `Nonempty EvenAevalIdentityValuationData` is a **canonical-model tower for every Hermitian datum**: level-M coordinate functions θ_M, algebraic numbers ζ_M, and a relation "σ ∈ Aut(ℂ) carries point y to point y′ and moves level structures by the adelic matrix u", with the groupoid axioms (identity = arithmetic group, inverses, composition, linearity of σ on θ_M). It is the same object as Sernau's `CongruenceTower` (`Lib/Hermitian/Model/Basic.lean:117`), field for field. Its existence is proved without the geometry: the producer closure has 3,231 declarations, none shared with abc's closure, and none of them mention the geometry, Gaussian, Liouville, Witt or Riemann. The proof is the classical Faltings–Kazhdan–Borovoi–Milne route (models by automorphic forms, rigidity, conjugation by automorphisms of ℂ), and its soft devices are ordinary analysis (ultrafilter limits in compact balls, Baire for generic points, geometric Hahn–Banach, Tychonoff), all on the consumer side. **So ZP does read a second structure that abc and RH do not, but it is classical Shimura-variety data, not a second object of the geometry's kind.** By the letter of the frozen site definition it counts as an existence site (P1 and P4 fail for ZP as worded). By the spirit ("nothing else of the geometry's kind is data") it is clean.

## 1. What the structure says [C]

`PureShimura.EvenAevalIdentityValuationData` (`P/PureShimuraVarieties/AdicGaloisImages/YExt.lean:126`) has one field `C : ∀ D : Dt, D.BaseBaseIsAlgebraicYData`. The inner structure (same file, ~lines 104–124):

| release field | meaning | Sernau `CongruenceTower` |
|---|---|---|
| `r, θ M` | level-M coordinates of Γ(M)\X | `baseModel.θ`, `exists_model` covers |
| `ζ M`, `base` (algebraic) | field of definition ℚ(ζ_M) | `ζ`, `isIntegral_ζ` |
| `SrcTgtCoreConditionToRData σ y y′ u` | σ ∈ Aut(ℂ) sends y to y′ with marking u | `Marking σ y y′ u` |
| `ex` | σ fixing ζ_M moves every point, and σ∘θ_M(y) ∝ θ_M(y′) | `exists_model`, `proportional_of_marking` |
| `one` | σ = id gives exactly the Γ(3)-action | `marking_refl`, `eq_one_of_marking` |
| `inv`, `mul` | inverses, composition | `marking_trans` |
| `lin` | σ acts on θ_M by an invertible matrix | Hecke-translate permutation in `IsMarking` |

ZP consumes it through these fields: about 365 files take `S : EvenAevalIdentityValuationData` as a parameter (Frobenius congruences, maximal special finiteness, integral models), and the Galois-orbit lower bound reads the relation. **[C for the parameter count; I for "only through fields"]**

## 2. How it is proved in the release

- `appendGt` (`GaloisActionOnPoints/AppendGt.lean:92`), named in the census, is **not on the root path** (nothing above it in the graph). The root reaches the tower through `IsPreconnectedConnectedComponentInTheory.canonInProof : RCondition = ∀ D, Nonempty D.BaseBaseIsAlgebraicYData` (`StatementEqProofType.lean:233`), used by `canonSubgroupSubalgebra` in three assembly files; `.some` then picks one tower per D. **[C]**
- The content is `idealCondition_22` (`StatementEqProofType.lean:112`): from principal models η_M of every level (`IsSymmSubCondition`, models by automorphic forms) and a Harish-Chandra chart with vector fields (`HasDerivAtCondition`), it builds θ, ζ and the relation. **[C]**
- The key move is a filter on Aut(ℂ): `finrankEqProd = 𝓟{σ fixes ℚ̄} ⊓ ⨅_z comap (σ ↦ σ z) (𝓝 z)` (`FContractibleSpace.lean:39`), the automorphisms that fix ℚ̄ and are pointwise near the identity. For such σ, conjugates of points are points with markings (`SubgroupRingAutCondition`, `RTendstoUniformlyOn.lean:99`). A Galois lemma (`AddSubgroupMatrixCondition`, line 100) then upgrades "eventually along this filter" to "all σ fixing one algebraic ζ". This is the Faltings/Kazhdan rigidity argument: a nearby conjugate of a rigid analytic family is the family itself. **[C statements; I the reading]**
- Soft devices in the producer closure (`release_producer_soft.txt`): 10 ultrafilter uses (compactness of closed balls for limits, `subalgebraGt` ultrafilter asymptotics, Siegel-set charts for sequences tending to the boundary), 8 compactness, 1 Baire (`dense_iInter_of_isOpen`, a generic real point), 1 geometric Hahn–Banach (convexity of the bounded domain), 1 `IsAlgClosed.lift`, 9 `Classical.choose`/`.some`. Every statement I read returns numbers, points, charts or plain properties, not an axiomatised structure. **[C for the hits; I for "plain" on the ones I read only by statement]**
- Independence: 0 declarations shared with `AbcInequalityRationals`; no name or path in the closure contains Gaussian, Liouville, Witt, Riemann or zeta (one `ModelEmbZetaZetaData` is a ζ_M structure). The 21 "Frobenius" names are in `AutomorphicForms.G` (Hecke/ℓ-adic Frobenius on forms). **[C]**

## 3. Sernau's counterpart

- The census paired row 6 with `PeriodPoint.exists_isCrystalline`. That pairing is wrong. The structure-level match is `IsSmallWithSpecialBasePoint.exists_congruenceTower_isSmall` (`New/Shimura/CanonicalTower/Existence.lean:171`), `∃ T : D.CongruenceTower, small`. Its docstring cites Milne 1990 II 4.2/6.1 and Faltings 1984. The conjugation step is `exists_isMarking` (`Lib/Automorphic/Tower/Conjugation.lean:301`), "a case of Borovoi–Milne on conjugates of Shimura varieties". **[C]**
- Import closure minus Abc and Riemann closures: 497 modules (`tower_only.txt`). Soft keywords appear in 16 files (`tower_soft.txt`): ultrafilter places in `Elimination/Specialization/Moved` and `ArithmeticGroup/NearAction` (both read by `SmallForms/Deformation` for rigidity of forms), the ultrapower of ℂ, Baire for generic points, Montel. All are proof devices with plain conclusions, per their headers. **[C headers; I proofs]**
- `exists_isCrystalline` (census B1) has no release counterpart. The release has no A_inf route, as the census already found.

## 4. Score against the frozen predictions

- P1 (one existence site per part): ZP fails as worded. It already failed on rows 2–5. Row 6 adds a site that is classical and canonical up to the choice of coordinates.
- P2 (nothing else is data): fails as worded for ZP, holds in spirit. The extra datum is the Galois action on Shimura-variety points (canonical models, weak form), not a non-constructive object of the geometry's kind.
- P4 (most embarrassing outcome: ZP reads more non-constructed structure): literally yes, but not at A_inf and not of the embarrassing kind. The census's step-16/A_inf suspicion stays refuted.
- Census score stays **Partial**. Row 6 changes from undetermined to "classical second structure (canonical tower), both editions, independent of the geometry".

## 5. What this means for the Definition

The pruned datum (what abc and RH read) is not too small for any arithmetic purpose ZP has. ZP adds the classical theory of canonical models as its own input, proved in both editions from automorphic forms. A Definition should not absorb it, any more than it absorbs Baily–Borel.

## Not checked

- I did not read the proofs of `IsSymmSubCondition` (models by forms of all levels) or `HasDerivAtCondition` (charts) beyond their producers' first lines.
- I did not check that `finrankEqProd` is `NeBot`. It must be for the argument to have content. It should be, because wild automorphisms fixing ℚ̄ can be close to the identity at finitely many points.
- Keyword scans miss devices with other names, and Mathlib internals are not in the graph.

## Files

`clos.py`, `prod.py`, `soft.py` (release graph queries), `release_producer_soft.txt`, `imp.py`, `tower_only.txt`, `tower_soft.txt` (Sernau import closure and soft hits).
