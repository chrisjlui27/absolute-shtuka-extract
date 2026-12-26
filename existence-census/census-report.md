# Census of existence sites across the release: report against the frozen predictions

Dec 26 2026. Predictions: predictions-frozen-2026-12-26.md (committed c5c0ee6 before any source was opened).
Sources: release @ d4095ec (56 explorer graphs), Sernau's rewriting @ 6b1a33c. Nothing was built.
Four Fable agents did the reading; their memos are in release-graphs/, sernau-sweep/, k-functoriality/, zilber-pink/. I re-read in source the four findings that go against the predictions (marked ✔ below). Everything else is as checked or inferred as the agent memos say.

## Score: Partial

No part was found with a second, independent object of the same kind as the geometry. But "exactly one existence site, nothing else is data" fails as worded, in four ways, and one Zilber–Pink item is undetermined.

## P1 (exactly one existence site per part): fails as worded

| # | Site | Edition | Parts | Kind | Reading |
|---|---|---|---|---|---|
| 1 | the geometry: `Nonempty ArithmeticGaussianGeometry` / `AdelicModel.nonempty K` | both | all 56 (release: 1 call site in 40 parts, 2 in 12, 3 in 4); Sernau: 2 call sites in the whole tree | the predicted one | confirmed |
| 2 | ✔ `∃ A, PreservesStepJoinsAtPrimes A ∧ IsFrobeniusRankInvariant A` | release | ERH, Artin, Dedekind ×2 (these 4 do NOT contain the plain `nonempty_arithmeticGaussianGeometry_*`) | same chain, stronger statement; the two clauses are proved from the construction, not for an arbitrary A | the release's zeta parts read more than bare existence |
| 3 | ✔ `nonempty_arakelovDegree (A) : Nonempty (ArakelovDegree A)`, nine axioms, Zorn | release | all 56, consumer side | a second non-constructed object, but it exists for every A | in Sernau the height is built inside `AdelicModel.nonempty` (`exists_invariant_height`), so there it is part of the one object |
| 4 | residue-model family (`PrimeDigitModel W`, `LiftingModel`, `GoodRuleTower`, `DirectionalUltralimit`, …), ∀ W = A.res P, ultraproducts and Zorn | release | all 56 | soft, but theorems about any A | Sernau: `FiltrationCone` = model with points in an ultrapower, a definition, on every proof path |
| 5 | ✔ reduction modulo almost all primes by ultraproduct (`Nonempty (Reduction k L)`, `primeUltrafilter`) | Sernau `Lib/Cartier`; release has function-field ultraproducts | Mordell, Bombieri–Lang, BMY, Shafarevich, SharpMordell (13 theorem files by imports); not abc, RH, Artin, Vojta, Torsion, Serre, ZP | independent of the geometry; a standard technique, structure-valued | fits the frozen definition of a site; not a new object |
| 6 | ✔ Zilber–Pink: release closed `Nonempty EvenAevalIdentityValuationData` (an Aut(ℂ)-indexed relation on uniformised points; no geometry parameter; Baire, germs, compactness below it; proof unread). Sernau: `PeriodPoint.exists_isCrystalline` via compactness of a profinite group, plus ultraproducts of p-adic fields and ℂ ≅ ℂ_p | each edition its own | ZP only | UNDETERMINED: could be routine (a Galois action on special points, a point of a compact group) or a genuine second input | next thing to read |

Also: five CAT(0) parts (BMY, Lang–Vojta finiteness, Bombieri–Lang FromEquations, Shafarevich ×2) make about 1,150 consumer-side ultrafilter uses against about 280 elsewhere and reach chain internals (`Nonempty τ.Real`) that are not fields of the geometry (inferred from the graph, unread).

## P2 (nothing else is data): holds for the named suspects, with the exceptions above

- Frobenius: explicit construction in both editions.
- A_inf: in Sernau a constructed ring (`AInf = WittVector p (PreTilt O p)`), `Cris`, `DeRhamPlus` explicit quotients; absent from the release (name search; the release route is Sen theory and Frobenius lifts).
- CAT(0) spaces, Witt actions: constructions or theorems about the object.
- No `axiom`, `sorry`, `opaque`, or "given a model M" hypothesis in Sernau's top-level theorems. ZP's statement quantifies over a `HermitianDatum`, not a Shimura datum with model.
- Exceptions: rows 2, 3 and 5 are inputs the abc-pruned datum does not contain as stated; row 6 is open.

## P4 (Zilber–Pink step 16, A_inf): the named suspicion fails; a different ZP item is open

Step 16 is "Large orbits" (`New/Period/Main.lean`). A_inf there is constructed. ZP is the only theorem that uses both chains: Witt vanishing (through `exists_heightScales`) and RH (`riemannHypothesis F` in `Period/SplitPrimes/FrobeniusDensity.lean:133`, for effective Frobenius density). The open item is row 6.

## The K question

- G1 confirmed. Release: `ArithmeticGaussianGeometry extends GaussianGeometry ℚ`, no K. One object over ℚ serves every part. Number-field parts reach K by construction (`resRed_2` plus a bounded-degree transfer; project 14 builds `W : GaussianGeometry L` from A through `structure Ext L` with no soft device, which is where row 2's two clauses are consumed).
- G2 confirmed. Sernau: a separate non-constructive object per field, `AdelicModel K`. No base change, restriction, uniqueness or comparison lemma. The only model-to-model map is the special fibre. Gal(L/ℚ) acts outside the model (on an index set of ring maps), not as a field of it.
- G3 wrong for Sernau, right for the release. Sernau calls existence at infinitely many fields inside one proof (the field of each point, for abc in all degrees, Vojta in all degrees, Serre), but each call ends in a model-free statement, so no compatibility is ever needed. abc over a fixed number field and Szpiro over number fields call it at ℚ only.
- So the two editions answer "one object for every K" in opposite ways, and neither proves or uses compatibility. The release shows a single object over ℚ suffices, with a constructed base change to L that needs the two extra properties.

## What this does to the frozen paragraph

- "An object over a number field K": the release needs only K = ℚ. The per-K form is Sernau's packaging.
- The pruned datum (what abc and RH read in Sernau's tree) is not shown too small for Sernau's tree: every theorem there reaches the geometry only through the two known call sites. Against the release it lacks, as stated, the degree (row 3, folded into Sernau's model) and the two zeta clauses (row 2, which Sernau's RH does without).
- Entitled now: in Sernau's tree, the geometry is the only non-constructed object of its kind for all theorems, modulo row 6. Not entitled: "nothing else is non-constructive" (rows 4, 5), or "ZP reads nothing more" (row 6).

## Not checked

- Proof bodies behind row 6 in both editions; the CAT(0) datum τ; `transferHeightTransfer`; `Lib/Hermitian`, `Lib/Automorphic`, `Period/Translates`, `Denominator`, `Mixed`.
- Sernau reach claims below import-closure level are name-matched for most theorems (fully traced for Abc and SerreUniformity).
- Mathlib is not in the release graphs; soft devices inside Mathlib lemmas are seen only through direct references.
- Of 451 structure-existence theorems outside `New/Model` in Sernau's tree, 17 with a soft primitive in their body were read; the rest were classed from first proof lines.

## Next reads, ranked

1. Row 6: the proof of `Nonempty EvenAevalIdentityValuationData` (release) and what `exists_isCrystalline` replaces it with (Sernau).
2. Row 2: why the release's RH needs `IsFrobeniusRankInvariant` and step-join preservation as properties of the chosen A while Sernau's does not.
3. The five CAT(0) parts' `Nonempty τ.Real`.
