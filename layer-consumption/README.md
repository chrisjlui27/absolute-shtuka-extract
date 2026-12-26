# Where abc's proof consumes the information layer (step 3 of the Dec 26 plan)

*Dec 26 2026. Thread "Read where abc consumes the layer". Source: Sernau's tree `lsernau/abc-lean` @ `6b1a33c`, built here (`lake build Theorems.Abc`, exit 0, Lean 4.36.0). Three Fable readers took the duality, height and entropy slices (`slice-*.md`); I re-read the statements quoted below myself and ran an exact dependency check on the compiled environment (`Consume.lean`, `consume-out.txt`). Labels: **(Lean)** compiled here or a statement read in compiled source; **(dep)** constant-level dependency in the closure of `Theorems.abc_explicit` (108,603 constants); **(doc)** comment only.*

## 0. Verdict

**Neither frozen outcome holds as worded. The layer is consumed through two channels, and only one of them is scalar.**

1. **Scalar channel (heights, part D of the Witt vanishing theorem).** Norm² = entropy, the thin tail, and the height laws enter only as real equalities and inequalities. Exact norm equalities are used as equality cases, which turn counts into identities of points, but there is no product rule anywhere on this side.
2. **Structural channel (step 5, then part C, jet duality).** Modulo the auxiliary prime, the layer's digit filtrations are shown to carry an action of the Witt vectors W(F̄_p): a torus acting by Teichmüller homotheties χ ↦ z + [t](χ − z), and translation operators with a Taylor formula for Witt addition, U(ξ+ε)·U(η)⁻¹ = Σ ε^I T_I. Vectors of the model are paired with polynomials in Witt coordinates through these operators. This happens before anything becomes a real number.
3. **Where the layer leaves the proof.** The last statement that depends on the model but does not mention it is `Atlas.exists_vanishingChain`, whose conclusion is that a polynomial in Witt coordinates vanishes (π G = 0). The abc inequality is drawn from that vanishing afterwards, in `Vojta/Abc`. So the layer is not used "only as a scalar inequality", and the use does not go through the abc statement. **(dep)**
4. **But the layer is not a derivation.** No map on the layer obeys D(fg) = fD(g) + gD(f). The Leibniz rule sits on the polynomial side (`WittJet.hasseDeriv`, Hasse derivatives for Witt addition), which is pure algebra with no model in its dependencies. The layer supplies the dual object: the module that plays "derivatives of Dirac masses".

**Core sentence the Lean supports:** *modulo a large prime the layer is a module over the Witt vectors with a real dimension, and abc consumes it through Taylor expansion for Witt addition.* "Positive functional" is too little. "Arithmetic derivation" names the wrong side of the pairing.

## 1. The disputed claim: "failure to commute is the carry"

**False as worded, true after one correction.**

- The cone sum ∔ is commutative: `CatZeroCone.coneAdd_comm` (`Lib/CatZero/Basic.lean:252`). **(Lean)** What fails is associativity (holds under `Splits`) and cancellation.
- The failure of cancellation is not the carry. It already occurs for two independent bits under XOR, where nothing carries (`Family/Info.lean:155` with `EntropyCone.lean:141`). **(Lean)**
- What is the carry is the failure of the layer's torus to be additive. `exists_monoidHom_graph` extracts a multiplicative map f : F̄_p^× → End(𝒳) from the orbit maps of the digit filtrations. `pow_eq_zero_of_add_eq_one` (`Orbit/Scalars.lean:129`) proves (f(s) + f(t) − 1)^n = 0 when s + t = 1, from the reflection s ↔ 1 − s (`reflection_mem_hom`, `Orbit/Lines.lean:165`). `exists_ringHom_teichmuller` then gives a ring map θ on W(F̄_p) with θ([t]) = f(t). **(Lean)**
- New here, compiled against the tree (`CarryDefect.lean`, standard axioms): f(s) + f(t) − f(s+t) = θ([s] + [t] − [s+t]), and that Witt vector has coordinate 0 equal to zero. So the additivity defect of the layer's torus is exactly the image of a Witt carry. **(Lean)**
- In the height channel carries are never measured. They are noise of small entropy (`Lift/FullNorm/Rules.lean:33`, "They differ by a rare carry"; `Lib/Probability/SmallCarry.lean`). The ℤ/4 example "¬ x ≤ x because of the carry" is a docstring (`Family/Order.lean:47`), not a theorem. **(doc)**

Corrected wording: *the layer is additive in the coefficients and commutative in ∔; its Teichmüller operators are multiplicative, and their failure to add is the carry.*

## 2. Consumption sites

| Layer input | First consumer | How it is used | Channel |
|---|---|---|---|
| `norm_sq_eq` (the unit) | `Entropy.lean:71` (mod p), `Lift/FiltrationCone/CenteredPoints.lean:117` | base case of norm² = entropy; then equality cases (`HasOrbit` iff ‖η‖ = ‖y‖, `red_digitPoint_pi`, `fibre_hnFiltration_eq_coneAdd`) | scalar, used as rigidity |
| `dist_truncate_sq_le` (thin tail) | `DigitHeight/ProjectionsAndTails.lean:119` | a distance error for the far pencil law; one probability (digit below −σ/2²⁷ with probability ≥ 2⁻⁴⁶, `HasStandardDigit`) | scalar |
| `lattice_step_mem_uIcc` | `Model/Adelic/Reduction.lean:72` | makes the reduction mod 𝔭 additive in the coefficients | structural, no product rule |
| `η_infKer_add_le`, `η_add`, `η_smul` (height) | `Lift/Height/*` | sub- and submodularity; `liouville_inequality_filtration` outputs a real inequality | scalar |
| symmetry equivariance + additivity (shears, reflection) and the clause-F lemmas (HN fibres on ℙ¹, pull-back along u ↦ t·u^k, saturation) | `Orbit/Lines`, `Orbit/Scalars` | build the W(F̄_p)-action `exists_isTeichmullerAction` | **structural** |
| the W(F̄_p)-action | `JetDuality/WittAction/DigitExtension.lean:159` (`exists_distributionModel`) | fields `orbitMap_eq`, `periodic`, `splits_x`, `coneAdd_eq` of `DistributionModel` | **structural** |
| `DistributionModel` | `WittAction/Translation.lean:300` (`translation_div_mem`), `Annihilator.lean:66` (`measurePairing`) | Taylor formula; pairing of vectors with jet polynomials | **Taylor / Leibniz-type** |
| both channels meet | `OneDenominator/Negligible.lean` (`eventually_mem_pointIdeal`) | `JetDuality.le_relVal` (a dimension bound) against the Liouville inequality forces f ∈ pointIdeal | inequality ⇒ vanishing |

Where a product rule is stated in Lean: `hasseDeriv_mul_of_mem_supported`, `hasseDeriv_mul_pow_char_pow_of_lt` (`Lib/WittJet/Hasse.lean`), `Finsupp.hasseDeriv_moment` (`JetDuality/Moments.lean:45`, integration by parts for a finite measure). All three are model-free. On the layer side multiplicativity is composition of operators (`mul_mem_polynomialMaps_raising`, `IsGenericTranslation.mul`). The annihilator of a filtration is a linear subspace of the jet ring, not an ideal; the ideal is taken downstream (`killedIdeal`, `Negligible.lean:172`).

## 3. Exact dependencies (compiled)

Does the named theorem depend on the named input? **(dep)**

| Theorem | `norm_sq_eq` | thin tail | height law | Witt action | `hasseDeriv` |
|---|---|---|---|---|---|
| `exists_isTeichmullerAction` | yes | no | no | – | no |
| `pow_eq_zero_of_add_eq_one` | yes | no | no | – | no |
| `exists_distributionModel` | yes | no | no | yes | no |
| `translation_div_mem` | no | no | no | no | no |
| `exists_jetDuality` (part C) | yes | no | no | yes | yes |
| `liouville_inequality_filtration` (part D) | no | no | yes | no | no |
| `eventually_hasStandardDigit` | yes | yes | yes | yes | no |
| `WittJet.jet_elimination`, `exists_imitatesDifferential` | no | no | no | no | – |
| `Atlas.exists_vanishingChain` | yes | yes | yes | yes | yes |

Counts in the abc closure: 907 constants use `norm_sq_eq`, 459 the height law, 276 the Witt action, 143 the thin tail. 31 theorems depend on `AdelicModel.nonempty` without a model type in their statement; apart from the `Gluing` helpers they are `exists_heightScales`, `exists_hasVanishing`, `exists_vanishingChain` and the `Vojta/Abc` inequalities.

Two readings follow.
- The unit feeds the structural channel as well as the ruler: the Witt action depends on `norm_sq_eq`. The thin tail and the height do not reach part C at all.
- Part C is two halves that never touch before `exists_jetDuality`: an algebra half (Witt-addition Taylor calculus, model-free) and a layer half (Witt action, layer only). `translation_div_mem` depends on neither input because it is proved from the nine `DistributionModel` fields as axioms. Those nine fields are the exact interface through which abc consumes the layer's structure.

## 4. The "Hilbert layers die at level ≥ 3" tension

No conflict. ‖x‖ is the distance to the apex of a CAT(0) cone (`Lib/CatZero/Basic.lean:102`); the pairing comes from the law of cosines and is only superadditive (`inner_add_inner_le`, `:89`). Two filtrations share an adapted basis, where the norm is Euclidean; three need not. `EntropyCone.lean:107` says "no Hilbert space is an example". **(Lean for the definitions, doc for the last quote)** A squared-norm field does not make the layer Hilbert.

## 5. What changes in the v0 paragraph and the referee's ruling

- "Frobenius, the swap carry and Kodaira–Spencer are theorems about any layer, not data" stands for the first two and is now sharper: the Witt action is a theorem that uses the unit, the symmetries and additivity, and nothing from the tail or the height. **(dep)**
- Entitled now: "the layer is consumed as a W(F̄_p)-module through Taylor expansion for Witt addition, and its additivity defect is the carry."
- Still not entitled: "the layer is a derivation" and "Kodaira–Spencer class". The derivation is the Hasse derivative on jets; the layer is what it is paired with.
- The conjecture "the layer's non-commutativity is the carry" should be replaced by the corrected wording in §1.

## 6. Limits

- Constant-level dependency shows use, not necessity. I did not test whether the Witt action survives a zero layer (it may hold trivially there).
- Only abc over ℚ in Sernau's tree was read; the archive edition and the other release parts were not.
- "Derivatives of Dirac masses" is the comments' picture. Lean has steps, level projections and End(M)-valued polynomial maps; `Splitting.orbitMap` and `polynomialMaps` were read from statements and docstrings, not proof by proof.
- The readers' line numbers were spot-checked for every row in §1 and for `Scalars`, `Translation`, `Annihilator`, `Negligible`, `DistributionModel`; other rows rest on the slice notes.

## 7. Suggested next (one item)

Use the nine `DistributionModel` fields as the test object for step 4's function-field check: over F_q(t), do they reduce to ordinary jets with d/dt? That would say whether the structural channel is the arithmetic stand-in for the derivative or something extra.

## Files

`layer-consumption-memo.md` (this), `Consume.lean` + `consume-out.txt` (dependency check; run `lake env lean Consume.lean` in a built copy of Sernau's tree, 100 s), `CarryDefect.lean` (two lemmas, standard axioms), `slice-duality.md`, `slice-height.md`, `slice-entropy.md` (readers' notes).
