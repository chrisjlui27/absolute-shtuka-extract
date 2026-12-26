# Slice C (JetDuality + SpectralMeasure/Orbit): how the layer is consumed

Source: lsernau/abc-lean @6b1a33c, `src/`. Read, not built. "Comment" = docstring/header only; "Lean" = the statement itself.

## Verdict
Mixed, with a clean seam. The layer enters part C in two ways.

(L) Structurally, through an operator calculus on the model's module M mod p: the digit filtrations ζ(X+χV), ζ(V) give gradings of M, whose tori give operators on M that are *polynomial in the Witt coordinates* of the base point (Taylor formula for Witt addition). Vectors of M are paired with jet polynomials through these operators. This is a Taylor/translation (Hasse–Schmidt-type) use, not a number. It happens before anything collapses to an inequality.
(S) Numerically, through exactly two facts about one digit: variance (‖ζ(digit)‖ = σ) and one lower-tail probability (2⁻⁴⁶ at −σ/2²⁷), plus dimension counting (`val_part`, Chebyshev/Markov in `Cell`). These produce one number: relVal(source, highSpan) ≥ ρ^(−10b).

What is NOT there: no map D with D(fg) = fDg + gDf on the layer side. The annihilator of a filtration is a K-submodule of the jet ring, not an ideal; no lemma in the slice uses multiplication of two jet polynomials G·G′ against the layer. Products of polynomials enter only (i) inside the pairing measure (pure algebra, `Moments`/`Pairing`, with `hasseDeriv_mul`), and (ii) downstream in part B (`OneDenominator.Negligible`: `killedIdeal U := coreIdeal 𝒜 L (annihilator U)`, the largest ideal inside the annihilator).

## 1. The annihilator / pairing
- `JetDuality` (Defs.lean:236–285) is a structure whose field `annihilator : RealFiltration L → Submodule 𝔽̄_[p] (JetRing 𝔽̄_[p] ι n)` is data, with `annihilator_sup` (join ↦ meet) and three rules: `le_annihilator_distributionsAt` (order), `le_annihilator_weightGE` (degree), `le_relVal` (a space annihilating F with F(z) ≠ 0 misses the source by ≥ 1/(8ρ^(10b+1))), plus `distributionsAt_le` (a zero lemma for polynomials ⇒ inclusion of filtrations).
- Construction (Annihilator.lean:66–70): `measurePairing k μ : JetRing →ₗ End K M` = Σ over the points (ξ,η) of a finite measure μ of `G(ξ) · projectedProduct(lastPoint, k, β ↦ U_β(π)/U_β(η_β))`. So the vector m ∈ M is translated from a variable point η to a fixed point π by the operators `translation`, its level-k component is taken, and the result (polynomial in η) is integrated against G(ξ).
- `annihilator A` (Annihilator.lean:184–187) = `weightLE … (N − 10bΔ) ⊓ ⨅ k μ (IsPairingMeasure …), A.orthogonalBilin(measurePairing … mod highSpan)`. A Submodule; linear in G. Not an ideal, not claimed to be.
- The rules are proved from `IsPairingMeasure` (Pairing.lean:260; "integral of G(ξ)∏V_β(η_β) is zero if the orders at some point add up to more than Σ(k_β+δ)") and the raising property of translations. The only *Leibniz rule stated in Lean* in the folder is `Finsupp.hasseDeriv_moment` (Moments.lean:45–60, docstring "Leibniz's rule for moments", proof uses `hasseDeriv_mul`): this is integration by parts for the finite measure ν on K×K, i.e. pure algebra over K, no model.
- Multiplicativity on the operator side: `mul_mem_polynomialMaps_raising` (Translation.lean:98) and `IsGenericTranslation.mul` (:108): products of polynomial families of operators whose degree-r terms raise weight by ≥ r and order by ≤ r+c. This is a filtered-algebra (order/weight additive under composition) statement about End(M); it is the Leibniz-like structure that the layer feeds.

## 2. `DistributionModel` (DistributionModel.lean:70–101): fields and their source
Fields: `x : WittIndex → 𝕎 → M.Filtration`, `y`, `splitting β z` (a real grading at each integer centre), `up_eq` (grading induces y), `splits_y`, `splits_x`, `coneAdd_eq : x β z ∔ y β = x β 0 ∔ y β`, `periodic` (x depends on χ mod p^d), `orbitMap_eq` (the torus s = t^(p^(n−1)) moves x β χ to x β (z + [t](χ−z))).
All fields are fed from the GaussianModel mod p via the spectral measure (`exists_distributionModel`, DigitExtension.lean:159–236):
- x, y = `S.filtration n (onLowDigits d δ)` of X+zV and of V;
- `coneAdd_eq` ← `filtration_add_mul_coneAdd` (Laws.lean:145): ζ_low(E+zV) ∔ ζ_all(V) = ζ_low(E) ∔ ζ_all(V), from `leAlong_const_mul_of_le` (the shear order `LeAlong`);
- `orbitMap_eq`, `periodic`, `splits_x` ← `exists_isTeichmullerAction` (Scalars.lean:159) through `slopeLine`, `orbitMap_slopeLine`, `slopeLine_eq_of_dvd`.
The record `DistributionFiltrations` (Defs.lean:118) has "no axioms" (its docstring), just x, y, corner, ρ.
Numeric layer inputs (the only ones in C):
- `HasStandardDigit` (Cell.lean:201–206): `norm_eq : ‖S.filtration 1 (onAllDigits γ)‖ = σ` and `le_relVal Z : 2⁻⁴⁶ ≤ relVal ⊤ (step (−σ/2²⁷))`. Verified in FiltrationLiouville/OneDigit.lean:95–132 from the norm (variance one, `eventually_norm_sum_eq`) and the thin tail (`G.dist_truncate_lt`, `le_relVal_step_of_dist_truncate_le`). This is where norm_sq_eq and dist_truncate_sq_le reach C.
- `val_part` (SpectralMeasure field, Defs.lean:127): dim e_U = n∫_U dμ/μ.
- `Distributive.lean` `inner_coneAdd_pow_mul` (:117): inner product additive ⇒ flat ⇒ steps distribute (uses the pairing ⟪,⟫, a real number, to get a lattice identity).
- Output: `exists_le_cellProbability` → `large : relLowerBound ≤ relVal(source, highSpan)` (Main.lean:147–156).

## 3. WittAction, additivity, carry
- "ζ(X+zV) makes sense for z ∈ W(F̄_p)": `exists_distributionModel` (DigitExtension.lean:159) gives X.x β χ for all χ ∈ 𝕎 agreeing with the digit filtration at p-adic integers (x_eq); via `slopeLine` = graph of χ acting on the characters module 𝒳 (`exists_graph`, Scalars.lean:221).
- "torus moves z by [t]": field `orbitMap_eq`; `orbitMap_slopeLine` (DigitExtension.lean:103): `orbitMap (single (inr β′) (p^n·w)) s (ℓ χ) = ℓ ((if β=β′ then teichmuller s ^ w else 1) * χ)`; `torus_mem_moving` (Translation.lean:55).
- Additivity statements. The one comparison of a sum with a cone-sum is an *equality with no defect*: `coneAdd_eq` / `filtration_add_mul_coneAdd` (ζ(E+zV) ∔ ζ(V) = ζ(E) ∔ ζ(V)). No statement in the slice of the form ζ(X+V) vs ζ(X) ∔ ζ(V) with a defect term. The cone sum ∔ here is commutative; what the proof uses is *absorption* (`LeAlong`), and its failure.
- Failure of absorption IS attributed to the carry, in a comment only: Order.lean:47–50, "The order along the identity … is transitive, but in general not reflexive. For the top binary digit κ on ℤ/4 the family x = 𝓘(κE) has ¬ x ≤ x: because of the carry, κE and κD do not determine κ(E+D)." No Lean theorem states this example (comment only).
- Where the carry enters in Lean, three places:
  (a) Scalars.lean:129 `pow_eq_zero_of_add_eq_one`: for the multiplicative family f t (graphs of the orbit of the diagonal), `(s + t : K) = 1 → (f s + f t − 1)^n = 0`. Header comment: "as [s]+[t]−1 ∈ pW(K) predicts". So the operators extracted from the layer are multiplicative and additive only up to nilpotents; the additivity defect is exactly the Teichmüller carry. It is proved from the ℙ¹ symmetry t ↦ 1−t (`reflection_mem_hom`) and freeness, and then `exists_ringHom_teichmuller` (Lib/WittVector/UniversalProperty.lean:65) upgrades f to a ring map W(K) → End(𝒳). The docstring calls it "Additivity up to nilpotents"; the word "carry" is not in this file.
  (b) Translation.lean:296–303 `translation_div_mem`: "here ξ + ε is a Witt sum"; `digitTranslation` (:141) translates by (1−[t])(z′−z), one factor per Teichmüller digit p^i[t_i] (`exists_isGenericTranslation`). The Taylor formula U(ξ+ε)U(η)⁻¹ = Σ ε^I T_I is for Witt addition.
  (c) Block.lean:17, :104 "Carries go up" (`notMem_vars_translate_X_sub`) and Lib/WittJet/Hasse.lean:8–20: `hasseDeriv` = coefficient of Y^I in F(X+Y), + Witt addition; "Carries make it differ from the usual divided derivative: for p=2, (X+Y)₁ = X₁+Y₁−X₀Y₀". Pure algebra, used by Pairing (`axisPairing`, highest coordinate "carries into no other").
- So: the carry is not presented as a failure of commutation of the layer. It appears as (i) non-reflexivity of the absorption order (comment), (ii) the nilpotent additivity defect f(s)+f(t)−1 of the torus operators (Lean), (iii) the Witt addition polynomials in the Taylor calculus (Lean, algebra side).

## 4. `exists_jetDuality` (Main.lean:113–171)
Hypotheses: a spectral measure `D : SpectralMeasure W 𝔥` on a `GaussianModel 𝔽̄_[p]`, margins P with σ = p^a·𝔥, n ≤ m, `standard : D.HasStandardDigit band 1`, uniform E. Conclusion: `∃ c : _ ⊕ _ → Fin (ρ²), ∀ z, Nonempty (JetDuality P.Δ (D.distributionFiltrations E (gridValue ρ ∘ c) ρ) z)`.
The model still appears: the lattice L is `W.M.Sub Unit` and the filtrations are `D.filtration …`. The conclusion's content toward polynomials is the `JetDuality` structure, whose only quantitative clause is `le_relVal` (an inequality between a constant and a relVal) and whose `distributionsAt_le` is an inclusion of filtrations. The collapse to a real inequality happens when `le_relVal` meets the Liouville inequality for filtrations (`NearlyContains.liouville`, FiltrationLiouville) in OneDenominator/Negligible.lean:329 (`lt.not_ge (Y.jetDuality.le_relVal ne_zero …)`).

## Consumers (outside slice, noted only)
OneDenominator/Negligible.lean: :172 `killedIdeal U := coreIdeal 𝒜 L (Y.jetDuality.annihilator U)`, :178 uses `annihilator_sup`, :213/:370 `le_annihilator_weightGE`, :224 `le_annihilator_distributionsAt`, :329 `le_relVal`, :407 `distributionsAt_le` fed by the zero lemma of `JetElimination.Line`. Ideal structure (products of forms, `numeratorForm ^ G`, :242) is taken on the polynomial side via `coreIdeal`, not supplied by the layer.

## Skeptic's caveats
- "Derivatives of Dirac masses" is the comments' picture. In Lean there is no object δ_z^(k); there are steps of filtrations, level projections, and End(M)-valued polynomial maps. The Taylor formula is Lean (`translation_div_mem`), the Dirac-mass reading is comment.
- The statement "non-commutativity of the layer = carry" has no Lean counterpart in this slice. Nearest Lean fact: `pow_eq_zero_of_add_eq_one`.
- I did not open `Splitting.orbitMap`, `polynomialMaps`, `raising` definitions line by line; their content is taken from docstrings plus the statements quoted.
