# Do the layer's Witt-jet fields reduce to ordinary d/dt jets over F_q(t)?

*Dec 26 2026. Thread "Compare Witt-jet fields to function-field jets". Source: Sernau's tree `lsernau/abc-lean` @ `6b1a33c`, read (not rebuilt) at `New/WittVanishing/JetDuality/DistributionModel.lean`, `WittAction/DigitExtension.lean`, `WittAction/Translation.lean`, `New/ModP/SpectralMeasure/Orbit/Scalars.lean`, `Lib/WittJet/Hasse.lean`. Inputs: `layer-consumption/README.md` (PR 75), `/mnt/project-files/research/function-field-datum/ff-datum-memo.md`, track 48 (`reports/witt-vs-jets`). Labels: **(Lean)** compiled here, **(S)** read in source, **(P)** paper argument here, **(M)** earlier project memo.*

## 0. Verdict

**In form yes, in content no, and the derivation d/dt itself never appears.**

1. **Form.** The nine `DistributionModel` fields are axioms for one picture, which the source's own docstring states: *vectors behave like the Taylor coefficients δ_χ^(k) of Dirac masses on a line over W_d(F̄_p), with the affine group (translations and Teichmüller homotheties) acting.* Replace W_d(F̄_p) by its equal-characteristic twin K[π]/π^d and every field is met by the classical Hasse–Taylor model. Under the standard dictionary "Witt coordinate j of a at p ↔ Hasse derivative D_t^(j) a(α) at a place α", that model is the space of truncated d/dt Taylor expansions at one place. **(S)(P)**
2. **Content.** Exactly three things change, and they are the three Witt-only inputs that the rest of the proof uses:
   - the **carry** goes to zero (translation is coordinatewise; the defect f(s)+f(t)−f(s+t) of `CarryDefect.lean` is 0, proved below) **(Lean)**;
   - the **Frobenius weights** go flat: Teichmüller [t] scales Witt coordinate j by t^(p^j), so the torus degree of coordinate j is p^(j+1−n) (`normalizedWeight`); a scalar t scales every jet coordinate by t, degree 1 for all **(S)(P)**;
   - the **p-map** goes to zero: for Witt addition (D_x)^p = ∂_next digit (`sIdentity_4`), for jets (∂/∂c_j)^p = 0 **(M, track 48)**.
   Track 48 showed the derivative-elimination step is false with jets at the Lean's own parameters, so the reduced fields cannot carry abc, as they must not: t^p + 1 = (t+1)^p is a counterexample over F_q(t). **(M)**
3. **Where the depth comes from.** Over F_q(t) the layer cannot supply depth ≥ 2. Its Witt action is a ring map θ : W(F̄_p) → End 𝒳, and when 𝒳 is a module over F_q[t]/P^n (characteristic p) every such θ factors through W/p = F̄_p: it sees only coordinate 0 and is additive on Teichmüller lifts. **(Lean, `EqualCharCollapse.lean`)** So the π-direction has to come from the residue ring acting on 𝒳, i.e. from the base, not from the layer. In the Lean over ℚ the same is true one level down: 𝒳 is a ℤ/p^n-module because the residues are residues of integers, and θ only extends that ℤ/p^n-structure. **(S)** The difference is that in mixed characteristic the base's uniformizer p and the layer's Teichmüller torus are fused by the carry into one ring W(F̄_p); in equal characteristic they stay independent (K[[π]] = K ⊗ F_p[[π]]), which is what makes the jets plain.
4. **No derivation.** No field is a derivation, in either characteristic. The model's operators are translations and homotheties of the line; "d/dt" enters only as the choice of coordinates on that line (Taylor coefficients at a place). Mason's Wronskian a b′ − a′ b uses d/dt as a global derivation on F_q(t); the structural channel is per place and never forms it. This agrees with PR 75 ("the layer is not a derivation; it is the dual object") and with the function-field datum memo ("not d/dt, idle for Mason").

**One-line answer:** the Witt-jet fields are the arithmetic deformation of ordinary Hasse–Taylor jets at a place, and the deformation is exactly the coupling of the scalar torus to the uniformizer (carry + Frobenius weights + nonzero p-map); switching the coupling off gives d/dt-coordinate jets that are too weak for abc, and switching it on is something the layer cannot do over F_q(t).

## 1. The nine fields, one by one

| Field | Statement (S) | Over F_q(t) (K[π]/π^d in place of W_d) |
|---|---|---|
| `x β χ` | filtration "order at χ", χ ∈ W(K) | same, χ ∈ K[[π]]; order at a jet point |
| `y β` | filtration "weight ≥ a" (order at ∞) | unchanged |
| `splitting β z` | real grading at each centre z ∈ ℕ | unchanged in form, but **centres must be global polynomials** z ∈ F_q[t]: ℕ maps onto F_p ⊂ K[[π]], only p distinct points, so ℕ cannot reach depth 2 |
| `up_eq` | grading induces y β | unchanged |
| `splits_y`, `splits_x` | the torus at z fixes y and the other x | unchanged (characteristic-blind lattice statements) |
| `coneAdd_eq` | x β z ∔ y β independent of z | unchanged (cone sum, no characteristic) |
| `periodic` | x β χ depends on χ mod p^d | χ mod π^d |
| `orbitMap_eq` | torus at t^(p^(n−1)) moves χ ↦ z + [t](χ − z) | χ ↦ z + t(χ − z), a K-linear homothety; uniform weights; the Frobenius pre-twist F of `exists_distributionModel` is no longer needed |

Seven fields are characteristic-blind. `periodic` changes p to π. `orbitMap_eq` is where the Witt structure sits, through the Teichmüller lift and its weights.

The Taylor formula built on these fields (`translation_div_mem`, U(ξ+ε)/U(η) = Σ ε^I T_I with "ξ + ε a Witt sum") becomes the additive Taylor formula, whose coefficients are the ordinary divided derivatives ∂^(I)/∂c^I in the jet coordinates; the carry term of `Lib/WittJet/Hasse.lean` (for p = 2, (X+Y)₁ = X₁+Y₁−X₀Y₀) disappears.

## 2. Lean (compiled here)

`EqualCharCollapse.lean`, against Mathlib at the repo's pin (Lean 4.34.1), standard axioms only (`lean-check-output.txt`):

- `map_eq_of_p_dvd`: a ring map θ : W(K) → R with p = 0 in R satisfies θ x = θ y whenever p ∣ x − y.
- `p_dvd_of_coeff_zero`: over a perfect field of characteristic p, coordinate 0 of x vanishing implies p ∣ x (x = V y = p · F⁻¹ y).
- `map_teichmuller_add`: under the same hypotheses θ[s] + θ[t] = θ[s+t].

Read with `exists_ringHom_teichmuller` (Sernau, `Lib/WittVector/UniversalProperty.lean`): if the characters module is of characteristic p, the layer's Witt action has depth 1 and zero carry.

## 3. Limits

- The equal-characteristic `DistributionModel` (𝕎 replaced by K[[π]]) was not written in Lean; the column "over F_q(t)" is a paper translation of each field's statement. The claim that the Hasse–Taylor model satisfies them rests on the source's docstring model plus the translation.
- I did not check whether the layer over F_q(t) admits a commuting π-action on 𝒳 (it would if the residues are taken in F_q[t]/P^n, as in the ff-datum dictionary), only that θ cannot provide it.
- "Too weak for abc" rests on track 48's jet counterexample at the Lean's parameters and on the inseparable triple, not on a run of the full chain with jets.
