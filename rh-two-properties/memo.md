# Why the release's RH reads two extra properties, and why Sernau's does not

Dec 26 2026. Sources read: release @ d4095ec (project 14, `projects/14-l-function-zeros/src/P/`, paths below are relative to it unless marked) and Sernau @ 6b1a33c (`src/…`). Nothing was built; import closures were computed from the source (`closure.py` here). Tags: **[code]** read in the Lean, **[us]** our inference.

## Bottom line

1. **The two properties are not extra data. They are the price the release pays for building everything from one geometry over ℚ.** One property is local: at each prime, a sum of two Gaussian steps has no extra integral points. It makes each prime's realization an isometry on Gaussian points. The other is a Frobenius descent condition. It lets a prime of a Galois field L with residue degree f be read as one closed point instead of f geometric points. Both hold for the release's construction by design: they come from a local lemma (`stepIdentity_28`) and from building the residue model over F_P (`AppRange`). Neither is a field of `ArithmeticGaussianGeometry`, and neither follows from its fields as written. **[code]**
2. **Sernau's model does without them for two structural reasons.** (a) It is built separately over every number field, with lattices at the primes 𝔭 of that field, so a closed point is native and no Frobenius descent is needed. (b) Its local pairing at 𝔭 is *defined* from the same lattices whose reduction mod π gives the special fibre. So "local pairing ≤ inner product of the reductions" is a theorem. That inequality does the job the isometry does in the release. **[code]**
3. **Answer to "extra data, or follows from the object abc uses?"** In Sernau's tree, they follow from the object abc uses. abc reads every `AdelicModel` field, and RH reads a subset of them (memory: RH reads all fields except the thin-tail one). In the release they do not follow from the AGG fields, but they cost nothing, because they are properties of the one construction. Not settled: whether every AGG has them. No counter-model was built.

## 1. The two properties (release)

**StepJoins.** `PreservesStepJoinsAtPrimes A` (`GaloisReductionEstimates/PrimeDigitCones/DigitsCore.lean:28`):

> for every prime ℓ and step subspaces U, U' of A, `realize ℓ (U ⊔ U') = realize ℓ U ⊔ realize ℓ U'`.

The inequality ⊇ is free, because `realize ℓ` is monotone. The content is ⊆: the ℓ-adic lattice of a sum of two Gaussian steps is the sum of their lattices, with no saturation. **[code]** In the AGG's own terms, this says the local image defect `rel(realize(S.map t), (realize S).map t)` vanishes for the addition map t = (1 1) on U ⊕ U' (`realize_directSum` turns the right side into the join). So StepJoins says the **global image defect of adding two Gaussian steps is zero at every prime**. The AGG fields only bound the weighted sum of such defects by an entropy term (`primeDefectBound`); they never make a defect zero. **[us]**

Picture: the lines through (1,0) and (1,ℓ) in ℚ² have saturated lattices whose sum has index ℓ in ℤ². StepJoins says Gaussian steps never meet like that.

**Frob.** `IsFrobeniusRankInvariant A` (`GaloisGaussianGeometry/BaseGeometryExistence/Pair.lean:52`): after reduction at P, replacing a matrix by its entrywise P-th power never changes rank. This is a descent datum to F_P (track 23). **[code]**

**Where they come from.** `exists_arithmeticGeometry_with_frobenius_and_stepJoins` (`…/ExistsArithmeticGeometryWithFrobeniusAndStepJoins.lean:13`) runs the same chain as abc (binary model, seed, represented model, power-invariant model Z), then calls `Z.primesEqRed`. In `PowerInvariantGaussianModel.primesEqGrpOver` (`…/PrimesEqGrpOver.lean`), `realize ℓ` is the `grpOver` of the local model `LocalImpl ℓ`, and StepJoins is `LocalImpl.stepIdentity_28` (`Framework/GaussianModels/StepRankIntegrals/SubmoduleSystemIdentity.lean:70`). Its proof is an index identity: the log-index of the sum of two scaled local step lattices equals the first moment of the sum of the two shifted global filtrations (`integralIdentityEqNatAbs`). That is the degree law of the construction, applied at ℓ. For Frob, the residue data is built over ZMod P and then base-changed (`AppRange`). **[code]**

## 2. Where they are consumed

The release has two RH routes. **[code]** (import closures in `closure-out.txt`)

| Route | Statement | Reads StepJoins | Reads Frob |
|---|---|---|---|
| ℚ route: `valDual : RiemannHypothesis` (`ArtinLFunctions/ArtinHolomorphy/ValDual.lean:11`) via `existsLift` → `PairMemDomUpperData` (field `exact`) | Mathlib RH for ζ | yes, at the primes ℓ of ℚ | no |
| L route: ERH, Artin, Dedekind ×2 via `galoisPrimeEstimateInputs` → `Ext L` (fields `exact`, `frob`) | ζ_K zero-free right of 1/2, for all K | yes, carried to L | yes |

**StepJoins, consumer 1: the place is an isometry on Gaussian points.** `distIdentity_22` (`BoxTileEstimates/TiledBoxFamilies/DistIdentity.lean:14`; the L version is in `GaloisGeometryBaseChange/ResidueStepBounds/StepCondition.lean:115`) proves that dist(local image of F x, local image of F x') = dist(F x, F x'). "≤" holds for any A because realization is 1-Lipschitz. "≥" uses StepJoins on approximating step filtrations. This is `ValuationSubringDistCondition`. **[code]**

**What the isometry buys.** `valueNonpos_3` (`GaloisReductionEstimates/CoordinateRenamings/ValueNonpos2.lean:142`) shows `b_ℓ(F p, x̂) ≤ 0` for independent Gaussian F p and x. Its proof takes N independent renamed copies and uses the isometry to keep them orthogonal at ℓ. Cauchy–Schwarz then gives N·β ≤ C·√N, so β ≤ 0. Then `matrixBound_13` (`…/MatrixBound4.lean:28`) gives **local superadditivity**: b_ℓ(y, x ⊞ F p) ≥ b_ℓ(y, x) + ⟨y, F p⟩. In words: adding an independent Gaussian point raises the local term at ℓ by at least its global inner product. The prime-side sums of both routes are built from this. **[code]**

**StepJoins, consumer 2: base change to L.** `Ext.grpOverIdentity_17` (`IntegralSubmoduleSystems/PrimeIdealComponents/GrpOverIdentity.lean:143`) transports StepJoins through restriction of scalars (`e U = U^D`) to the geometry W over L. The L-level isometry is then proved the same way. **[code]**

**Frob, its one consumer.** `Ext.resResSub_2` (`…/ResResSub.lean:191`) feeds `FilterEqMul`. The f embeddings O_L → F̄_P above 𝔓 form one Frobenius orbit and give equal ranks, so their sum is f times one rank, which gives the Euler factor at N𝔓 = P^f (track 23). It is vacuous for L = ℚ, which is why the ℚ route does not read it. **[code]**

## 3. What Sernau does instead

**Frob job.** `AdelicModel K` is a separate object for every number field, with `LocalLattices G 𝔭` indexed by `HeightOneSpectrum (𝓞 K)` and weights log N𝔭/[K:ℚ] (`src/New/Model/Adelic/Lattices/Defs.lean`). The RH, ERH and Artin route calls `AdelicModel.nonempty L` once, at a Galois L ∋ √−1 (`New.Zeta.CastelnuovoSeveri`). The closed point 𝔭 is built in, so the f-to-1 collapse never comes up. The Frobenius element enters through Mathlib's `IsArithFrobAt` and a Teichmüller theorem at the counted primes (`FixedPrime`, `DigitPoint.Frobenius`; this is clause 8 from the Dec 25 thread, a theorem there). **[code]**

**StepJoins job.** Sernau needs the same local superadditivity. It is `isLocalPairing_pairing`: β(y, x) + ⟪y, z⟫ ≤ β(y, x ∔ z) whenever (x, z) is *preserved* (`src/New/Lift/FiltrationCone/LocalPairing.lean`). It is proved from two facts.
- `pairing_le_inner_red`: β_𝔭(y, x) ≤ ⟪ȳ, x̄⟫. This is a theorem about any `LocalLattices` (`pairing_le_inner_reduction`), because the special fibre is *read off the same lattices* mod π.
- Preserved pairs are produced by theorems, not assumed. `red_info` and `red_info_pair` say the reduction of an information point of uniform variables is the information point in the fibre. `preservesInner_of_splits` then gives preservation. These rest on the fibre being Gaussian again, which comes from the field `lattice_step_mem_uIcc`. That field says that mod π, the lattice of the step of a sum lies between the meet and the join of the two step lattices. abc reads it too.

So Sernau's "preserved" (⟪x̄, z̄⟫ = ⟪x, z⟫ after reduction) replaces the release's isometry at ℓ. It is derived for information points from fields that abc already reads. **[code]**

**Why the release cannot do the same.** In the release, the char-0 place `pl ℓ` and the residue geometry `res P` are two separate fields. They are linked only by the one-way inequality `map_red_le_and_rel_le`. Nothing bounds the place pairing b_ℓ by an inner product in `res ℓ`. So the release supplies the "≥" half of the isometry directly, as StepJoins. **[us]**, from the field list.

## 4. What this means for the Definition

- Both extra properties drop out of the Definition. Read in the per-field form (Sernau's packaging), clause 8 (Frobenius at counted primes) is already a theorem there, and the pruned datum (Sernau's model fields) covers RH. Neither property should be added as a clause.
- If one wants a **single object over ℚ** (the release's packaging), the Definition would need two more lines:
  - (i) the place and the fibre come from one lattice family (so β ≤ ⟪ȳ, x̄⟫), or, as the release does, zero image defect on Gaussian step pairs;
  - (ii) the fibres are defined over F_P (descent).
- Line (ii) is the zero-leg Frobenius structure. Line (i) is the arithmetic analogue of "independent Gaussians stay orthogonal at every place", the local form of the `add` law.

## Not checked

- Whether some AGG fails StepJoins or Frob. No countermodel was built.
- Whether the release's ℚ route could avoid StepJoins through `map_red_le_and_rel_le`.
- The prime-side sums above `matrixBound_13` were not traced in detail.
- No Lean build. Closures are import-level, not decl-level, and decl-level checks would need the release tree built.
