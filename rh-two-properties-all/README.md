# Lead 3: does every release geometry have RH's two Frobenius properties? (Dec 26)

Follow-up to `rh-two-properties/` (PR 76), which left open whether every `ArithmeticGaussianGeometry` (AGG)
satisfies `PreservesStepJoinsAtPrimes` (StepJoins) and `IsFrobeniusRankInvariant` (Frob). Sources: release
@ d4095ec (projects 14, 15), our extract's AGG (`src/P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry.lean`,
same 34 fields), built here with Lean v4.34.1. Marks: **[code]** read in source, **[math]** argued here on
paper, not compiled.

## Answer

**Not decided, and I now think it cannot be decided with what exists.** Neither a proof nor a countermodel is
in reach, for reasons that are structural rather than a matter of effort:

1. **No field forces either property, and the release knows it.** The release states its existence theorem
   for RH, ERH, Artin and Dedekind as `∃ A, PreservesStepJoinsAtPrimes A ∧ IsFrobeniusRankInvariant A`
   (`ExistsArithmeticGeometryWithFrobeniusAndStepJoins.lean:13`), proving both clauses from the construction.
   Had they followed from the 34 fields, the clauses would have been lemmas about every AGG. **[code]**
2. **The fields bound the StepJoins defect but never make it zero.** Plugging the two-step configuration into
   the field `primeDefectBound` gives the only constraint the fields put on it (below): the log-weighted sum
   of StepJoins defects over all primes is at most a sum of binary entropies of the ranks. That is
   strictly positive unless a rank is 0 or 1. **[math]**
3. **Frob is about matrices over F̄_P, which no field mentions.** The reduction fields (`rank_red`,
   `red_step_F`, `red_act`, `red_directSum`, `map_red_le_and_rel_le`) constrain `red P` only against integer
   matrices. Frob asks about arbitrary matrices over F̄_P. **[code]**
4. **Countermodels cannot be built by twisting a known geometry.** The only AGGs known are the ones the
   existence chain builds (release; our `AbsoluteShtuka.Chain.existence`), and they satisfy both properties by
   construction. Every way of modifying one that keeps it an AGG is structure-preserving: renamings
   (`localAct`, `act`), radial scaling, and, on the residue side, any rank-preserving automorphism of the
   F̄_P-lattice. Such a lattice automorphism is semilinear (the fundamental theorem of projective geometry,
   in von Neumann's coordinatised form for continuous geometries), so it acts on scalars by a field
   automorphism of F̄_P. Every such automorphism commutes with x ↦ x^P, because Gal(F̄_P/F_P) is abelian. So
   every twist preserves Frob. Twists also send steps to steps and lattices to lattices, so they preserve
   StepJoins. A countermodel would need a second, genuinely different existence construction: a Gaussian
   geometry over F̄_P that is not defined over F_P, or local models at ℓ where two Gaussian step lattices
   meet with positive index. Nobody has one. **[math]**

So the honest status is **independent of the fields as far as anyone can check, with no model to prove it.**
This does not change PR 76's conclusion for the Definition. In Sernau's per-field form neither property is
needed. In a single-object-over-ℚ form both must be written in as clauses, exactly as the release does.

## The quantitative StepJoins bound from `primeDefectBound` [math]

Take step subspaces U, U' (of Gaussian points), ranks r = rank U, r' = rank U', r∨ = rank(U ⊔ U'). In
`primeDefectBound` put ρ = Fin 2, rows U, U', and n = 2 columns v = (1,1)ᵀ then (0,1)ᵀ:

- S₀ = U × U', S₁ = S₀ + Δ (diagonal), S₂ = S₁ + 0 × M = ⊤.
- Step 1 defect at ℓ: in o² the lattice realize(S₀) + Δo is the preimage, under (a, b) ↦ a − b, of
  realize U + realize U'. S₁ is the preimage of U ⊔ U', and `realize_inf_comap` gives realize S₁ =
  preimage of realize(U ⊔ U'). The index is preserved under preimage by a surjection, so the step-1 defect
  equals the StepJoins defect d_ℓ(U, U') = rel(realize(U ⊔ U'), realize U ⊔ realize U').
- Step 2 defect: ≥ 0, discarded.
- Allocation (forced by `IsRowAllocation`, all entries of [1 | v] are ±1 so the log-weight part is 0):
  w = [[r, 0, 1 − r, 0], [0, r', r∨ − r', 1 − r∨]].
- Bound:

  Σ_ℓ log ℓ · d_ℓ(U, U') ≤ η(r) + η(1 − r) + η(r') + η(r∨ − r') + η(1 − r∨), where η(t) = −t log t.

At r = r' = 1/2 with U, U' independent (r∨ = 3/4) the right side is 5·(log 2)/2 ≈ 1.73 nats. So the fields allow defects
of total size O(1) per step pair, spread over primes. StepJoins says they are all 0. Nothing in the fields
pushes the right side to 0: adding rows or direct sums adds entropy at the same rate as defect.

Two cautions. The middle step (preimage of realize U + realize U') is the classical saturated-lattice
picture. In the abstract `ClosedSubmoduleSystem` it needs a comap/index lemma I did not formalise. And this
is a necessary condition only, with no claim of sharpness.

## What would settle it

- **Proof route:** a field that ties the place to the fibre as one lattice family (Sernau's
  `pairing_le_inner_red`), or the release's own `PrimesRangeCondition`
  (`DigitsCore.lean:24`, b_P(y, z) ≤ conePairing of the reductions). Neither is an AGG field. With one of them
  added, PR 76 shows that the StepJoins job (local superadditivity) is done without StepJoins.
- **Countermodel route:** a second existence construction (point 4). Out of scope for any session.

## Not done

- No Lean. I built the AGG module here (Lean v4.34.1, Mathlib cache) to check the field list against the
  memo, but did not formalise the entropy bound. The comap/index step is the obstacle.
- Whether the release's ℚ route could replace StepJoins by `map_red_le_and_rel_le` (PR 76's open item) is
  unchanged.
