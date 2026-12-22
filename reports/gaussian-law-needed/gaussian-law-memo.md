# Is the Gaussian law needed at all?

*Dec 22 2026. Thread "Test whether the Gaussian law is needed at all". Sources: our extract
`chrisjlui27/absolute-shtuka-extract` @ `8c60abf` (Sutherland archive, project 11);
`lsernau/abc-lean` @ `6b1a33c` (Sernau's refactor, 2,515 Lean files, cloned in full);
`mirefek/arithmetic-filtration-geometry` @ `main` (the extract of Sernau's model). Scratch tests:
`tests.py` / `out.txt` here (`python3 -I tests.py`, numpy + scipy). Lean: `src/AbsoluteShtuka/GaussianLaw.lean`
in the extract (see the end for build status).*
*Labels: **(code)** read in the Lean; **(Lean)** proved in GaussianLaw.lean; **(checked)** computed in tests.py;
**(proof)** short argument here; **(inference)** my reading.*

## 0. The answer

**No, and that cuts against track 35.** The exact Gaussian law carries no weight in abc.

1. **The bound in the form stepLevelLam uses does not follow** from scale + rotation-equivariance + thin
   tails. That form is pointwise in the level: rankDistance(step(l/N), step b) ≤ δ/√(2πv). A two-point law
   has every property those axioms are ever used to deliver, and it has no such bound for any constant
   **(Lean, §2)**.
2. **Sernau's edition does not derive `normal` either.** No Lean file in the 2,515 mentions a Gaussian
   measure (`gaussianReal` occurs 0 times; our extract has it in 37 files under `src/P`) **(code)**.
   The docstrings say the law is never computed, not even for the model the tree builds
   (`OfLogVolume`: "the factor `c` is not computed, so the law of `F(x)` is not known") **(code)**.
   So the gap between the editions is not a missing derivation.
3. **The refactor avoids the step instead.** It states every comparison *integrated over levels*. In
   that form, rounding a threshold by δ costs exactly δ, and a distance-ε perturbation costs at most ε in
   rank, **for every law, atoms included** **(Lean, §3)**. Where it needs a pointwise probability, the
   event has constant size. It gets that from Paley–Zygmund plus thin tails, which atoms do not affect
   (`le_relVal_step_of_dist_truncate_le`) **(code, checked)**.

**What this means for the continuum claim.** Track 35 §2(a) said the most concrete place the proof needs
a continuum is exact Gaussian anti-concentration, with atoms at fixed spacing as the obstruction. That is
an artefact of how Sutherland's archive packages the step, not a need of the proof. In the integrated
form a discrete (atomic) law survives the step we declared it could not. Track 35's other point still
stands: the continuum buys completeness and uniform constants (limits, density, compactness). Sernau's
model is still a completion (`definableClosure`, `AdelicModel.dense`). **What it no longer buys is
smoothness.**

## 1. What the archive's step uses, exactly **(code)**

`ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.stepLevelLam`
(`src/P/GaussianGeometryEstimates/LevelPackages/StepLevelLam.lean`):

- `hnorm : w.rankMeasure = gaussianReal 0 v` comes from `hex.normal`, where `hex := K.level.isExact P hP`.
  That is the field `normal` of `PrimePowerModules.ValuationSubringMvPolynomial`
  (`Framework/PrimePowerFiltrations/StableGLAndDigitModels/Cone.lean`), stated as
  `SubMatrixLowRelEqCases y := y.rankMeasure = gaussianReal 0 (radius y ^ 2)`.
- It is proved in `PrimePowerFiltrationSystem.exact` (`ResidueGeometry/PrimeErrorTerms/Exact.lean`) by
  `spanGeDigits` (`ResidueGeometry/FiltrationSystems/GramEqDet.lean`). That proof reads the rank measure off
  a box sum of digit filtrations via `IsAsymptotic.castGtNeSec`. The digit filtrations are
  `entropyFiltration W e` (`PrimeDigitModel.one`) in the residue geometry `W : GaussianGeometry (F̄_p)`.
  Their law is fixed by the `chain` field (`HasGaussianChainLaw`). So the residue `normal` is
  **transported from AGG's `chain`**, not derived from symmetry.
- It is consumed twice, both times through `AtomToRealNonnegTheory.atomExpExpNonpos`:
  `hNV`/`cardInProof_125` give the density bound, so rank is (1/√(2πv))-Lipschitz in the level, and
  `realInProof_33` gives "CAT(0) distance ≤ e ⇒ rank distance ≤ … at the level l/N". **Both are
  pointwise-in-level (Kolmogorov) statements.**

## 2. The derivability test: no **(Lean + proof)**

What Sernau's axioms give about laws:

| Axiom (`GaussianModel`, `AdelicModel`) | What the tree extracts from it about the law of F(x) |
|---|---|
| `filtration_nnreal_smul` (scale) | law of F(cx) = law of F(x) dilated by c |
| `filtration_smul` with `Symmetry.rotation` | `inner_copy_filtration`: ⟪F(ι₀x), F(ι₁y)⟫ = 0, so copies are orthogonal (second moments only) |
| `norm_sq_eq` | one variance fixed: ‖F(fair coin)‖² = log 2 |
| `dist_truncate_sq_le` | Chernoff tails in L² |

`GaussianLaw.lean` proves:
- `rademacher_mean`, `rademacher_var`, `rademacher_bounded`: ±1 is centred, has unit variance, and has
  thin tails in the strongest form.
- `rademacher_copies_orthogonal`: independent copies are orthogonal.
- `rademacher_rotation_moments`: for every a² + b² = 1, aX + bX′ has mean 0 and variance 1.
- `rademacher_not_lipschitzRank`: **no** C gives |rank b − rank b′| ≤ C|b − b′|.
- In general, `FiniteLaw.not_lipschitzRank_of_atom`: any atom of positive weight kills every pointwise
  bound.

Numerically (T1, as in track 35), a Binomial(100) lattice law keeps a pointwise gap of 0.0796 from δ = 10⁻¹
down to 10⁻⁴. The Gaussian tracks δ/√(2π) to four digits **(checked)**.

**Could the full axioms still force the law?** Only through Maxwell's argument. If the sum of independent
copies were a *convolution*, then X ~ (X + X′)/√2 with finite variance forces a Gaussian. Iterating from
±1 drives the largest atom 0.5 → 0.079 and the Kolmogorov distance 0.25 → 0.050 in six steps (T5)
**(checked)**. `rademacher_rotation_changes_law` shows that convolution would rule ±1 out: rank 3/4
against 1/2 at level 0 **(Lean)**. But a convolution needs two things Sernau's model lacks:
- a product rule for ranks on disjoint sites, which is our `prod`/`IndependentRanksMultiply`, absent
  there (extract-diff §B);
- a common adapted basis, so that ∔ is pointwise addition.

Sernau's docstring shows ∔ has no cancellation and is not associative: 1_A ∔ 1_B = 1_P = 1_A ∔ 1_C with
B ≠ C (`GaussianModel` head) **(code)**. So **`normal` ⇐ rotations + `prod` + distributivity, by Maxwell.
Without `prod` it is not derivable along any route, and Sernau's tree never tries.** Whether the bare 15
axioms happen to exclude atoms is undecided. Nothing in either tree depends on it **(inference)**.

## 3. What replaces it: level-integrated comparisons are law-free **(Lean + code)**

`GaussianLaw.lean`:
- `FiniteLaw.integral_rank_sub_rank_add`: ∫ (rank b − rank(b+δ)) db = δ for **every** finite law
  (T2: lattice 0.100000 / 0.010000 / 0.001000, the same as the Gaussian).
- `FiniteCoupling.integral_abs_rank_sub_le_sqrt`: ∫ |rank_X b − rank_Y b| db ≤ 𝔼|X−Y| ≤ ‖X−Y‖₂
  (W₁ ≤ W₂). T3: with a lattice law and an ε-shift, the Kolmogorov gap stays at the atom (0.0796) while
  the integrated gap is ε **(checked)**.

These are the forms Sernau's edition uses **(code)**:
- `NearlyContains.relVal_le` (`WittVanishing/FiltrationLiouville/ModPrimes.lean`) bounds "the integral
  over `a` of the dimension of `E_a` modulo `U_a`", not one level.
- Heights are `-∫ deg y_a da` (`lipschitzHeight`). Distances are `dist² = 2∫ levelGap`
  (`Lib/ValuedLattice/RealFiltration/Metric.lean`).
- Pointwise probabilities appear only for constant-size events:
  - Chebyshev at far levels: `relVal_iInf_step_le`, `New/Foundations/Filtration/Events.lean`.
  - Paley–Zygmund at a level near the bulk: `RealFiltration.le_relVal_step_of_dist_truncate_le`, giving
    P(w < −2⁻²⁷) ≥ 2⁻⁴⁶ from mean 0, norm 1 and thin tails. T4 passes it for ±1, Binomial and a
    3-point law.
- Where the archive's prime selection needs "the residue filtration is near the level matrix at level
  l/N", the refactor's step 8 needs only that a filtration *nearly contains* a Dirac mass in this
  integrated sense (`WittVanishing/Main.lean`, part D) **(code, inference)**.

## 4. Corrections to our notes

- **Track 35 §2(a)/(b) and §0 point 3.** Strike "a discrete version fails at any fixed resolution".
  Replace it with: "fails only in the pointwise packaging of Sutherland's archive. In Sernau's
  level-integrated packaging, threshold rounding and distance-to-rank cost δ and ε for any law." The
  continuum's remaining jobs are completeness and uniformity, not anti-concentration.
- **Track 30.** The "buy" of the Gaussian axioms (exact CLT → anti-concentration) is an archive feature.
  `normal`'s single real use (`NatAbs.stepIdentity_84`, ranks multiply for uncorrelated + jointly
  Gaussian) is the archive's way of getting `prod`. The refactor drops both together, which fits §2: the
  law and the product rule stand or fall as a pair **(inference)**.
- **Track 22's "Gaussian info noise" axiom group** should read as "rotation symmetry (orthogonality of
  independent copies) + Chernoff tails", with no law.
- **Not affected:** the claim that every rad-seeing step is discrete. It gets stronger: now no step
  needs a smooth law.

## 5. Open

- Whether the 15 bare `AdelicModel` axioms admit a model whose step ranks have atoms (§2). A finite model
  is impossible because the rotations need infinitely many independent copies. A completed one with
  atomic one-dimensional laws is not excluded by anything I found.
- I only sampled the abc chain's consumers in Sernau's tree for pointwise level statements, by reading
  and grep, not with a proof-term closure. A build of `Theorems.Abc` (README: under 2 CPU hours with a
  Mathlib cache, which this container cannot reach) plus a closure scan for `step` lemmas used at a
  single level would make §3 airtight.
