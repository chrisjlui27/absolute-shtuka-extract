# Lean anchors for the reworded Definition (Dec 25 2026)

The Dec 25 clause probes each named a Lean statement as its natural follow-up. This folder and two
files of the archive tree hold the ones that are compiled. Every theorem listed depends only on
`propext`, `Classical.choice`, `Quot.sound`; no `sorry`.

| clause of the Definition | file | main statements |
|---|---|---|
| rigid height datum | `DefinitionAnchors/HeightRigidity.lean` (this package, Sernau's tree) | `sum_le_vol_of_basis` (P1: any log volume, any ring, any labels: weight of a column basis ≤ vol); `isGreatest_vol` (P2: over a field, labels compared through weights: vol = max over column bases); `Gaussian.ConvexLogVolume.isGreatest_vol_of_profile` (Sernau's `J` on one profile `x` with shifts `β` is `max_I ∑_{i∈I} β i`, whatever `x`); `vol_eq_of_profile` (two convex log volumes over a field agree on one-profile matrices) |
| information layer with one constant `c ≠ 0` | `DefinitionAnchors/LayerRigidity.lean` (this package) | `InformationLayer` (= Sernau's `EntropyCone` minus the unit); `rescale` (nonzero bit ⇒ an entropy cone on the same cone after one rescale); `norm_info_sq`, `norm_info_sq_eq` (`‖𝓘(Z)‖² = c · H(Z)`, `c = ‖F(bit)‖² / log 2`); `not_cancellative` (an entropy cone's `∔` never cancels); `constant_eq_zero_of_cancellative`; `exists_dist_sq_eq` (failure of cancellation has size `2 c log 2`) |
| read at each prime by the cheapest lift along `t = ℓ` | `src/AbsoluteShtuka/LiftInfimum.lean` (archive tree) | `sInfLog_eq_sInf_lift` (the release's `sInfLog` = infimum of the Gauss cost over monomial lifts along `t ↦ ℓ`); `costSet_smul_prime` (`ℓ • T` lowers every cost by exactly 1: multiply the lift by `t`); `exists_lift_add` |
| Mason–Stothers derivative with poles; radical = residue divisor | `src/AbsoluteShtuka/WittPoleLaw.lean` (archive tree, Mathlib only) | `mul_coeff_one` (`(xy)₁ = x₀^p y₁ + x₁ y₀^p` in characteristic `p`); `pole_law` (`(u^k w)₁ = u₀^(p(k-1)) (k u₁ w₀^p + u₀^p w₁)`); `pole_law_of_dvd` (wild case `p ∣ k`); `wittDlog_chart` (`θ(u^k w) = k θ(u) + θ(w)`, simple pole, residue `k`) |
| the two height data share one core | `DefinitionAnchors/Core.lean` = `src/AbsoluteShtuka/DefinitionCore.lean` (the same file in both trees, Mathlib only); `DefinitionAnchors/CoreOfSernau.lean` (this package); `src/AbsoluteShtuka/DefinitionCoreOfRelease.lean` (archive tree) | `DefinitionCore.HeightCore` (a global column function `J` and one `Δ 𝔭` per prime, on integer matrices with a profile and a shift per column; each obeys `ColumnRules`: block sums add, identity = sum of shifts, monotone under column operations that respect profiles and lower shifts, subadditive on block triangular matrices, raising all shifts by `c` adds `rank · c`; plus `Δ 𝔭 ≤ J` and convexity of `J` in the shifts); `CoreOfSernau.heightCore` (Sernau's `LocalLogVolumeFamily K` has it, all profiles allowed, primes of `K`); `DefinitionCoreOfRelease.heightCore` (the release's `GaussianFunctionalAxioms` has it, primes of `ℤ`); `HeightCore.loss_nonneg`, `loss_raise`, `loss_one`, `loss_fromBlocks` (consequences proved once from the core) |

Outputs: `check-output.txt` here (`lake build DefinitionAnchors CheckAnchors`, 18,424 jobs) and
`reports/definition-anchors/check-output.txt` at the root
(`lake build AbsoluteShtuka.DefinitionAnchorsCheck`, 9,868 jobs).

## What the common core leaves out

The two trees use different Lean and Mathlib versions, so the core is one Mathlib-only file kept
identical in both (`diff` shows no difference) rather than one compiled module, and no single Lean
theorem mentions both sides. What each side has beyond the core:

* Sernau only: invariance under local permutations and rotations, convexity in the coefficients
  (not just the shifts), homogeneity, the two tail bounds, the order condition `hasOrderGE`, and
  the two-sided product formula `0 ≤ Σ_𝔭 loss ≤ rank · log(rank!)`. The core keeps only
  `0 ≤ loss` at each prime.
* Release only: `move` and `context` (how the value depends on the profiles), `prime` (`Δ ℓ` does
  not see a column scaled by `ℓ` and shifted by 1), `star` (Hadamard's bound, in entropy form),
  `unit`, `scale`, and `pair` (the exact Gaussian value of the two-column test). The allowed-profile
  predicate `Q` is kept as a parameter of the core.
* The core's `mono` (a column operation that keeps the profile and lowers the shift cannot raise
  the value) is the release's field word for word, and is Sernau's `mul_mul_le` with his
  `RespectsLabels`, whose order on profiles is equality.
* The Sernau map reads the integer matrix over `K` for `J` and over the algebraic integers for
  `Δ 𝔭`; his structures also take matrices that do not come from `ℤ`, which the core does not see.

## Gaps closed (Dec 25, second pass)

Memo: `research/lean-anchor-gaps/lean-anchor-gaps-memo.md` in the project files.

| gap | status | file | main statements |
|---|---|---|---|
| P3 (submodular in the shifts) | compiled, for any log volume and from the common core | `DefinitionAnchors/Submodular.lean`; `DefinitionAnchors/CoreSubmodular.lean` = `src/AbsoluteShtuka/DefinitionCoreSubmodular.lean` (same text except the import); `src/AbsoluteShtuka/DefinitionCoreOfRelease.lean` | `vol_add_vol_le`, `vol_shift_submodular`, `ConvexLogVolume.submodular`; `ColumnRules.submodular`, `HeightCore.submodular_global`, `submodular_atPrime`; `DefinitionCoreOfRelease.submodular_global`, `submodular_atPrime` (the release's `J` and `Δ ℓ`) |
| rigidity when `c = 0` | compiled | `DefinitionAnchors/LayerRigidityZero.lean`, `DefinitionAnchors/LayerFamily/` (Sernau's family calculus with the unit field deleted; see its README) | `ModPLayer.norm_one_sq_mul_log_two`, `InformationLayer.info_eq_zero_of_bit`, `norm_info_sq_all`, `norm_info_sq_eq_all` (`‖𝓘(Z)‖² = c · H(Z)` for every layer) |
| merged Laurent lifts | the memo's unconditional claim is false (counterexample: log rank of a flattening, `T = I₂`, `G = 1/2`); equality compiled under subadditivity of `exp (F / G)` | `src/AbsoluteShtuka/LiftInfimumMerged.lean` | `MonomialLift.exists_merged_le`, `sInf_mergedCostSet_eq`, `sInfLog_le_of_mem_mergedCostSet` |
| merged Laurent lifts in the release's range (Dec 25, any number of legs) | compiled: `exp (F / G)` is subadditive **iff** `F.g y ≤ G` (for flats `Vleft y ≤ G`, the release's range), for every `TensorValuation`; the counterexample's `G = 1/2 < g = 1` is the only failure mode. So the Laurent form holds on the whole range | `src/AbsoluteShtuka/LaurentFormRange.lean`, check `LaurentFormRangeCheck.lean`, output `reports/laurent-form-range/check-output.txt` | `gaussSubadditive_of_g_le` (from the release's `TensorValuation.expBound_68`), `g_le_of_gaussSubadditive`, `gaussSubadditive_iff`, `sInf_mergedCostSet_eq_of_g_le`, `Flat.gaussSubadditive_iff_vleft_le`, `Flat.sInf_mergedCostSet_eq_of_vleft_le` |
| pole law vs `ShiftDerivation` | tied: one pole law for σ-derivations, two instances | `src/AbsoluteShtuka/WittPoleLawTie.lean` | `pole_law_of_twisted`, `pole_law_of_twisted_of_cast`, `ShiftDerivation.pole_law`, `ShiftDerivation.pole_law_of_dvd`, `coeff_one_twisted`, `witt_pole_law` |

## What is still not here

* The conjugacy "L-convex in the shifts ⇒ Legendre transform of an M-convex function" (Murota–Shioura)
  is cited, not compiled. The core has convexity for `J` only, not for `Δ 𝔭`.
* The pole law tie is an instance statement: the twists differ (`σ = id` for the shift derivation,
  Frobenius on the head for `x₁`), so neither derivation is the other. `WittTranslationBase` has no
  Leibniz field and carries the law only through `ofWitt`. Witt length 2 only.
* Whether the tensor-power regularisation `isAlgClosedIsLocalRing` closes the gap between merged and
  monomial lifts was not examined.
* The pairing bound ("pairing at most mutual information") is in `pairing/`, by another thread.
* Clause 7 (the relation a + b = c, three legs: one Frobenius block at the own prime, separable away
  from it, the Witt carry, the Gibbs value) is in the top-level `three-legs/` folder.

Build: `lake exe cache get` inside `.lake/packages/mathlib` now works in the project container
(`cache.mathlib.org` was allowed on Dec 25), so no source build of Mathlib is needed.
