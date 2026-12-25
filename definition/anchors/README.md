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

Outputs: `check-output.txt` here (`lake build DefinitionAnchors CheckAnchors`, 18,358 jobs) and
`reports/definition-anchors/check-output.txt` at the root
(`lake build AbsoluteShtuka.DefinitionAnchorsCheck`, 9,082 jobs).

## What is not here

* **Rigidity when `c = 0`.** `norm_info_sq` assumes the bit is not zero; the proof rescales to
  Sernau's unit, and there is nothing to rescale when the bit vanishes.
* **P3** (the log volume is submodular in the shifts) is not formalised.
* **Merged Laurent lifts.** `sInfLog_eq_sInf_lift` is over lifts presented as sums of monomials,
  where two monomials may have the same degree. The memo's form, over Laurent polynomials with
  distinct degrees, needs `φ(s + s') ≤ φ(s) + φ(s')` for `φ = exp (F / G)`; the release's field
  `TensorValuation.add` gives `F(s + s') ≤ max (F s) (F s') + F(equality tensor)`, which does not
  imply it for every `G`. The merged infimum is ≥ `sInfLog`; equality is open here, and the memo's
  hand proof of it has this gap.
* **The pole law is for Mathlib's `WittVector`**, not stated through `ShiftDerivation` /
  `WittTranslationBase` of `AbsoluteShtuka.WittDerivative` (those are translation derivatives of the
  additive Witt group; the pole law is multiplicative). Witt length 2 only.
* The pairing bound ("pairing at most mutual information") is in `pairing/`, by another thread.

Build: `lake exe cache get` inside `.lake/packages/mathlib` now works in the project container
(`cache.mathlib.org` was allowed on Dec 25), so no source build of Mathlib is needed.
