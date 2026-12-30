# PLAN-v2 short-term items (Dec 30)

Source: constantterm/gln @9924a353b, built slices from the one-time Dec 30 build (no new build).
Neon's claims were treated as unverified data and checked against source.

## 1. Existence vs consumption split (done, Lean)

`Split.lean` cuts the existence roots (`AdelicModel.nonempty`, `ProfileModel.proposition_one`,
`ProfileModel.exists_system`, `ExactProducts.exists_model`; their closure = 94,187 constants) and
walks each target's closure with existence-side constants skipped. Output: `split-out.txt`.

| field | abc (`absLogHeight₁_le_slope_two`) | RH (`NumberField.riemannHypothesis`) | FM (`weightZeroImpliesFiniteImage`) |
|---|---|---|---|
| M, action, filtration, filtration_smul, filtration_ofCoeffs_add | used | used | used |
| filtration_nnreal_smul | — | — | used |
| tail_le | used (1, via `dist_truncate_sq_le`) | — | used |
| dense, norm_sq_eq | used | used | used |
| lattices, degree, deg_action | used | used | used |
| isClosedUnderMatrices, top_mem, η, directSum, infKer_add_le | used | used | used |
| **nonneg** (new) | used (1: `Presentation.neg_le_deg`) | used (1) | used (2) |
| **top_le** (new) | used (3: `deg_top`, `sum_log_le_boxDeg_top`, `FitsIn.deg_sub_le`) | used (3) | used (5) |
| isValuedBy, placeAction, isEquivariant | used | used | used |
| lattice_step_mem_uIcc | — | — | — |
| proposition_one, IsGood | — | — | used |

Reading: the morning "every field is read" survives the cut. Almost every field is read on the
consumption side too, not only to build the model. Exceptions: `tail_le` is existence-only for RH;
`filtration_nnreal_smul` only matters for FM; `lattice_step_mem_uIcc` is not used by any consumer.
The two new fields enter consumption through the `SubspaceHeight.Presentation` degree calculus, at
1–5 sites each. That makes them candidates for a "drop and re-prove" test (L3), not proofs that
they are needed. "Used" still means "occurs in a consumer proof", not "needed".

## 2. World construction seam (source read; map not attempted)

`World` exists via `Laurent.Companion.Universe` (a complete rank-metric von Neumann-regular factor
ring with Sym action), and `nonempty_universe` builds it from `Example.Matrices`. That is the
completion of finite-site matrices with ultrapower germs over `hyperfilter ℕ`, the same
continuous-geometry construction as Sernau's. No declaration maps an AdelicModel to a World or
back. Their dependents meet in 791 modules, all at assembly. "Good model ⇒ World" is still open.
The natural first test: does a good model's lattices satisfy `rank_exact` plus `rk_tens`?

## 3. Packing no-go (done, Lean, standard axioms)

`PackingNoGo.lean` uses gln's `IsPacking` shape (source/target/functional/injective) in the naive
model (Sub = all K-subspaces of a finite-dim W). The packing is the graph of an isomorphism Q^ι ≅ W,
so #ι·dim Q = dim W. Hence `not_isPacking` when dim W < #ι, and `no_finite_world`: no
finite-dimensional W carries packings for every n. This is rank-free and stronger than Neon's rank
argument (rk Q = 1/#ι). `#print axioms`: propext, Classical.choice, Quot.sound; 0 sorry.

## 4. Good models under mixing (evidence; no Lean)

In `ExactProducts/Selection/Main.lean`, `convex_coord_good` proves that the set of `Family.Good`
coordinates is convex (`Family.Good.mix`). But the exact product laws (`IsProduct`) are obtained
only at Rigid lower-extreme points (`exists_rigid`). DimensionsMultiply is quadratic
(dim(S∩T) = dim S · dim T), so a linear mix of two product laws is not a product law in general.
Verdict: "good" is convex; "good + exact products" is an extreme-point property. Not checked: whether
`coord_mix` mixes dimensions linearly. If it does, the quadratic argument applies verbatim.

## 5. Spec audit slice: Matching (partial)

`Challenge.lean:23713`, `Model.Matching ρ ψ` := ∃ b, `HasFrobeniusEigenvalues ψ b` (cofinitely many
v: ψ.fin v unramified, and roots of the charpoly of the degree −1 Frobenius equal b v) ∧
cofinitely `Eigenvalues ι ρ v b` (for every maximal 𝔓 over v and every Frobenius lift g, the roots
of charpoly(ρ g⁻¹), sent through ι, equal b v). This is the standard strong-multiplicity-one
matching of Satake and Frobenius eigenvalues, not vacuous on its face. For r = 1 it is class field
theory. Caveats: ι : Q̄_ℓ ≃+* ℂ is a non-canonical choice; "for every Frobenius lift" is the
strict (non-vacuous) direction. Not yet read: `ShtukaOf`, `IsLFunction`. `galois_to_automorphic`
(line 37661) is `sorry` in Challenge, as expected for a statement file.

## Next
- L3 drop test: delete `top_le` and `nonneg` and re-prove the 3–5 consumer sites (needs a gln build, i.e. Lui's approval).
- Try "good model ⇒ World" on `rank_exact` and `rk_tens`.
- Finish the audit slice: `ShtukaOf` and `IsLFunction`.
