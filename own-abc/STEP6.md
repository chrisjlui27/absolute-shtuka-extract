# Step 6, the geometry and its degree: ledger row (Dec 30 2026)

Added by the thread "Bridge the torus spine to abc's second half". Until now step 6 had no row of its own: it is
consumed inside step 7's imported `criterionBudget_of_geometry` (the "degree bound, 2,678" in step 7's size column).
This file gives it one; nothing in `LEDGER.md` was rewritten, one row was inserted in its imported table.

| piece | what it says | Lean | understood | size (release theorems, `#audit_ours`) |
|---|---|---|---|---|
| 6.A | every geometry carries an Arakelov degree (Zorn, invariant solution of the degree inequalities; "no cycle gains" uses the product inequality on a composite matrix) | `ArithmeticProofFramework.nonempty_arakelovDegree` (imported) | Lemmas 6.4.1, 6.4.2 **paper**; encoding and (span) **sketch**; no cycle gains **sketch** (gap: the product inequality) | 1,340 |
| 6.B | submodularity with defect, constant `4|ι|` (`|ι| log 24` in the proof) | **ours** (Dec 30): `Step6Map.Own.submodularity_own` (repo `step6-map/Step6Map/SubmodOwn.lean`), same statement as the release's `MatrixDegreeCalculus.degBoundInProof` | **paper and Lean**: the shear (a,b) ↦ (a+b, b) on S ⊕ S', `rationalImage` + E1, `cut` (first projection S ⊔ S', flat S ∩ S'), E2 | **0** beyond the statement's vocabulary (release: 879 raw, 382 beyond the vocabulary) |
| 6.5 | the nine estimates at 2000 | `NumberFieldAlgebraMapCondition` (imported) | **no** | not measured |
| E1 | a left-invertible integer matrix has image defect 0 (rests on "the zero subspace realizes to zero" at every prime) | `Step6Map.Own.globalDefect_eq_zero_of_leftInverse`, `Own.realize_bot`, `Own.realize_map_of_leftInverse` (repo `step6-map/Step6Map/E1E2Own.lean`) | **ours** (Dec 30 evening) | **0** beyond the statement's vocabulary (release E1: 42) |
| E2 | composition rule for image defects, subadditive form Δ(st,S) ≤ Δ(s,tS) + Δ(t,S) | `Step6Map.Own.globalDefect_mul_le`, `Own.localDefect_mul_le` | **ours**; the release's exact identity with the kernel term is not redone | **0** beyond the vocabulary (release E2: 57) |
| 6 → gln | a step 6 degree gives gln's `SubspaceHeight` laws (η = −deg; Schmidt law from rationalImage on the graph + cut) | `Step6Map.ofArakelovDegree`, `Step6Map.schmidt_law` (repo `step6-map/`, new) | **paper and Lean** | 173 for the Schmidt law (E1, E2, closure lemmas); 867 for the whole package (`top_le` via `degEqZero_2`) |

**Dec 30 evening: E1 and E2 are ours, and so is the Schmidt law.** `Step6Map.Own.schmidt_law_own` (same statement as
`Step6Map.schmidt_law`) uses only the step-6 axioms `d.rationalImage`, `d.cut`, `d.nonpos`, `d.summable`, the
geometry's axioms (`realize_inf_comap`, `map_realize_le`, `isPure_and_localRank_eq_rank`) and the local lattice
axioms (`strict`, `rel_inf`, `rel_add`, `rel_map`, `shift_add`, `rel_shift_shift`, `pow_le_shift_and_rel_eq`,
`scale_*`, `rel_eq_iSup_rel_sup_scale`, `bot_mem'`, `L_le_C`). Count (`step6-map/own-audit-output.txt`): **0 release
theorems beyond the statement's vocabulary** (`#audit_beyond`; the statement's vocabulary, i.e. the definition of
`ArithmeticGaussianGeometry` and its lattice instances, already reaches 67 non-projection release theorems, the same
67 for every statement here; structure-field projections are counted as axioms, as in the step 7 thread's
`#audit_proof`). Before: 74 beyond the vocabulary. Raw `#audit_ours` (projections and vocabulary included): 100.
Standard axioms.

What is still imported in step 6: 6.A (`nonempty_arakelovDegree`, 1,340), the nine estimates, and `top_le` of the
height package (`degEqZero_2`, deg ⊤ = 0). *Later Dec 30:* 6.B is ours too (row above). So the **laws** of step 6 (E1,
E2, Schmidt, submodularity) are ours; the **existence** of a degree (6.A) and the estimates are not. deg ⊤ = 0 is not
cheap: its lower half needs ⊤ to be a step subspace, i.e. `F(0) = 0`, a consequence of the Gaussian chain law
(release `HasGaussianChainLaw.algebraMapMapRingHom`), so it belongs with the Gaussian side, not with step 6's calculus.
