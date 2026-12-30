# Step 6 → the AdelicModel's height package

*Dec 30 2026, thread "Bridge the torus spine to abc's second half". Lean 4.34.1, Mathlib d13f23b (the pins of this
repo and of gln @9924a353b). Build: `lake build Step6Map` (≈390 release modules; standard axioms, no sorry).*

**What is compiled.** For any `ArakelovDegree d` on an `ArithmeticGaussianGeometry A` (Alpöge's release, the object
step 6 builds), `η := −d.deg` satisfies gln's `SubspaceHeight` laws (`GaussianModel/AbcAndZeta/Model/Adelic/Degree/SubspaceHeight.lean`),
transcribed onto the step-generated subspaces of `A`:

| gln field | here | proof | release theorems in closure |
|---|---|---|---|
| `nonneg` | `HeightPackage.nonneg` | `d.nonpos` | field only |
| `directSum` | `HeightPackage.directSum` | `d.directSum` | field only |
| `infKer_add_le` (Schmidt law) | `schmidt_law`: deg S + Δ^im(p, S) − schmidtSize p S ≤ deg(S ⊓ ker p) | `d.rationalImage` on the graph x ↦ (p x, x), `d.cut`, `d.nonpos`; the composition rule (E2) and left-inverse rule (E1) for image defects; `flat_graph` (ours) | 173 (E1, E2 and closure lemmas) |
| `top_le` | `HeightPackage.top_le` | release `degEqZero_2` (deg ⊤ = 0) | most of the 867 of `ofArakelovDegree` |
| `deg_action` | `HeightPackage.act` (η invariant under the geometry's action; gln asks only for the derived degree under permutations) | `d.act` | field only |

`nonempty_heightPackage : Nonempty (HeightPackage A)` composes this with the release's step 6.A
(`nonempty_arakelovDegree`, 1,340 release theorems, imported).

**What differs from gln's statement, and is not claimed.**
- Base field ℚ (gln: any number field K, places 𝔭 of 𝓞_K).
- Index: gln's `L.index s n p A` is a truncation (finite prime set `s`, depth `n`) of a local lattice index; here
  the full global image defect Σ_ℓ log ℓ·δ_ℓ(p, S), which bounds every such truncation from above, so this law is the
  stronger form. The two local indices are not identified (gln's place module has π^s for real s; the release has
  `rel_ℓ` on realisations).
- Size: gln's `hadamardSize p` (depends on p only); here `schmidtSize p S = rank S·log max|graph p| + row cost +
  |ι ⊔ κ| log 2`, which depends on S through `rank S` only.
- The laws hold on step-generated subspaces (gln: on its definable family 𝒟).
- No map of *models*: the Gaussian side (release: law and `prod`; gln: rotations, `IsVarianceNormalized`) is not
  touched. This joins the editions' height packages only.

**Dec 30 evening: the image-defect rules and the Schmidt law, ours.** `Step6Map/E1E2Own.lean`, `Step6Map/SchmidtOwn.lean`:

| statement | Lean | release theorems beyond the statement's vocabulary (`#audit_beyond`) | release version |
|---|---|---|---|
| a pure local subspace of local rank 0 is 0 | `Own.pure_rank_zero` | 0 | `xEqY_6` |
| the zero subspace realizes to zero | `Own.realize_bot` | 0 | `subEqBot` |
| E1 local: realize(tS) = t·realize(S) if st = 1 | `Own.realize_map_of_leftInverse` | 0 | `grpOverIdentity_3` |
| E1: Δ^im(t, S) = 0 if st = 1 | `Own.globalDefect_eq_zero_of_leftInverse` | 0 | 42 |
| E2, subadditive: Δ(st,S) ≤ Δ(s,tS) + Δ(t,S) | `Own.globalDefect_mul_le` | 0 | exact identity: 57 |
| Schmidt law | `Own.schmidt_law_own` | 0 | old `schmidt_law`: 74 |
| 6.B submodularity with defect | `Own.submodularity_own` (`SubmodOwn.lean`) | 0 | `degBoundInProof`: 382 |

Proof of the core lemma: rank 0 gives rel(Y, πo) = 0 (finite, ≤ rel(o, πo) = |ι|), so Y ≤ πo by strictness; purity
gives Y = πY, so Y ≤ πⁿo for all n (π is monotone on C because, after adding a ball, it is a shift, an order
isomorphism); the field `rel_eq_iSup_rel_sup_scale` then gives rel(Y, 0) = 0. The `rel` calculus (sup, monotone,
antitone, triangle, maps contract) is re-derived from `rel_inf`, `rel_add`, `rel_map`. "Vocabulary" = theorems that
the statement's own constants already reach (67, the same for every statement here: the definition of
`ArithmeticGaussianGeometry` is built with proofs); structure-field projections count as axioms. The strict
`#audit_ours` counts (vocabulary and projections included) are in `own-audit-output.txt`. Standard axioms.

Not redone: the exact E2 identity with its kernel term; 6.A, the nine estimates; `top_le` (deg ⊤ = 0, needs F(0) = 0 from the Gaussian chain law).

Files: `Step6Map/SchmidtLaw.lean`, `Step6Map/Existence.lean`, `Step6Map/Check.lean` (+ `check-output.txt`),
`Step6Map/AuditRun.lean` (+ `audit-output.txt`, the `#audit_ours` lists), `Step6Map/E1E2Own.lean`,
`Step6Map/SchmidtOwn.lean`, `Step6Map/VocabAudit.lean` + `Step6Map/ProjAudit.lean` (+ `own-audit-output.txt`).
