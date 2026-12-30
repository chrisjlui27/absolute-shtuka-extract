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

Files: `Step6Map/SchmidtLaw.lean`, `Step6Map/Existence.lean`, `Step6Map/Check.lean` (+ `check-output.txt`),
`Step6Map/AuditRun.lean` (+ `audit-output.txt`, the `#audit_ours` lists).
