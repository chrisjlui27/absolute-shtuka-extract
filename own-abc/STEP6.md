# Step 6, the geometry and its degree: ledger row (Dec 30 2026)

Added by the thread "Bridge the torus spine to abc's second half". Until now step 6 had no row of its own: it is
consumed inside step 7's imported `criterionBudget_of_geometry` (the "degree bound, 2,678" in step 7's size column).
This file gives it one; nothing in `LEDGER.md` was rewritten, one row was inserted in its imported table.

| piece | what it says | Lean | understood | size (release theorems, `#audit_ours`) |
|---|---|---|---|---|
| 6.A | every geometry carries an Arakelov degree (Zorn, invariant solution of the degree inequalities; "no cycle gains" uses the product inequality on a composite matrix) | `ArithmeticProofFramework.nonempty_arakelovDegree` (imported) | Lemmas 6.4.1, 6.4.2 **paper**; encoding and (span) **sketch**; no cycle gains **sketch** (gap: the product inequality) | 1,340 |
| 6.B | submodularity with defect, constant `4|ι|` (`|ι| log 24` in the proof) | `MatrixDegreeCalculus.degBoundInProof` (imported) | **paper** (human-proof-6-11 part 1, from D2, D4, D5, E1, E2) | 879 |
| 6.5 | the nine estimates at 2000 | `NumberFieldAlgebraMapCondition` (imported) | **no** | not measured |
| 6 → gln | a step 6 degree gives gln's `SubspaceHeight` laws (η = −deg; Schmidt law from rationalImage on the graph + cut) | `Step6Map.ofArakelovDegree`, `Step6Map.schmidt_law` (repo `step6-map/`, new) | **paper and Lean** | 173 for the Schmidt law (E1, E2, closure lemmas); 867 for the whole package (`top_le` via `degEqZero_2`) |

Not "ours" under the strict standard (the Schmidt law still reaches E1/E2 and closure lemmas of the release). The
cheapest route to an "ours" step 6.B is the same file pattern: `flat_graph` is already ours; E1 and E2 are the next
targets (the human proof marks them [W]).
