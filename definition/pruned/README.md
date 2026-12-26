# pruned/: the Definition pruned to what abc reads (Dec 25–26)

`PrunedDefinition K` = clauses 1 and 2 of `WorkingDefinition` + the three conditions the abc derivation
needs (homogeneity, Chernoff upper tail, layer scale `c ≥ exp (-5)`). Standard axioms, no `sorry`.

| Lean | statement |
|---|---|
| `PrunedDefinition.abc`, `sernauAbc` | one `PrunedDefinition ℚ` gives the archive's `AbcInequality` (and Sernau's ε form) |
| `normalize`, `normalize_height`, `normalize_Δ`, `normalize_layerConstant` | the free constant `c` is not data: replace it by `exp (-5)`, nothing else changes |
| `toFamily`, `ofFamily`, `toFamily_ofFamily`, `ofFamily_toFamily_normalize` | with `c = exp (-5)` the pruned Definition **is** Sernau's `LocalLogVolumeFamily` (both round trips `rfl`) |
| `nonempty` | not vacuous (Sernau's existence theorem; absent from abc's closure) |
| `CheckPruned.lean` | closure of `abc` (98,736 constants): no existence theorem; clause 3 lemmas present; 17 clause-F lemmas present, 8 with datum-free statements (Frobenius pull-back on ℙ¹, Teichmüller ring map) and 9 stated for every `GaussianModel` (rounding, arcs, reflection, Witt action, spectral measure); no counted-prime Frobenius |

Build: `lake build PrunedDefinition CheckPruned` (19,466 jobs, ≈ 20 min on 4 cores with the Mathlib cache).
Output: `check-output.txt`. Memo: project file `research/pruned-definition/pruned-definition-memo.md`.
