# working/: the working Definition as a Lean structure, and abc from it (Dec 25)

`WorkingDefinition K` (`WorkingDefinition/Basic.lean`) states the clauses of the progress summary
(rev 101) that can be hypotheses on a datum, in their closest Lean reading on Sernau's tree, and maps
the structure onto Sernau's `LocalLogVolumeFamily` / `AdelicModel`. `WorkingDefinition/Abc.lean`
and `threadedq/ShtukaThreadedQ/Working.lean` prove abc from it. Standard axioms, no `sorry`.

| Lean | statement |
|---|---|
| `WorkingDefinition` | clause 1 (log volume rules, value on identity, convexity, places `Δ 𝔭` seeing `ord_𝔭`, Hadamard/product formula) and clause 2 (symmetry invariance, one constant `c > 0` bounding the layer below at variance 12) |
| `Homogeneous`, `ChernoffTail`, `LayerScale` | the three hypotheses the wording does not state: `J (c•p) = c J p`; `E max (X+β,0) ≤ exp (β + Q/2)`; `c ≥ exp (-5)` |
| `abcInequality_of_workingDefinition` | working Definition + the three, over every number field ⇒ the archive's `AbcInequality` |
| `ShtukaThreadedQ.abcInequality_of_workingDefinition_rat` | **the same from one working Definition over `ℚ`** (threaded proof copied with a per-field hypothesis `HasDefinitionAt F`; compiles with `F = ℚ` only) |
| `ofLocalLogVolumeFamily`, `toLocalLogVolumeFamily_ofLocalLogVolumeFamily`, `holds` | every Sernau family is a working Definition with `c = exp (-5)` (round trip `rfl`); not vacuous |
| `submodular` | clause 1's "submodular in the shifts" follows from the three log-volume rules (anchor `vol_add_vol_le`) |
| `clause3_seesNoMore` | clause 3's one-sided law holds in every Gaussian model over `𝔽̄_p`: a theorem, not a hypothesis |
| `CheckWorking.lean` | closure: abc reads all 12 datum fields; contains `inner_info_le`; constants from the modules that build clauses 4–6 inside the proof; no `IsFrobenius` outside Mathlib; no existence theorem |
| `CheckWorkingQ.lean` | the ℚ-only proof's closure has no existence theorem |

Build: `lake build WorkingDefinition ShtukaThreadedQ CheckWorking CheckWorkingQ` (19,478 jobs for the tree;
with `lake exe cache get` in `.lake/packages/mathlib` the whole build took ≈ 25 min on 4 cores).
Output: `check-output.txt`. Memo: project file `research/working-definition-abc/working-definition-abc-memo.md`.
