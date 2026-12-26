# working/: the working Definition as a Lean structure, and abc from it (Dec 25)

## Referee corrections (26 Dec 2026)

Applied from the independent Fable referee report `research/referee-abc-working-definition/referee-report.md`. Nothing that Lean checks was wrong. The text below is unchanged except where marked.

- Framing. abc is already an unconditional theorem of the same tree, so "Definition ⇒ abc" is trivially true as a bare implication. The whole content of this result is a dependency fact: Sernau's abc proof runs from this datum as its only model input, and the proof term does not pass through the existence theorems. It is not evidence that the Definition is the right object, since any theorem of the tree threads the same way. Quote the headline as the dependency fact.
- "c must be quantitative, c ≥ e⁻⁵; c ≠ 0 does not map" is false. PR 73 compiles abc from any c > 0, and the referee confirmed that build.
- "Used" in the clause table means "read by the proof term". No field was tested for necessity. That `Homogeneous` and `ChernoffTail` "must be added" is unverified as necessity: they are fields of Sernau's datum and his proof reads them. "Rigidity on profile 0 does not give homogeneity" is asserted without a counter-model.
- The round trip is a retraction, not an equivalence. Family → working Definition → family is the identity by `rfl`. The other composite forgets the constant c and returns c = e⁻⁵.
- "Over ℚ alone" means the datum is indexed by ℚ. A datum over ℚ already contains, for each prime, a log volume on matrices over the ring of all algebraic integers.
- The module counts for clauses 4 to 7 reproduce. That those modules are the clauses is our identification, not a Lean fact.
- "Clause 8 idle" means no clause-8 (counted-prime) Frobenius in the closure. The closure contains 110 Mathlib Frobenius constants, so never write "no Frobenius".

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
