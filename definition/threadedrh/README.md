# threadedrh/: the Riemann hypothesis from the working Definition (Dec 25–26)

Sernau's proof of RH (`lsernau/abc-lean` @ `6b1a33c`) calls the existence theorem once:
`AdelicModel.nonempty L` in `New.Zeta.CastelnuovoSeveri`, for a Galois `L ∋ √-1`. The library
`ShtukaThreadedRH` copies the five modules from there to `Theorems.Riemann`, with the hypothesis
`[ShtukaThreadedQ.HasDefinitionAt L]` (the same class as the rational abc proof) in place of that call.

| Lean | statement |
|---|---|
| `ShtukaThreadedRH.riemannHypothesis_of_workingDefinition` | **one working Definition over `ℚ(i)`** + `Homogeneous`, `ChernoffTail`, `LayerScale` ⇒ Mathlib's `RiemannHypothesis` |
| `ShtukaThreadedRH.riemannHypothesis_of_definitionAt_gaussian` | the same from the candidate Definition at `ℚ(i) = CyclotomicField 4 ℚ` |
| `NumberField.riemannHypothesis_of_embedding` (threaded) | Definition over one Galois `L ∋ √-1` ⇒ ERH for every `K ↪ L` |
| `ShtukaThreadedRH.riemannHypothesis`, `generalizedRiemannHypothesis`, `extendedRiemannHypothesis_entire` | Sernau's statements from `HasDefinitionGaloisI` (Definition over every Galois `L ∋ √-1`) |
| `..._of_workingDefinition` variants | the same from working Definitions |

All `[propext, Classical.choice, Quot.sound]`; no existence theorem in the closure.

Clause report (`../clausereport/ClauseReport.lean`, run by `../CheckRH.lean` and `../CheckRHAbc.lean`;
output `check-output.txt`): which datum fields, model fields, and clause 3–8 / Frobenius-axiom
markers each proof term reaches. `#model_fields_report` cuts the closure at the datum ⇒ model step.

Build (in `definition/`): `lake build ShtukaThreadedRH ClauseReport CheckRH CheckRHAbc`
(Sernau's RH tree ≈ 23 min wall on 4 cores with the Mathlib cache; abc side ≈ 10 min more).

See `../rhweak/` for the fork in which RH compiles with any layer constant and no thin tails.
