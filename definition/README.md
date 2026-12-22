# definition/: the non-constructive Definition, in Lean

A candidate for the withheld "Definition", stated on Luke Sernau's full proof tree
(`lsernau/abc-lean` @ `6b1a33c`, Lean 4.36.0, Mathlib v4.36.0, required by git) and proved to give
the geometry.

**Candidate.** `ShtukaDefinition.SchmidtDatum K` (Schmidt's height model, in log-volume form: a global
log volume `J` over `K`, local log volumes `Δ 𝔭` that see `ord_𝔭`, Hadamard's bound with no error)
together with `SchmidtDatum.GaussianLayer` (one field: the variable a profile names is not zero).

| Lean | statement |
|---|---|
| `SchmidtDatum.localLogVolumeFamilyEquiv` | datum + layer ≃ Sernau's `LocalLogVolumeFamily K` (nothing added or dropped) |
| `nonempty_adelicModel` | datum + layer ⇒ `Nonempty (AdelicModel K)` (Sernau's step 4, with the datum as hypothesis) |
| `exists_gaussianLayer` | the candidate is not vacuous (Sernau's steps 1–3, non-constructive) |
| `pairLogVolume_const` | any convex log volume: `J((1 1); (0,β),(0,r)) = β` for `r ≤ β` |
| `not_gaussianLayer_of_profileBlind` | a datum whose `J` ignores profiles (e.g. Schmidt's classical one) has no layer |
| `Check.lean` `#closure_check` | `Theorems.abc` reaches the 1,897 constants of steps 1–3 only through `LocalLogVolumeFamily.nonempty` |

All headline theorems: `[propext, Classical.choice, Quot.sound]`. Output: `check-output.txt`.

Build: `lake build` (Mathlib from source ≈ 2.5 h on 4 cores; Sernau's 265 files for the adelic model,
600 with abc, ≈ 30 min more). `cache.mathlib.org` and `reservoir.lean-lang.org` are refused in the
project's container, so the first build is from source.
