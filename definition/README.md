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

| `Bridge.Statement` `abcInequality_of_explicit` | Sernau's explicit abc ⇒ the archive's `AbcInequality` (verbatim copy; `exp (2^2^(12n+89)) ≤ 2^2^2^(12n+90)`, `exp_le_tower`) |
| `Bridge.Statement` `abc_of_abcInequality` | the archive's `AbcInequality` ⇒ Sernau's `ε` form `Statements.abc` |
| `Bridge.abcInequality` | the archive's `AbcInequality`, proved by Sernau's tree |
| `ShtukaThreaded.abcInequality_of_definition` | **the candidate Definition over every number field ⇒ the archive's `AbcInequality`**, Sernau's proof with the Definition as a hypothesis |
| `CheckThreaded.lean` `#threaded_check` | that proof's closure contains neither `AdelicModel.nonempty` nor `LocalLogVolumeFamily.nonempty`; from the existence modules only the 6 declarations of the structure `LocalLogVolumeFamily` |

All headline theorems: `[propext, Classical.choice, Quot.sound]`. Output: `check-output.txt`.

Build: `lake build` (Mathlib from source ≈ 2.5 h on 4 cores; Sernau's 265 files for the adelic model,
600 with abc, ≈ 30 min more). `cache.mathlib.org` and `reservoir.lean-lang.org` are refused in the
project's container, so the first build is from source.

## The bridge to our chain (Dec 24)

Our chain (`src/AbsoluteShtuka/Chain`, Lean 4.34.1) proves the archive's `AbcInequality` from
`Nonempty ArithmeticGaussianGeometry` (34 fields). This package now proves the same statement, copied
verbatim, from the candidate Definition through Sernau's `AdelicModel` (15 fields). The two models
are joined at that statement, not by a map of structures, and no such map exists in either direction
with the fields as they are: `AdelicModel` has no Gaussian law (`chain`, `normal`) and no product rule
(`prod`), which a Rademacher model shows do not follow from its fields
(`src/AbsoluteShtuka/GaussianLaw.lean`), and `ArithmeticGaussianGeometry` has no rotations, which
`GaussianModel.action` needs. The toolchains differ too (4.34.1 vs 4.36.0). Sernau's explicit
constant is the sharper one, so his statement implies the archive's and not conversely; the
archive's statement implies his `ε` form.

**Threading.** In Sernau's tree the abc branch calls the existence theorem once, in
`DigitHeight.exists_heightScales` (`#threading_check` in `Check.lean`: 51 declarations use it, in `Scales` and the nine
modules above it). The library `ShtukaThreaded` (folder `threaded/`) holds copies of those nine
modules, `WittVanishing.Range` to `Theorems.Abc`, changed only by renamed imports, an instance
argument `[ShtukaThreaded.HasDefinition]` on every declaration, and one call replaced by
`exists_heightScales_of_definition` (`ShtukaThreaded/Definition.lean`, Sernau's lemma with the
model from `ShtukaDefinition.nonempty_adelicModel`). Its declarations share names with Sernau's
originals, so it cannot be imported next to `Theorems.Abc`; it is a separate library with its own
check, `CheckThreaded.lean`.

## The working Definition (Dec 25)

`working/` states the Dec 25 clause wording as a structure `WorkingDefinition K` and proves abc from it,
over `ℚ` alone (`threadedq/`), with three named extra hypotheses (homogeneity, Chernoff tail, layer scale
`c ≥ exp (-5)`). Clauses 3–6 are theorems of the model, not hypotheses. See `working/README.md`.

## The Riemann hypothesis from the working Definition (Dec 26)

`threadedrh/` threads the working Definition into Sernau's RH proof (one existence call, in
Castelnuovo–Severi). RH compiles from one working Definition over **ℚ(i)** (abc needed ℚ), and
`rhweak/` shows, in a 5-file fork, that RH needs **any layer constant c > 0 and no thin tails**
(abc fails in that fork). `clausereport/` + `CheckRH.lean` / `CheckRHAbc.lean` give the side-by-side
clause report. See `threadedrh/README.md` and `threadedrh/rh-from-definition-memo.md`.
