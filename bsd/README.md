# bsd: the synthetic square and the two seams of OpenAI's weak-BSD proof

A standalone Lake project (Lean 4.34.1, Mathlib `d13f23b`) holding the part of OpenAI's Lean proof of
rank E(ℚ) = ord_{s=1} L(E, s) (github.com/openai/math, commit `25d68c07`, `lean/OAI`, Apache-2.0)
that defines the synthetic square and the phases, and the two theorems that turn them into BSD.

- `OAI/…`: 2,779 modules copied **unmodified** from the release (list: `reports/extract-modules.json`).
  This is the import closure of the square interface, both seams and the statements: 359k of the
  release's 2.09M lines. The existence constructions (`EllipticRank.production`, the lower stage
  proofs `RADCOM.Join.*`) and modularity (`RankCircuits.LT.Coda`) are **not** here.
- `src/BSDSquare/Seams.lean`: the two seams restated, and `main_of_seams`.
- `src/BSDSquare/Square.lean`: readable aliases (`SyntheticSquare`, `PhaseGroup`, `Phases`, …) with
  the paper picture each implements.
- `src/BSDSquare/Fidelity.lean`: audit of the comparator statement (`E.LSeries`, `finrank`, `meromorphicOrderAt`).
- `reports/closure-map.md`: sizes of every piece of the full proof, and the proof spine.

## Status (Dec 20 2026): compiled

`lake build` succeeds (7,008 jobs including Mathlib) with **no change to any copied file**. The only
setting needed is the release's `radcomOptions` for the `RADCOM` half (see `lakefile.lean`).
`lake env lean src/BSDSquare/Check.lean` (output: `reports/check-output.txt`):

```lean
theorem BSDSquare.upper_of_station [PlaceAPI] (hex : CompletionExistence) (hp : PNT.Effective)
    (setup : EllipticRank.Desk.Arranges) (activate : …) : EllipticRank.Upper   -- rank ≤ order
theorem BSDSquare.lowerShort_of_stages [26 stage theories] : LowerShort        -- order ≤ rank
theorem BSDSquare.main_of_seams (upper) [26 stage theories] : BSD.MainStatement
theorem BSDSquare.Fidelity.weakBSD_iff_forall …   -- the order at 1 is the same for every continuation
theorem BSDSquare.Fidelity.weakBSD_of_main (h : MainStatement) (bridge : Euler product = E.LSeries) …
-- all: axioms [propext, Classical.choice, Quot.sound]
```

Absent from the environment: `EllipticRank.production`, `EllipticRank.arithmetic`, `EllipticRank.upper`,
`RankCircuits.LT.modularity`, `RADCOM.Join.LowerShort`, `RADCOM.main`, `Rat.weakBSD`.

## Statement audit (comparator `BSD.lean`)

1. `E.LSeries` (Mathlib, T. Browning): Dirichlet series of the Euler product over height-one primes
   of 𝓞_K, local polynomial from the **minimal model**: `1 − a_p T + p T²` (good), `1 − T` (split
   multiplicative), `1 + T` (nonsplit), `1` (additive). Standard. The release's internal L-function is the
   same Euler product written over `ℚ_p`/`ℤ_p`; the private `lSeries_eq` identifies the two on
   Re s > 3/2 through the modularity atlas (`weakBSD_of_main` takes this as `bridge`).
2. `meromorphicOrderAt L 1 = (finrank : WithTop ℤ)`: `⊤` (L ≡ 0 near 1) is excluded, and the order does
   **not** depend on which meromorphic continuation is chosen (`weakBSD_iff_forall`, proved here by the
   identity theorem from agreement on Re s > 3/2). So the `∃ L` cannot be gamed.
3. `Module.finrank ℤ E(ℚ)` is 0 when the rank is infinite, and the challenge does not assume
   Mordell–Weil. On its own the challenge is therefore weaker than BSD for a hypothetical curve of
   infinite rank. The release proves the stronger `Module.rank ℤ E(ℚ) = a` (cardinal), which forces
   finite rank (`rank_lt_aleph0_of_main`), so the proof closes this gap.

Build: Lean 4.34.1, `lake build` (no Mathlib cache is reachable from our sandbox; Mathlib builds from
source, about 2.5 h on 4 cores; the extract adds about 1 h).
