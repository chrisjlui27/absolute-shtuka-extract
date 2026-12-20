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

Build: `lake build` (no Mathlib cache is reachable from our sandbox; Mathlib builds from source).
