# s-unit: effective n-term S-unit equations from the release's many-term abc

`SUnit.effectiveSUnit_of_manyTermAbc : ManyTermAbc.Statement → SUnit.EffectiveSUnitStatement`.

* `src/SUnit/ManyTermAbc.lean`: verbatim copy of the readable edition's `further/statements/ManyTermAbc.lean`
  (only the imports changed). The release proves it as `ExplicitBounds.SubspaceTheorem.manyTermAbc_computable`
  (project 11); the release's Skolem theorem uses it.
* `src/SUnit/Effective.lean`: for a number field K of degree d, a finite set S of finite places, n ≥ 2 and a
  non-degenerate solution of a₁x₁ + ⋯ + aₙxₙ = 1 with every aᵢxᵢ an S-unit,
  h(a₁x₁ : ⋯ : aₙxₙ : −1) ≤ (C(n,2) + 1/(t+1)) · Σ_{v∈S} log N v / d + A(n,d,t)(1 + log |disc K|),
  with the release's computable A. S enters only through Σ log N v.
* `src/SUnit/Check.lean`, `check-output.txt`: axioms are propext, Classical.choice, Quot.sound.

Build: Lean v4.34.1, Mathlib d13f23b (no cache available here: `lake build` compiles 3,421 jobs from source,
about 75 min on 4 cores). Memo: project file `research/effective-s-unit/effective-s-unit-memo.md`.
