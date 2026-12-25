# Clause 8 and clause 5+7 as one axiom (Frobenius = time log ℓ of the digit flow)

Memo: `shared-axiom-memo.md` (copy of project file `research/shared-axiom/shared-axiom-memo.md`).

- `src/SharedAxiom/FrobeniusAffine.lean` (Mathlib only): the maps `u ↦ α u^(ℓ^e) + β` form a monoid
  `Aff₁ ⋊ Frobᴺ` (`toFun_comp`, `frob_comp_aff`, `eq_comp_frobPow`); translations are
  torus ∘ reflection ∘ torus (`translation_eq`); Frobenius fixes 𝔽_ℓ-points (`frobPow_fixes_primeField`,
  specialization A) and permutes Galois sheets (`frobPow_sheet`, specialization B);
  `F [t] = [t^ℓ]` and `V ∘ F = ℓ` on Witt vectors.
- `depcheck/SharedDeps.lean`, `depcheck/SpecPath.lean`: proof-term closure queries, run inside
  `lsernau/abc-lean` @ 6b1a33c after `lake build Theorems.Riemann Theorems.Abc` (`SpecPath` also needs
  `eighth-clause/DepCheck.lean`). Outputs in `reports/`.

Check: `lake exe cache get && lake build && lake env lean Check.lean` (Lean v4.36.0, Mathlib v4.36.0);
output in `check-output.txt`, standard axioms only. (Today's check compiled the file against the
Mathlib v4.36.0 of Sernau's tree, the same Mathlib tag.)
