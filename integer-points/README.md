# integer-points

Can {2,∞} integer linear algebra (Smith forms, determinant parity, the dualNumber_3 parity
lemma) build an explicit *curved* point of the asymptotic spectrum (the planar crossing point)?
Verdict: no. Memo: `research/integer-curved-point/integer-curved-point-memo.md` in the project files.

Standalone over Mathlib (`d13f23b`, Lean 4.34.1); does not import the root extract.

- `IntegerPoints/ScalarCharacter.lean`: the scalar character `χ n = F(n·⟨1⟩)` of any spectral
  point over ℤ is ultrametric (`add_le_max`) and is either `1` off zero (a ℚ-point) or `ε^{v_p}`
  for exactly one prime `p` (`classification`); the residue end `ε = 0` is a character
  (`residue_character`). So Δ_ℤ = Δ_ℚ ⊔ one ε-family per prime: no point sees 2 and ∞ together.
- `IntegerPoints/Holder.lean`: placed per-cut functionals (geometric means of additive cut
  invariants: ranks, ranks mod p, ε-Smith counts) are strictly super-additive on non-proportional
  pairs (`geomMean_strict_superadditive`, `additive_forces_proportional`), so never spectral points.

Build: `lake build` (do not run `lake update`; the Mathlib cache host is blocked here). Axioms:
`check-output.txt` (standard axioms only).
