# The relation s + t = 1 generates the Witt action (Definition clauses 5 + 7)

Abstract Lean form of Sernau's `exists_isTeichmullerAction` (`lsernau/abc-lean` @ 6b1a33c,
`src/New/ModP/SpectralMeasure/Orbit/Scalars.lean`).

- `src/WittFromRelation/UniversalProperty.lean`: Sernau's `src/Lib/WittVector/UniversalProperty.lean`,
  copied verbatim (Apache 2.0), two comment lines added.
- `src/WittFromRelation/Basic.lean`: given a multiplicative (toric) family `f : Kˣ →* End_R M`,
  `R = ℤ/p^n`, and the layer condition (p-torsion = multiples of p^(n-1)), the relation
  `f s + f t = 1` on the top layer for `s + t = 1` holds iff `f` extends to a ring map
  `W(K) → End_R M` along the Teichmüller lift (`swapOnTop_iff`). Also `[s] + [t] - 1 ∈ p W(K)`
  (`teichmuller_add_sub_one_mem`).

Check: `lake exe cache get && lake build && lake env lean Check.lean` (Lean v4.36.0, Mathlib v4.36.0);
output in `check-output.txt`, standard axioms only.

Memo: project file `research/witt-from-relation/witt-from-relation-memo.md`.
