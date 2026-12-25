# Group-ring case of the ℓ-adic Bini lemma at ℓ = 2

Machine check of §4 of `research/bini-literature/bini-literature-memo.md` (project files).

**Theorem (`bini_padic`, `bini_int`, `bini_zmod`).** Let `B` be the structure tensor of `ℤ₂[C₂]`.
If `2^k·⟨N⟩ ≤ B^{⊗n} ⊗ ⟨2^k⟩` over `ℤ₂` (or over `ℤ`, or only modulo `2^(k+1)`), then
`N ≤ 3·2^k·#{a ∈ {0,1}^n : |a| ≤ (n+k)/3}`.

Pieces, all in `src/BiniGroupRing/Basic.lean`:

- `card_le_of_sliceDecomp_diag`: over any ring whose elements are totally ordered by
  divisibility, `π·⟨N⟩` with `π ≠ 0` is not a sum of fewer than `N` slices. The proof is an
  echelon-form elimination (`exists_echelon`), with no Smith normal form.
- `Bn_eq`, `Bn_support`: `y^a·y^b = (−2)^{|a∧b|} y^{a∨b}`, and modulo `2^(k+1)` every nonzero
  entry has `|a|`, `|b|` or `n − |c|` at most `(n+k)/3`.
- `SliceDecomp.of_restricts`, `sliceDecomp_of_cover`: slices pass to restrictions; a covered
  support gives slices.
- `B1_restricts_G1`, `G1_restricts_B1`: the basis `1, y = x − 1` and the group basis `1, x`
  give the same tensor over `ℤ` (the case `n = 1`; `Bn` is by definition the Kronecker power).

Build: Lean v4.34.1, Mathlib `d13f23b`. `lake build` (3,099 jobs, about 80 minutes from source
on 4 cores), then `lake env lean src/Check.lean`. Output in `check-output.txt`: standard axioms
only, no `sorry`.

## Per-carry cost (Dec 25, `PerCarry.lean`)

Corollary of `bini_padic`: with `k` carries, `N ≤ 3·2^k·3^⌊(k+2)/3⌋·S(n,⌊n/3⌋)`, where
`3·S(n,⌊n/3⌋)` is the carry-free F₂ bound. Each carry costs a bounded factor (≤ 6 for the first,
≤ 2·3^{1/3} on average): `bini_per_carry_padic`, `bini_per_carry_zmod`, `one_carry_factor_six`.
Memo: `research/bounded-cost-carry/bounded-cost-carry-memo.md` in the project files.
