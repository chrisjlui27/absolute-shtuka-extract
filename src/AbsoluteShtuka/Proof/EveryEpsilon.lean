import P.AbcPolynomialMethod.TowerConstants.AbcInequality

/-!
# abc for every ε > 0

`AbcInequality` is stated for the exponents `1 + 1/(n+1)`. This module passes to every real `ε > 0`, with the
explicit constant

  `K(ε) = tower 3 (12 · ⌈1/ε⌉ + 78)`.

The step is elementary: with `m = ⌈1/ε⌉ ≥ 1` and `n = m − 1` one has `1/(n+1) = 1/m ≤ ε` and
`12n + 90 = 12m + 78`, and the radical is at least `1`, so raising it to the larger exponent `1 + ε` only
increases the right-hand side.

This file is ours; it imports only the release's statement of `AbcInequality`. The unconditional theorem is
`AbsoluteShtuka.Chain.abc_every_eps`.
-/

namespace AbsoluteShtuka.Proof
open AbcStatement

/-- The radical of a natural number is at least `1`. -/
theorem one_le_naturalRadical (m : ℕ) : 1 ≤ naturalRadical m :=
  Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- **abc for every `ε > 0`, from `AbcInequality`**: coprime positive `a + b = c` satisfy
`c ≤ tower 3 (12⌈1/ε⌉ + 78) · rad(abc)^(1 + ε)`. -/
theorem abc_every_eps_of_abc (h : AbcInequality) (ε : ℝ) (hε : 0 < ε) :
    NaturalInequalityAt ε (tower 3 (12 * ⌈1 / ε⌉₊ + 78) : ℕ) := by
  intro a b c ha hb hab habc
  have hm : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (one_div_pos.mpr hε)
  obtain ⟨n, hn⟩ : ∃ n, ⌈1 / ε⌉₊ = n + 1 := ⟨⌈1 / ε⌉₊ - 1, by omega⟩
  have hK : 12 * ⌈1 / ε⌉₊ + 78 = 12 * n + 90 := by omega
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ ((n : ℝ) + 1) := by
      have := Nat.le_ceil (1 / ε)
      rw [hn] at this
      exact_mod_cast this
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ hε] at h1
    linarith [mul_comm ε ((n : ℝ) + 1)]
  have hrad : (1 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) := by
    exact_mod_cast one_le_naturalRadical (a * b * c)
  rw [hK]
  calc (c : ℝ) ≤ (tower 3 (12 * n + 90) : ℕ) * (naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
        h n a b c ha hb hab habc
    _ ≤ (tower 3 (12 * n + 90) : ℕ) * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hrad (by linarith)) (Nat.cast_nonneg _)

/-- The qualitative statement: for every `ε > 0` some constant works. -/
theorem qualitative_of_abc (h : AbcInequality) : QualitativeNaturalAbc :=
  fun ε hε => ⟨_, abc_every_eps_of_abc h ε hε⟩

end AbsoluteShtuka.Proof
