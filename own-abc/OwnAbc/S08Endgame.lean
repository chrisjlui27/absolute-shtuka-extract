import OwnAbc.S08ParityRank

/-!
# Step 8, endgame: `dualNumber_3` with its one assumed input named

Status: **ours** (Mathlib only; ported from `dualnumber3/`, PR #10, Dec 22).

`dualNumber_3` (`off_lines_criterion` in the reading edition) has two halves.

1. **Compression (assumed here, proved in the release).**  From the two hypotheses
   (cheap crossing `H1`, cheap Cayley routing `H2`) the release builds, by universality of
   layered square networks, a matrix `A` on the `N = 2^n` cell assignments of a layout with
   * `rank A ≤ R · N / 2^Δ`,
   * `|A| ≤ 2^(h + 1 + r)`,
   * `A ≡ ½ I (mod ℤ)` up to `2 r / 2^s`,
   and with the layout's parameters satisfying `64 r 2^n ≤ 2^s` and `R (h + r + n + 9) < 2^Δ`.
   This is everything in `false_of_approximation_and_cells` before its last line
   (`CellwiseApproximationContradiction.lean`), about 40k lines.  We package its *output* as
   the proposition `HalfIdentityCompressed`.

2. **Parity (proved here).**  No such matrix exists: `not_halfIdentityCompressed`.  This is the
   release's `no_low_rank_half_identity_approx`, re-proved from Mathlib, under a gap condition
   weaker by a factor of 2 (`R (h + r + n + 6) < 2 · 2^Δ`).

So, in plain words: `dualNumber_3 = (H1 ∧ H2 → ∃ parameters, HalfIdentityCompressed …) + parity`.
Only the first half is assumed.

We also record that the lemma's hypotheses are satisfiable below full rank
(`fibonacci_half_identity`): integer shifts really do buy rank, so the lemma is not vacuous.
-/

open Matrix

namespace OwnAbc.Step8

/-- The output of the compression half of `dualNumber_3`. -/
def HalfIdentityCompressed (n h r s R Δ : ℕ) : Prop :=
  ∃ A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ,
    (A.rank : ℝ) ≤ R * 2 ^ n / 2 ^ Δ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, ∃ z : ℤ, |A x y - ((if x = y then 1 else 0) / 2 + z)| ≤ 2 * r / 2 ^ s

/-- **Endgame, sharpened.**  With `32 r 2^n ≤ 2^s` and `R (h + r + n + 6) < 2 · 2^Δ` there is no
compressed half-identity. -/
theorem not_halfIdentityCompressed_of_gap {n h r s R Δ : ℕ} (acc : 32 * r * 2 ^ n ≤ 2 ^ s)
    (gap : R * (h + r + n + 6) < 2 * 2 ^ Δ) : ¬ HalfIdentityCompressed n h r s R Δ := by
  rintro ⟨A, hA, ha, hc⟩
  have hcard : Fintype.card (Fin (2 ^ n)) = 2 ^ n := Fintype.card_fin _
  have acc' : (32 * r * 2 ^ n : ℝ) ≤ 2 ^ s := by exact_mod_cast acc
  have hc' : ∀ x y : Fin (2 ^ n), ∃ z : ℤ, |A x y - ((if x = y then 1 else 0) / 2 + z)| ≤
      1 / (16 * Fintype.card (Fin (2 ^ n))) := by
    intro x y
    obtain ⟨z, hz⟩ := hc x y
    refine ⟨z, hz.trans ?_⟩
    rw [hcard, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have h1 := two_mul_card_le_rank_mul_log A ha hc'
  rw [hcard, Nat.log_pow one_lt_two] at h1
  rw [le_div_iff₀ (by positivity)] at hA
  have h2 : A.rank * 2 ^ Δ ≤ R * 2 ^ n := by exact_mod_cast hA
  have h3 : 2 ^ n * (2 * 2 ^ Δ) ≤ 2 ^ n * (R * (h + r + n + 6)) :=
    calc 2 ^ n * (2 * 2 ^ Δ) = (2 * 2 ^ n) * 2 ^ Δ := by ring
      _ ≤ A.rank * (h + 1 + r + n + 5) * 2 ^ Δ := Nat.mul_le_mul_right _ h1
      _ = A.rank * 2 ^ Δ * (h + r + n + 6) := by ring
      _ ≤ R * 2 ^ n * (h + r + n + 6) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ n * (R * (h + r + n + 6)) := by ring
  exact gap.not_ge (Nat.le_of_mul_le_mul_left h3 (by positivity))

/-- **Endgame, release parameters** (`no_low_rank_half_identity_approx`). -/
theorem not_halfIdentityCompressed {n h r s R Δ : ℕ} (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (gap : R * (h + r + n + 9) < 2 ^ Δ) : ¬ HalfIdentityCompressed n h r s R Δ :=
  not_halfIdentityCompressed_of_gap
    (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) acc) (by nlinarith)

/-- **`dualNumber_3` modulo its compression half.**  If the two hypotheses yield a compressed
half-identity with release-admissible parameters, they are contradictory. -/
theorem dualNumber3_of_compression {H1 H2 : Prop}
    (compression : H1 → H2 → ∃ n h r s R Δ : ℕ, 64 * r * 2 ^ n ≤ 2 ^ s ∧
      R * (h + r + n + 9) < 2 ^ Δ ∧ HalfIdentityCompressed n h r s R Δ)
    (h₁ : H1) (h₂ : H2) : False := by
  obtain ⟨n, h, r, s, R, Δ, acc, gap, hA⟩ := compression h₁ h₂
  exact not_halfIdentityCompressed acc gap hA

/-- The hypotheses of the parity lemma hold below full rank: at `N = 2`, the rank-one matrix
`½ (55, 34)ᵀ (1, 34/55)` is within `1/110 ≤ 1/32` of `½ I` modulo `ℤ`, with entries `≤ 2^5`.
(It comes from the Fibonacci matrix `[[55, 34], [34, 21]] ≡ I (mod 2)` and Cassini's identity.) -/
theorem fibonacci_half_identity :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.rank ≤ 1 ∧ (∀ x y, |A x y| ≤ 2 ^ 5) ∧
      ∀ x y, ∃ z : ℤ, |A x y - ((if x = y then 1 else 0) / 2 + z)| ≤ 1 / (16 * Fintype.card (Fin 2)) := by
  refine ⟨Matrix.vecMulVec ![55 / 2, 17] ![1, 34 / 55], Matrix.rank_vecMulVec_le _ _, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;>
      simp [Matrix.vecMulVec_apply] <;> norm_num [abs_of_pos]
  · intro x y
    fin_cases x <;> fin_cases y
    · exact ⟨27, by simp [Matrix.vecMulVec_apply]; norm_num⟩
    · exact ⟨17, by simp [Matrix.vecMulVec_apply]; norm_num⟩
    · exact ⟨17, by simp [Matrix.vecMulVec_apply]⟩
    · exact ⟨10, by simp [Matrix.vecMulVec_apply]; norm_num [abs_of_pos]⟩

end OwnAbc.Step8
