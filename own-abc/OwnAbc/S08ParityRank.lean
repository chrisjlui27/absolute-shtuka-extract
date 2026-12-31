import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Step 8, parity: the `{p, ∞}` determinant-parity rank lemma

Status: **ours** (Mathlib only; ported from `dualnumber3/`, PR #10, Dec 22).

This file isolates the only arithmetic step of `dualNumber_3`
(reading edition: `SignedSumProduct.off_lines_criterion`).  In the release the step is
`RankLowerBound.card_le_rank_mul_log`, used once by
`LayeredLineFamily.no_low_rank_half_identity_approx`.

We prove it here from Mathlib alone, in a form that is more general than the release:

* any prime `p` and any `q ≥ 1` in place of `2` and `1`;
* any integer target `U` with `p ∤ det U` in place of the identity;
* real matrices (the release works over `ℚ`).

The proof is the product formula for the nonzero integer `det (U + p^q Z)`:
its `p`-adic absolute value is `1` (`det_add_ppow_not_dvd`), so its archimedean absolute
value is `≥ 1`; a row-by-row expansion (`abs_det_add_le`) bounds the archimedean value
above by `rank`-many large rows and the remaining small rows.

We also prove the companion `p`-adic expansion (`ppow_dvd_det_add_ppow_smul`), which is the
shape of OpenAI ATG's "rank under a divisible error" lemma: the low-rank part is integral and
the error is `p`-adically small, so `p^(q (N - rank)) ∣ det`.
-/

open Matrix Finset
open scoped BigOperators

namespace OwnAbc.Step8

section Expansion

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Rows indexed by `S` from `A`, the others from `B`. -/
def mixRows {R : Type*} (S : Finset X) (A B : Matrix X X R) : Matrix X X R :=
  Matrix.of fun x y => if x ∈ S then A x y else B x y

/-- Row multilinearity of the determinant: `det (A + B) = ∑_S det (mixRows S A B)`. -/
theorem det_add_eq_sum_mixRows {R : Type*} [CommRing R] (A B : Matrix X X R) :
    (A + B).det = ∑ S : Finset X, (mixRows S A B).det := by
  have := (Matrix.detRowAlternating (R := R) (n := X)).toMultilinearMap.map_add_univ A B
  simp only [AlternatingMap.coe_multilinearMap] at this
  refine this.trans (Finset.sum_congr rfl fun S _ => congrArg _ ?_)
  ext x y
  simp only [mixRows, Matrix.of_apply, Finset.piecewise]
  split_ifs <;> rfl

/-- A nonzero mixed determinant has at most `rank A` rows from `A`. -/
theorem card_le_rank_of_mixRows_det_ne_zero {K : Type*} [Field K] (A B : Matrix X X K)
    (S : Finset X) (h : (mixRows S A B).det ≠ 0) : S.card ≤ A.rank := by
  have hli := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp ((↑) : S → X)
    Subtype.val_injective
  have hRowEq : ((fun i => mixRows S A B i) ∘ ((↑) : S → X)) = fun x : S => A.row x := by
    funext x; ext y; simp [mixRows, x.2, Matrix.row]
  rw [hRowEq] at hli
  rw [Matrix.rank_eq_finrank_span_row, ← Fintype.card_coe, ← finrank_span_eq_card hli]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

/-- Leibniz bound with a separate bound for each row. -/
theorem abs_det_le_factorial_mul_prod (A : Matrix X X ℝ) (r : X → ℝ)
    (h : ∀ x y, |A x y| ≤ r x) :
    |A.det| ≤ (Fintype.card X).factorial * ∏ x, r x := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ => ∏ x, r x) fun σ _ => ?_).trans_eq ?_)
  · have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hs, one_mul, Finset.abs_prod, ← Equiv.prod_comp σ r]
    gcongr with i
    exact h _ _
  · simp [Fintype.card_perm, nsmul_eq_mul]

/-- **Archimedean place.** If `|A| ≤ a`, `|B| ≤ ε` and `0 < ε ≤ a`, then
`|det (A + B)| ≤ 2^N · N! · ε^N · (a/ε)^(rank A)`, i.e. `2^N N! a^r ε^(N-r)`. -/
theorem abs_det_add_le (A B : Matrix X X ℝ) {a ε : ℝ} (hε : 0 < ε) (hεa : ε ≤ a)
    (hA : ∀ x y, |A x y| ≤ a) (hB : ∀ x y, |B x y| ≤ ε) :
    |(A + B).det| ≤
      2 ^ Fintype.card X * ((Fintype.card X).factorial * (ε ^ Fintype.card X * (a / ε) ^ A.rank)) := by
  have h1 : 1 ≤ a / ε := by rw [le_div_iff₀ hε]; linarith
  have key : ∀ S : Finset X, |(mixRows S A B).det| ≤
      (Fintype.card X).factorial * (ε ^ Fintype.card X * (a / ε) ^ A.rank) := by
    intro S
    by_cases hd : (mixRows S A B).det = 0
    · rw [hd, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hε.le _) (pow_nonneg (by linarith) _))
    refine (abs_det_le_factorial_mul_prod _ (fun x => if x ∈ S then a else ε) fun x y => ?_).trans ?_
    · simp only [mixRows, Matrix.of_apply]
      split_ifs
      exacts [hA x y, hB x y]
    · gcongr
      calc (∏ x, if x ∈ S then a else ε) = ∏ x, ε * (if x ∈ S then a / ε else 1) := by
            refine Finset.prod_congr rfl fun x _ => ?_
            split_ifs
            · field_simp
            · ring
        _ = ε ^ Fintype.card X * (a / ε) ^ S.card := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_mem,
              Finset.univ_inter, Finset.prod_const]
        _ ≤ _ := by
            gcongr
            exact card_le_rank_of_mixRows_det_ne_zero A B S hd
  rw [det_add_eq_sum_mixRows]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun S _ => key S).trans_eq ?_)
  simp [Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]

/-- Scaling the rows outside `S` by `c`. -/
theorem mixRows_smul_eq_diagonal_mul {R : Type*} [CommRing R] (S : Finset X) (A B : Matrix X X R)
    (c : R) :
    mixRows S A (c • B) = Matrix.diagonal (fun x => if x ∈ S then 1 else c) * mixRows S A B := by
  ext x y
  simp only [mixRows, Matrix.of_apply, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **`p`-adic place.** If `Y, W` are integral then `(p^q)^(N - rank_ℚ Y) ∣ det (Y + p^q W)`.
This is the shape of ATG's divisible-error rank lemma. -/
theorem ppow_dvd_det_add_ppow_smul (Y W : Matrix X X ℤ) (c : ℤ) :
    c ^ (Fintype.card X - (Y.map (Int.cast : ℤ → ℚ)).rank) ∣ (Y + c • W).det := by
  rw [det_add_eq_sum_mixRows]
  refine Finset.dvd_sum fun S _ => ?_
  by_cases hd : (mixRows S Y (c • W)).det = 0
  · rw [hd]; exact dvd_zero _
  have hS : S.card ≤ (Y.map (Int.cast : ℤ → ℚ)).rank := by
    refine card_le_rank_of_mixRows_det_ne_zero _ ((c • W).map (Int.cast : ℤ → ℚ)) S ?_
    have hmap : (mixRows S (Y.map (Int.cast : ℤ → ℚ)) ((c • W).map (Int.cast : ℤ → ℚ))) =
        (Int.castRingHom ℚ).mapMatrix (mixRows S Y (c • W)) := by
      ext x y; simp only [mixRows, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
      split_ifs <;> simp
    rw [hmap, ← RingHom.map_det]
    exact fun h0 => hd (by simpa using h0)
  rw [mixRows_smul_eq_diagonal_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ite,
    Finset.prod_const_one, one_mul, Finset.prod_const]
  have hcard : (Finset.univ.filter fun x => x ∉ S).card = Fintype.card X - S.card := by
    rw [Finset.filter_not, Finset.card_sdiff, Finset.card_univ]
    · simp
  rw [hcard]
  exact Dvd.dvd.mul_right (pow_dvd_pow c (by omega)) _

end Expansion

section Unit

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `det (U + p^q Z) ≡ det U (mod p)`; so `p ∤ det U` gives `p ∤ det (U + p^q Z)`. -/
theorem det_add_ppow_not_dvd (p : ℕ) {q : ℕ} (hq : 1 ≤ q) (U Z : Matrix X X ℤ)
    (hU : ¬ (p : ℤ) ∣ U.det) : ¬ (p : ℤ) ∣ (U + ((p : ℤ) ^ q) • Z).det := by
  intro h
  apply hU
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  have hmap : (Int.castRingHom (ZMod p)).mapMatrix (U + ((p : ℤ) ^ q) • Z) =
      (Int.castRingHom (ZMod p)).mapMatrix U := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul, map_pow, eq_intCast, Int.cast_natCast, ZMod.natCast_self]
    rw [zero_pow (by omega), zero_mul, add_zero]
  have e1 : ((U + ((p : ℤ) ^ q) • Z).det : ZMod p) =
      (Int.castRingHom (ZMod p)) (U + ((p : ℤ) ^ q) • Z).det := rfl
  have e2 : (U.det : ZMod p) = (Int.castRingHom (ZMod p)) U.det := rfl
  rw [e1, RingHom.map_det, hmap, ← RingHom.map_det] at h
  exact h

/-- The product formula step: `1 ≤ |det (U + p^q Z)|`. -/
theorem one_le_abs_det_add_ppow (p : ℕ) {q : ℕ} (hq : 1 ≤ q) (U Z : Matrix X X ℤ)
    (hU : ¬ (p : ℤ) ∣ U.det) : 1 ≤ |(U + ((p : ℤ) ^ q) • Z).det| := by
  refine Int.one_le_abs fun h0 => det_add_ppow_not_dvd p hq U Z hU ?_
  rw [h0]; exact dvd_zero _

end Unit

section Main

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **General parity rank lemma.**  Let `p ≥ 2`, `q ≥ 1`, and let `U` be an integer matrix with
`p ∤ det U`.  If a real matrix `A` satisfies `A = p^(-q) U + Z + E` with `Z` integral,
`|A| ≤ a`, `|E| ≤ ε` and `0 < ε ≤ a`, then
`1 ≤ 2^N · N! · (p^q ε)^N · (a/ε)^(rank A)`. -/
theorem one_le_of_near_ppow_inv (p : ℕ) (hp : 2 ≤ p) {q : ℕ} (hq : 1 ≤ q)
    (U Z : Matrix X X ℤ) (hU : ¬ (p : ℤ) ∣ U.det) (A E : Matrix X X ℝ) {a ε : ℝ}
    (hε : 0 < ε) (hεa : ε ≤ a)
    (hdecomp : A = ((p : ℝ) ^ q)⁻¹ • U.map (Int.cast : ℤ → ℝ) + Z.map (Int.cast : ℤ → ℝ) + E)
    (hA : ∀ x y, |A x y| ≤ a) (hE : ∀ x y, |E x y| ≤ ε) :
    (1 : ℝ) ≤ 2 ^ Fintype.card X *
      ((Fintype.card X).factorial * (((p : ℝ) ^ q * ε) ^ Fintype.card X * (a / ε) ^ A.rank)) := by
  set c : ℝ := (p : ℝ) ^ q with hc
  have hc0 : 0 < c := by positivity
  -- the integer matrix M = U + p^q Z and its real image c • A - c • E
  have hM : ((U + ((p : ℤ) ^ q) • Z).map (Int.cast : ℤ → ℝ)) = c • A + (-(c • E)) := by
    rw [hdecomp]
    ext x y
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
      Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hc]
    field_simp
    ring
  have hdet : (((U + ((p : ℤ) ^ q) • Z).det : ℤ) : ℝ) = (c • A + (-(c • E))).det := by
    rw [← hM]
    exact RingHom.map_det (Int.castRingHom ℝ) _
  have hlow : (1 : ℝ) ≤ |(c • A + (-(c • E))).det| := by
    rw [← hdet]
    exact_mod_cast one_le_abs_det_add_ppow p hq U Z hU
  have hrank : (c • A).rank = A.rank :=
    Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc0.ne')
  have hup := abs_det_add_le (c • A) (-(c • E)) (a := c * a) (ε := c * ε) (by positivity)
    (by gcongr) (fun x y => by
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc0]
      exact mul_le_mul_of_nonneg_left (hA x y) hc0.le)
    (fun x y => by
      simp only [Matrix.neg_apply, abs_neg, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc0]
      exact mul_le_mul_of_nonneg_left (hE x y) hc0.le)
  rw [hrank, mul_div_mul_left _ _ hc0.ne'] at hup
  exact hlow.trans hup

/-- Release form (`four_pow_le_two_pow_double`), recovered as the case `p = 2`, `q = 1`, `U = 1`,
`ε = 1/(16N)`: `4^N ≤ (2^h · 16 N)^(rank A)`. -/
theorem four_pow_le_of_near_half_identity (A : Matrix X X ℝ) {h : ℕ} (hN : 0 < Fintype.card X)
    (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, ∃ z : ℤ, |A x y - ((if x = y then 1 else 0) / 2 + z)| ≤
      1 / (16 * Fintype.card X)) :
    (4 : ℝ) ^ Fintype.card X ≤ (2 ^ h * (16 * Fintype.card X)) ^ A.rank := by
  set N := Fintype.card X with hNdef
  choose z hz using hc
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set ε : ℝ := 1 / (16 * N) with hεdef
  have hε : 0 < ε := by positivity
  have hεa : ε ≤ 2 ^ h :=
    calc ε ≤ 1 := by rw [hεdef, div_le_one (by positivity)]; linarith
      _ ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have key := one_le_of_near_ppow_inv 2 le_rfl le_rfl 1 (Matrix.of z) (by simp) A
    (A - (((2 : ℕ) : ℝ) ^ 1)⁻¹ • (1 : Matrix X X ℤ).map (Int.cast : ℤ → ℝ) -
      (Matrix.of z).map (Int.cast : ℤ → ℝ)) hε hεa (by abel) hA (fun x y => by
        have := hz x y
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul] at this ⊢
        convert this using 2
        split_ifs <;> push_cast <;> ring)
  -- key : 1 ≤ 2^N N! (2ε)^N (2^h/ε)^r
  have hfac : ((N.factorial : ℕ) : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow _
  have h2ε : ((2 : ℕ) : ℝ) ^ 1 * ε = 1 / (8 * N) := by rw [hεdef]; push_cast; field_simp; norm_num
  have hdiv : (2 : ℝ) ^ h / ε = 2 ^ h * (16 * N) := by rw [hεdef]; field_simp
  rw [h2ε, hdiv] at key
  have : (1 : ℝ) ≤ 2 ^ N * ((N : ℝ) ^ N * ((1 / (8 * N)) ^ N * (2 ^ h * (16 * N)) ^ A.rank)) :=
    key.trans (by gcongr)
  have e : (2 : ℝ) ^ N * ((N : ℝ) ^ N * ((1 / (8 * N)) ^ N * (2 ^ h * (16 * N)) ^ A.rank)) =
      (2 ^ h * (16 * N)) ^ A.rank / 4 ^ N := by
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff (by positivity)]
    have : (2 : ℝ) ^ N * (N : ℝ) ^ N * (1 / (8 * N)) ^ N * 4 ^ N = 1 := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      rw [show (2 : ℝ) * N * (1 / (8 * N)) * 4 = 1 by field_simp; norm_num, one_pow]
    calc _ = (2 ^ N * (N : ℝ) ^ N * (1 / (8 * N)) ^ N * 4 ^ N) * (2 ^ h * (16 * N)) ^ A.rank := by
          ring
      _ = _ := by rw [this, one_mul]
  rw [e, le_div_iff₀ (by positivity), one_mul] at this
  exact this

/-- Release form `card_le_rank_mul_log`, improved by a factor 2 on the left:
`2 N ≤ rank A · (h + log₂ N + 5)`. -/
theorem two_mul_card_le_rank_mul_log (A : Matrix X X ℝ) {h : ℕ} (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, ∃ z : ℤ, |A x y - ((if x = y then 1 else 0) / 2 + z)| ≤
      1 / (16 * Fintype.card X)) :
    2 * Fintype.card X ≤ A.rank * (h + Nat.log 2 (Fintype.card X) + 5) := by
  rcases Nat.eq_zero_or_pos (Fintype.card X) with hN | hN
  · rw [hN]; exact Nat.zero_le _
  have h4 := four_pow_le_of_near_half_identity A hN hA hc
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Fintype.card X)
  have key : (4 : ℕ) ^ Fintype.card X ≤ (2 ^ (h + Nat.log 2 (Fintype.card X) + 5)) ^ A.rank := by
    have : ((4 : ℕ) ^ Fintype.card X : ℝ) ≤
        ((2 ^ (h + Nat.log 2 (Fintype.card X) + 5) : ℕ) : ℝ) ^ A.rank := by
      push_cast
      refine h4.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (Fintype.card X : ℝ) ≤ 2 ^ (Nat.log 2 (Fintype.card X) + 1) := by
        exact_mod_cast hlt.le
      calc (2 : ℝ) ^ h * (16 * Fintype.card X) ≤ 2 ^ h * (16 * 2 ^ (Nat.log 2 (Fintype.card X) + 1)) := by
            gcongr
        _ = 2 ^ (h + Nat.log 2 (Fintype.card X) + 5) := by ring
    exact_mod_cast this
  rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at key
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp key
  linarith

/-- The release's exact statement `card_le_rank_mul_log` (over `ℝ`), as a corollary. -/
theorem card_le_rank_mul_log (A : Matrix X X ℝ) {h : ℕ} (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, ∃ z : ℤ, |A x y - ((if x = y then 1 else 0) / 2 + z)| ≤
      1 / (16 * Fintype.card X)) :
    Fintype.card X ≤ A.rank * (h + Nat.log 2 (Fintype.card X) + 8) := by
  have := two_mul_card_le_rank_mul_log A hA hc
  nlinarith [Nat.zero_le (A.rank * (h + Nat.log 2 (Fintype.card X) + 5))]

/-- **`p`-adic place, ATG shape.**  If `Y` is integral of rational rank `R`, `W` is integral, and
`det (Y + p^q W) ≠ 0`, then `(p^q)^(N - R) ≤ |det (Y + p^q W)|`. -/
theorem ppow_le_abs_det (Y W : Matrix X X ℤ) (c : ℤ) (h : (Y + c • W).det ≠ 0) :
    |c ^ (Fintype.card X - (Y.map (Int.cast : ℤ → ℚ)).rank)| ≤ |(Y + c • W).det| := by
  obtain ⟨k, hk⟩ := ppow_dvd_det_add_ppow_smul Y W c
  rw [hk, abs_mul]
  have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact h hk
  exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hk0)

end Main

end OwnAbc.Step8
