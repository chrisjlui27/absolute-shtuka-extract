import BiniGroupRing.Basic

/-!
# Each carry costs a bounded factor in the group-ring family

Corollary of `bini_zmod` / `bini_padic`. Write `S(n, w) = #{a ∈ {0,1}^n : |a| ≤ w}`
(`lowCount`). With no carry (`k = 0`) the theorem gives the F₂ slice-rank bound
`N ≤ 3·S(n, ⌊n/3⌋)` for `B̄^{⊗n}`. With `k` carries it gives
`N ≤ 3·2^k·3^⌊(k+2)/3⌋·S(n, ⌊n/3⌋)`, so each power of 2 in the denominator costs at most a
bounded factor (at most 6 for the first carry, `2·3^{1/3} ≈ 2.88` per carry on average).
This is the bounded-cost form of the carry lemma, on the subrank side of `ℤ₂[C₂]^{⊗n}`.
-/

namespace BiniGroupRing

open Finset

/-- Number of `a ∈ {0,1}^n` of weight exactly `j`. -/
def exactCount (n j : ℕ) : ℕ := (univ.filter fun a : Fin n → Bool => wt a = j).card

lemma exactCount_eq_choose (n j : ℕ) : exactCount n j = n.choose j := by
  classical
  have key : (univ.filter fun a : Fin n → Bool => wt a = j).card
      = (powersetCard j (univ : Finset (Fin n))).card := by
    refine Finset.card_nbij' (fun a => univ.filter fun i => a i = true)
      (fun s i => decide (i ∈ s)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [coe_filter, mem_univ, true_and] at ha
      simpa [mem_powersetCard, wt] using ha
    · intro s hs
      simp only [mem_coe, mem_powersetCard] at hs
      have : (univ.filter fun i => decide (i ∈ s) = true) = s := by ext i; simp
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      unfold wt
      rw [this]; exact hs.2
    · intro a _
      funext i
      simp
    · intro s _
      ext i
      simp
  rw [exactCount, key, card_powersetCard, card_univ, Fintype.card_fin]

lemma lowCount_mono (n : ℕ) {m m' : ℕ} (h : m ≤ m') : lowCount n m ≤ lowCount n m' := by
  unfold lowCount
  exact card_le_card fun a ha => by
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact le_trans ha h

lemma lowCount_succ (n w : ℕ) : lowCount n (w + 1) = lowCount n w + exactCount n (w + 1) := by
  classical
  unfold lowCount exactCount
  rw [← card_union_of_disjoint]
  · congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  · rw [disjoint_filter]
    intro a _ h1 h2
    omega

lemma exactCount_le_lowCount (n w : ℕ) : exactCount n w ≤ lowCount n w := by
  unfold exactCount lowCount
  exact card_le_card fun a ha => by
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact le_of_eq ha

/-- One step of weight costs a factor at most 3, as long as `w ≥ (n-2)/3`. -/
lemma lowCount_succ_le (n w : ℕ) (h : n ≤ 3 * w + 2) :
    lowCount n (w + 1) ≤ 3 * lowCount n w := by
  have hc : n.choose (w + 1) ≤ 2 * n.choose w := by
    have e := Nat.choose_succ_right_eq n w
    have : n.choose (w + 1) * (w + 1) ≤ 2 * n.choose w * (w + 1) := by
      rw [e]
      have : n - w ≤ 2 * (w + 1) := by omega
      calc n.choose w * (n - w) ≤ n.choose w * (2 * (w + 1)) := Nat.mul_le_mul_left _ this
        _ = 2 * n.choose w * (w + 1) := by ring
    exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos w)
  rw [lowCount_succ, exactCount_eq_choose]
  have := exactCount_le_lowCount n w
  rw [exactCount_eq_choose] at this
  omega

lemma lowCount_add_le (n w : ℕ) (h : n ≤ 3 * w + 2) (j : ℕ) :
    lowCount n (w + j) ≤ 3 ^ j * lowCount n w := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc lowCount n (w + (j + 1)) = lowCount n (w + j + 1) := by rw [Nat.add_assoc]
      _ ≤ 3 * lowCount n (w + j) := lowCount_succ_le n (w + j) (by omega)
      _ ≤ 3 * (3 ^ j * lowCount n w) := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (j + 1) * lowCount n w := by ring

/-- The weight threshold of `k` carries is at most `⌊(k+2)/3⌋` above the carry-free one. -/
lemma lowCount_carry_le (n k : ℕ) :
    lowCount n ((n + k) / 3) ≤ 3 ^ ((k + 2) / 3) * lowCount n (n / 3) := by
  calc lowCount n ((n + k) / 3) ≤ lowCount n (n / 3 + (k + 2) / 3) :=
        lowCount_mono n (by omega)
    _ ≤ 3 ^ ((k + 2) / 3) * lowCount n (n / 3) := lowCount_add_le n (n / 3) (by omega) _

/-- **Bounded cost per carry (group ring, mod `2^(k+1)`).** If `2^k·⟨N⟩` is a restriction of
`B^{⊗n} ⊗ ⟨2^k⟩` over `ℤ/2^(k+1)`, then `N ≤ 3·2^k·3^⌊(k+2)/3⌋·S(n,⌊n/3⌋)`: the carry-free
bound `3·S(n,⌊n/3⌋)` times at most `2·3^{1/3}` per carry, up to a factor 3. -/
theorem bini_per_carry_zmod (n k N : ℕ)
    (h : Restricts (diag (Fin N) ((2 : ZMod (2 ^ (k + 1))) ^ k))
      (tensorUnit (Bn (ZMod (2 ^ (k + 1))) n) (2 ^ k))) :
    N ≤ 3 * 2 ^ k * 3 ^ ((k + 2) / 3) * lowCount n (n / 3) := by
  have h1 := bini_zmod n k N h
  have h2 := lowCount_carry_le n k
  calc N ≤ 3 * 2 ^ k * lowCount n ((n + k) / 3) := h1
    _ ≤ 3 * 2 ^ k * (3 ^ ((k + 2) / 3) * lowCount n (n / 3)) := Nat.mul_le_mul_left _ h2
    _ = 3 * 2 ^ k * 3 ^ ((k + 2) / 3) * lowCount n (n / 3) := by ring

/-- The same over `ℤ₂`. -/
theorem bini_per_carry_padic (n k N : ℕ)
    (h : Restricts (diag (Fin N) ((2 : ℤ_[2]) ^ k)) (tensorUnit (Bn ℤ_[2] n) (2 ^ k))) :
    N ≤ 3 * 2 ^ k * 3 ^ ((k + 2) / 3) * lowCount n (n / 3) := by
  have h1 := bini_padic n k N h
  have h2 := lowCount_carry_le n k
  calc N ≤ 3 * 2 ^ k * lowCount n ((n + k) / 3) := h1
    _ ≤ 3 * 2 ^ k * (3 ^ ((k + 2) / 3) * lowCount n (n / 3)) := Nat.mul_le_mul_left _ h2
    _ = 3 * 2 ^ k * 3 ^ ((k + 2) / 3) * lowCount n (n / 3) := by ring

/-- **One carry costs at most a factor 6** against the carry-free bound `3·S(n,⌊n/3⌋)`. -/
theorem one_carry_factor_six (n N : ℕ)
    (h : Restricts (diag (Fin N) ((2 : ℤ_[2]) ^ 1)) (tensorUnit (Bn ℤ_[2] n) (2 ^ 1))) :
    N ≤ 6 * (3 * lowCount n (n / 3)) := by
  have := bini_per_carry_padic n 1 N h
  norm_num at this
  omega

end BiniGroupRing
