import OwnAbc.S09Assemble

/-!
# Step 9, part 5: from an approximation of `2^(−hi)·E_n` to the release's dyadic format

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §4.

Multiply `|2^(−hi) E − Σ_k s_k/2^(h_k) − Z| ≤ 2^(−(hi+acc+1))` by `2^hi`. A term with `h_k = 0` is `2^hi` times an
integer and moves into `Z`; a term with `h_k > hi + lo` is smaller than `4^n/2^(lo+1)` and moves into the error; the
rest have exponent `hi − h_k ∈ [−lo, hi)`. With at most `2^n` terms, `lo ≥ acc + 3n + 1` and `z ≥ 3n + 2` the error
and the integer part fit. Unused slots are filled with the zero network.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound

/-- The zero network. -/
def Square.zero (n p : ℕ) : Square n p := ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩

theorem Square.zero_value (n p : ℕ) : (Square.zero n p).value = 0 := funext fun x => by simp [Square.value, Square.zero]

theorem signType_zero (n : ℕ) :
    SignTypeCondition (weierstrassCurveSubmodule := fun _ => Fin (2 ^ n)) resultantIffRoots ![0, 0, n - 0, n - 0]
      (0 : (Fin 4 → Fin (2 ^ n)) → ℤ) := by
  have := (Square.zero n 0).signType
  rwa [Square.zero_value] at this

/-- The release's dyadic format with square networks. -/
abbrev House (n J lo hi acc z : ℕ) : Prop :=
  MvPolynomialHouseExpHouseData (oppositePairIndicator n)
    (fun t => ∃ p ≤ n, SignTypeCondition (weierstrassCurveSubmodule := fun _ => Fin (2 ^ n)) resultantIffRoots
      ![p, p, n - p, n - p] t) J lo hi acc z

theorem house_of_cycle {n J lo hi acc z : ℕ} {K : Type} [Fintype K] [DecidableEq K] (hK : Fintype.card K ≤ J)
    (hJ : J ≤ 2 ^ n) (hhi : 0 < hi) (hlo : acc + 3 * n + 1 ≤ lo) (hz : 3 * n + 2 ≤ z)
    (h : CycleApprox n K (1 / 2 ^ hi) (1 / 2 ^ (hi + acc + 1))) : House n J lo hi acc z := by
  obtain ⟨s, hk, Z, hs, hb, hZ⟩ := h
  classical
  -- which terms are kept
  let keep : K → Prop := fun k => 0 < hk k ∧ hk k ≤ hi + lo
  let emb : K ↪ Fin J := (Fintype.equivFin K).toEmbedding.trans (Fin.castLEEmb hK)
  let pre : Fin J → Option K := fun j => if h : ∃ k, emb k = j then some (Classical.choose h) else none
  have pre_emb : ∀ k, pre (emb k) = some k := fun k => by
    have h : ∃ k', emb k' = emb k := ⟨k, rfl⟩
    simp only [pre, dif_pos h]
    exact congrArg some (emb.injective (Classical.choose_spec h))
  have pre_none : ∀ j, (∀ k, emb k ≠ j) → pre j = none := fun j hj => by
    show (if h : ∃ k, emb k = j then some (Classical.choose h) else none) = none
    rw [dif_neg]
    rintro ⟨k, hk'⟩
    exact hj k hk'
  let t : Fin J → (Fin 4 → Fin (2 ^ n)) → ℤ := fun j =>
    match pre j with
    | some k => if keep k then s k else 0
    | none => 0
  let he : Fin J → ℤ := fun j =>
    match pre j with
    | some k => if keep k then (hi : ℤ) - hk k else 0
    | none => 0
  -- the moved parts
  let Z' : (Fin 4 → Fin (2 ^ n)) → ℤ := fun x => Z x + ∑ k ∈ univ.filter (fun k => hk k = 0), s k x
  let E' : (Fin 4 → Fin (2 ^ n)) → ℤ := fun x =>
    2 ^ lo * oppositePairIndicator n x - ∑ k ∈ univ.filter keep, 2 ^ (lo + hi - hk k) * s k x - 2 ^ (lo + hi) * Z' x
  -- sums over slots are sums over kept terms
  have hsum : ∀ (f : Fin J → ℚ) (g : K → ℚ), (∀ j, (∀ k, emb k ≠ j) → f j = 0) → (∀ k, f (emb k) = g k) →
      ∑ j, f j = ∑ k, g k := by
    intro f g h0 h1
    rw [← Finset.sum_subset (Finset.subset_univ (univ.map emb)) (fun j _ hj => h0 j fun k hk' => hj
      (Finset.mem_map.2 ⟨k, mem_univ _, hk'⟩)), Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ => h1 k
  have hzp : ∀ k, keep k → ((2 : ℚ) ^ (((hi : ℤ) - hk k : ℤ))) = 2 ^ (lo + hi - hk k) / 2 ^ lo := by
    intro k hkk
    rw [eq_div_iff (by positivity), ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    have := hkk.2
    push_cast [Nat.cast_sub (by omega : hk k ≤ lo + hi)]
    ring
  have hE' : ∀ x, ((E' x : ℤ) : ℚ) / 2 ^ lo = (oppositePairIndicator n x : ℚ) -
      ∑ k ∈ univ.filter keep, (2 : ℚ) ^ (lo + hi - hk k) / 2 ^ lo * s k x - 2 ^ hi * Z' x := by
    intro x
    simp only [E']
    push_cast
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    field_simp
    ring
  -- the three kinds of terms
  have split3 : ∀ (f : K → ℝ), ∑ k, f k = ∑ k ∈ univ.filter (fun k => hk k = 0), f k +
      ∑ k ∈ univ.filter keep, f k + ∑ k ∈ univ.filter (fun k => hi + lo < hk k), f k := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun k => hk k = 0)]
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun k => ¬ hk k = 0) keep]
    rw [Finset.filter_filter, Finset.filter_filter, add_assoc]
    congr 2
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [mem_filter, mem_univ, true_and, keep]; omega
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [mem_filter, mem_univ, true_and, keep]; omega
  have hsb : ∀ k x, |(s k x : ℝ)| ≤ 4 ^ n := fun k x => by exact_mod_cast hb k x
  have hcard : (Fintype.card K : ℝ) ≤ 2 ^ n := by exact_mod_cast hK.trans hJ
  have h2pos : ∀ m : ℕ, (0 : ℝ) < 2 ^ m := fun m => by positivity
  -- the Z part
  have hZ' : ∀ x, |Z' x| ≤ 2 ^ z := by
    intro x
    have h0 := hZ x
    have hE01 : |(oppositePairIndicator n x : ℝ)| ≤ 1 := by
      unfold oppositePairIndicator; split_ifs <;> simp
    have hS : |∑ k, (s k x : ℝ) / 2 ^ (hk k)| ≤ Fintype.card K * 4 ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _k : K, (4 : ℝ) ^ n := Finset.sum_le_sum fun k _ => by
            rw [abs_div, abs_of_pos (h2pos _)]
            exact (div_le_self (abs_nonneg _) (one_le_pow₀ one_le_two)).trans (hsb k x)
        _ = _ := by simp
    have hth : |(1 / 2 ^ hi : ℝ) * oppositePairIndicator n x| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) hE01).trans (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))
    have hacc : (1 / 2 ^ (hi + acc + 1) : ℝ) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
    have hZx : |(Z x : ℝ)| ≤ 2 + Fintype.card K * 4 ^ n := by
      set A := (1 / 2 ^ hi : ℝ) * oppositePairIndicator n x
      set B := ∑ k, (s k x : ℝ) / 2 ^ (hk k)
      have h1 := abs_sub (A - B) (A - B - Z x)
      rw [show (A - B) - (A - B - Z x) = Z x by ring] at h1
      have h2 : |A - B| ≤ |A| + |B| := abs_sub _ _
      linarith
    have hS0 : |∑ k ∈ univ.filter (fun k => hk k = 0), (s k x : ℝ)| ≤ Fintype.card K * 4 ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _k ∈ univ.filter (fun k => hk k = 0), (4 : ℝ) ^ n := Finset.sum_le_sum fun k _ => hsb k x
        _ ≤ ∑ _k : K, (4 : ℝ) ^ n := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
        _ = _ := by simp
    have h48 : (Fintype.card K : ℝ) * 4 ^ n ≤ 2 ^ (3 * n) := by
      calc _ ≤ (2 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = _ := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
    have hz' : (2 : ℝ) + 2 * 2 ^ (3 * n) ≤ 2 ^ z := by
      calc _ ≤ (2 : ℝ) ^ (3 * n + 2) := by
            rw [pow_add]; have : (1 : ℝ) ≤ 2 ^ (3 * n) := one_le_pow₀ one_le_two; nlinarith
        _ ≤ _ := pow_le_pow_right₀ one_le_two hz
    have : |(Z' x : ℝ)| ≤ 2 ^ z := by
      simp only [Z']
      push_cast
      refine (abs_add_le _ _).trans ?_
      linarith
    exact_mod_cast this
  -- the error part
  have herr : ∀ x, |((E' x : ℤ) : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc := by
    intro x
    have key : (((E' x : ℤ) : ℚ) / 2 ^ lo : ℚ) = ((2 : ℝ) ^ hi * ((1 / 2 ^ hi : ℝ) * oppositePairIndicator n x -
        ∑ k, (s k x : ℝ) / 2 ^ (hk k) - Z x) +
        ∑ k ∈ univ.filter (fun k => hi + lo < hk k), (2 : ℝ) ^ hi * ((s k x : ℝ) / 2 ^ (hk k)) : ℝ) := by
      rw [hE' x]
      push_cast
      rw [split3 (fun k => (s k x : ℝ) / 2 ^ (hk k))]
      simp only [Z']
      push_cast
      have e1 : ∑ k ∈ univ.filter keep, (2 : ℝ) ^ (lo + hi - hk k) / 2 ^ lo * s k x =
          2 ^ hi * ∑ k ∈ univ.filter keep, (s k x : ℝ) / 2 ^ (hk k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk' => ?_
        have hkk := (Finset.mem_filter.1 hk').2
        have := hkk.2
        have hp : (2 : ℝ) ^ (lo + hi - hk k) * 2 ^ (hk k) = 2 ^ hi * 2 ^ lo := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hp' : (2 : ℝ) ^ (lo + hi - hk k) = 2 ^ hi * 2 ^ lo / 2 ^ (hk k) := by
          rw [eq_div_iff (h2pos _).ne', hp]
        rw [hp']
        field_simp
      have e0 : ∑ k ∈ univ.filter (fun k => hk k = 0), (s k x : ℝ) =
          ∑ k ∈ univ.filter (fun k => hk k = 0), (s k x : ℝ) / 2 ^ (hk k) := by
        refine Finset.sum_congr rfl fun k hk' => ?_
        rw [(Finset.mem_filter.1 hk').2]; simp
      rw [e1, e0, ← Finset.mul_sum]
      have hinv : (2 : ℝ) ^ hi * (1 / 2 ^ hi) = 1 := by field_simp
      linear_combination (-(oppositePairIndicator n x : ℝ)) * hinv
    have hR : |(2 : ℝ) ^ hi * ((1 / 2 ^ hi : ℝ) * oppositePairIndicator n x - ∑ k, (s k x : ℝ) / 2 ^ (hk k) - Z x) +
        ∑ k ∈ univ.filter (fun k => hi + lo < hk k), (2 : ℝ) ^ hi * ((s k x : ℝ) / 2 ^ (hk k))| ≤ 1 / 2 ^ acc := by
      refine (abs_add_le _ _).trans ?_
      have hA : |(2 : ℝ) ^ hi * ((1 / 2 ^ hi : ℝ) * oppositePairIndicator n x - ∑ k, (s k x : ℝ) / 2 ^ (hk k) - Z x)|
          ≤ 1 / 2 ^ (acc + 1) := by
        rw [abs_mul, abs_of_pos (h2pos _)]
        calc _ ≤ (2 : ℝ) ^ hi * (1 / 2 ^ (hi + acc + 1)) := by gcongr; exact hZ x
          _ = _ := by rw [show hi + acc + 1 = hi + (acc + 1) by ring, pow_add]; field_simp
      have hB : |∑ k ∈ univ.filter (fun k => hi + lo < hk k), (2 : ℝ) ^ hi * ((s k x : ℝ) / 2 ^ (hk k))| ≤
          1 / 2 ^ (acc + 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _k ∈ univ.filter (fun k => hi + lo < hk k), (4 : ℝ) ^ n / 2 ^ (lo + 1) :=
              Finset.sum_le_sum fun k hk' => by
                have hlt := (Finset.mem_filter.1 hk').2
                rw [abs_mul, abs_div, abs_of_pos (h2pos _), abs_of_pos (h2pos _)]
                calc (2 : ℝ) ^ hi * (|(s k x : ℝ)| / 2 ^ hk k) ≤ 2 ^ hi * (4 ^ n / 2 ^ (hi + lo + 1)) := by
                      gcongr
                      · exact hsb k x
                      · exact one_le_two
                      · omega
                  _ = _ := by rw [pow_add, pow_add, pow_add]; field_simp
          _ ≤ ∑ _k : K, (4 : ℝ) ^ n / 2 ^ (lo + 1) := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = Fintype.card K * 4 ^ n / 2 ^ (lo + 1) := by simp [mul_div_assoc]
          _ ≤ 2 ^ (3 * n) / 2 ^ (lo + 1) := by
              gcongr
              calc _ ≤ (2 : ℝ) ^ n * 4 ^ n := by gcongr
                _ = _ := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
          _ ≤ 1 / 2 ^ (acc + 1) := by
              rw [div_le_div_iff₀ (h2pos _) (h2pos _), one_mul, ← pow_add]
              exact pow_le_pow_right₀ one_le_two (by omega)
      calc _ ≤ (1 : ℝ) / 2 ^ (acc + 1) + 1 / 2 ^ (acc + 1) := add_le_add hA hB
        _ = _ := by field_simp; ring
    have h' : (((|((E' x : ℤ) : ℚ) / 2 ^ lo|) : ℚ) : ℝ) ≤ ((1 / 2 ^ acc : ℚ) : ℝ) := by
      rw [Rat.cast_abs, key]
      push_cast
      exact hR
    exact Rat.cast_le.mp h'
  refine ⟨t, he, E', Z', fun j => ?_, fun x => ⟨?_, ?_, ?_⟩⟩
  · -- the slots are networks with admissible exponents
    simp only [t, he]
    rcases hp : pre j with _ | k
    · simp only [hp]
      exact ⟨⟨0, Nat.zero_le _, by simpa using signType_zero n⟩, by omega, by omega⟩
    · simp only [hp]
      by_cases hkk : keep k
      · simp only [if_pos hkk]
        obtain ⟨h1, h2⟩ := hkk
        exact ⟨hs k, by omega, by omega⟩
      · simp only [if_neg hkk]
        exact ⟨⟨0, Nat.zero_le _, by simpa using signType_zero n⟩, by omega, by omega⟩
  · -- the identity
    have hT : ∑ j, (2 : ℚ) ^ he j * t j x = ∑ k ∈ univ.filter keep, (2 : ℚ) ^ (lo + hi - hk k) / 2 ^ lo * s k x := by
      rw [Finset.sum_filter]
      refine hsum _ _ (fun j hj => ?_) (fun k => ?_)
      · simp [t, he, pre_none j hj]
      · simp only [t, he, pre_emb k]
        by_cases hkk : keep k
        · rw [if_pos hkk, if_pos hkk, if_pos hkk, hzp k hkk]
        · rw [if_neg hkk, if_neg hkk, if_neg hkk]; simp
    rw [hT, hE' x]
    ring
  · exact herr x
  · exact hZ' x

end OwnAbc.Step9
