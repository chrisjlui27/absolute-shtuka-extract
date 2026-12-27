import OwnAbc.WittWeight


/-!
# Step 4: the Bezout division with weight bounds

Status: **ours** (Mathlib only). The cofactors in `1 = A^a·α + B^g·β − R·Q` (when `A + B = 1 + R`) come from the
binomial expansion of `(A + B)^(a+g−1)` and the geometric sum for `(1 + R)^(a+g−1) − 1`, so their weights are at
most `(a + g)` times the largest weight of `A`, `B`, `R`.
-/

namespace OwnAbc.Step4
open Finset OwnAbc.WittWeight

variable {S : Type*} [CommRing S] (Φ : Filtration S)

theorem natCast_mem (m : ℕ) : (m : S) ∈ Φ.F 0 := by
  rw [← nsmul_one]; exact AddSubgroup.nsmul_mem _ Φ.one_mem _

theorem bezout_split_mem {A B R : S} {M : ℝ} (hM : 0 ≤ M) (hA : A ∈ Φ.F M) (hB : B ∈ Φ.F M) (hR : R ∈ Φ.F M)
    (hAB : A + B = 1 + R) (a g : ℕ) :
    ∃ α β Q : S, α ∈ Φ.F ((a + g : ℕ) * M) ∧ β ∈ Φ.F ((a + g : ℕ) * M) ∧ Q ∈ Φ.F ((a + g : ℕ) * M) ∧
      1 = A ^ a * α + B ^ g * β - R * Q := by
  set N := a + g - 1 with hN
  have hle : ((N : ℕ) : ℝ) * M ≤ ((a + g : ℕ) : ℝ) * M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) hM
  -- the binomial cofactors
  refine ⟨∑ m ∈ (range (N + 1)).filter (fun m => a ≤ m), A ^ (m - a) * B ^ (N - m) * (N.choose m : S),
    ∑ m ∈ (range (N + 1)).filter (fun m => ¬ a ≤ m), A ^ m * B ^ (N - m - g) * (N.choose m : S),
    ∑ i ∈ range N, (1 + R) ^ i, ?_, ?_, ?_, ?_⟩
  · refine Φ.sum_mem _ _ _ fun m hm => Φ.mono hle ?_
    obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
    rw [mem_range] at hm1
    have h := Φ.mul_mem (Φ.mul_mem (Φ.pow_mem hA (m - a)) (Φ.pow_mem hB (N - m))) (natCast_mem Φ (N.choose m))
    refine Φ.mono ?_ h
    rw [add_zero, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hM
    exact_mod_cast (show m - a + (N - m) ≤ N by omega)
  · refine Φ.sum_mem _ _ _ fun m hm => Φ.mono hle ?_
    obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
    rw [mem_range] at hm1
    have h := Φ.mul_mem (Φ.mul_mem (Φ.pow_mem hA m) (Φ.pow_mem hB (N - m - g))) (natCast_mem Φ (N.choose m))
    refine Φ.mono ?_ h
    rw [add_zero, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hM
    exact_mod_cast (show m + (N - m - g) ≤ N by omega)
  · refine Φ.sum_mem _ _ _ fun i hi => Φ.mono hle ?_
    rw [mem_range] at hi
    have h1 : 1 + R ∈ Φ.F M := AddSubgroup.add_mem _ (Φ.mono hM Φ.one_mem) hR
    refine Φ.mono ?_ (Φ.pow_mem h1 i)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hM
  · have hbin : (A + B) ^ N = A ^ a * (∑ m ∈ (range (N + 1)).filter (fun m => a ≤ m),
          A ^ (m - a) * B ^ (N - m) * (N.choose m : S)) +
        B ^ g * ∑ m ∈ (range (N + 1)).filter (fun m => ¬ a ≤ m), A ^ m * B ^ (N - m - g) * (N.choose m : S) := by
      rw [add_pow, ← sum_filter_add_sum_filter_not (range (N + 1)) (fun m => a ≤ m), mul_sum, mul_sum]
      congr 1
      · refine sum_congr rfl fun m hm => ?_
        have := (mem_filter.1 hm).2
        rw [show A ^ m = A ^ a * A ^ (m - a) by rw [← pow_add, Nat.add_sub_cancel' this]]; ring
      · refine sum_congr rfl fun m hm => ?_
        obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
        rw [mem_range] at hm1
        rw [show B ^ (N - m) = B ^ g * B ^ (N - m - g) by rw [← pow_add]; congr 1; omega]; ring
    have hgeom : (∑ i ∈ range N, (1 + R) ^ i) * R = (1 + R) ^ N - 1 := by
      have := geom_sum_mul (1 + R) N
      rwa [add_sub_cancel_left] at this
    rw [← hbin, hAB, mul_comm R, hgeom]; ring

end OwnAbc.Step4
