import Mathlib

/-!
# Step 4: the Bezout division

Status: **ours** (Mathlib only). If `A + B = 1 + R`, then for any `a, g` there are `α, β, Q` with
`1 = A^a·α + B^g·β − R·Q`. Used with `A = grpOver(X₂)·t₀^(p^(n−1))`, `B = grpOver(X₃)·grpOver(X₀)` and `R` the
`p^(n−1)`-th power of the first digit of the Bezout relation (Frobenius is additive in characteristic `p`): it lets us
divide the `t₀`-padding out of a product-rule membership, at the cost of a factor-rule term and an ideal term.
-/

namespace OwnAbc.Step4

theorem bezout_split {S : Type*} [CommRing S] (A B R : S) (hR : A + B = 1 + R) (a g : ℕ) :
    ∃ α β Q : S, 1 = A ^ a * α + B ^ g * β - R * Q := by
  have hmem : (A + B) ^ (a + g - 1) ∈ Ideal.span ({A ^ a, B ^ g} : Set S) :=
    (Ideal.span ({A ^ a, B ^ g} : Set S)).add_pow_add_pred_mem_of_pow_mem
      (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  obtain ⟨α, β, h⟩ := Ideal.mem_span_pair.1 hmem
  obtain ⟨Q, hQ⟩ : R ∣ (1 + R) ^ (a + g - 1) - 1 := by
    simpa using sub_dvd_pow_sub_pow (1 + R) 1 (a + g - 1)
  refine ⟨α, β, Q, ?_⟩
  rw [mul_comm (A ^ a), mul_comm (B ^ g), h, hR, ← hQ]
  ring

end OwnAbc.Step4
