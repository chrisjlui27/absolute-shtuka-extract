import Mathlib

/-!
# Step 5a: the weighted Siegel lemma

Status: **ours** (Mathlib only). `step5a-math.md`, §1; `research/harmonic-witt-gain`, Lemma B.

Unknowns `u` (finitely many) and conditions `c` (any number) carry weights, and the conditions are triangular:
condition `c` sees unknown `u` only if `wt c ≤ wt u`. If for some `0 ≤ x < 1`
`Σ_c x^(wt c) < Σ_u x^(wt u)`, there is a nonzero solution.

Proof. Abel summation: `x^w = (1 − x) Σ_(s ≥ w) x^s`, so `Σ_u x^(wt u) = (1 − x) Σ_s x^s U(s)` with `U(s)` the
number of unknowns of weight `≤ s`, and the same for the conditions. So `C(s) < U(s)` for some `s`. Keep only the
unknowns of weight `≤ s`: by triangularity they meet only the (finitely many) conditions of weight `≤ s`, fewer than
the unknowns, and rank–nullity gives a nonzero solution.
-/

noncomputable section

namespace OwnAbc.Step5A

open scoped ENNReal

/-- Abel summation for one term: `x^w = (1 − x) Σ_(s ≥ w) x^s`. -/
theorem abel_term {x : ℝ≥0∞} (hx : x < 1) (w : ℕ) :
    x ^ w = (1 - x) * ∑' s : ℕ, (if w ≤ s then x ^ s else 0) := by
  have hsum : ∑' s : ℕ, (if w ≤ s then x ^ s else 0) = x ^ w * (1 - x)⁻¹ := by
    rw [← (ENNReal.summable).sum_add_tsum_nat_add' (k := w)]
    rw [Finset.sum_eq_zero fun s hs => if_neg (by have := Finset.mem_range.1 hs; omega), zero_add]
    simp_rw [if_pos (Nat.le_add_left _ _), pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]
  rw [hsum, mul_comm, mul_assoc, ENNReal.inv_mul_cancel (tsub_pos_of_lt hx).ne'
    (ENNReal.sub_ne_top ENNReal.one_ne_top), mul_one]

/-- Abel summation for a family. -/
theorem abel_sum {C : Type*} {x : ℝ≥0∞} (hx : x < 1) (wC : C → ℕ) :
    ∑' c, x ^ wC c = (1 - x) * ∑' s : ℕ, x ^ s * ∑' c, (if wC c ≤ s then (1 : ℝ≥0∞) else 0) := by
  simp_rw [abel_term hx (wC _)]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  congr 1
  refine tsum_congr fun s => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun c => by split_ifs <;> simp

/-- **Weighted Siegel lemma.** -/
theorem siegel {K : Type*} [Field K] {U C : Type*} [Fintype U] [DecidableEq U] (wU : U → ℕ) (wC : C → ℕ)
    (φ : C → (U → K) →ₗ[K] K) (htri : ∀ c u, φ c (Pi.single u 1) ≠ 0 → wC c ≤ wU u)
    {x : ℝ≥0∞} (hx : x < 1) (hcount : ∑' c, x ^ wC c < ∑' u, x ^ wU u) :
    ∃ f : U → K, f ≠ 0 ∧ ∀ c, φ c f = 0 := by
  classical
  -- a level where conditions are fewer than unknowns
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∑' c, (if wC c ≤ s then (1 : ℝ≥0∞) else 0) <
      ∑' u, (if wU u ≤ s then (1 : ℝ≥0∞) else 0) := by
    by_contra h
    push Not at h
    rw [abel_sum hx wC, abel_sum hx wU] at hcount
    refine absurd hcount (not_lt.2 ?_)
    gcongr with s
    exact h s
  -- the unknowns of weight `≤ s`
  set SU := Finset.univ.filter fun u => wU u ≤ s with hSU
  have hUs : ∑' u, (if wU u ≤ s then (1 : ℝ≥0∞) else 0) = SU.card := by
    rw [tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
  -- the conditions of weight `≤ s` are finitely many
  have hne : ∑' c, (if wC c ≤ s then (1 : ℝ≥0∞) else 0) ≠ ⊤ :=
    (hs.trans_le (by rw [hUs])).ne_top
  have hfin : {c | (1 : ℝ≥0∞) ≤ if wC c ≤ s then 1 else 0}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top hne one_ne_zero
  have hset : {c | (1 : ℝ≥0∞) ≤ if wC c ≤ s then 1 else 0} = {c | wC c ≤ s} := by
    ext c; by_cases h : wC c ≤ s <;> simp [h]
  rw [hset] at hfin
  set SC := hfin.toFinset with hSC
  have hCs : ∑' c, (if wC c ≤ s then (1 : ℝ≥0∞) else 0) = SC.card := by
    rw [tsum_eq_sum (s := SC) fun c hc => if_neg (by simpa [hSC] using hc)]
    rw [Finset.sum_congr rfl fun c hc => if_pos (by simpa [hSC] using hc), Finset.sum_const, nsmul_one]
  rw [hUs, hCs] at hs
  have hcard : SC.card < SU.card := by exact_mod_cast hs
  -- extension by zero and the restricted system
  let E : (SU → K) →ₗ[K] (U → K) :=
    LinearMap.pi fun u => if h : u ∈ SU then LinearMap.proj (⟨u, h⟩ : SU) else 0
  have hE : ∀ g u, E g u = if h : u ∈ SU then g ⟨u, h⟩ else 0 := fun g u => by
    simp only [E, LinearMap.pi_apply]; split_ifs <;> rfl
  let Ψ : (SU → K) →ₗ[K] (SC → K) := LinearMap.pi fun c : SC => (φ c).comp E
  have hker : LinearMap.ker Ψ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_coe]
    exact hcard)
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨E g, fun h => hg0 ?_, fun c => ?_⟩
  · funext u
    have := congrFun h u.1
    rw [hE, dif_pos u.2] at this
    exact this
  · by_cases hc : wC c ≤ s
    · have := congrFun (LinearMap.mem_ker.1 hg) ⟨c, by simpa [hSC] using hc⟩
      simpa [Ψ] using this
    · rw [← Finset.univ_sum_single (E g), map_sum]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [show Pi.single u (E g u) = E g u • Pi.single u (1 : K) by
        funext j; by_cases hj : j = u
        · subst hj; simp
        · simp [hj], map_smul, smul_eq_mul]
      by_cases hu : u ∈ SU
      · have : φ c (Pi.single u 1) = 0 := by
          by_contra h
          have := htri c u h
          have hu' : wU u ≤ s := by simpa [hSU] using hu
          omega
        rw [this, mul_zero]
      · rw [hE, dif_neg hu, zero_mul]

theorem count_finite {β : Type*} (w : β → ℕ) (s : ℕ) (hF : {c | w c ≤ s}.Finite) :
    ∑' c, (if w c ≤ s then (1 : ℝ≥0∞) else 0) = hF.toFinset.card := by
  classical
  rw [tsum_eq_sum (s := hF.toFinset) fun c hc => if_neg (by simpa using hc)]
  rw [Finset.sum_congr rfl fun c hc => if_pos (by simpa using hc), Finset.sum_const, nsmul_one]

/-- **Weighted Siegel lemma, any number of unknowns** (solutions are finitely supported). -/
theorem siegel' {K : Type*} [Field K] {U C : Type*} (wU : U → ℕ) (wC : C → ℕ)
    (φ : C → (U →₀ K) →ₗ[K] K) (htri : ∀ c u, φ c (Finsupp.single u 1) ≠ 0 → wC c ≤ wU u)
    {x : ℝ≥0∞} (hx : x < 1) (hcount : ∑' c, x ^ wC c < ∑' u, x ^ wU u) :
    ∃ f : U →₀ K, f ≠ 0 ∧ ∀ c, φ c f = 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∑' c, (if wC c ≤ s then (1 : ℝ≥0∞) else 0) <
      ∑' u, (if wU u ≤ s then (1 : ℝ≥0∞) else 0) := by
    by_contra h
    push Not at h
    rw [abel_sum hx wC, abel_sum hx wU] at hcount
    refine absurd hcount (not_lt.2 ?_)
    gcongr with s
    exact h s
  -- conditions of weight `≤ s`
  have hne : ∑' c, (if wC c ≤ s then (1 : ℝ≥0∞) else 0) ≠ ⊤ := (hs.trans_le le_top).ne_top
  have hfin : {c | (1 : ℝ≥0∞) ≤ if wC c ≤ s then 1 else 0}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top hne one_ne_zero
  have hset : {c | (1 : ℝ≥0∞) ≤ if wC c ≤ s then 1 else 0} = {c | wC c ≤ s} := by
    ext c; by_cases h : wC c ≤ s <;> simp [h]
  rw [hset] at hfin
  set SC := hfin.toFinset with hSC
  rw [count_finite wC s hfin] at hs
  -- enough unknowns of weight `≤ s`
  obtain ⟨SU, hSUsub, hSUcard⟩ : ∃ SU : Finset U, (∀ u ∈ SU, wU u ≤ s) ∧ SC.card < SU.card := by
    by_cases hU : {u | wU u ≤ s}.Finite
    · rw [count_finite wU s hU] at hs
      exact ⟨hU.toFinset, fun u hu => by simpa using hu, by exact_mod_cast hs⟩
    · obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hU (SC.card + 1)
      exact ⟨t, fun u hu => ht hu, by omega⟩
  -- the restricted system
  let E : (SU → K) →ₗ[K] (U →₀ K) :=
    ∑ u : SU, (LinearMap.proj u : (SU → K) →ₗ[K] K).smulRight (Finsupp.single u.1 (1 : K))
  have hE : ∀ g, E g = ∑ u : SU, g u • Finsupp.single u.1 (1 : K) := fun g => by
    simp [E, LinearMap.sum_apply]
  have hEφ : ∀ c g, φ c (E g) = ∑ u : SU, g u * φ c (Finsupp.single u.1 1) := fun c g => by
    rw [hE, map_sum]; exact Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
  let Ψ : (SU → K) →ₗ[K] (SC → K) := LinearMap.pi fun c : SC => (φ c).comp E
  have hker : LinearMap.ker Ψ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_coe]
    exact hSUcard)
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨E g, fun h => hg0 ?_, fun c => ?_⟩
  · funext u
    have := congrArg (fun F : U →₀ K => F u.1) h
    simp only [hE, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [Finset.sum_eq_single u (fun u' _ hu' => if_neg (fun h' => hu' (Subtype.ext h')))
      (fun h' => absurd (Finset.mem_univ u) h'), if_pos rfl] at this
    exact this
  · by_cases hc : wC c ≤ s
    · have := congrFun (LinearMap.mem_ker.1 hg) ⟨c, by simpa [hSC] using hc⟩
      simpa [Ψ] using this
    · rw [hEφ]
      refine Finset.sum_eq_zero fun u _ => ?_
      have : φ c (Finsupp.single u.1 1) = 0 := by
        by_contra h
        have := htri c u.1 h
        have := hSUsub u.1 u.2
        omega
      rw [this, mul_zero]

end OwnAbc.Step5A
