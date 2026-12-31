import OwnAbc.S09RouteHouse

/-!
# Step 9, routing part 6: cheap routing (C2)

Status: **ours** (Mathlib + release *definitions*), given **duality** as a hypothesis. Memo
`research/own-existence/step9-math.md` §6.

On the Cayley graph of `𝔽₂^(a·a)` with the `4^a` rank-one generators (an expander, `Expander.expander`), every
permutation tensor is asymptotically cheaper than the edge tensor with 4 bits per edge (`route_le`). Unpacking the
approximations (`net_of_power`), putting them in the dyadic format (`house_generic`) and merging terms of equal
exponent (`house_merge`, `net_sum_bits`) gives the release's `SubmoduleSpanCondition_8` with `5` bits per edge and
`n₀(C) ≤ a·C³`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound
open ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

variable {V Pe : Type} [Fintype V] [DecidableEq V] [Fintype Pe] [DecidableEq Pe] {en : Pe → Bool → V}

/-- Powers of the permutation tensor, read through `W ≃ (Fin n → Y)`. -/
theorem filter_power (π : Equiv.Perm V) {Y W : Type} [DecidableEq Y] [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) :
    tensorPower n (filterInProof_3 π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = filterInProof_3 π W x := by
  simp only [tensorPower, filterInProof_3, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

theorem exp_neg_two_le {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
    _ ≤ Real.exp 1 ^ (2 * m) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = Real.exp (2 * m) := by rw [← Real.exp_nat_mul]; simp

/-- **One permutation**: the dyadic format with `5n` bits per edge. -/
theorem route_house [Nonempty Pe]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V) {β : ℕ}
    (hM : MemExpCondition memC (filterInProof_3 π (Fin (2 ^ β))) (edgeInProof en (Fin (2 ^ 4)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      MvPolynomialHouseExpHouseData (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0) (SignTypeCondition en fun _ => 5 * n)
        ((C + C' + (4 * Fintype.card Pe + 3)) * n) ((C + (4 * Fintype.card Pe + 3)) * n) (C' * n) (C * n)
        ((4 * Fintype.card Pe + 3) * n) := by
  obtain ⟨f, hf, H⟩ := hM (Real.log 2) (Real.log_pos one_lt_two)
  obtain ⟨c, hcf⟩ : ∃ c : ℝ, ∀ C ≥ 1, f C ≤ c * C ^ 3 := hf
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  set b := 4 * Fintype.card Pe + 3 with hb
  have hCC : 1 ≤ (C + C') ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hn0 : 0 < n := lt_of_lt_of_le (by nlinarith) hn
  have hs : (1 : ℝ) ≤ ((2 * (C + C') : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (C + C'))
  have hfn : f ((2 * (C + C') : ℕ) : ℝ) ≤ n := by
    refine (hcf _ hs).trans ?_
    have h1 : c * ((2 * (C + C') : ℕ) : ℝ) ^ 3 ≤ (⌈c⌉₊ : ℝ) * ((2 * (C + C') : ℕ) : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)
    have h2 : ⌈c⌉₊ * (2 * (C + C')) ^ 3 ≤ n := le_trans (by nlinarith [Nat.zero_le ((C + C') ^ 3)]) hn
    refine h1.trans ?_
    exact_mod_cast h2
  obtain ⟨J, hJ, A, hh, Z, hA⟩ := H _ hs n hfn (1 / 2 ^ (C' * n))
  have hJ' : J ≤ 2 ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at hJ
    exact_mod_cast hJ
  -- coordinates
  let w : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) := fun x i => (w x.1 i, w x.2 i)
  choose t ht hT using fun j => net_of_power (W := fun _ => Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) (A j) fun _ => r
  have hnet : ∀ j, Net en (Fin (2 ^ (4 * n))) (t j) := fun j =>
    (ht j).equiv (Fintype.equivOfCardEq (by simp [pow_mul]))
  have : Nonempty V := ⟨en (Classical.arbitrary Pe) false⟩
  -- the dyadic format with one slot per term, then one slot per exponent
  have hhouse : MvPolynomialHouseExpHouseData (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
      (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0) (Net en (Fin (2 ^ (4 * n))))
      (2 ^ n) ((C + b) * n) (C' * n) (C * n) (b * n) := by
    refine house_generic (b := 4 * n * Fintype.card Pe + n) net_zero (by positivity) t hnet hh
      (fun x => Z fun v => r (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) hJ' fun x => ?_
    · exact le_trans (by split_ifs <;> simp) (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2))
    · refine (sum_le_card_nsmul _ _ _ fun j _ => (hnet j).abs_le x).trans ?_
      simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_mul, pow_add, mul_comm]
      gcongr
      exact_mod_cast hJ'
    · have h1 := hA fun v => r (x v)
      have hF : tensorPower n (filterInProof_3 π (Fin (2 ^ β))) (fun v => r (x v)) =
          filterInProof_3 π (Fin (2 ^ (β * n))) x := filter_power π w x
      simp only [hT, hF] at h1
      have hcast : ((filterInProof_3 π (Fin (2 ^ (β * n))) x : ℚ) : ℝ) =
          (((if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0 : ℤ)) : ℝ) := by
        simp only [filterInProof_3]; split_ifs <;> simp
      rw [hcast] at h1
      push_cast at h1 ⊢
      refine h1.trans ?_
      refine le_trans (le_of_eq ?_) (exp_neg_two_le (m := C' * n + C * n) (by positivity))
      push_cast
      ring_nf
  have hmerge := house_merge (C' := SignTypeCondition en fun _ => 5 * n)
    (fun t s ht => by
      have := net_sum_bits (w := n) hc le_rfl t s ht
      rwa [show 4 * n + n = 5 * n by ring] at this) hhouse
  rwa [show (C + C' + b) * n = (C + b) * n + C' * n by ring]

/-- **Cheap routing (C2)** from duality. -/
theorem routing_own (hD : Duality memC) : Routing := fun h => by
  refine ⟨5, fun ν k₀ => ?_⟩
  set a := 2 * ν + k₀ + 1 with ha
  obtain ⟨g, hspan, hexp⟩ := Expander.expander a
  have hD4 : 0 < 4 ^ a := by positivity
  have : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD4⟩⟩
  let en : (Fin (a * a) → ZMod 2) × Fin (4 ^ a) → Bool → Fin (a * a) → ZMod 2 := fun p c => cond c (p.1 + g p.2) p.1
  have hc : ∀ S : (Fin (a * a) → ZMod 2) → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v :=
    fun S hS => connected_of_expander hD4 hexp S fun u p => hS (u, p)
  have hroute : ∀ π, MemExpCondition memC (filterInProof_3 π (Fin (2 ^ (4 ^ a)))) (edgeInProof en (Fin (2 ^ 4))) :=
    fun π => route_le hD h en (fun S _ => by simpa [en] using hexp S) π
  choose n₀ hn₀ using fun π => route_house hc π (hroute π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD4, ?_, le_rfl, hspan, le_rfl, univ.sup n₀, _,
    fun C C' n hC hC' hn π => hn₀ π C C' n hC hC' (le_trans (Nat.mul_le_mul_right _ (le_sup (mem_univ π))) hn)⟩
  rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by nlinarith)

/-- **Step 9 with routing ours**: LB from step 8, given duality, four-point ⇒ flat and the rerouting bound. -/
theorem step9_own' (hD : Duality memC) (hFP : FourPointFlat memC) (hRe : Rerouting)
    (h8 : PermCondition_2 → SubmoduleSpanCondition_8 → False) : DyadicCycleLowerBound :=
  step9_own hD hFP hRe (routing_own hD) h8

end OwnAbc.Step9
