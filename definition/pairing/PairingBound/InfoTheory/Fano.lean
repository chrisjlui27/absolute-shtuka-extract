import PairingBound.InfoTheory.SecondMoment

/-!
# Fano's inequality for `M` values, and an exact coupling with the uniform law

* `condEntropy_le_prob_ne_mul_log_add` (Fano): if `W` takes `M` values and `g(Y)` guesses it, then
  `H(W | Y) ≤ P(W ≠ g(Y)) log M + log 2`. From Sernau's conditional Gibbs inequality
  (`Finset.condEntropy_le_expect`).
* `exists_balanced_card_ne_le` (exact coupling): a map `v` from a set of `M T` points to `Fin M`
  can be changed on at most `∑ₘ |#v⁻¹(m) - T|` points into a map all of whose fibres have `T` points.
  This is the maximal coupling of the law of `v` with the uniform law, done by counting.
-/

open Function Finset Real Discrete
open scoped BigOperators

namespace PairingBound

/-- **Fano's inequality.** -/
theorem condEntropy_le_prob_ne_mul_log_add {Ω β : Type} [Fintype Ω] {M : ℕ} [NeZero M]
    (W : Ω → Fin M) (Y : Ω → β) (g : β → Fin M) :
    (univ : Finset Ω).condEntropy W Y ≤
      (univ : Finset Ω).prob (fun x => W x ≠ g (Y x)) * log M + log 2 := by
  classical
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  let ℓ : β → Fin M → ℝ := fun b a => if a = g b then 0 else log M
  have total : ∀ b, log (∑ a ∈ univ, exp (-ℓ b a)) ≤ log 2 := by
    intro b
    have pos : 0 < ∑ a ∈ (univ : Finset (Fin M)), exp (-ℓ b a) :=
      sum_pos (fun _ _ => exp_pos _) univ_nonempty
    refine Real.log_le_log pos ?_
    have : ∀ a, exp (-ℓ b a) ≤ (if a = g b then 1 else 0) + 1 / M := by
      intro a
      simp only [ℓ]
      split_ifs
      · simp
      · rw [exp_neg, exp_log hM]; simp
    calc ∑ a ∈ univ, exp (-ℓ b a) ≤ ∑ a ∈ (univ : Finset (Fin M)), ((if a = g b then 1 else 0) + 1 / (M : ℝ)) :=
          sum_le_sum fun a _ => this a
      _ = 2 := by
          rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hM.ne']
          norm_num
  have key := condEntropy_le_expect (s := (univ : Finset Ω)) (X := W) (Y := Y)
    (t := fun _ => univ) (fun _ _ => mem_univ _) ℓ
  refine key.trans ?_
  rw [expect_add_distrib]
  gcongr
  · rw [prob_eq_expect, expect_mul]
    refine expect_le_expect fun x _ => ?_
    simp only [ℓ]
    split_ifs <;> simp_all
  · rcases isEmpty_or_nonempty Ω with hΩ | hΩ
    · simp; positivity
    · rw [← expect_const (univ_nonempty (α := Ω)) (log 2)]
      exact expect_le_expect fun x _ => total (Y x)

/-- **Exact coupling with the uniform law.** -/
theorem exists_balanced_card_ne_le {S : Type} [Fintype S] [DecidableEq S] {M T : ℕ}
    (hS : Fintype.card S = M * T) (v : S → Fin M) :
    ∃ ω : S → Fin M, (∀ m, #{x | ω x = m} = T) ∧
      (#{x | ω x ≠ v x} : ℝ) ≤ ∑ m, |(#{x | v x = m} : ℝ) - T| := by
  -- Keep `min (#v⁻¹ m) T` points of each colour and recolour the rest to fill the deficits.
  have keep : ∀ m : Fin M, ∃ K : Finset S, K ⊆ univ.filter (fun x => v x = m) ∧ #K = min #{x | v x = m} T :=
    fun m => exists_subset_card_eq (min_le_left _ _)
  choose K hKsub hKcard using keep
  let Kall : Finset S := univ.biUnion K
  have hdisj : ((univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint K := by
    intro m _ m' _ hmm'
    refine disjoint_left.2 fun x hx hx' => hmm' ?_
    have h1 := hKsub m hx; have h2 := hKsub m' hx'
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    rw [← h1, h2]
  have hKall : #Kall = ∑ m, min #{x | v x = m} T := by
    rw [card_biUnion hdisj]; exact sum_congr rfl fun m _ => hKcard m
  let R := {x // x ∉ Kall}
  let D := Σ m : Fin M, Fin (T - min #{x | v x = m} T)
  have hcv : ∑ m : Fin M, #{x | v x = m} = M * T := by
    rw [← hS, ← card_univ, card_eq_sum_card_fiberwise (f := v) fun _ _ => mem_univ _]
  have hRD : Fintype.card R = Fintype.card D := by
    rw [Fintype.card_subtype_compl, Fintype.card_sigma]
    simp only [Fintype.card_fin, Fintype.card_coe]
    rw [hKall, hS]
    have : ∀ m : Fin M, T - min #{x | v x = m} T + min #{x | v x = m} T = T :=
      fun m => Nat.sub_add_cancel (min_le_right _ _)
    have hsum : ∑ m : Fin M, (T - min #{x | v x = m} T) + ∑ m : Fin M, min #{x | v x = m} T =
        M * T := by
      rw [← sum_add_distrib, sum_congr rfl fun m _ => this m, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
    omega
  let e : R ≃ D := Fintype.equivOfCardEq hRD
  let ω : S → Fin M := fun x => if h : x ∈ Kall then v x else (e ⟨x, h⟩).1
  refine ⟨ω, fun m => ?_, ?_⟩
  · -- The fibre of `m` is `K m` together with the points recoloured to `m`.
    have split : #{x | ω x = m} = #{x | x ∈ Kall ∧ v x = m} + #{x | ∃ h : x ∉ Kall, (e ⟨x, h⟩).1 = m} := by
      rw [← card_union_of_disjoint]
      · congr 1; ext x; simp only [ω, mem_filter, mem_univ, true_and, mem_union]
        by_cases h : x ∈ Kall <;> simp [h]
      · exact disjoint_left.2 fun x h1 h2 => by
          simp only [mem_filter, mem_univ, true_and] at h1 h2
          obtain ⟨h, _⟩ := h2; exact h h1.1
    have part1 : #{x | x ∈ Kall ∧ v x = m} = min #{x | v x = m} T := by
      rw [← hKcard m]; congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, Kall, mem_biUnion]
      constructor
      · rintro ⟨⟨m', hm'⟩, rfl⟩
        have := hKsub m' hm'; simp only [mem_filter, mem_univ, true_and] at this
        rwa [this]
      · intro hx
        have := hKsub m hx; simp only [mem_filter, mem_univ, true_and] at this
        exact ⟨⟨m, hx⟩, this⟩
    have part2 : #{x | ∃ h : x ∉ Kall, (e ⟨x, h⟩).1 = m} = T - min #{x | v x = m} T := by
      have : #{x | ∃ h : x ∉ Kall, (e ⟨x, h⟩).1 = m} = Fintype.card {r : R // (e r).1 = m} := by
        rw [Fintype.card_subtype, ← card_map ⟨Subtype.val, Subtype.val_injective⟩]
        congr 1; ext x
        simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h, hm⟩; exact ⟨⟨x, h⟩, hm, rfl⟩
        · rintro ⟨r, hm, rfl⟩; exact ⟨r.2, hm⟩
      rw [this, Fintype.card_congr (e.subtypeEquiv (p := fun r => (e r).1 = m)
        (q := fun d : D => d.1 = m) fun r => Iff.rfl)]
      rw [Fintype.card_subtype]
      have : (univ.filter fun d : D => d.1 = m) = (univ : Finset (Fin (T - min #{x | v x = m} T))).map
          ⟨Sigma.mk m, sigma_mk_injective⟩ := by
        ext ⟨m', j⟩; simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro rfl; exact ⟨j, rfl⟩
        · rintro ⟨j', h⟩; cases h; rfl
      rw [this, card_map, card_univ, Fintype.card_fin]
    rw [split, part1, part2, Nat.add_sub_cancel' (min_le_right _ _)]
  · -- Only recoloured points can differ from `v`.
    have sub : #{x | ω x ≠ v x} ≤ #(univ \ Kall) := by
      refine card_le_card fun x hx => ?_
      simp only [mem_filter, mem_univ, true_and, mem_sdiff] at hx ⊢
      intro h; exact hx (by simp [ω, h])
    have hR : #(univ \ Kall) = ∑ m : Fin M, (#{x | v x = m} - min #{x | v x = m} T) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hKall, hS, ← hcv,
        sum_tsub_distrib _ fun m _ => min_le_left _ _]
    calc (#{x | ω x ≠ v x} : ℝ) ≤ ∑ m : Fin M, ((#{x | v x = m} - min #{x | v x = m} T : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, ← hR]; exact_mod_cast sub
      _ ≤ ∑ m, |(#{x | v x = m} : ℝ) - T| := by
          refine sum_le_sum fun m _ => ?_
          rw [Nat.cast_sub (min_le_left _ _)]
          rcases le_total #{x | v x = m} T with h | h
          · rw [min_eq_left h, sub_self]; exact abs_nonneg _
          · rw [min_eq_right h]; exact le_abs_self _
end PairingBound

namespace PairingBound

/-- The exact coupling on a finite subset `S` of a type, extended by `0` off `S`. -/
theorem exists_balanced_on_finset {Ω : Type} [Fintype Ω] [DecidableEq Ω] {M T : ℕ} [NeZero M]
    (S : Finset Ω) (hS : #S = M * T) (v : Ω → Fin M) :
    ∃ ω : Ω → Fin M, (∀ m, #(S.filter fun x => ω x = m) = T) ∧
      (#(S.filter fun x => ω x ≠ v x) : ℝ) ≤ ∑ m, |(#(S.filter fun x => v x = m) : ℝ) - T| := by
  classical
  have card_sub : ∀ P : Ω → Prop, [DecidablePred P] →
      #{x : {x // x ∈ S} | P x.1} = #(S.filter P) := by
    intro P _
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1; ext x; simp [and_comm]
  obtain ⟨ω', hbal, hne⟩ := exists_balanced_card_ne_le (S := {x // x ∈ S})
    (by rw [Fintype.card_coe, hS]) fun x => v x.1
  let ω : Ω → Fin M := fun x => if h : x ∈ S then ω' ⟨x, h⟩ else 0
  have hω : ∀ x : {x // x ∈ S}, ω x.1 = ω' x := fun x => by simp [ω, x.2]
  refine ⟨ω, fun m => ?_, ?_⟩
  · rw [← card_sub, ← hbal m]; simp_rw [hω]
  · have e1 := card_sub fun x => ω x ≠ v x
    simp_rw [hω] at e1
    rw [← e1]
    refine hne.trans_eq (sum_congr rfl fun m _ => ?_)
    rw [card_sub fun x => v x = m]

end PairingBound
