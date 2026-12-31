import OwnAbc.S09DualProd

/-!
# Step 9, duality part 7: block-diagonal tensors

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §9.

If `S` and `T` vanish off the "diagonal blocks" (every leg's letter has the same block label `w`), and each block
has its own approximation whose weights depend only on a class `κ w`, then the block approximations glue into one,
with `Σ_k J_k` terms (one per class and index, not one per block): `loose_block`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

variable {V : Type} {P Q : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (P v)] [∀ v, Fintype (Q v)]
  {β K : Type} [DecidableEq β] [Fintype K] [DecidableEq K]

open Classical in
/-- **Gluing block approximations.** -/
theorem loose_block [Nonempty V] {θ acc H : ℝ} {S : (∀ v, P v) → ℚ} {T : (∀ v, Q v) → ℚ}
    (bP : ∀ v, P v → β) (bQ : ∀ v, Q v → β) (κ : β → K)
    (hS : ∀ x u v, bP u (x u) ≠ bP v (x v) → S x = 0) (hT : ∀ y u v, bQ u (y u) ≠ bQ v (y v) → T y = 0)
    (ι : K → Type) [∀ k, Fintype (ι k)] (c : ∀ k, ι k → ℝ) (hc : ∀ k i, |c k i| ≤ 1)
    (A : ∀ k, ι k → β → ∀ v, P v → Q v → ℤ) (hA : ∀ k i w v a b, (|A k i w v a b| : ℝ) ≤ H)
    (hA0 : ∀ k i w v a b, bQ v b ≠ w → A k i w v a b = 0) (hH : 0 ≤ H)
    (Z : β → (∀ v, P v) → ℤ)
    (happ : ∀ w (x : ∀ v, P v), (∀ v, bP v (x v) = w) →
      |θ * S x - ∑ i, c (κ w) i * appR (A (κ w) i w) T x - Z w x| ≤ acc)
    (hacc : 0 ≤ acc) :
    Loose θ acc (∑ k, (Fintype.card (ι k) : ℝ)) H S T := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  set M : (Σ k, ι k) → ∀ v, P v → Q v → ℤ :=
    fun p v a b => if κ (bP v a) = p.1 then A p.1 p.2 (bP v a) v a b else 0
  refine ⟨Σ k, ι k, inferInstance, M, fun p => c p.1 p.2,
    fun x => if ∀ v, bP v (x v) = bP v₀ (x v₀) then Z (bP v₀ (x v₀)) x else 0,
    by rw [Fintype.card_sigma, Nat.cast_sum], fun p => hc p.1 p.2, fun p v a b => ?_, fun x => ?_⟩
  · simp only [M]; split_ifs
    · exact hA _ _ _ _ _ _
    · simpa using hH
  by_cases hx : ∀ v, bP v (x v) = bP v₀ (x v₀)
  · set w := bP v₀ (x v₀)
    have hM : ∀ p : Σ k, ι k, appR (M p) T x = if κ w = p.1 then appR (A p.1 p.2 w) T x else 0 := by
      intro p
      unfold appR
      split_ifs with hk
      · refine sum_congr rfl fun y _ => ?_
        congr 1
        refine prod_congr rfl fun v _ => ?_
        simp only [M, hx v, hk, if_true]
      · refine sum_eq_zero fun y _ => ?_
        rw [prod_eq_zero (mem_univ v₀)]
        · ring
        · simp only [M, hx v₀]; rw [if_neg hk]; simp
    show |θ * S x - ∑ p, c p.1 p.2 * appR (M p) T x -
      ((if (∀ v, bP v (x v) = w) then Z w x else 0 : ℤ) : ℝ)| ≤ acc
    rw [if_pos hx, Fintype.sum_sigma]
    simp only [hM, mul_ite, mul_zero]
    have hin : ∀ k, (∑ i : ι k, if κ w = k then c k i * appR (A k i w) T x else 0) =
        if κ w = k then ∑ i : ι k, c k i * appR (A k i w) T x else 0 := by
      intro k; split_ifs <;> simp
    simp only [hin]
    rw [sum_ite_eq univ (κ w) (fun k => ∑ i : ι k, c k i * appR (A k i w) T x), if_pos (mem_univ _)]
    exact happ w x hx
  · push Not at hx
    obtain ⟨u, hu⟩ := hx
    have hS0 := hS x u v₀ hu
    have hM0 : ∀ p, appR (M p) T x = 0 := by
      intro p
      unfold appR
      refine sum_eq_zero fun y _ => ?_
      by_cases hy : ∀ v, bQ v (y v) = bP v (x v)
      · rw [hT y u v₀ (by rw [hy u, hy v₀]; exact hu)]; simp
      · push Not at hy
        obtain ⟨v, hv⟩ := hy
        rw [prod_eq_zero (mem_univ v)]
        · ring
        · simp only [M]; split_ifs
          · rw [hA0 _ _ _ v _ _ hv]; simp
          · simp
    show |θ * S x - ∑ p, c p.1 p.2 * appR (M p) T x -
      ((if (∀ v, bP v (x v) = bP v₀ (x v₀)) then Z (bP v₀ (x v₀)) x else 0 : ℤ) : ℝ)| ≤ acc
    rw [if_neg (fun h => hu (h u)), hS0]
    simp [hM0, hacc]

end OwnAbc.Step9.Dual
