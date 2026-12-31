import OwnAbc.S09DualBlock

/-!
# Step 9, duality part 8: words in a power of a direct sum

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §9.

`dsum F F'` lives on alphabets `X v ⊕ X' v` and is `F` on all-left letters, `F'` on all-right letters, `0` on mixed
ones. In its `n`-th power a letter of a leg is a word `a : Fin n → X ⊕ X'`; its block is the left/right pattern.
For a pattern `w`, block-`w` letters are pairs (left part, right part) (`blockEquiv`), and the power is
`F^{⊗#left} ⊗ F'^{⊗#right}` there.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

/-- Left/right pattern of a word. -/
def pat {n : ℕ} {A B : Type} (a : Fin n → A ⊕ B) : Fin n → Bool := fun i => (a i).isLeft

theorem pat_apply {n : ℕ} {A B : Type} {w : Fin n → Bool} {a : Fin n → A ⊕ B} (ha : pat a = w) (i : Fin n) :
    (a i).isLeft = w i := congrFun ha i

/-- Block-`w` words are pairs of a left part and a right part. -/
def blockEquiv {n : ℕ} (w : Fin n → Bool) (A B : Type) :
    {a : Fin n → A ⊕ B // pat a = w} ≃ ({i // w i = true} → A) × ({i // w i = false} → B) where
  toFun a := (fun l => (a.1 l.1).getLeft (by rw [pat_apply a.2 l.1, l.2]),
              fun r => (a.1 r.1).getRight (by
                have h : (a.1 r.1).isLeft = false := by rw [pat_apply a.2 r.1, r.2]
                simpa using h))
  invFun p := ⟨fun i => if h : w i = true then Sum.inl (p.1 ⟨i, h⟩) else Sum.inr (p.2 ⟨i, by simpa using h⟩),
    by funext i; unfold pat; by_cases h : w i = true <;> simp [h]⟩
  left_inv a := by
    obtain ⟨a, ha⟩ := a
    apply Subtype.ext
    funext i
    have hi : (a i).isLeft = w i := pat_apply ha i
    by_cases h : w i = true
    · simp only [dif_pos h]
      rw [h] at hi
      exact (Sum.inl_getLeft _ _)
    · simp only [dif_neg h]
      have : (a i).isLeft = false := by rw [hi]; simpa using h
      exact (Sum.inr_getRight _ _)
  right_inv p := by
    obtain ⟨f, g⟩ := p
    ext l
    · simp [l.2]
    · have : ¬ w l.1 = true := by simp [l.2]
      simp [this]


section ext
variable {V : Type} {P Q : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (P v)] [∀ v, Fintype (Q v)]
  (p : ∀ v, P v → Prop) (q : ∀ v, Q v → Prop) [∀ v, DecidablePred (p v)] [∀ v, DecidablePred (q v)]

/-- Extension by zero of a matrix between sub-alphabets. -/
def extM (A : ∀ v, {a // p v a} → {b // q v b} → ℤ) : ∀ v, P v → Q v → ℤ :=
  fun v a b => if h : p v a ∧ q v b then A v ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

theorem appR_extM (A : ∀ v, {a // p v a} → {b // q v b} → ℤ) (T : (∀ v, Q v) → ℚ) (x : ∀ v, P v)
    (hx : ∀ v, p v (x v)) :
    appR (extM p q A) T x = appR A (fun y => T fun v => (y v).1) (fun v => ⟨x v, hx v⟩) := by
  unfold appR
  have hzero : ∀ y : ∀ v, Q v, ¬ (∀ v, q v (y v)) →
      (∏ v, (extM p q A v (x v) (y v) : ℝ)) * (T y : ℝ) = 0 := by
    intro y hy
    push Not at hy
    obtain ⟨v, hv⟩ := hy
    rw [prod_eq_zero (mem_univ v)]
    · ring
    · simp [extM, hv]
  rw [← sum_filter_of_ne (p := fun y => ∀ v, q v (y v)) (fun y _ h => by
    by_contra hy; exact h (hzero y hy))]
  rw [sum_subtype (filter (fun y : ∀ v, Q v => ∀ v, q v (y v)) univ) (p := fun y => ∀ v, q v (y v))
    (fun y => by simp)]
  refine Fintype.sum_equiv (Equiv.subtypePiEquivPi) _ _ fun y => ?_
  congr 1
  refine prod_congr rfl fun v _ => ?_
  simp [extM, hx v, y.2 v, Equiv.subtypePiEquivPi]

end ext


section dsum
variable {V : Type} {X X' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]

/-- Direct sum of two tensors on the same legs. -/
def dsum (F : (∀ v, X v) → ℚ) (F' : (∀ v, X' v) → ℚ) (x : ∀ v, X v ⊕ X' v) : ℚ :=
  if h : ∀ v, (x v).isLeft = true then F (fun v => (x v).getLeft (h v))
  else if h' : ∀ v, (x v).isLeft = false then F' (fun v => (x v).getRight (by simpa using h' v)) else 0

theorem dsum_mixed (F : (∀ v, X v) → ℚ) (F' : (∀ v, X' v) → ℚ) (x : ∀ v, X v ⊕ X' v) (u v : V)
    (h : (x u).isLeft ≠ (x v).isLeft) : dsum F F' x = 0 := by
  unfold dsum
  rw [dif_neg, dif_neg]
  · intro h'; exact h (by rw [h' u, h' v])
  · intro h'; exact h (by rw [h' u, h' v])

theorem dsum_pow_mixed (F : (∀ v, X v) → ℚ) (F' : (∀ v, X' v) → ℚ) {n : ℕ} (x : ∀ v, Fin n → X v ⊕ X' v)
    (u v : V) (h : pat (x u) ≠ pat (x v)) : tensorPower n (dsum F F') x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  unfold tensorPower
  exact prod_eq_zero (mem_univ i) (dsum_mixed F F' _ u v hi)

/-- Block letters of a power, as pairs of shorter words. -/
def bw {n : ℕ} (w : Fin n → Bool) (A B : Type) :
    {a : Fin n → A ⊕ B // pat a = w} ≃
      (Fin (Fintype.card {i // w i = true}) → A) × (Fin (Fintype.card {i // w i = false}) → B) :=
  (blockEquiv w A B).trans (Equiv.prodCongr (Equiv.arrowCongr (Fintype.equivFin _) (Equiv.refl A))
    (Equiv.arrowCongr (Fintype.equivFin _) (Equiv.refl B)))

theorem dsum_pow_block [Nonempty V] (F : (∀ v, X v) → ℚ) (F' : (∀ v, X' v) → ℚ) {n : ℕ} (w : Fin n → Bool)
    (y : ∀ v, {a : Fin n → X v ⊕ X' v // pat a = w}) :
    tensorPower n (dsum F F') (fun v => (y v).1) =
      tensorKroneckerProduct (tensorPower _ F) (tensorPower _ F') (fun v => bw w (X v) (X' v) (y v)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  unfold tensorPower tensorKroneckerProduct
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => w i = true)]
  congr 1
  · dsimp only
    rw [← (Fintype.equivFin {i // w i = true}).prod_comp]
    refine prod_congr rfl fun l _ => ?_
    have hl : ∀ v, ((y v).1 l.1).isLeft = true := fun v => by rw [pat_apply (y v).2 l.1, l.2]
    simp only [dsum, dif_pos hl, bw, blockEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
      Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id, Equiv.coe_fn_mk,
      Equiv.symm_apply_apply]
  · dsimp only
    rw [← (Fintype.equivFin {i // w i = false}).prod_comp]
    refine (Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by simp) _ _ fun r => ?_).symm
    have hr : ∀ v, ((y v).1 r.1).isLeft = false := fun v => by
      rw [pat_apply (y v).2 r.1]; simpa using r.2
    have hnot : ¬ ∀ v, ((y v).1 r.1).isLeft = true := fun h => by simpa [hr v₀] using h v₀
    simp only [dsum, dif_neg hnot, dif_pos hr, bw, blockEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id, Equiv.coe_fn_mk,
      Equiv.symm_apply_apply, Equiv.subtypeEquivRight_apply_coe]

end dsum


section pad
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

/-- A loose approximation with at most `N` terms, padded to exactly `N` terms (data form). -/
theorem loose_fin {θ acc H : ℝ} {N : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hH : 0 ≤ H)
    (h : Loose θ acc N H S T) :
    ∃ (A : Fin N → ∀ v, X v → Y v → ℤ) (c : Fin N → ℝ) (Z : (∀ v, X v) → ℤ), (∀ j, |c j| ≤ 1) ∧
      (∀ j v a b, (|A j v a b| : ℝ) ≤ H) ∧ ∀ x, |θ * S x - ∑ j, c j * appR (A j) T x - Z x| ≤ acc := by
  obtain ⟨ι, _, A, c, Z, hcard, hc, hA, happ⟩ := h
  have hN : Fintype.card ι ≤ N := by exact_mod_cast hcard
  set e := Fintype.equivFin ι
  refine ⟨fun j => if h : (j : ℕ) < Fintype.card ι then A (e.symm ⟨j, h⟩) else fun _ _ _ => 0,
    fun j => if h : (j : ℕ) < Fintype.card ι then c (e.symm ⟨j, h⟩) else 0, Z, fun j => ?_,
    fun j v a b => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs
    · exact hc _
    · simp
  · dsimp only
    split_ifs
    · exact hA _ _ _ _
    · simpa using hH
  · have hs : ∑ j : Fin N, (if h : (j : ℕ) < Fintype.card ι then c (e.symm ⟨j, h⟩) else 0) *
        appR (if h : (j : ℕ) < Fintype.card ι then A (e.symm ⟨j, h⟩) else fun _ _ _ => 0) T x =
        ∑ i, c i * appR (A i) T x := by
      rw [← e.symm.sum_comp]
      refine (Fintype.sum_of_injective (Fin.castLE hN) (Fin.castLE_injective hN) _ _ (fun j hj => ?_)
        fun m => ?_).symm
      · have : ¬ (j : ℕ) < Fintype.card ι := fun h' => hj ⟨⟨j, h'⟩, rfl⟩
        simp [this]
      · simp only [Fin.coe_castLE, m.2, dif_pos]
    rw [hs]
    exact happ x

end pad

end OwnAbc.Step9.Dual
