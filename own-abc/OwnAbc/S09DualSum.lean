import OwnAbc.S09DualWord

/-!
# Step 9, duality part 9: powers of a direct sum at a fixed power

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §9.

`loose_dsum`: if for every `a ≤ n` the tensor `F^{⊗a} ⊗ F'^{⊗(n−a)}` has an approximation with `N` terms by
`T^{⊗a} ⊗ T'^{⊗(n−a)}`, then `(F ⊕ F')^{⊗n}` has one with `(n+1)·N` terms by `(T ⊕ T')^{⊗n}`: the blocks of a
pattern `w` with `a` lefts reuse the class-`a` approximation through `bw'`, and `loose_block` glues them.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem appR_rename {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
    (eX : ∀ v, X v ≃ X' v) (eY : ∀ v, Y v ≃ Y' v) (B : ∀ v, X' v → Y' v → ℤ) {T : (∀ v, Y v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (hT : ∀ y, T y = T' fun v => eY v (y v)) (x : ∀ v, X v) :
    appR (fun v a b => B v (eX v a) (eY v b)) T x = appR B T' fun v => eX v (x v) := by
  unfold appR
  refine Fintype.sum_equiv (Equiv.piCongrRight eY) _ _ fun y => ?_
  simp only [hT, Equiv.piCongrRight_apply]
  rfl

theorem card_right {n : ℕ} (w : Fin n → Bool) :
    Fintype.card {i // w i = false} = n - Fintype.card {i // w i = true} := by
  have h := Fintype.card_subtype_compl (fun i => w i = true)
  rw [Fintype.card_fin] at h
  rw [← h]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)

/-- Block letters as pairs of words of lengths `a` and `n − a`. -/
def bw' {n : ℕ} (w : Fin n → Bool) (A B : Type) :
    {a : Fin n → A ⊕ B // pat a = w} ≃
      (Fin (Fintype.card {i // w i = true}) → A) × (Fin (n - Fintype.card {i // w i = true}) → B) :=
  (bw w A B).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (finCongr (card_right w)) (Equiv.refl B)))

theorem tp_cast {m m' : ℕ} (h : m = m') (F : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → X v) :
    tensorPower m F z = tensorPower m' F (fun v => Equiv.arrowCongr (finCongr h) (Equiv.refl _) (z v)) := by
  subst h; rfl


section dsum
variable {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem dsum_pow_block' [Nonempty V] (F : (∀ v, X v) → ℚ) (F' : (∀ v, X' v) → ℚ) {n : ℕ} (w : Fin n → Bool)
    (y : ∀ v, {a : Fin n → X v ⊕ X' v // pat a = w}) :
    tensorPower n (dsum F F') (fun v => (y v).1) =
      tensorKroneckerProduct (tensorPower _ F) (tensorPower _ F') (fun v => bw' w (X v) (X' v) (y v)) := by
  rw [dsum_pow_block F F' w y]
  unfold tensorKroneckerProduct
  rw [tp_cast (card_right w) F']
  rfl

open Classical in
/-- **Powers of a direct sum, at one power.** -/
theorem loose_dsum [Nonempty V] {θ acc H : ℝ} {N n : ℕ} {F : (∀ v, X v) → ℚ} {F' : (∀ v, X' v) → ℚ}
    {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (hH : 0 ≤ H) (hacc : 0 ≤ acc)
    (h : ∀ a : Fin (n + 1), Loose θ acc N H
      (tensorKroneckerProduct (tensorPower a F) (tensorPower (n - a) F'))
      (tensorKroneckerProduct (tensorPower a T) (tensorPower (n - a) T'))) :
    Loose θ acc ((n + 1) * N) H (tensorPower n (dsum F F')) (tensorPower n (dsum T T')) := by
  choose Ac cc Zc hcc hAc happc using fun a => loose_fin hH (h a)
  set κ : (Fin n → Bool) → Fin (n + 1) := fun w =>
    ⟨Fintype.card {i // w i = true}, Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans (by simp))⟩
  set Ab : (Fin n → Bool) → Fin N → ∀ v, (Fin n → X v ⊕ X' v) → (Fin n → Y v ⊕ Y' v) → ℤ :=
    fun w j => extM (fun v p => pat p = w) (fun v q => pat q = w)
      (fun v p q => Ac (κ w) j v (bw' w (X v) (X' v) p) (bw' w (Y v) (Y' v) q))
  have hbound := loose_block (θ := θ) (acc := acc) (H := H) (S := tensorPower n (dsum F F'))
    (T := tensorPower n (dsum T T')) (fun v => pat) (fun v => pat) κ
    (fun x u v huv => dsum_pow_mixed F F' x u v huv) (fun y u v huv => dsum_pow_mixed T T' y u v huv)
    (fun _ => Fin N) cc (fun k i => hcc k i) (fun k i w => Ab w i)
    (fun k i w v a b => by
      simp only [Ab, extM]; split_ifs
      · exact hAc _ _ _ _ _
      · simpa using hH)
    (fun k i w v a b hb => by simp only [Ab, extM]; rw [dif_neg (fun h => hb h.2)])
    hH (fun w x => if hx : ∀ v, pat (x v) = w then Zc (κ w) (fun v => bw' w (X v) (X' v) ⟨x v, hx v⟩) else 0)
    (fun w x hx => ?_) hacc
  · refine loose_mono hbound le_rfl ?_ le_rfl
    simp
  · have hT' : ∀ y : ∀ v, {q : Fin n → Y v ⊕ Y' v // pat q = w},
        tensorPower n (dsum T T') (fun v => (y v).1) =
          tensorKroneckerProduct (tensorPower _ T) (tensorPower _ T') (fun v => bw' w (Y v) (Y' v) (y v)) :=
      dsum_pow_block' T T' w
    have hA : ∀ j, appR (Ab w j) (tensorPower n (dsum T T')) x =
        appR (Ac (κ w) j) (tensorKroneckerProduct (tensorPower _ T) (tensorPower _ T'))
          (fun v => bw' w (X v) (X' v) ⟨x v, hx v⟩) := by
      intro j
      simp only [Ab]
      rw [appR_extM _ _ _ _ x hx]
      exact appR_rename (fun v => bw' w (X v) (X' v)) (fun v => bw' w (Y v) (Y' v)) _ hT' _
    have hS : (tensorPower n (dsum F F') x : ℝ) =
        (tensorKroneckerProduct (tensorPower _ F) (tensorPower _ F')
          (fun v => bw' w (X v) (X' v) ⟨x v, hx v⟩) : ℝ) := by
      rw [← dsum_pow_block' F F' w (fun v => ⟨x v, hx v⟩)]
    simp only [hA, hS, dif_pos hx]
    exact happc (κ w) _

end dsum

end OwnAbc.Step9.Dual
