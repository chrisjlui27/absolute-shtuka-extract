import P.Framework.TensorValuations.LabelledTensors.LabelledTensor

/-!
# Step 9, part 1: what a tensor valuation says about pairings

Status: **ours** (Mathlib + release *definitions*; the valuation's axioms are used by destructuring the structure,
never through the release's lemmas about it). Memo `research/own-existence/step9-math.md` §2.

* **Leg maps.** If `S x = T (f x)` for leg-wise maps `f_v`, then `S` is a restriction of `T`, so `F S ≤ F T`; with
  maps both ways the values agree.
* **Pairs.** The pairing tensor `[x_a = x_b]` on the alphabet `Fin L → Bool` has value `L · log 2 · d(a, b)`
  (`push` reduces one bit to the definition of `d`, `mul` adds bits).
* **Two disjoint pairings** have value `(d(a,b) + d(c,d)) · L log 2` (`mul` again).
* **The comparison.** With `S = [z₀=z₂][z₁=z₃]` (the crossing) and `T` the direct sum of the two side pairings
  `[z₀=z₁][z₂=z₃]` and `[z₀=z₃][z₁=z₂]` (an extra bit per leg says which), the four-point tree inequality for `d`
  gives `F S ≤ F T`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework

variable {P : Type}

section LegMaps
variable {V : Type} [Fintype V] [DecidableEq V] {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, DecidableEq (Y v)]

/-- A tensor read through leg-wise maps is a restriction. -/
theorem restriction_of_comp {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => f v (x v)) : IsRationalTensorRestriction S T := by
  refine ⟨fun v a b => if b = f v a then 1 else 0, fun x => ?_⟩
  show S x = ∑ y : ∀ v, Y v, (∏ v, (if y v = f v (x v) then (1 : ℚ) else 0)) * T y
  rw [Finset.sum_eq_single (fun v => f v (x v))]
  · simp [h x]
  · intro y _ hy
    obtain ⟨v, hv⟩ : ∃ v, y v ≠ f v (x v) := by
      by_contra hc
      push Not at hc
      exact hy (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem val_le_of_comp (F : TensorValuation P) (y : V → P) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (hS : S ≠ 0) (f : ∀ v, X v → Y v) (h : ∀ x, S x = T fun v => f v (x v)) :
    F.val (labelledTensor S y) ≤ F.val (labelledTensor T y) := by
  obtain ⟨val, -, mono, -, -, -, -⟩ := F
  exact mono S T y (restriction_of_comp f h) hS

end LegMaps

theorem val_eq_of_comp {V : Type} [Fintype V] [DecidableEq V] {X Y : V → Type} [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (Y v)] (F : TensorValuation P) (y : V → P)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (f : ∀ v, X v → Y v)
    (g : ∀ v, Y v → X v) (hf : ∀ x, S x = T fun v => f v (x v)) (hg : ∀ z, T z = S fun v => g v (z v)) :
    F.val (labelledTensor S y) = F.val (labelledTensor T y) :=
  le_antisymm (val_le_of_comp F y hS f hf) (val_le_of_comp F y hT g hg)

section Pairs
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The pairing tensor `[x_a = x_b]`. -/
def pairT {α : Type} [DecidableEq α] (a b : V) (x : V → α) : ℚ := if x a = x b then 1 else 0

theorem pairT_ne_zero {α : Type} [DecidableEq α] [Inhabited α] (a b : V) : (pairT a b : (V → α) → ℚ) ≠ 0 :=
  fun h => by simpa [pairT] using congrFun h fun _ => default

/-- The two-leg equality tensor of the definition of `d`. -/
abbrev eq2 : (Fin 2 → Bool) → ℚ := equalityTensor (A := Bool) (univ : Finset (Fin 2))

theorem eq2_apply (z : Fin 2 → Bool) : eq2 z = if z 0 = z 1 then 1 else 0 := by
  unfold eq2 equalityTensor
  congr 1
  apply propext
  constructor
  · intro h; exact h 0 (mem_univ _) 1 (mem_univ _)
  · intro h u _ v _
    fin_cases u <;> fin_cases v <;> simp [h]

theorem eq2_ne_zero : eq2 ≠ 0 := fun h => by simpa [eq2_apply] using congrFun h fun _ => true

/-- `d` unfolded (definitional). -/
theorem d_def (F : TensorValuation P) (p q : P) :
    F.d p q = F.val (labelledTensor eq2 ![p, q]) / Real.log 2 := rfl

/-- One bit: the pairing tensor on `Bool` has value `log 2 · d(y a, y b)`. -/
theorem val_pair_bool (F : TensorValuation P) (y : V → P) {a b : V} (hab : a ≠ b) :
    F.val (labelledTensor (pairT a b : (V → Bool) → ℚ) y) = Real.log 2 * F.d (y a) (y b) := by
  have hpush : F.val (labelledTensor (push ![a, b] eq2) y) = F.val (labelledTensor eq2 ![y a, y b]) := by
    have hy : y ∘ ![a, b] = ![y a, y b] := funext fun i => by fin_cases i <;> rfl
    obtain ⟨val, z0, mono, mul, push', add, const⟩ := F
    rw [← hy]
    exact push' ![a, b] eq2 y eq2_ne_zero
  have hne : (push ![a, b] eq2 : (V → (Fin 2 → Bool)) → ℚ) ≠ 0 := fun h => by
    simpa [push, eq2_apply] using congrFun h fun _ _ => true
  have key : F.val (labelledTensor (pairT a b : (V → Bool) → ℚ) y) =
      F.val (labelledTensor (push ![a, b] eq2 : (V → (Fin 2 → Bool)) → ℚ) y) := by
    refine val_eq_of_comp F y (pairT_ne_zero a b) hne (fun _ c => fun _ => c)
      (fun v w => if v = a then w 0 else w 1) (fun x => ?_) (fun z => ?_)
    · simp [pairT, push, eq2_apply]
    · simp [pairT, push, eq2_apply, hab.symm]
  rw [key, hpush, d_def]
  field_simp [Real.log_pos one_lt_two |>.ne']

/-- Pairings are invariant under relabelling the alphabet. -/
theorem val_pair_equiv (F : TensorValuation P) (y : V → P) (a b : V) {α β : Type} [Fintype α] [DecidableEq α]
    [Inhabited α] [Fintype β] [DecidableEq β] [Inhabited β] (e : α ≃ β) :
    F.val (labelledTensor (pairT a b : (V → α) → ℚ) y) = F.val (labelledTensor (pairT a b : (V → β) → ℚ) y) := by
  refine val_eq_of_comp F y (pairT_ne_zero a b) (pairT_ne_zero a b) (fun _ => e) (fun _ => e.symm)
    (fun x => ?_) (fun z => ?_) <;> simp [pairT]

/-- `mul`, as a lemma. -/
theorem val_kron (F : TensorValuation P) (y : V → P) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    F.val (labelledTensor (tensorKroneckerProduct S T) y) = F.val (labelledTensor S y) + F.val (labelledTensor T y) := by
  obtain ⟨val, z0, mono, mul, push', add, const⟩ := F
  exact mul S T y hS hT

/-- Pairings on a product alphabet add (`mul`). -/
theorem val_pair_prod (F : TensorValuation P) (y : V → P) (a b : V) {α β : Type} [Fintype α] [DecidableEq α]
    [Inhabited α] [Fintype β] [DecidableEq β] [Inhabited β] :
    F.val (labelledTensor (pairT a b : (V → α × β) → ℚ) y) =
      F.val (labelledTensor (pairT a b : (V → α) → ℚ) y) + F.val (labelledTensor (pairT a b : (V → β) → ℚ) y) := by
  have h : (pairT a b : (V → α × β) → ℚ) = tensorKroneckerProduct (pairT a b) (pairT a b) := by
    funext z
    simp only [tensorKroneckerProduct, pairT, Prod.ext_iff]
    split_ifs <;> simp_all
  rw [h]
  exact val_kron F y (pairT_ne_zero a b) (pairT_ne_zero a b)

instance : Inhabited (Fin 0 → Bool) := ⟨Fin.elim0⟩

/-- `L` bits: the pairing tensor on `Fin L → Bool` has value `L · log 2 · d(y a, y b)`. -/
theorem val_pair (F : TensorValuation P) (y : V → P) {a b : V} (hab : a ≠ b) (L : ℕ) :
    F.val (labelledTensor (pairT a b : (V → (Fin L → Bool)) → ℚ) y) = L * (Real.log 2 * F.d (y a) (y b)) := by
  induction L with
  | zero =>
    have e : (Fin 0 → Bool) ≃ (Fin 0 → Bool) × (Fin 0 → Bool) :=
      { toFun := fun _ => (Fin.elim0, Fin.elim0), invFun := fun _ => Fin.elim0,
        left_inv := fun _ => funext fun i => i.elim0, right_inv := fun _ => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0) }
    have h1 := val_pair_equiv F y a b e
    rw [val_pair_prod] at h1
    simp only [Nat.cast_zero, zero_mul]
    linarith
  | succ L ih =>
    have e : (Fin (L + 1) → Bool) ≃ Bool × (Fin L → Bool) :=
      { toFun := fun w => (w 0, Fin.tail w), invFun := fun p => Fin.cons p.1 p.2,
        left_inv := fun w => Fin.cons_self_tail w, right_inv := fun p => by simp }
    rw [val_pair_equiv F y a b e, val_pair_prod, ih, val_pair_bool F y hab]
    push_cast
    ring

/-- Two disjoint pairings: `[x_a = x_b][x_c = x_d]`. -/
def pair2 {α : Type} [DecidableEq α] (a b c d : V) (x : V → α) : ℚ := pairT a b x * pairT c d x

theorem pair2_ne_zero {α : Type} [DecidableEq α] [Inhabited α] (a b c d : V) : (pair2 a b c d : (V → α) → ℚ) ≠ 0 :=
  fun h => by simpa [pair2, pairT] using congrFun h fun _ => default

theorem val_pair2 (F : TensorValuation P) (y : V → P) {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (L : ℕ) :
    F.val (labelledTensor (pair2 a b c d : (V → (Fin L → Bool)) → ℚ) y) =
      L * (Real.log 2 * (F.d (y a) (y b) + F.d (y c) (y d))) := by
  have hK : F.val (labelledTensor (pair2 a b c d : (V → (Fin L → Bool)) → ℚ) y) =
      F.val (labelledTensor (tensorKroneckerProduct (pairT a b : (V → (Fin L → Bool)) → ℚ)
        (pairT c d : (V → (Fin L → Bool)) → ℚ)) y) := by
    refine val_eq_of_comp F y (pair2_ne_zero a b c d) ?_ (fun _ q => (q, q))
      (fun v w => if v = a ∨ v = b then w.1 else w.2) (fun x => ?_) (fun z => ?_)
    · intro h
      simpa [tensorKroneckerProduct, pairT] using congrFun h fun _ => (default, default)
    · simp [pair2, tensorKroneckerProduct]
    · simp [pair2, tensorKroneckerProduct, pairT, hca, hcb, hda, hdb]
  rw [hK, val_kron F y (pairT_ne_zero a b) (pairT_ne_zero c d), val_pair F y hab L, val_pair F y hcd L]
  ring

end Pairs

section Crossing

variable (Q : Type) [Fintype Q] [DecidableEq Q]

/-- The crossing pairing `[z₀ = z₂][z₁ = z₃]` on `Q⁴`. -/
def crossT (z : Fin 4 → Q) : ℚ := pair2 0 2 1 3 z

/-- The side pairings: `true` ↦ `[z₀=z₁][z₂=z₃]`, `false` ↦ `[z₀=z₃][z₁=z₂]`. -/
def sideT (ω : Bool) (z : Fin 4 → Q) : ℚ := if ω then pair2 0 1 2 3 z else pair2 0 3 1 2 z

/-- Their direct sum: each leg carries a bit saying which side pairing is used. -/
def sumT (z : Fin 4 → Bool × Q) : ℚ :=
  if ∀ v, (z v).1 = (z 0).1 then sideT Q (z 0).1 fun v => (z v).2 else 0

theorem sumT_side (ω : Bool) (x : Fin 4 → Q) : sideT Q ω x = sumT Q fun v => (ω, x v) := by
  simp [sumT]

theorem sumT_integral : Integral (sumT Q) := fun z => by
  refine ⟨if sumT Q z = 1 then 1 else 0, ?_⟩
  unfold sumT sideT pair2 pairT
  split_ifs <;> simp_all

theorem sumT_ne_zero [Inhabited Q] : sumT Q ≠ 0 := fun h => by
  simpa [sumT, sideT, pair2, pairT] using congrFun h fun _ => (true, default)

/-- **The comparison.** If `d` satisfies the four-point tree inequality, the crossing is at most the direct sum of
the side pairings, on the alphabet `Fin L → Bool`. -/
theorem val_cross_le (F : TensorValuation (Fin 4)) (L : ℕ)
    (h4 : F.d 0 2 + F.d 1 3 ≤ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2)) :
    F.val (labelledTensor (crossT (Fin L → Bool)) id) ≤ F.val (labelledTensor (sumT (Fin L → Bool)) id) := by
  have hc : F.val (labelledTensor (crossT (Fin L → Bool)) id) = L * (Real.log 2 * (F.d 0 2 + F.d 1 3)) :=
    val_pair2 F id (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) L
  have hA : F.val (labelledTensor (pair2 0 1 2 3 : (Fin 4 → (Fin L → Bool)) → ℚ) id) =
      L * (Real.log 2 * (F.d 0 1 + F.d 2 3)) :=
    val_pair2 F id (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) L
  have hB : F.val (labelledTensor (pair2 0 3 1 2 : (Fin 4 → (Fin L → Bool)) → ℚ) id) =
      L * (Real.log 2 * (F.d 0 3 + F.d 1 2)) :=
    val_pair2 F id (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) L
  have hAT := val_le_of_comp F id (S := (pair2 0 1 2 3 : (Fin 4 → (Fin L → Bool)) → ℚ)) (pair2_ne_zero 0 1 2 3) (fun _ q => (true, q)) (fun x => sumT_side _ true x)
  have hBT := val_le_of_comp F id (S := (pair2 0 3 1 2 : (Fin 4 → (Fin L → Bool)) → ℚ)) (pair2_ne_zero 0 3 1 2) (fun _ q => (false, q)) (fun x => sumT_side _ false x)
  have hL : (0 : ℝ) ≤ L * Real.log 2 := by positivity
  rw [hc]
  rcases le_max_iff.1 h4 with h | h
  · refine le_trans ?_ hAT
    rw [hA]
    nlinarith
  · refine le_trans ?_ hBT
    rw [hB]
    nlinarith

end Crossing

end OwnAbc.Step9
