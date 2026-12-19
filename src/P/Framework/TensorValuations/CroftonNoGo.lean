module

public import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
public import P.Framework.TensorValuations.LabelSpaceGeometry.FlatAndLiouvilleCertificate

/-!
# No flat is a Crofton (line-averaged flattening-rank) functional

Tracks 43/45 proposed the *Crofton flat*
  `C(T, y) = ½ ∫ log rank(flattening of T across the line L) dμ(L)`
as the minimal flat. It is normalised so that `d(p, q) = |p − q|`, satisfies `mul`, `mono`, `push`, `const`,
and gives the forced value `log 2 · Vleft` on equality tensors. It fails the max-plus axiom `add`.

Test tensors, three legs `0 1 2`, labels `Fin N` on every leg:
* `pairTensor N 0 1 = [z₀ = z₁]` (leg 2 free), `pairTensor N 1 2 = [z₁ = z₂]` (leg 0 free).

For legs at collinear points with leg 1 in the middle and unit gaps, both flattenings of the sum have rank `N`,
so the Crofton value of the sum is `2 log N`. Below, the `add` axiom plus two exact values give
`≤ log N + 2 log 2` for **every** tensor valuation with these distances. That is smaller than `2 log N` once `N > 4`.
-/

@[expose] public section

open Finset

namespace ArithmeticProofFramework

/-- `[z_i = z_j]` on three legs with labels `Fin N`; the third leg is free. -/
abbrev pairTensor (N : ℕ) (i j : Fin 3) : (Fin 3 → ∀ _ : Unit, Fin N) → ℚ :=
  logIdentity (E := Unit) (fun _ b => if b then j else i) (fun _ => Fin N)

/-- The path `0 — 1 — 2` with `Bool` labels on both edges. -/
abbrev pathEnds : Bool → Bool → Fin 3 := fun e b => if e then (if b then 2 else 1) else (if b then 1 else 0)

theorem pairTensor_const (N : ℕ) [NeZero N] (i j : Fin 3) : pairTensor N i j (fun _ _ => 0) = 1 := by
  simp [pairTensor, logIdentity]

theorem pairTensor_ne_zero (N : ℕ) [NeZero N] (i j : Fin 3) : pairTensor N i j ≠ 0 := fun h => by
  have := congrFun h (fun _ _ => 0)
  rw [pairTensor_const] at this
  simp at this

theorem pairTensor_add_ne_zero (N : ℕ) [NeZero N] : pairTensor N 0 1 + pairTensor N 1 2 ≠ 0 := fun h => by
  have := congrFun h (fun _ _ => 0)
  rw [Pi.add_apply, pairTensor_const, pairTensor_const] at this
  norm_num at this

/-- The three-leg equality tensor is a restriction of the path tensor `[z₀ = z₁][z₁ = z₂]`. -/
theorem equalityTensor_restricts_path :
    MaxCondition (equalityTensor (A := Bool) (univ : Finset (Fin 3)))
      (logIdentity pathEnds (fun _ : Bool => Bool)) := by
  refine MaxCondition.sub' (fun _ (a : Bool) => fun _ : Bool => a) fun x => ?_
  have key : (∀ u ∈ (univ : Finset (Fin 3)), ∀ v ∈ (univ : Finset (Fin 3)), x u = x v) ↔
      ∀ e : Bool, x (pathEnds e false) = x (pathEnds e true) := by
    constructor
    · intro h e; exact h _ (mem_univ _) _ (mem_univ _)
    · intro h u _ v _
      have h0 := h false
      have h1 := h true
      simp only [pathEnds] at h0 h1
      fin_cases u <;> fin_cases v <;> simp_all
  simp only [equalityTensor, logIdentity]
  by_cases hx : ∀ u ∈ (univ : Finset (Fin 3)), ∀ v ∈ (univ : Finset (Fin 3)), x u = x v
  · simp only [key.1 hx]; simpa using hx
  · have hk : ¬ ∀ e : Bool, x (pathEnds e false) = x (pathEnds e true) := fun h => hx (key.2 h)
    simp only [hx, hk]

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem val_pairTensor (N : ℕ) [NeZero N] (i j : Fin 3) (y : Fin 3 → P) :
    F.val (labelledTensor (pairTensor N i j) y) = F.d (y i) (y j) * Real.log N := by
  rw [pairTensor, F.logIdentity]
  simp

theorem val_equalityTensor_three_le (y : Fin 3 → P) :
    F.val (labelledTensor (equalityTensor (A := Bool) (univ : Finset (Fin 3))) y) ≤
      (F.d (y 0) (y 1) + F.d (y 1) (y 2)) * Real.log 2 := by
  refine (F.finrankBound equalityTensor_restricts_path.finrankBound y).trans_eq ?_
  rw [F.logIdentity]
  simp [pathEnds, add_mul, add_comm]

/-- **Max-plus bound on the overlap of two pair tensors**, valid for every tensor valuation. -/
theorem val_pairTensor_add_le (N : ℕ) [NeZero N] (y : Fin 3 → P) :
    F.val (labelledTensor (pairTensor N 0 1 + pairTensor N 1 2) y) ≤
      max (F.d (y 0) (y 1)) (F.d (y 1) (y 2)) * Real.log N + (F.d (y 0) (y 1) + F.d (y 1) (y 2)) * Real.log 2 := by
  have h := F.add (pairTensor N 0 1) (pairTensor N 1 2) y (pairTensor_ne_zero N 0 1) (pairTensor_ne_zero N 1 2)
    (pairTensor_add_ne_zero N)
  rw [F.val_pairTensor, F.val_pairTensor] at h
  have hN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hmax : max (F.d (y 0) (y 1) * Real.log N) (F.d (y 1) (y 2) * Real.log N) =
      max (F.d (y 0) (y 1)) (F.d (y 1) (y 2)) * Real.log N := (max_mul_of_nonneg _ _ hN).symm
  rw [hmax] at h
  exact h.trans (add_le_add_right (F.val_equalityTensor_three_le y) _)

end TensorValuation

/-- **No flat is the Crofton functional.** At unit-spaced points every flat gives the sum of the two pair tensors
value at most `log N + 2 log 2`; the Crofton functional gives `2 log N` at collinear unit-spaced points
(both flattening ranks equal `N`). These differ for every `N > 4`; here `N = 8`. -/
theorem Flat.val_pairTensor_add_lt_crofton (F : Flat) (y : Fin 3 → EuclideanPlane)
    (h01 : dist (y 0) (y 1) = 1) (h12 : dist (y 1) (y 2) = 1) :
    F.val (labelledTensor (pairTensor 8 0 1 + pairTensor 8 1 2) y) < 2 * Real.log 8 := by
  have h := F.toTensorValuation.val_pairTensor_add_le 8 y
  rw [F.d_eq_dist, F.d_eq_dist, h01, h12] at h
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : ((8 : ℕ) : ℝ) = 8 := by norm_num
  rw [this] at h
  rw [h8] at h ⊢
  norm_num at h
  linarith

end ArithmeticProofFramework
