import CarryCodes.BoundedCost
import Mathlib.Tactic.Ring

/-!
# Diagonal certificates of matroids: the regular (free) half

For a binary matrix `A` (rows `i : Fin r`, columns `p : Fin n`, the points of the matroid `M[A]`),
the *diagonal form* is `D_A(x, y, z) = ∑_p (x · A_p) y_p z_p`. A rank-one point `x ⊗ y ⊗ z` over
`𝔽₂` is *singular* for `D_A` when `y, z` are supported on `{p : x · A_p = 0}` and
`∑_p A_p y_p z_p = 0`. PR 47's Fano certificate is `D_A` for the Fano matrix.

`diag_free`: if `A` has a `ℤ/4` lift `Â` in which every `𝔽₂`-cycle of `A` lifts to a `ℤ/4`-cycle
**with the same support** (true for regular matroids: a TU signing plus Camion's signed circuits),
then for every dependency `∑ₖ xₖ ⊗ yₖ ⊗ zₖ = 0` of singular points the values of `D_A` at the
`0/1` lifts add up to `0` in `ℤ/4`. So `D_A` certifies no carry obstruction at all.
-/

namespace CarryCodes.Diag

open Finset

variable {r n N : ℕ}

/-- `0/1` lift of an element of `𝔽₂`. -/
abbrev lf (b : ZMod 2) : ZMod 4 := (b.val : ZMod 4)

lemma red_lf (b : ZMod 2) : red (lf b) = b := by revert b; decide

lemma lf_mul (a b : ZMod 2) : lf (a * b) = lf a * lf b := by revert a b; decide

lemma split (a b : ZMod 4) (h : red a = red b) : ∃ c, a = b + 2 * c := by revert a b; decide

lemma mul_eq_zero_of_red (a b : ZMod 4) (ha : red a = 0) (hb : red b = 0) : a * b = 0 := by
  revert a b; decide

lemma two_mul_eq_zero_of_red (a s : ZMod 4) (hs : red s = 0) : 2 * a * s = 0 := by
  revert a s; decide

/-- Value of the diagonal form `D_Ã` at the `0/1` lifts of `(x, y, z)`. -/
def val (A : Fin r → Fin n → ZMod 2) (x : Fin r → ZMod 2) (y z : Fin n → ZMod 2) : ZMod 4 :=
  ∑ p, (∑ i, lf (x i) * lf (A i p)) * (lf (y p) * lf (z p))

/-- Support-preserving lifts of cycles: the hypothesis that makes `D_A` free. -/
def SupportLift (A : Fin r → Fin n → ZMod 2) (Ahat : Fin r → Fin n → ZMod 4) : Prop :=
  (∀ i p, red (Ahat i p) = A i p) ∧
  ∀ w : Fin n → ZMod 2, (∀ i, ∑ p, A i p * w p = 0) →
    ∃ wh : Fin n → ZMod 4, (∀ i, ∑ p, Ahat i p * wh p = 0) ∧
      ∀ p, red (wh p) = w p ∧ (w p = 0 → wh p = 0)

/-- At a singular point the `Â`-value vanishes. -/
lemma valHat_zero (A : Fin r → Fin n → ZMod 2) (Ahat : Fin r → Fin n → ZMod 4)
    (hA : SupportLift A Ahat) (x : Fin r → ZMod 2) (y z : Fin n → ZMod 2)
    (hsupp : ∀ p, y p ≠ 0 → ∑ i, x i * A i p = 0)
    (hcyc : ∀ i, ∑ p, A i p * (y p * z p) = 0) :
    ∑ p, (∑ i, lf (x i) * Ahat i p) * (lf (y p) * lf (z p)) = 0 := by
  obtain ⟨wh, hwh, hred⟩ := hA.2 (fun p => y p * z p) hcyc
  have h0 : ∑ p, (∑ i, lf (x i) * Ahat i p) * wh p = 0 := by
    calc ∑ p, (∑ i, lf (x i) * Ahat i p) * wh p
        = ∑ i, lf (x i) * ∑ p, Ahat i p * wh p := by
          simp only [sum_mul, mul_sum, mul_assoc]; exact sum_comm
      _ = 0 := sum_eq_zero fun i _ => by rw [hwh i, mul_zero]
  have hterm : ∀ p, (∑ i, lf (x i) * Ahat i p) * (lf (y p) * lf (z p) - wh p) = 0 := by
    intro p
    by_cases hw : y p * z p = 0
    · have hl : lf (y p) * lf (z p) = 0 := by rw [← lf_mul, hw]; rfl
      rw [hl, (hred p).2 hw, sub_zero, mul_zero]
    · have hy : y p ≠ 0 := fun h => hw (by rw [h, zero_mul])
      apply mul_eq_zero_of_red
      · rw [map_sum]
        simp only [map_mul, red_lf, hA.1]
        exact hsupp p hy
      · rw [map_sub, map_mul, red_lf, red_lf, (hred p).1, sub_self]
  calc ∑ p, (∑ i, lf (x i) * Ahat i p) * (lf (y p) * lf (z p))
      = ∑ p, (∑ i, lf (x i) * Ahat i p) * (lf (y p) * lf (z p) - wh p)
        + ∑ p, (∑ i, lf (x i) * Ahat i p) * wh p := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun p _ => by ring
    _ = 0 := by rw [sum_eq_zero fun p _ => hterm p, h0, zero_add]

/-- **Regular half.** If `A` has a support-preserving lift, the diagonal form `D_A` has total `0`
on every dependency of its singular points: it obstructs no one-carry dependency. -/
theorem diag_free (A : Fin r → Fin n → ZMod 2) (Ahat : Fin r → Fin n → ZMod 4)
    (hA : SupportLift A Ahat)
    (X : Fin N → Fin r → ZMod 2) (Y Z : Fin N → Fin n → ZMod 2)
    (hsupp : ∀ k p, Y k p ≠ 0 → ∑ i, X k i * A i p = 0)
    (hcyc : ∀ k i, ∑ p, A i p * (Y k p * Z k p) = 0)
    (hdep : ∀ i p q, ∑ k, X k i * Y k p * Z k q = 0) :
    ∑ k, val A (X k) (Y k) (Z k) = 0 := by
  -- write the 0/1 lift of A as Â + 2·D
  choose D hD using fun i p => split (lf (A i p)) (Ahat i p) (by rw [red_lf, hA.1])
  have hk : ∀ k, val A (X k) (Y k) (Z k)
      = ∑ p, (∑ i, lf (X k i) * Ahat i p) * (lf (Y k p) * lf (Z k p))
        + 2 * ∑ i, ∑ p, D i p * (lf (X k i) * lf (Y k p) * lf (Z k p)) := by
    intro k
    unfold val
    simp only [hD, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring
  simp only [hk, sum_add_distrib]
  rw [sum_eq_zero fun k _ => valHat_zero A Ahat hA (X k) (Y k) (Z k) (hsupp k) (hcyc k),
    zero_add, ← mul_sum]
  have : ∑ k, ∑ i, ∑ p, D i p * (lf (X k i) * lf (Y k p) * lf (Z k p))
      = ∑ i, ∑ p, D i p * ∑ k, lf (X k i) * lf (Y k p) * lf (Z k p) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [sum_comm]; simp only [mul_sum]
  rw [this, mul_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [mul_sum]
  refine sum_eq_zero fun p _ => ?_
  rw [← mul_assoc]
  apply two_mul_eq_zero_of_red
  rw [map_sum]
  simp only [map_mul, red_lf]
  exact hdep i p p

end CarryCodes.Diag
