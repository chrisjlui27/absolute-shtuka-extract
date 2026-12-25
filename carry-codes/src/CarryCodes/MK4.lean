import CarryCodes.DiagonalFree

/-!
# `M(K4)` satisfies the support-lift hypothesis

`M(K4)` (the regular rank-3 matroid: six of the seven Fano points) with its totally unimodular
signing `Â`: each of its 8 cycles lifts to a `ℤ/4`-cycle with the same support. So by
`diag_free` its diagonal form certifies no carry obstruction (`mk4_free`).
-/

namespace CarryCodes.Diag.MK4

open Finset

def A : Fin 3 → Fin 6 → ZMod 2 := ![![1, 0, 0, 1, 1, 0], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 1]]

def Ahat : Fin 3 → Fin 6 → ZMod 4 := ![![1, 0, 0, 1, 1, 0], ![0, 1, 0, 3, 0, 1], ![0, 0, 1, 0, 3, 3]]

/-- An explicit signed lift of each cycle. -/
def lift (w : Fin 6 → ZMod 2) : Fin 6 → ZMod 4 :=
  if w = ![0, 0, 0, 0, 0, 0] then ![0, 0, 0, 0, 0, 0] else
  if w = ![0, 0, 0, 1, 1, 1] then ![0, 0, 0, 1, 3, 1] else
  if w = ![0, 1, 1, 0, 0, 1] then ![0, 1, 3, 0, 0, 3] else
  if w = ![0, 1, 1, 1, 1, 0] then ![0, 1, 3, 1, 3, 0] else
  if w = ![1, 0, 1, 0, 1, 0] then ![1, 0, 3, 0, 3, 0] else
  if w = ![1, 0, 1, 1, 0, 1] then ![1, 0, 3, 3, 0, 3] else
  if w = ![1, 1, 0, 0, 1, 1] then ![1, 3, 0, 0, 3, 1] else
  if w = ![1, 1, 0, 1, 0, 0] then ![1, 3, 0, 3, 0, 0] else
  0

theorem lift_spec : ∀ w : Fin 6 → ZMod 2, (∀ i, ∑ p, A i p * w p = 0) →
    (∀ i, ∑ p, Ahat i p * lift w p = 0) ∧ ∀ p, red (lift w p) = w p ∧ (w p = 0 → lift w p = 0) := by
  decide +kernel

theorem supportLift : SupportLift A Ahat :=
  ⟨by decide +kernel, fun w hw => ⟨lift w, lift_spec w hw⟩⟩

/-- The diagonal form of `M(K4)` obstructs no dependency of its singular points. -/
theorem mk4_free {N : ℕ} (X : Fin N → Fin 3 → ZMod 2) (Y Z : Fin N → Fin 6 → ZMod 2)
    (hsupp : ∀ k p, Y k p ≠ 0 → ∑ i, X k i * A i p = 0)
    (hcyc : ∀ k i, ∑ p, A i p * (Y k p * Z k p) = 0)
    (hdep : ∀ i p q, ∑ k, X k i * Y k p * Z k q = 0) :
    ∑ k, val A (X k) (Y k) (Z k) = 0 :=
  diag_free A Ahat supportLift X Y Z hsupp hcyc hdep

end CarryCodes.Diag.MK4
