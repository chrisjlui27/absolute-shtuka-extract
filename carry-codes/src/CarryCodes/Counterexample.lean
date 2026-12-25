import CarryCodes.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# `TwoCodeLift` is false: a Fano-plane counterexample

Index the seven coordinates of `𝔽₂⁷` by the points `p` of the Fano plane `PG(2,2)` (written as
nonzero vectors of `𝔽₂³`), and for `a ∈ 𝔽₂³ ∖ 0` let `L_a = {p : a·p = 0}` (three points).
The 49 rank-one tensors

* `a ⊗ e_p ⊗ e_q` for `p ≠ q` in `L_a` (42 of them), and
* `a ⊗ 1_{L_a} ⊗ 1_{L_a}` (7 of them),

sum to zero in `𝔽₂³ ⊗ 𝔽₂⁷ ⊗ 𝔽₂⁷` (for fixed `a` they add up to `a ⊗ ∑_{p ∈ L_a} e_p ⊗ e_p`, and the
three `a` with `a·p = 0` add up to `0`). This dependency has **no** lift mod 4.

Certificate: the trilinear form `Φ(x, y, z) = ∑_p (x·p) y_p z_p` (the "Fano diagonal" form). Every
one of the 49 points is a singular point of `Φ` mod 2, so for any lifts the value of `Φ̃` at a
lifted point does not depend on the lift (`S_lift`). At the `0/1` lifts the values add up to
`18 ≡ 2 (mod 4)`, while a lifted dependency would force the sum to be `0`.

Since `three_site_of_two_code` turns any instance of `TwoCodeLift` into a mod-4 lift of the
dependency, `TwoCodeLift` fails for the two coordinate codes of the `aₙ` and the `cₙ`
(`N = 49`, `r = 3`, `s = 7`): `not_twoCodeLift`.
-/

namespace CarryCodes.Fano

open Finset

/-- The seven points of the Fano plane as `0/1` vectors in `(ℤ/4)³` (`j ↦ binary digits of j+1`). -/
def P : Fin 7 → Fin 3 → ZMod 4 :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

/-- Coefficients of the Fano diagonal trilinear form `Φ(x,y,z) = ∑_p (x·p) y_p z_p`. -/
def F (i : Fin 3) (j h : Fin 7) : ZMod 4 := if j = h then P j i else 0

/-- The form `Φ̃` over `ℤ/4`. -/
def S (x : Fin 3 → ZMod 4) (y z : Fin 7 → ZMod 4) : ZMod 4 :=
  ∑ i, ∑ j, ∑ h, F i j h * x i * y j * z h

/-- first factors `aₙ ∈ 𝔽₂³` -/
def A : Fin 49 → Fin 3 → ZMod 2 := ![
    ![1, 0, 0],
    ![1, 0, 0],
    ![1, 0, 0],
    ![1, 0, 0],
    ![1, 0, 0],
    ![1, 0, 0],
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 1, 0],
    ![0, 1, 0],
    ![0, 1, 0],
    ![0, 1, 0],
    ![0, 1, 0],
    ![0, 1, 0],
    ![1, 1, 0],
    ![1, 1, 0],
    ![1, 1, 0],
    ![1, 1, 0],
    ![1, 1, 0],
    ![1, 1, 0],
    ![1, 1, 0],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 1],
    ![1, 0, 1],
    ![1, 0, 1],
    ![1, 0, 1],
    ![1, 0, 1],
    ![1, 0, 1],
    ![1, 0, 1],
    ![1, 0, 1],
    ![0, 1, 1],
    ![0, 1, 1],
    ![0, 1, 1],
    ![0, 1, 1],
    ![0, 1, 1],
    ![0, 1, 1],
    ![0, 1, 1],
    ![1, 1, 1],
    ![1, 1, 1],
    ![1, 1, 1],
    ![1, 1, 1],
    ![1, 1, 1],
    ![1, 1, 1],
    ![1, 1, 1]]

/-- second factors `cₙ ∈ 𝔽₂⁷` -/
def C : Fin 49 → Fin 7 → ZMod 2 := ![
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1, 0],
    ![1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 1, 1, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 1, 1, 0, 0, 1],
    ![1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1],
    ![0, 1, 0, 0, 1, 0, 1],
    ![1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1],
    ![1, 0, 0, 0, 0, 1, 1],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 1, 1, 0]]

/-- third factors `dₙ ∈ 𝔽₂⁷` -/
def D : Fin 49 → Fin 7 → ZMod 2 := ![
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 1, 0, 1, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![1, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 1],
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![1, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 1, 1, 0]]


/-- `0/1` lift. -/
def lift01 {k : ℕ} (b : Fin k → ZMod 2) : Fin k → ZMod 4 := fun i => ((b i).val : ZMod 4)

/-- The 49 tensors `Aₙ ⊗ Cₙ ⊗ Dₙ` sum to zero over `𝔽₂`. -/
theorem dependency : ∀ i j h, ∑ n, A n i * C n j * D n h = 0 := by decide +kernel

/-- Every point is a singular point of `Φ` mod 2 (stated as `2·∂Φ = 0` in `ℤ/4`). -/
theorem sing_x : ∀ n i, 2 * ∑ j, ∑ h, F i j h * lift01 (C n) j * lift01 (D n) h = 0 := by
  decide +kernel

theorem sing_y : ∀ n j, 2 * ∑ i, ∑ h, F i j h * lift01 (A n) i * lift01 (D n) h = 0 := by
  decide +kernel

theorem sing_z : ∀ n h, 2 * ∑ i, ∑ j, F i j h * lift01 (A n) i * lift01 (C n) j = 0 := by
  decide +kernel

/-- At the `0/1` lifts the values of `Φ̃` add up to `18 ≡ 2 (mod 4)`. -/
theorem sum_values : ∑ n, S (lift01 (A n)) (lift01 (C n)) (lift01 (D n)) = 2 := by
  decide +kernel

lemma key (f x a y b z c : ZMod 4) :
    f * (x + 2 * a) * (y + 2 * b) * (z + 2 * c)
      = f * x * y * z + a * (2 * (f * y * z)) + b * (2 * (f * x * z)) + c * (2 * (f * x * y)) := by
  have h4 : (4 : ZMod 4) = 0 := rfl
  linear_combination (a * b * f * z + a * c * f * y + b * c * f * x + 2 * a * b * c * f) * h4

/-- **Lift invariance at a singular point.** If `(x₀, y₀, z₀)` is singular for `Φ` mod 2, then
`Φ̃(x₀ + 2α, y₀ + 2β, z₀ + 2γ) = Φ̃(x₀, y₀, z₀)` in `ℤ/4`. -/
theorem S_lift (x₀ α : Fin 3 → ZMod 4) (y₀ β z₀ γ : Fin 7 → ZMod 4)
    (hx : ∀ i, 2 * ∑ j, ∑ h, F i j h * y₀ j * z₀ h = 0)
    (hy : ∀ j, 2 * ∑ i, ∑ h, F i j h * x₀ i * z₀ h = 0)
    (hz : ∀ h, 2 * ∑ i, ∑ j, F i j h * x₀ i * y₀ j = 0) :
    S (fun i => x₀ i + 2 * α i) (fun j => y₀ j + 2 * β j) (fun h => z₀ h + 2 * γ h)
      = S x₀ y₀ z₀ := by
  unfold S
  simp only [key, sum_add_distrib]
  have e1 : ∑ i, ∑ j, ∑ h, α i * (2 * (F i j h * y₀ j * z₀ h)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    simp only [← mul_sum, hx i, mul_zero]
  have e2 : ∑ i, ∑ j, ∑ h, β j * (2 * (F i j h * x₀ i * z₀ h)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_congr rfl fun i _ => (mul_sum (s := univ) (f := fun h => 2 * (F i j h * x₀ i * z₀ h)) (β j)),
      ← mul_sum, ← sum_congr rfl fun i _ => mul_sum (s := univ) (f := fun h => F i j h * x₀ i * z₀ h) 2,
      ← mul_sum, hy j, mul_zero]
  have e3 : ∑ i, ∑ j, ∑ h, γ h * (2 * (F i j h * x₀ i * y₀ j)) = 0 := by
    have : ∀ i, ∑ j, ∑ h, γ h * (2 * (F i j h * x₀ i * y₀ j))
        = ∑ h, ∑ j, γ h * (2 * (F i j h * x₀ i * y₀ j)) := fun i => sum_comm
    rw [sum_congr rfl fun i _ => this i, sum_comm]
    refine sum_eq_zero fun h _ => ?_
    simp only [← mul_sum, hz h, mul_zero]
  rw [e1, e2, e3]; ring

lemma lift_decomp : ∀ x : ZMod 4, ∃ a : ZMod 4, x = ((red x).val : ZMod 4) + 2 * a := by decide

lemma two_mul_triple : ∀ (x y : ZMod 4) (b : ZMod 2),
    2 * (x * y * (b.val : ZMod 4)) = twice (red x * red y * b) := by decide

end CarryCodes.Fano

namespace CarryCodes

open Finset Fano

/-- Regrouping: `∑ F_{ijh} τ(uᵢ vⱼ wₕ) = ∑ₙ Φ̃(u(n), v(n), w(n))`. -/
lemma regroup {N : ℕ} (u : Fin 3 → Fin N → ZMod 4) (v : Fin 7 → Fin N → ZMod 4)
    (w : Fin 7 → Fin N → ZMod 4) :
    ∑ i, ∑ j, ∑ h, F i j h * dot (u i * v j) (w h)
      = ∑ n, S (fun i => u i n) (fun j => v j n) (fun h => w h n) := by
  calc ∑ i, ∑ j, ∑ h, F i j h * dot (u i * v j) (w h)
      = ∑ i, ∑ j, ∑ h, ∑ n, F i j h * u i n * v j n * w h n := by
        simp only [dot, mul_sum, Pi.mul_apply, mul_assoc]
    _ = ∑ i, ∑ j, ∑ n, ∑ h, F i j h * u i n * v j n * w h n :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm
    _ = ∑ i, ∑ n, ∑ j, ∑ h, F i j h * u i n * v j n * w h n :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ n, ∑ i, ∑ j, ∑ h, F i j h * u i n * v j n * w h n := sum_comm
    _ = _ := rfl

/-- **The single carry at three sites is not free.** The 49-term Fano dependency
`∑ₙ Aₙ ⊗ Cₙ ⊗ Dₙ = 0` over `𝔽₂` (`Fano.dependency`) has no lift mod 4: whatever lifts
`ãₙ, c̃ₙ, d̃ₙ` are chosen, `∑ₙ ãₙ ⊗ c̃ₙ ⊗ d̃ₙ ≠ 0` in `(ℤ/4)³ ⊗ (ℤ/4)⁷ ⊗ (ℤ/4)⁷`. -/
theorem no_lift_mod4 (a : Fin 49 → Fin 3 → ZMod 4) (c d : Fin 49 → Fin 7 → ZMod 4)
    (ha : ∀ n i, red (a n i) = A n i) (hc : ∀ n j, red (c n j) = C n j)
    (hd : ∀ n h, red (d n h) = D n h) :
    ¬ ∀ i j h, ∑ n, a n i * c n j * d n h = 0 := by
  intro hlift
  have hzero : ∑ i, ∑ j, ∑ h, F i j h * dot ((fun n => a n i) * fun n => c n j) (fun n => d n h) = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun h _ => by
      rw [← tensor_coord_eq_dot, hlift i j h, mul_zero]
  rw [regroup] at hzero
  have hn : ∀ n, S (fun i => a n i) (fun j => c n j) (fun h => d n h)
      = S (lift01 (A n)) (lift01 (C n)) (lift01 (D n)) := by
    intro n
    choose α hα using fun i => lift_decomp (a n i)
    choose β hβ using fun j => lift_decomp (c n j)
    choose γ hγ using fun h => lift_decomp (d n h)
    have e1 : (fun i => a n i) = fun i => lift01 (A n) i + 2 * α i := by
      funext i; rw [hα i, ha]; rfl
    have e2 : (fun j => c n j) = fun j => lift01 (C n) j + 2 * β j := by
      funext j; rw [hβ j, hc]; rfl
    have e3 : (fun h => d n h) = fun h => lift01 (D n) h + 2 * γ h := by
      funext h; rw [hγ h, hd]; rfl
    rw [e1, e2, e3]
    exact S_lift _ α _ β _ γ (sing_x n) (sing_y n) (sing_z n)
  rw [sum_congr rfl fun n _ => hn n, sum_values] at hzero
  exact absurd hzero (by decide)

/-- **`TwoCodeLift` is false.** The coordinate codes of the 49 Fano points (`N = 49`, `r = 3`,
`s = 7`) have no lifts mod 4 whose Schur-product span is saturated. -/
theorem not_twoCodeLift : ¬ TwoCodeLift := by
  intro hT
  obtain ⟨u, v, hu, hv, hsat⟩ := hT 49 3 7 (fun i n => A n i) (fun j n => C n j)
  obtain ⟨w, hw⟩ : ∃ w : Fin 7 → Fin 49 → ZMod 4, w = fun h n => lift01 (D n) h := ⟨_, rfl⟩
  have hdep : ∀ i j h, 2 * dot (u i * v j) (w h) = 0 := by
    intro i j h
    have : ∀ n, 2 * (u i n * v j n * w h n) = twice (A n i * C n j * D n h) := by
      intro n; rw [hw]; simp only [lift01]; rw [two_mul_triple, hu, hv]
    simp only [dot, mul_sum, Pi.mul_apply]
    rw [sum_congr rfl fun n _ => this n, ← twice_sum, dependency i j h]; rfl
  obtain ⟨δ, hδ⟩ := three_site_of_two_code u v w hsat hdep
  have hzero : ∑ i, ∑ j, ∑ h, F i j h * dot (u i * v j) (w h + 2 • δ h) = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun h _ => by
      rw [hδ i j h, mul_zero]
  rw [regroup] at hzero
  have hn : ∀ n, S (fun i => u i n) (fun j => v j n) (fun h => (w h + 2 • δ h) n)
      = S (lift01 (A n)) (lift01 (C n)) (lift01 (D n)) := by
    intro n
    choose α hα using fun i => lift_decomp (u i n)
    choose β hβ using fun j => lift_decomp (v j n)
    have hu' : (fun i => u i n) = fun i => lift01 (A n) i + 2 * α i := by
      funext i; rw [hα i, hu]; rfl
    have hv' : (fun j => v j n) = fun j => lift01 (C n) j + 2 * β j := by
      funext j; rw [hβ j, hv]; rfl
    have hw' : (fun h => (w h + 2 • δ h) n) = fun h => lift01 (D n) h + 2 * δ h n := by
      funext h; rw [hw]; simp [two_smul, two_mul]
    rw [hu', hv', hw']
    exact S_lift _ α _ β _ (fun h => δ h n) (sing_x n) (sing_y n) (sing_z n)
  rw [sum_congr rfl fun n _ => hn n, sum_values] at hzero
  exact absurd hzero (by decide)

end CarryCodes
