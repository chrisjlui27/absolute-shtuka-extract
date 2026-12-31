import OwnAbc.S09DualRestr

/-!
# Step 9, duality part 5: tensoring with a fixed integral tensor

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §9.

`S ≲ T ⇒ S ⊗ U ≲ T ⊗ U` for integral `T`, `U` (`mem_kron`): tensor each approximation of `S^{⊗n}` with the identity
on `U^{⊗n}`; the error is multiplied by `max |U^{⊗n}| ≤ (Σ|U|)^n`, absorbed by asking for a larger `C`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section rename
variable {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

/-- Loose approximations transport along leg-wise bijections of the alphabets. -/
theorem loose_rename {θ acc J H : ℝ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (eX : ∀ v, X v ≃ X' v) (eY : ∀ v, Y v ≃ Y' v)
    (hS : ∀ x, S x = S' fun v => eX v (x v)) (hT : ∀ y, T y = T' fun v => eY v (y v))
    (h : Loose θ acc J H S' T') : Loose θ acc J H S T := by
  obtain ⟨ι, _, A, c, Z, hcard, hc, hA, happ⟩ := h
  refine ⟨ι, _, fun i v a b => A i v (eX v a) (eY v b), c, fun x => Z fun v => eX v (x v), hcard, hc,
    fun i v a b => hA i v _ _, fun x => ?_⟩
  have e : ∀ i, appR (fun v a b => A i v (eX v a) (eY v b)) T x = appR (A i) T' fun v => eX v (x v) := by
    intro i
    unfold appR
    refine Fintype.sum_equiv (Equiv.piCongrRight eY) _ _ fun y => ?_
    simp only [hT, Equiv.piCongrRight_apply]
    rfl
  simp only [e, hS]
  exact happ _

end rename

section kron
variable {W : V → Type} [∀ v, Fintype (W v)]

open Classical in
/-- The matrix `A ⊗ id`. -/
def kronId (A : ∀ v, X v → Y v → ℤ) : ∀ v, X v × W v → Y v × W v → ℤ :=
  fun v a b => if a.2 = b.2 then A v a.1 b.1 else 0

open Classical in
theorem appR_kronId (A : ∀ v, X v → Y v → ℤ) (T : (∀ v, Y v) → ℚ) (U : (∀ v, W v) → ℚ) (x : ∀ v, X v × W v) :
    appR (kronId A) (tensorKroneckerProduct T U) x =
      appR A T (fun v => (x v).1) * (U fun v => (x v).2 : ℝ) := by
  unfold appR kronId tensorKroneckerProduct
  rw [← Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm
    (fun p : (∀ v, Y v) × (∀ v, W v) => (∏ v, ((if (x v).2 = p.2 v then A v (x v).1 (p.1 v) else 0 : ℤ) : ℝ)) *
      ((T p.1 * U p.2 : ℚ) : ℝ)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (fun v => (x v).2)]
  · simp only [if_true]
    push_cast
    ring
  · intro w _ hw
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hw
    rw [prod_eq_zero (mem_univ v) (by rw [if_neg (Ne.symm hv)]; simp), zero_mul]
  · intro h; exact absurd (mem_univ _) h


open Classical in
/-- Tensoring a loose approximation with a bounded integral tensor. -/
theorem loose_kron {θ acc J H MU : ℝ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, W v) → ℚ}
    (hU : Integral U) (hMU : ∀ w, |(U w : ℝ)| ≤ MU) (hH : 0 ≤ H) (h : Loose θ acc J H S T) :
    Loose θ (MU * acc) J H (tensorKroneckerProduct S U) (tensorKroneckerProduct T U) := by
  obtain ⟨ι, _, A, c, Z, hcard, hc, hA, happ⟩ := h
  choose u hu using hU
  refine ⟨ι, _, fun i => kronId (A i), c, fun x => Z (fun v => (x v).1) * u (fun v => (x v).2), hcard, hc,
    fun i v a b => ?_, fun x => ?_⟩
  · show (|((if a.2 = b.2 then A i v a.1 b.1 else 0 : ℤ) : ℝ)|) ≤ H
    split_ifs
    · exact hA i v _ _
    · simpa using hH
  · simp only [appR_kronId]
    have e : θ * (tensorKroneckerProduct S U x : ℝ) -
        ∑ i, c i * (appR (A i) T (fun v => (x v).1) * (U fun v => (x v).2 : ℝ)) -
        ((Z (fun v => (x v).1) * u (fun v => (x v).2) : ℤ) : ℝ) =
        (U fun v => (x v).2 : ℝ) * (θ * S (fun v => (x v).1) - ∑ i, c i * appR (A i) T (fun v => (x v).1) -
          Z (fun v => (x v).1)) := by
      unfold tensorKroneckerProduct
      push_cast
      rw [hu (fun v => (x v).2)]
      simp only [mul_sub, mul_sum, Rat.cast_intCast]
      congr 1
      · congr 1
        · ring
        · exact sum_congr rfl fun i _ => by ring
      · ring
    rw [e, abs_mul]
    exact mul_le_mul (hMU _) (happ _) (abs_nonneg _) ((abs_nonneg _).trans (hMU fun v => (x v).2))


theorem integral_kron {T : (∀ v, Y v) → ℚ} {U : (∀ v, W v) → ℚ} (hT : Integral T) (hU : Integral U) :
    Integral (tensorKroneckerProduct T U) := by
  intro x
  obtain ⟨a, ha⟩ := hT (fun v => (x v).1)
  obtain ⟨b, hb⟩ := hU (fun v => (x v).2)
  exact ⟨a * b, by simp [tensorKroneckerProduct, ha, hb]⟩

theorem tensorPower_kron (n : ℕ) (S : (∀ v, X v) → ℚ) (U : (∀ v, W v) → ℚ) (z : ∀ v, Fin n → X v × W v) :
    tensorPower n (tensorKroneckerProduct S U) z = tensorKroneckerProduct (tensorPower n S) (tensorPower n U)
      (fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v)) := by
  simp [tensorPower, tensorKroneckerProduct, prod_mul_distrib, Equiv.arrowProdEquivProdArrow]

/-- **Tensoring**: `S ≲ T ⇒ S ⊗ U ≲ T ⊗ U`. -/
theorem mem_kron [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, W v) → ℚ}
    (hT : Integral T) (hU : Integral U) (h : MemExpCondition memC S T) :
    MemExpCondition memC (tensorKroneckerProduct S U) (tensorKroneckerProduct T U) := by
  refine mem_of_loose (integral_kron hT hU) 1 le_rfl fun η hη => ?_
  obtain ⟨n₁, hn₁m, h1⟩ := h η hη
  obtain ⟨a1, ha1⟩ := memC_bound hn₁m
  set MU : ℝ := ∑ w, |(U w : ℝ)|
  have hMU0 : 0 ≤ MU := by positivity
  set lU := Real.log (MU + 1)
  have hlU : 0 ≤ lU := Real.log_nonneg (by linarith)
  refine ⟨|a1| * (2 + lU) ^ 3, fun C hC n hn θ => ?_⟩
  set C' := C + 1 + lU
  have hC' : 1 ≤ C' := by linarith
  have hC'3 : C' ^ 3 ≤ (2 + lU) ^ 3 * C ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) 3
  have hn1 : n₁ C' ≤ n := by
    have h0 := ha1 C' hC'
    have hp : 0 ≤ C' ^ 3 := by positivity
    have s1 : a1 * C' ^ 3 ≤ |a1| * ((2 + lU) ^ 3 * C ^ 3) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hp).trans (mul_le_mul_of_nonneg_left hC'3 (abs_nonneg _))
    nlinarith
  obtain ⟨J, hJ, hS⟩ := h1 C' hC' n hn1 θ
  have hMUn : ∀ w, |(tensorPower n U w : ℝ)| ≤ MU ^ n := fun w => by
    rw [← sum_abs_pow]
    exact single_le_sum (f := fun w => |(tensorPower n U w : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ w)
  have hk := loose_kron (integral_pow hU n) hMUn zero_le_one (loose_of_sign hS)
  have hr := loose_rename (S := tensorPower n (tensorKroneckerProduct S U))
    (T := tensorPower n (tensorKroneckerProduct T U))
    (fun v => Equiv.arrowProdEquivProdArrow _ _ _) (fun v => Equiv.arrowProdEquivProdArrow _ _ _)
    (tensorPower_kron n S U) (tensorPower_kron n T U) hk
  refine loose_mono hr ?_ hJ (by simp)
  have hMn : MU ^ n ≤ Real.exp (lU * n) := by
    calc MU ^ n ≤ (MU + 1) ^ n := pow_le_pow_left₀ hMU0 (by linarith) n
      _ = Real.exp (lU * n) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
  calc MU ^ n * Real.exp (-C' * n) ≤ Real.exp (lU * n) * Real.exp (-C' * n) := by gcongr
    _ = Real.exp (-(C + 1) * n) := by rw [← Real.exp_add]; congr 1; simp only [C']; ring

end kron

end OwnAbc.Step9.Dual
