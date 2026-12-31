import OwnAbc.S09DualMem

/-!
# Step 9, duality part 4: restrictions are cheaper

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §9.

If `S` is a rational restriction of an integral `T`, then `S ≲ T` (`mem_of_restr`): clear denominators,
`S^{⊗n} = q^{-n|V|} A^{⊗n}(T^{⊗n})` exactly, and the weight `θ q^{-n|V|}` splits into its integer part (an integer
multiple of an integer-valued tensor, so it goes to `Z`) and its fractional part (a weight in `[0, 1)`).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

/-- Leg-wise tensor power of integer matrices. -/
def powM (n : ℕ) (A : ∀ v, X v → Y v → ℤ) : ∀ v, (Fin n → X v) → (Fin n → Y v) → ℤ :=
  fun v a b => ∏ i, A v (a i) (b i)

theorem appR_powM (n : ℕ) (A : ∀ v, X v → Y v → ℤ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin n → X v) :
    appR (powM n A) (tensorPower n T) z = ∏ i, appR A T (fun v => z v i) := by
  unfold appR powM tensorPower
  rw [Finset.prod_univ_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun y => ?_
  simp only [Equiv.piComm, Equiv.coe_fn_mk, Function.swap]
  push_cast
  rw [prod_mul_distrib, prod_comm]

theorem appR_int {T : (∀ v, Y v) → ℚ} (hT : Integral T) (A : ∀ v, X v → Y v → ℤ) (x : ∀ v, X v) :
    ∃ m : ℤ, appR A T x = m := by
  choose t ht using hT
  refine ⟨intApp A t x, ?_⟩
  unfold appR intApp
  push_cast
  refine sum_congr rfl fun y _ => ?_
  rw [ht y, Rat.cast_intCast]

/-- A rational restriction with denominators cleared. -/
theorem restr_int {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsRationalTensorRestriction S T) :
    ∃ (r : ℝ) (A : ∀ v, X v → Y v → ℤ), ∀ x, (S x : ℝ) = r * appR A T x := by
  obtain ⟨A, hA⟩ := h
  set q : ℕ := ∏ v, ∏ a, ∏ b, (A v a b).den
  have hq : 0 < q := prod_pos fun v _ => prod_pos fun a _ => prod_pos fun b _ => Rat.den_pos _
  have hint : ∀ v a b, ∃ m : ℤ, (q : ℚ) * A v a b = m := by
    intro v a b
    have h1 : (A v a b).den ∣ ∏ b', (A v a b').den := dvd_prod_of_mem (fun b' => (A v a b').den) (mem_univ b)
    have h2 : (∏ b', (A v a b').den) ∣ ∏ a', ∏ b', (A v a' b').den :=
      dvd_prod_of_mem (fun a' => ∏ b', (A v a' b').den) (mem_univ a)
    have h3 : (∏ a', ∏ b', (A v a' b').den) ∣ q :=
      dvd_prod_of_mem (fun v' => ∏ a', ∏ b', (A v' a' b').den) (mem_univ v)
    obtain ⟨k, hk⟩ := h1.trans (h2.trans h3)
    refine ⟨(A v a b).num * k, ?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose m hm using hint
  refine ⟨((q : ℝ) ^ Fintype.card V)⁻¹, m, fun x => ?_⟩
  rw [hA x]
  unfold applyTensorMaps appR
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc]
  congr 1
  have : ∀ v, ((A v (x v) (y v) : ℚ) : ℝ) = ((q : ℝ))⁻¹ * (m v (x v) (y v) : ℝ) := by
    intro v
    have h1 := hm v (x v) (y v)
    have hq' : (q : ℝ) ≠ 0 := by positivity
    have h2 : (((q : ℚ) * A v (x v) (y v) : ℚ) : ℝ) = ((m v (x v) (y v) : ℚ) : ℝ) := congrArg _ h1
    push_cast at h2
    field_simp
    linarith
  simp only [this, prod_mul_distrib, prod_const, card_univ, inv_pow]


/-- **Restrictions are cheaper**: a rational restriction of an integral tensor is `≲` it. -/
theorem mem_of_restr [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T)
    (h : IsRationalTensorRestriction S T) : MemExpCondition memC S T := by
  obtain ⟨r, A, hA⟩ := restr_int h
  set M : ℝ := ∑ v, ∑ a, ∑ b, (|A v a b| : ℝ) + 1
  have hAM : ∀ v a b, (|A v a b| : ℝ) ≤ M := by
    intro v a b
    have h1 := single_le_sum (f := fun b => (|A v a b| : ℝ)) (fun _ _ => abs_nonneg _) (mem_univ b)
    have h2 := single_le_sum (f := fun a => ∑ b, (|A v a b| : ℝ)) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (mem_univ a)
    have h3 := single_le_sum (f := fun v => ∑ a, ∑ b, (|A v a b| : ℝ))
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ v)
    linarith
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ v, ∑ a, ∑ b, (|A v a b| : ℝ) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine mem_of_loose hT M hM1 fun η hη => ⟨0, fun C _ n _ θ => ?_⟩
  have hint := fun z => appR_int (integral_pow hT n) (powM n A) z
  choose m hm using hint
  set c := θ * r ^ n
  refine ⟨Unit, inferInstance, fun _ => powM n A, fun _ => Int.fract c, fun z => ⌊c⌋ * m z, ?_, fun _ => ?_,
    fun _ v a b => ?_, fun z => ?_⟩
  · simp only [Fintype.card_unit, Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  · rw [abs_of_nonneg (Int.fract_nonneg c)]
    exact (Int.fract_lt_one c).le
  · unfold powM
    push_cast
    rw [abs_prod]
    calc ∏ i, |(A v (a i) (b i) : ℝ)| ≤ ∏ _i : Fin n, M := by
          gcongr with i _
          exact hAM v (a i) (b i)
      _ = M ^ n := by rw [prod_const, card_univ, Fintype.card_fin]
  · have hS : (tensorPower n S z : ℝ) = r ^ n * appR (powM n A) (tensorPower n T) z := by
      rw [appR_powM]
      unfold tensorPower
      push_cast
      simp only [hA]
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    have e : θ * (tensorPower n S z : ℝ) - ∑ _i : Unit, Int.fract c * appR (powM n A) (tensorPower n T) z -
        ((⌊c⌋ * m z : ℤ) : ℝ) = 0 := by
      rw [hS, hm z]
      simp only [Fintype.sum_unique]
      push_cast
      have := Int.floor_add_fract c
      simp only [c] at this ⊢
      linear_combination (-(m z : ℝ)) * this
    rw [e, abs_zero]
    positivity

end OwnAbc.Step9.Dual
