import OwnAbc.S09DualKron

/-!
# Step 9, duality part 6: exact small approximations and products of approximations

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §9.

* `loose_exact`: any `S` is exactly a sum of `#X` rank-one sign restrictions of a nonzero integral `T`
  (weights' integer parts go to `Z`).
* `loose_prod`: approximations of `S₁` by `T₁` and of every `c S₂` by `T₂` give one of `S₁ ⊗ S₂` by `T₁ ⊗ T₂`
  (integral `S₂`, `T₁`).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

open Classical in
/-- **Exact approximation** by rank-one pieces. -/
theorem loose_exact (θ : ℝ) (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : Integral T) (y₀ : ∀ v, Y v)
    (hy₀ : T y₀ ≠ 0) : Loose θ 0 (Fintype.card (∀ v, X v)) 1 S T := by
  obtain ⟨t, ht⟩ := hT y₀
  have ht0 : (t : ℝ) ≠ 0 := by
    intro h; apply hy₀; rw [ht]; exact_mod_cast h
  set g : (∀ v, X v) → ℝ := fun x => θ * S x / t
  have happ : ∀ x₀ x : ∀ v, X v, appR (fun v a b => if a = x₀ v ∧ b = y₀ v then (1 : ℤ) else 0) T x =
      if x = x₀ then (t : ℝ) else 0 := by
    intro x₀ x
    unfold appR
    have : ∀ y : ∀ v, Y v, (∏ v, (((if x v = x₀ v ∧ y v = y₀ v then (1 : ℤ) else 0 : ℤ)) : ℝ)) =
        if x = x₀ ∧ y = y₀ then 1 else 0 := by
      intro y
      push_cast
      rw [prod_ite_zero, prod_const_one]
      congr 1
      simp only [mem_univ, true_implies, funext_iff]
      exact propext ⟨fun h => ⟨fun v => (h v).1, fun v => (h v).2⟩, fun h v => ⟨h.1 v, h.2 v⟩⟩
    simp only [this, ite_mul, one_mul, zero_mul]
    by_cases hx : x = x₀ <;> simp [hx, ht]
  refine ⟨∀ v, X v, inferInstance, fun x₀ v a b => if a = x₀ v ∧ b = y₀ v then 1 else 0,
    fun x₀ => Int.fract (g x₀), fun x => ⌊g x⌋ * t, le_rfl, fun x₀ => ?_, fun x₀ v a b => ?_, fun x => ?_⟩
  · rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
  · show |((if a = x₀ v ∧ b = y₀ v then (1 : ℤ) else 0 : ℤ) : ℝ)| ≤ 1
    split_ifs <;> simp
  · simp only [happ, mul_ite, mul_zero]
    rw [sum_ite_eq univ x, if_pos (mem_univ _)]
    have h1 := Int.floor_add_fract (g x)
    have h2 : θ * (S x : ℝ) = g x * t := by simp only [g]; field_simp
    push_cast
    rw [h2, abs_nonpos_iff]
    linear_combination (-(t : ℝ)) * h1


section prod
variable {X₂ Y₂ : V → Type} [∀ v, Fintype (X₂ v)] [∀ v, Fintype (Y₂ v)]

/-- Leg-wise Kronecker product of integer matrices. -/
def kronM (A : ∀ v, X v → Y v → ℤ) (B : ∀ v, X₂ v → Y₂ v → ℤ) : ∀ v, X v × X₂ v → Y v × Y₂ v → ℤ :=
  fun v a b => A v a.1 b.1 * B v a.2 b.2

theorem appR_kronM (A : ∀ v, X v → Y v → ℤ) (B : ∀ v, X₂ v → Y₂ v → ℤ) (T : (∀ v, Y v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) (x : ∀ v, X v × X₂ v) :
    appR (kronM A B) (tensorKroneckerProduct T T₂) x =
      appR A T (fun v => (x v).1) * appR B T₂ (fun v => (x v).2) := by
  unfold appR kronM tensorKroneckerProduct
  rw [← Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm
    (fun p : (∀ v, Y v) × (∀ v, Y₂ v) => (∏ v, ((A v (x v).1 (p.1 v) * B v (x v).2 (p.2 v) : ℤ) : ℝ)) *
      ((T p.1 * T₂ p.2 : ℚ) : ℝ)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y₂ _ => ?_
  push_cast
  rw [prod_mul_distrib]
  ring

theorem prod_alg {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)] (θ S S₂ Z ss : ℝ)
    (a c Z' mm : ι → ℝ) (b d : ∀ i, κ i → ℝ) (ha : ∀ i, mm i = a i) (hs : ss = S₂) :
    θ * (S * S₂) - ∑ i, ∑ j, d i j * (a i * b i j) - (Z * ss + ∑ i, mm i * Z' i) =
      S₂ * (θ * S - ∑ i, c i * a i - Z) + ∑ i, a i * (c i * S₂ - ∑ j, d i j * b i j - Z' i) := by
  rw [hs]
  simp only [ha]
  have h1 : S₂ * ∑ i, c i * a i = ∑ i, a i * (c i * S₂) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have h2 : ∀ i, a i * ∑ j, d i j * b i j = ∑ j, d i j * (a i * b i j) := fun i => by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h3 : ∑ i, a i * (c i * S₂ - ∑ j, d i j * b i j - Z' i) =
      ∑ i, a i * (c i * S₂) - ∑ i, ∑ j, d i j * (a i * b i j) - ∑ i, a i * Z' i := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← h2 i]; ring
  rw [h3]
  linear_combination h1

/-- **Product of approximations.** -/
theorem loose_prod {θ acc₁ J₁ H₁ acc₂ J₂ H₂ M₂ : ℝ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S₂ : (∀ v, X₂ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ} (hT : Integral T) (hS₂ : Integral S₂)
    (hM₂ : ∀ x, |(S₂ x : ℝ)| ≤ M₂) (hM0 : 0 ≤ M₂) (hH₁ : 0 ≤ H₁) (hacc₂ : 0 ≤ acc₂) (hJ₂ : 0 ≤ J₂)
    (h : Loose θ acc₁ J₁ H₁ S T) (h₂ : ∀ c : ℝ, |c| ≤ 1 → Loose c acc₂ J₂ H₂ S₂ T₂) :
    Loose θ (M₂ * acc₁ + J₁ * (H₁ ^ Fintype.card V * (∑ y, |(T y : ℝ)|) * acc₂)) (J₁ * J₂) (H₁ * H₂)
      (tensorKroneckerProduct S S₂) (tensorKroneckerProduct T T₂) := by
  obtain ⟨ι, _, A, c, Z, hcard, hc, hA, happ⟩ := h
  choose κ inst B d Z' hcard' hd hB happ' using fun i => h₂ (c i) (hc i)
  choose s hs using hS₂
  choose m hm using fun i x => appR_int hT (A i) x
  set E := H₁ ^ Fintype.card V * (∑ y, |(T y : ℝ)|) * acc₂ with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨Σ i, κ i, inferInstance, fun p => kronM (A p.1) (B p.1 p.2), fun p => d p.1 p.2,
    fun x => Z (fun v => (x v).1) * s (fun v => (x v).2) + ∑ i, m i (fun v => (x v).1) * Z' i (fun v => (x v).2),
    ?_, fun p => hd p.1 p.2, fun p v a b => ?_, fun x => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum]
    calc ∑ i, (Fintype.card (κ i) : ℝ) ≤ ∑ _i : ι, J₂ := sum_le_sum fun i _ => hcard' i
      _ = Fintype.card ι * J₂ := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ J₁ * J₂ := mul_le_mul_of_nonneg_right hcard hJ₂
  · show |((A p.1 v a.1 b.1 * B p.1 p.2 v a.2 b.2 : ℤ) : ℝ)| ≤ H₁ * H₂
    push_cast
    rw [abs_mul]
    exact mul_le_mul (hA _ _ _ _) (hB _ _ _ _ _) (abs_nonneg _) hH₁
  · set x₁ : ∀ v, X v := fun v => (x v).1
    set x₂ : ∀ v, X₂ v := fun v => (x v).2
    simp only [appR_kronM]
    have e : θ * (tensorKroneckerProduct S S₂ x : ℝ) -
        ∑ p : Σ i, κ i, d p.1 p.2 * (appR (A p.1) T x₁ * appR (B p.1 p.2) T₂ x₂) -
        ((Z x₁ * s x₂ + ∑ i, m i x₁ * Z' i x₂ : ℤ) : ℝ) =
        (S₂ x₂ : ℝ) * (θ * S x₁ - ∑ i, c i * appR (A i) T x₁ - Z x₁) +
          ∑ i, appR (A i) T x₁ * (c i * S₂ x₂ - ∑ j, d i j * appR (B i j) T₂ x₂ - Z' i x₂) := by
      rw [Fintype.sum_sigma]
      have hk : (tensorKroneckerProduct S S₂ x : ℝ) = (S x₁ : ℝ) * (S₂ x₂ : ℝ) := by
        simp [tensorKroneckerProduct, x₁, x₂]
      rw [hk]
      push_cast
      exact prod_alg _ _ _ _ _ _ _ _ _ _ _ (fun i => (hm i x₁).symm) (by rw [hs x₂, Rat.cast_intCast])
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans ?_))
    · rw [abs_mul]; exact mul_le_mul (hM₂ _) (happ _) (abs_nonneg _) hM0
    · calc ∑ i, |appR (A i) T x₁ * (c i * S₂ x₂ - ∑ j, d i j * appR (B i j) T₂ x₂ - Z' i x₂)|
          ≤ ∑ _i : ι, E := by
            refine sum_le_sum fun i _ => ?_
            rw [abs_mul, hE]
            exact mul_le_mul (abs_appR_le (A i) (hA i) T x₁) (happ' i x₂) (abs_nonneg _) (by positivity)
        _ = Fintype.card ι * E := by rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ J₁ * E := mul_le_mul_of_nonneg_right hcard hE0

end prod

end OwnAbc.Step9.Dual
