import OwnAbc.S09DualBits

/-!
# Step 9, duality part 2: composing approximations at a fixed power

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §9.

If `θ S ≈ Σ c_i A_i(T) + Z` and, for every weight `c` in `[-1, 1]`, `c T ≈ Σ d_k B_k(U) + Z'`, then pushing the
second approximation through each `A_i` gives `θ S ≈ Σ c_i d_k (A_i ∘ B_k)(U) + integer`, with the error of the
second multiplied by the size of `A_i` (`loose_trans`). Everything here is at one fixed tensor power.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

variable {V : Type} {X Y W : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (W v)]

/-- Leg-wise product of integer matrices. -/
def comp (A : ∀ v, X v → Y v → ℤ) (B : ∀ v, Y v → W v → ℤ) : ∀ v, X v → W v → ℤ :=
  fun v a c => ∑ b, A v a b * B v b c

/-- Integer restriction applied to an integer-valued function. -/
def intApp (A : ∀ v, X v → Y v → ℤ) (Z : (∀ v, Y v) → ℤ) (x : ∀ v, X v) : ℤ :=
  ∑ y : ∀ v, Y v, (∏ v, A v (x v) (y v)) * Z y

theorem appR_comp (A : ∀ v, X v → Y v → ℤ) (B : ∀ v, Y v → W v → ℤ) (U : (∀ v, W v) → ℚ) (x : ∀ v, X v) :
    appR (comp A B) U x = ∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * appR B U y := by
  unfold appR comp
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  push_cast
  rw [Finset.prod_univ_sum, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib]
  ring

theorem abs_prod_le {H : ℝ} (A : ∀ v, X v → Y v → ℤ) (hA : ∀ v a b, (|A v a b| : ℝ) ≤ H) (x : ∀ v, X v)
    (y : ∀ v, Y v) : |∏ v, (A v (x v) (y v) : ℝ)| ≤ H ^ Fintype.card V := by
  rw [abs_prod, ← Finset.card_univ, ← prod_const]
  gcongr with v _
  exact hA v (x v) (y v)

theorem abs_comp_le {H H' K : ℝ} (A : ∀ v, X v → Y v → ℤ) (B : ∀ v, Y v → W v → ℤ)
    (hA : ∀ v a b, (|A v a b| : ℝ) ≤ H) (hB : ∀ v a b, (|B v a b| : ℝ) ≤ H') (hH : 0 ≤ H) (hH' : 0 ≤ H')
    (hK : ∀ v, (Fintype.card (Y v) : ℝ) ≤ K) (v : V) (a : X v) (c : W v) :
    (|comp A B v a c| : ℝ) ≤ H * H' * K := by
  unfold comp
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b, |(A v a b : ℝ) * B v b c| ≤ ∑ _b : Y v, H * H' := by
        refine sum_le_sum fun b _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hA v a b) (hB v b c) (abs_nonneg _) hH
    _ = Fintype.card (Y v) * (H * H') := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ K * (H * H') := mul_le_mul_of_nonneg_right (hK v) (mul_nonneg hH hH')
    _ = H * H' * K := by ring


/-- Pushing an approximation of `c T` through an integer restriction `A`. -/
theorem loose_push {c acc' J' H' HA K : ℝ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, W v) → ℚ}
    (A : ∀ v, X v → Y v → ℤ) (hA : ∀ v a b, (|A v a b| : ℝ) ≤ HA) (hHA : 0 ≤ HA) (hH' : 0 ≤ H')
    (hK : ∀ v, (Fintype.card (Y v) : ℝ) ≤ K) (h : Loose c acc' J' H' T U) :
    ∃ (ι : Type) (_ : Fintype ι) (B : ι → ∀ v, X v → W v → ℤ) (d : ι → ℝ) (Z : (∀ v, X v) → ℤ),
      (Fintype.card ι : ℝ) ≤ J' ∧ (∀ k, |d k| ≤ 1) ∧ (∀ k v a b, (|B k v a b| : ℝ) ≤ HA * H' * K) ∧
      ∀ x, |c * appR A T x - ∑ k, d k * appR (B k) U x - Z x| ≤
        Fintype.card (∀ v, Y v) * (HA ^ Fintype.card V * acc') := by
  obtain ⟨ι, _, B, d, Z, hcard, hd, hB, happ⟩ := h
  refine ⟨ι, _, fun k => comp A (B k), d, intApp A Z, hcard, hd,
    fun k => abs_comp_le A (B k) hA (hB k) hHA hH' hK, fun x => ?_⟩
  have e : c * appR A T x - ∑ k, d k * appR (comp A (B k)) U x - (intApp A Z x : ℝ) =
      ∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) *
        (c * T y - ∑ k, d k * appR (B k) U y - Z y) := by
    simp only [appR_comp, intApp]
    unfold appR
    push_cast
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm (s := (univ : Finset ι))]
    congr 1
    · congr 1
      · exact sum_congr rfl fun y _ => by ring
      · exact sum_congr rfl fun y _ => sum_congr rfl fun k _ => sum_congr rfl fun z _ => by ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ y : ∀ v, Y v, |(∏ v, (A v (x v) (y v) : ℝ)) * (c * T y - ∑ k, d k * appR (B k) U y - Z y)|
      ≤ ∑ _y : ∀ v, Y v, HA ^ Fintype.card V * acc' := by
        refine sum_le_sum fun y _ => ?_
        rw [abs_mul]
        exact mul_le_mul (abs_prod_le A hA x y) (happ y) (abs_nonneg _) (by positivity)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]


/-- **Transitivity at a fixed power.** -/
theorem loose_trans {θ acc J H acc' J' H' K : ℝ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {U : (∀ v, W v) → ℚ} (hH : 0 ≤ H) (hH' : 0 ≤ H') (hacc' : 0 ≤ acc') (hJ' : 0 ≤ J')
    (hK : ∀ v, (Fintype.card (Y v) : ℝ) ≤ K)
    (h : Loose θ acc J H S T) (h' : ∀ c : ℝ, |c| ≤ 1 → Loose c acc' J' H' T U) :
    Loose θ (acc + J * (Fintype.card (∀ v, Y v) * (H ^ Fintype.card V * acc'))) (J * J') (H * H' * K) S U := by
  obtain ⟨ι, _, A, c, Z, hcard, hc, hA, happ⟩ := h
  choose ι' inst B d Z' hcard' hd hB happ' using
    fun i => loose_push (A i) (hA i) hH hH' hK (h' (c i) (hc i))
  set E := (Fintype.card (∀ v, Y v) : ℝ) * (H ^ Fintype.card V * acc') with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨Σ i, ι' i, inferInstance, fun p => B p.1 p.2, fun p => d p.1 p.2, fun x => Z x + ∑ i, Z' i x,
    ?_, fun p => hd p.1 p.2, fun p => hB p.1 p.2, fun x => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum]
    calc ∑ i, (Fintype.card (ι' i) : ℝ) ≤ ∑ _i : ι, J' := sum_le_sum fun i _ => hcard' i
      _ = Fintype.card ι * J' := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ J * J' := mul_le_mul_of_nonneg_right hcard hJ'
  · have e : θ * S x - ∑ p : Σ i, ι' i, d p.1 p.2 * appR (B p.1 p.2) U x - ((Z x + ∑ i, Z' i x : ℤ) : ℝ) =
        (θ * S x - ∑ i, c i * appR (A i) T x - Z x) +
          ∑ i, (c i * appR (A i) T x - ∑ k, d i k * appR (B i k) U x - Z' i x) := by
      rw [Fintype.sum_sigma]
      push_cast
      simp only [sum_sub_distrib]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (happ x) ((abs_sum_le_sum_abs _ _).trans ?_))
    calc ∑ i, |c i * appR (A i) T x - ∑ k, d i k * appR (B i k) U x - Z' i x| ≤ ∑ _i : ι, E :=
          sum_le_sum fun i _ => happ' i x
      _ = Fintype.card ι * E := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ J * E := mul_le_mul_of_nonneg_right hcard hE0

theorem loose_mono {θ acc acc' J J' H H' : ℝ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : Loose θ acc J H S T) (ha : acc ≤ acc') (hJ : J ≤ J') (hH : H ≤ H') : Loose θ acc' J' H' S T := by
  obtain ⟨ι, _, A, c, Z, hcard, hc, hA, happ⟩ := h
  exact ⟨ι, _, A, c, Z, hcard.trans hJ, hc, fun i v a b => (hA i v a b).trans hH, fun x => (happ x).trans ha⟩

theorem sign_abs_le (s : SignType) : |(((s : ℤ) : ℝ))| ≤ 1 := by cases s <;> simp

theorem sign_cast (s : SignType) : (((s : ℤ) : ℝ)) = (s : ℝ) := by cases s <;> simp

/-- The release's signed dyadic format is a loose approximation with entries at most `1`. -/
theorem loose_of_sign {θ acc : ℝ} {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : SignTypeCardCondition θ acc J S T) : Loose θ acc J 1 S T := by
  obtain ⟨A, e, Z, h⟩ := h
  refine ⟨Fin J, inferInstance, fun j v a b => (A j v a b : ℤ), fun j => (2 ^ e j)⁻¹, Z, by simp,
    fun j => ?_, fun j v a b => ?_, fun x => ?_⟩
  · rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  · exact sign_abs_le _
  · have : ∀ j, (cardInProof_7 (A j) T x : ℝ) / 2 ^ e j =
        (2 ^ e j)⁻¹ * appR (fun v a b => (A j v a b : ℤ)) T x := by
      intro j
      rw [cardInProof_7_eq, div_eq_inv_mul]
      congr 1
      unfold appR
      refine sum_congr rfl fun y _ => ?_
      congr 1
      refine prod_congr rfl fun v _ => ?_
      exact (sign_cast _).symm
    simpa only [this] using h x

end OwnAbc.Step9.Dual
