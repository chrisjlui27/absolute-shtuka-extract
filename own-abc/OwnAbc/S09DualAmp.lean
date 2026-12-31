import OwnAbc.S09DualRank

/-!
# Step 9, duality part 15: amplification

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §10.

If for every `η > 0` some power satisfies `S^{⊗m} ≲ GHZ_J ⊗ T^{⊗m}` with `J ≤ e^{ηm}`, then `S ≲ T`.
A GHZ factor costs only a count: `(GHZ_J ⊗ U)^{⊗k}` splits into `J^k` slices, each an integer restriction of
`U^{⊗k}` (`loose_ghz`); powers of powers are powers (`tp_mul`), and a leftover power `S^{⊗r}`, `r < m`, is
approximated exactly by rank-one pieces (`loose_exact`).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

/-- Slices of a power of `GHZ_J ⊗ U`. -/
theorem appR_ghz [Nonempty V] {k J : ℕ} (A : ∀ v, X v → (Fin k → Fin J × Y v) → ℤ) (U : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) :
    appR A (tensorPower k (tensorKroneckerProduct (ghz V J) U)) x =
      ∑ j : Fin k → Fin J, appR (fun v a b => A v a fun l => (j l, b l)) (tensorPower k U) x := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  unfold appR
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p : (Fin k → Fin J) × (∀ v, Fin k → Y v) => fun v l => (p.1 l, p.2 v l))
    ?_ _ _ ?_ ?_
  · rintro ⟨j, b⟩ ⟨j', b'⟩ e
    simp only [Prod.mk.injEq]
    refine ⟨funext fun l => ?_, funext fun v => funext fun l => ?_⟩
    · exact congrArg Prod.fst (congrFun (congrFun e v₀) l)
    · exact congrArg Prod.snd (congrFun (congrFun e v) l)
  · intro y hy
    have : tensorPower k (tensorKroneckerProduct (ghz V J) U) y = 0 := by
      by_contra hc
      apply hy
      refine ⟨(fun l => (y v₀ l).1, fun v l => (y v l).2), funext fun v => funext fun l => ?_⟩
      have h1 := prod_ne_zero_iff.1 hc l (mem_univ l)
      simp only [tensorKroneckerProduct, ghz, equalityTensor] at h1
      have h2 := left_ne_zero_of_mul h1
      have h3 : ∀ u ∈ univ, ∀ v ∈ univ, (y u l).1 = (y v l).1 := by
        by_contra h4; exact h2 (if_neg h4)
      show ((y v₀ l).1, (y v l).2) = y v l
      exact Prod.ext (h3 v₀ (mem_univ _) v (mem_univ _)) rfl
    rw [this, Rat.cast_zero, mul_zero]
  · rintro ⟨j, b⟩
    congr 1
    congr 1
    unfold tensorPower tensorKroneckerProduct ghz equalityTensor
    refine prod_congr rfl fun l _ => ?_
    simp

/-- **A GHZ factor costs only a count.** -/
theorem loose_ghz [Nonempty V] {θ acc K H : ℝ} {k J : ℕ} {S : (∀ v, X v) → ℚ} {U : (∀ v, Y v) → ℚ}
    (h : Loose θ acc K H S (tensorPower k (tensorKroneckerProduct (ghz V J) U))) :
    Loose θ acc (K * J ^ k) H S (tensorPower k U) := by
  obtain ⟨ι, _, A, c, Z, hcard, hc, hA, hZ⟩ := h
  refine ⟨ι × (Fin k → Fin J), inferInstance, fun p v a b => A p.1 v a fun l => (p.2 l, b l), fun p => c p.1, Z,
    ?_, fun p => hc p.1, fun p v a b => hA _ _ _ _, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  · have e : ∑ p : ι × (Fin k → Fin J), c p.1 * appR (fun v a b => A p.1 v a fun l => (p.2 l, b l))
        (tensorPower k U) x = ∑ i, c i * appR (A i) (tensorPower k (tensorKroneckerProduct (ghz V J) U)) x := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [appR_ghz, mul_sum]
    rw [e]
    exact hZ x

/-- Words of words. -/
def eMul (k m : ℕ) (A : Type) : (Fin k → Fin m → A) ≃ (Fin (k * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem tp_mul (k m : ℕ) (S : (∀ v, X v) → ℚ) (z : ∀ v, Fin k → Fin m → X v) :
    tensorPower k (tensorPower m S) z = tensorPower (k * m) S (fun v => eMul k m (X v) (z v)) := by
  unfold tensorPower
  rw [← Fintype.prod_equiv finProdFinEquiv (fun p : Fin k × Fin m => S fun v => z v p.1 p.2) _ (fun p => by
    simp [eMul, Equiv.arrowCongr_apply]; rfl)]
  rw [Fintype.prod_prod_type]

/-- Concatenation of words. -/
def eAdd (a b : ℕ) (A : Type) : (Fin a → A) × (Fin b → A) ≃ (Fin (a + b) → A) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr finSumFinEquiv (Equiv.refl A))

theorem tp_add (a b : ℕ) (S : (∀ v, X v) → ℚ) (z : ∀ v, (Fin a → X v) × (Fin b → X v)) :
    tensorKroneckerProduct (tensorPower a S) (tensorPower b S) z =
      tensorPower (a + b) S (fun v => eAdd a b (X v) (z v)) := by
  unfold tensorPower tensorKroneckerProduct
  rw [← Fintype.prod_equiv finSumFinEquiv (fun p : Fin a ⊕ Fin b => S fun v => Sum.elim (z v).1 (z v).2 p) _
    (fun p => by simp [eAdd, Equiv.arrowCongr_apply]; rfl)]
  rw [Fintype.prod_sum_type]
  rfl

/-- **Amplification**, integral case. -/
theorem amp_int [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : Integral S) (hT : Integral T)
    (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      MemExpCondition memC (tensorPower m S) (tensorKroneckerProduct (ghz V J) (tensorPower m T))) :
    MemExpCondition memC S T := by
  refine mem_of_loose hT 1 le_rfl fun η hη => ?_
  obtain ⟨m, J, hm, hJ, hmem⟩ := h (η / 4) (by positivity)
  obtain ⟨n₀, hn₀, H⟩ := hmem (η / 4) (by positivity)
  obtain ⟨a₀, ha₀⟩ := memC_bound hn₀
  set Ms : ℝ := ∑ x, |(S x : ℝ)| + 1 with hMs
  have hMs1 : 1 ≤ Ms := by
    have : 0 ≤ ∑ x, |(S x : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
    linarith
  set M₂ : ℝ := Ms ^ m with hM₂
  have hM₂1 : 1 ≤ M₂ := one_le_pow₀ hMs1
  set L : ℝ := Real.log M₂ with hL_def
  have hL : 0 ≤ L := Real.log_nonneg hM₂1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set D : ℝ := 2 * m + L + 1 with hD_def
  have hD : 1 ≤ D := by linarith
  set Cx : ℝ := Fintype.card (∀ v, X v) + 1 with hCx_def
  have hCx : 1 ≤ Cx := by
    have : (0 : ℝ) ≤ Fintype.card (∀ v, X v) := Nat.cast_nonneg _
    linarith
  set N₁ : ℝ := 2 * m * Real.log Cx / η with hN₁_def
  have hN₁ : 0 ≤ N₁ := by have := Real.log_nonneg hCx; positivity
  refine ⟨m * (8 * |a₀| * D ^ 3) + 2 * m + N₁ + 1, fun C hC N hN θ => ?_⟩
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hNa : m * (8 * |a₀| * D ^ 3) * C ^ 3 + 2 * m + N₁ + 1 ≤ N := by
    have e : (m * (8 * |a₀| * D ^ 3) + 2 * m + N₁ + 1) * C ^ 3 =
        m * (8 * |a₀| * D ^ 3) * C ^ 3 + (2 * m + N₁ + 1) * C ^ 3 := by ring
    have := mul_le_mul_of_nonneg_left hC3 (show (0 : ℝ) ≤ 2 * m + N₁ + 1 by positivity)
    linarith
  set k := N / m with hk_def
  set r := N % m with hr_def
  have hkr : N = k * m + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod N m).symm
  have hr : r < m := Nat.mod_lt _ hm
  have hNr : (N : ℝ) = k * m + r := by exact_mod_cast hkr
  have hrm : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hk0' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set X₀ : ℝ := 8 * |a₀| * D ^ 3 * C ^ 3 with hX₀
  have hX₀0 : 0 ≤ X₀ := by positivity
  have hkbig : X₀ + 1 < k := by
    have h5 : (X₀ + 2) * m < (k + 1) * m := by
      have : (N : ℝ) < (k + 1) * m := by rw [hNr]; linarith
      have e : (X₀ + 2) * m = m * (8 * |a₀| * D ^ 3) * C ^ 3 + 2 * m := by rw [hX₀]; ring
      linarith
    have := lt_of_mul_lt_mul_right h5 (by positivity)
    linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  set C' : ℝ := (C + 1) * D with hC'_def
  have hC'1 : 1 ≤ C' := by nlinarith
  have hC'2 : C' ≤ 2 * C * D := by nlinarith
  have hk0 : n₀ C' ≤ k := by
    have h6 := ha₀ C' hC'1
    have h7 : a₀ * C' ^ 3 ≤ |a₀| * C' ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h8 : C' ^ 3 ≤ (2 * C * D) ^ 3 := pow_le_pow_left₀ (by positivity) hC'2 3
    have h9 : |a₀| * C' ^ 3 ≤ |a₀| * (2 * C * D) ^ 3 := mul_le_mul_of_nonneg_left h8 (abs_nonneg _)
    have e : |a₀| * (2 * C * D) ^ 3 = X₀ := by rw [hX₀]; ring
    linarith
  obtain ⟨K, hK, hsign⟩ := H C' hC'1 k hk0 θ
  have L2 := loose_ghz (loose_of_sign hsign)
  have L3 : Loose θ (Real.exp (-C' * k)) (K * J ^ k) 1 (tensorPower (k * m) S) (tensorPower (k * m) T) :=
    loose_rename (fun v => (eMul k m (X v)).symm) (fun v => (eMul k m (Y v)).symm)
      (fun x => by rw [tp_mul]; simp) (fun y => by rw [tp_mul]; simp) L2
  obtain ⟨y₀, hy₀⟩ := tensorPower_ne_zero h0 r
  have hM : ∀ x, |(tensorPower r S x : ℝ)| ≤ M₂ := fun x => (abs_le_pow_sum r x).trans (by
    calc (∑ y, |(S y : ℝ)|) ^ r ≤ Ms ^ r :=
          pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (by linarith) r
      _ ≤ Ms ^ m := pow_le_pow_right₀ hMs1 hr.le)
  have L4 := loose_prod (integral_pow hT (k * m)) (integral_pow hS r) hM (by linarith) zero_le_one le_rfl
    (Nat.cast_nonneg _) L3 (fun c _ => loose_exact c (tensorPower r S) (integral_pow hT r) y₀ hy₀)
  have L5 := loose_rename (S := tensorPower (k * m + r) S) (T := tensorPower (k * m + r) T)
    (fun v => (eAdd (k * m) r (X v)).symm) (fun v => (eAdd (k * m) r (Y v)).symm)
    (fun x => by rw [tp_add]; simp) (fun y => by rw [tp_add]; simp) L4
  rw [hkr]
  refine loose_mono L5 ?_ ?_ (by simp)
  · simp only [mul_zero, add_zero]
    rw [← Real.exp_log (show 0 < M₂ by linarith), ← Real.exp_add, Real.exp_le_exp]
    push_cast
    have p1 : L + 1 ≤ (C + 1) * (L + 1) * k := by
      have h1 : 0 ≤ (L + 1) * (C * k + (k - 1)) :=
        mul_nonneg (by linarith) (add_nonneg (by positivity) (by linarith))
      have e1 : (C + 1) * (L + 1) * k - (L + 1) = (L + 1) * (C * k + (k - 1)) := by ring
      linarith
    have p2 : (C + 1) * (k * m + m) ≤ (C + 1) * (2 * m) * k := by
      have h1 : 0 ≤ (C + 1) * m * (k - 1) := mul_nonneg (by positivity) (by linarith)
      have e1 : (C + 1) * (2 * m) * k - (C + 1) * (k * m + m) = (C + 1) * m * (k - 1) := by ring
      linarith
    have p3 : (C + 1) * (k * m + r) ≤ (C + 1) * (k * m + m) := by
      have h1 : 0 ≤ (C + 1) * (m - r) := mul_nonneg (by positivity) (by linarith)
      have e1 : (C + 1) * (k * m + m) - (C + 1) * (k * m + r) = (C + 1) * (m - r) := by ring
      linarith
    have e : C' * k = (C + 1) * (2 * m) * k + (C + 1) * (L + 1) * k := by rw [hC'_def, hD_def]; ring
    have e2 : -C' * k = -(C' * k) := by ring
    rw [e2]
    linarith
  · have hc1 : (Fintype.card (∀ v, Fin r → X v) : ℝ) ≤ Real.exp (m * Real.log Cx) := by
      rw [card_pi_pow, Real.exp_nat_mul, Real.exp_log (by linarith)]
      push_cast
      calc (Fintype.card (∀ v, X v) : ℝ) ^ r ≤ Cx ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) r
        _ ≤ Cx ^ m := pow_le_pow_right₀ hCx hr.le
    have hJk : (J : ℝ) ^ k ≤ Real.exp (η / 4 * m * k) := by
      rw [show η / 4 * m * k = k * (η / 4 * m) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hJ k
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    calc (K : ℝ) * J ^ k * (Fintype.card (∀ v, Fin r → X v) : ℝ)
        ≤ Real.exp (η / 4 * k) * Real.exp (η / 4 * m * k) * Real.exp (m * Real.log Cx) := by
          gcongr
      _ = Real.exp (η / 4 * k + η / 4 * m * k + m * Real.log Cx) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (η * ↑(k * m + r)) := by
          rw [Real.exp_le_exp]
          push_cast
          have q1 : η / 2 * N₁ = m * Real.log Cx := by rw [hN₁_def]; field_simp
          have hpos : 0 ≤ (m : ℝ) * (8 * |a₀| * D ^ 3) * C ^ 3 := by positivity
          have q2 : N₁ ≤ k * m + r := by linarith only [hNa, hNr, hpos]
          have q3 : (k : ℝ) ≤ k * m := le_mul_of_one_le_right hk0' hm'
          have f1 : η / 4 * k ≤ η / 4 * (k * m + r) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have f2 : η / 4 * m * k ≤ η / 4 * (k * m + r) := by
            have e : η / 4 * m * k = η / 4 * (k * m) := by ring
            rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have f3 : η / 2 * N₁ ≤ η / 2 * (k * m + r) := mul_le_mul_of_nonneg_left q2 (by positivity)
          linarith only [q1, f1, f2, f3]

/-- **Amplification.** -/
theorem amp [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      MemExpCondition memC (tensorPower m S) (tensorKroneckerProduct (ghz V J) (tensorPower m T))) :
    MemExpCondition memC S T := by
  obtain ⟨q, hq, hqS⟩ := exists_clear S
  have H := amp_int hqS hT h0 fun η hη => by
    obtain ⟨m, J, hm, hJ, hmem⟩ := h η hη
    refine ⟨m, J, hm, hJ, ?_⟩
    have := mem_smul_left ((q : ℚ) ^ m) hmem
    convert this using 1
    funext z
    rw [tensorPower_smul]
  have := mem_smul_left (q : ℚ)⁻¹ H
  convert this using 1
  funext x
  field_simp

end OwnAbc.Step9.Dual
