import OwnAbc.S09RerGood
import OwnAbc.S09RerLoose

/-!
# Step 9, rerouting part 13: one loose approximation of `W^{⊗n}` by copies of the wire network

Status: **ours** (Mathlib + release *definitions*). Memo §11 ("Truncation", "Count, size, conversion").

For one `n` (and grid scale `h`, `k` letters per cell, threshold `A`): split `θ = m + θ₁ + r` with
`θ₁ = q / 2^A`. The high part of `D^N W^{⊗n}` is `D^N 2^A` times an integer, the bad part is small,
and each good key family is a restriction of `n β` copies of the wire network (`good_restr`).
So `θ W^{⊗n}` is, up to an integer and an error `2^{-A} + bad / D^N`, a sum of `|G|` restrictions
with coefficients `θ₁ / D^N ∈ [0, 1]`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace OwnAbc.Step9.Rer
open Finset ArithmeticProofFramework OwnAbc.Step9.Dual

/-- Relabelling the copies `Fin n × Fin β` as `Fin n` then `Fin β`. -/
theorem appR_curry {Λ X E : Type} [Fintype Λ] [DecidableEq Λ] [Fintype X] [Fintype E] {n β : ℕ}
    (A : ∀ _ : Λ, X → (Fin n × Fin β → E) → ℤ) (T : (Λ → Fin n × Fin β → E) → ℚ) (x : Λ → X) :
    appR A T x = appR (fun v a (z : Fin n → Fin β → E) => A v a (fun p => z p.1 p.2))
      (fun z => T (fun v p => z v p.1 p.2)) x := by
  unfold appR
  symm
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => (Equiv.curry _ _ _).symm) _ _ fun z => rfl

theorem powN_curry {Λ : Type} [Fintype Λ] [DecidableEq Λ] {M n β : ℕ} (L : Ed Λ → ℕ)
    (z : Λ → Fin n → Fin β → Ed Λ × (Fin M → Bool)) :
    powN (Cp := Fin n × Fin β) L (fun v p => z v p.1 p.2) = tensorPower n (tensorPower β (netN L)) z := by
  unfold powN tensorPower
  rw [Fintype.prod_prod_type]

theorem integral_edgesT {V E : Type} [Fintype E] (en : E → Bool → V) (Y : Type) [DecidableEq Y] :
    Integral (edgesT en Y) := fun z => ⟨if ∀ e, z (en e false) e = z (en e true) e then 1 else 0, by
  unfold edgesT; split_ifs <;> simp⟩

theorem edgesT_mem {V E : Type} [Fintype E] (en : E → Bool → V) (Y : Type) [DecidableEq Y] (z : V → E → Y) :
    0 ≤ edgesT en Y z ∧ edgesT en Y z ≤ 1 := by
  unfold edgesT; split_ifs <;> norm_num

theorem tensorPower_edgesT_mem {V E : Type} [Fintype V] [Fintype E] (en : E → Bool → V) (Y : Type) [DecidableEq Y]
    (n : ℕ) (z : V → Fin n → E → Y) :
    |((tensorPower n (edgesT en Y) z : ℚ) : ℝ)| ≤ 1 := by
  unfold tensorPower
  push_cast
  rw [abs_of_nonneg (prod_nonneg fun i _ => by exact_mod_cast (edgesT_mem en Y _).1)]
  exact prod_le_one₀ (fun i _ => by exact_mod_cast (edgesT_mem en Y _).1)
    (fun i _ => by exact_mod_cast (edgesT_mem en Y _).2)

namespace RData
variable {u : ℕ} (d : RData u) {g k : ℕ}

/-- The good key families. -/
def good (g k A : ℕ) : Finset (Fin g × Fin g → ℕ × ℕ × (Fin 4 → ℕ)) :=
  (Fintype.piFinset fun _ => d.keys k).filter fun Kv => ∑ c, (Kv c).1 < A ∧ ∑ c, (Kv c).2.1 < A

theorem key_fst_le (ω : Fin k → Fin (d.J + 2)) : (d.key ω).1 ≤ k := by
  show (univ.filter fun t => ω t = 0).card ≤ k
  exact (card_le_univ _).trans (le_of_eq (Fintype.card_fin k))

theorem good_eq (A : ℕ) (bd₀ bd₁ : Bool × Fin g → (Fin k → Fin (2 ^ u))) :
    (∑ sv ∈ (Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1)).filter (fun sv => ∑ c, sv c < A),
        ∑ Kv ∈ (Fintype.piFinset fun c => d.keysS k (sv c)).filter (fun Kv => ∑ c, (Kv c).2.1 < A),
          GC (fun c => d.cellSum (Kv c)) bd₀ bd₁) =
      ∑ Kv ∈ d.good g k A, GC (fun c => d.cellSum (Kv c)) bd₀ bd₁ := by
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun Kv c => (Kv c).1)
    (t := (Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1)).filter (fun sv => ∑ c, sv c < A))]
  · refine sum_congr rfl fun sv hsv => sum_congr ?_ fun _ _ => rfl
    ext Kv
    simp only [good, keysS, mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨hK, -, hτ⟩, hs⟩
      exact ⟨fun c => ⟨hK c, by rw [← hs]⟩, hτ⟩
    · rintro ⟨hK, hτ⟩
      have hs : (fun c => (Kv c).1) = sv := funext fun c => (hK c).2
      refine ⟨⟨fun c => (hK c).1, ?_, hτ⟩, hs⟩
      rw [hs]; exact (mem_filter.1 hsv).2
  · intro Kv hKv
    simp only [good, mem_filter, Fintype.mem_piFinset] at hKv
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun c => ?_, hKv.2.1⟩
    obtain ⟨ω, -, hω⟩ := mem_image.1 (hKv.1 c)
    rw [← hω]
    exact Nat.lt_succ_of_le (d.key_fst_le ω)

/-- The error left after the split `θ = m + θ₁ + r`. -/
theorem split_err (θ Wx Dn Ix bad good : ℝ) (A : ℕ) (hDn : 0 < Dn)
    (key : Dn * Wx = Dn * 2 ^ A * Ix + bad + good) (m q : ℤ) :
    θ * Wx - ((q / 2 ^ A) / Dn) * good - ((m : ℝ) * Wx + q * Ix) =
      (θ - m - q / 2 ^ A) * Wx + (q / 2 ^ A) * (bad / Dn) := by
  have hgood : good = Dn * Wx - Dn * 2 ^ A * Ix - bad := by linarith
  subst hgood
  field_simp
  ring

theorem err_bound (e W t b Dn lA Ms a : ℝ) (he : |e| ≤ a) (hW : |W| ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hDn : 0 < Dn) (hlA : 0 < lA) (hb : |b| * lA ≤ Ms) : |e * W + t * (b / Dn)| ≤ a + Ms / (lA * Dn) := by
  have e2 : |t * (b / Dn)| = t * (|b| / Dn) := by rw [abs_mul, abs_of_nonneg ht0, abs_div, abs_of_pos hDn]
  have h1 : |e * W| ≤ a := by
    rw [abs_mul]
    calc |e| * |W| ≤ a * 1 := mul_le_mul he hW (abs_nonneg _) ((abs_nonneg e).trans he)
      _ = a := mul_one a
  have h2 : t * (|b| / Dn) ≤ Ms / (lA * Dn) := by
    have hb' : |b| ≤ Ms / lA := by rw [le_div_iff₀ hlA]; exact hb
    calc t * (|b| / Dn) ≤ 1 * ((Ms / lA) / Dn) := by gcongr
      _ = Ms / (lA * Dn) := by rw [one_mul, div_div]
  calc |e * W + t * (b / Dn)| ≤ |e * W| + |t * (b / Dn)| := abs_add_le _ _
    _ ≤ a + Ms / (lA * Dn) := by rw [e2]; exact add_le_add h1 h2

set_option maxHeartbeats 1000000 in
/-- **One loose approximation.** -/
theorem core_loose {κ h k n : ℕ} (hκ : 1 ≤ κ) (hu : 0 < u) (hh : 0 < h) (hn : n ≤ h * k)
    {lam : ℕ} (hlam : (d.J + 2) ^ k ≤ 2 ^ lam) (H : ℝ) (hH1 : 1 ≤ H) (h2 : ∀ x, |(d.nL2 x : ℝ)| ≤ H)
    (h1' : ∀ x, |(d.nL1 x : ℝ)| ≤ H) (hco : ∀ j, (d.co j : ℝ) ≤ H) (A β P lamC : ℕ) (hlamC : 1 ≤ lamC)
    (hcost : ∀ Kv ∈ d.good (κ * h) k A, (∑ c, ∑ i : Fin 4, (((Kv c).2.2 i + lam : ℕ) : ℝ)) / (u * h) +
      8 * ((κ * h : ℕ) : ℝ) * k + Fintype.card (Ed (Lam κ)) ≤ n * β)
    (hP : ∀ Kv ∈ d.good (κ * h) k A, Fintype.card (PVar (κ * h) k u fun c i => (Kv c).2.2 i + lam) ≤ P)
    (θ : ℝ) :
    Loose θ (1 / 2 ^ A + (((∑ ℓ : Fin (d.J + 2), (if ℓ = 1 then (lamC : ℤ) else 1) * mass (d.letF ℓ)) ^
        (k * ((κ * h) * (κ * h))) : ℤ) : ℝ) / ((lamC : ℝ) ^ A * (d.D : ℝ) ^ (k * ((κ * h) * (κ * h)))))
      (d.good (κ * h) k A).card (2 ^ P * (H ^ k) ^ ((κ * h) * (κ * h) * 4))
      (tensorPower n (Wt κ u)) (tensorPower n (tensorPower β (netN (M := u) (Lw κ u)))) := by
  classical
  have hg1 : 1 ≤ κ * h := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  -- the good restrictions
  have hgr := fun Kv : d.good (κ * h) k A =>
    good_restr (κ := κ) hκ d hu hh hlam H hH1 h2 h1' hco Kv.1 β (hcost Kv.1 Kv.2)
  choose Af hAf hAx using hgr
  -- integrality of `W^{⊗n}`
  have hWi : Integral (tensorPower n (Wt κ u)) := integral_pow (integral_edgesT _ _) n
  choose Wz hWz using hWi
  -- the high part
  choose I hI using fun x : Lam κ → Fin n → CW κ → (Fin u → Bool) =>
    d.hi_div A (bdE (k := k) hh x false) (bdE (k := k) hh x true)
  set m : ℤ := ⌊θ⌋ with hm
  set q : ℤ := ⌊(θ - m) * 2 ^ A⌋ with hq
  have hA0 : (0 : ℝ) < 2 ^ A := by positivity
  have hm1 : (m : ℝ) ≤ θ := Int.floor_le θ
  have hm2 : θ < m + 1 := Int.lt_floor_add_one θ
  have hq1 : (q : ℝ) ≤ (θ - m) * 2 ^ A := Int.floor_le _
  have hq2 : (θ - m) * 2 ^ A < q + 1 := Int.lt_floor_add_one _
  have hq0 : (0 : ℝ) ≤ q := by
    have : (0 : ℤ) ≤ q := Int.floor_nonneg.2 (mul_nonneg (by linarith) hA0.le)
    exact_mod_cast this
  have ht0 : 0 ≤ (q : ℝ) / 2 ^ A := div_nonneg hq0 hA0.le
  have ht1 : (q : ℝ) / 2 ^ A ≤ 1 := by
    rw [div_le_one hA0]; nlinarith
  have hr : |θ - m - q / 2 ^ A| ≤ 1 / 2 ^ A := by
    rw [abs_le]
    constructor
    · have : (q : ℝ) / 2 ^ A ≤ θ - m := by rw [div_le_iff₀ hA0]; exact hq1
      have : (0 : ℝ) ≤ 1 / 2 ^ A := by positivity
      linarith
    · have : θ - m < (q + 1) / 2 ^ A := by rw [lt_div_iff₀ hA0]; exact hq2
      rw [add_div] at this
      linarith
  set Dn : ℝ := (d.D : ℝ) ^ (k * ((κ * h) * (κ * h))) with hDn
  have hDn0 : 0 < Dn := pow_pos (by exact_mod_cast d.hD) _
  have hDn1 : 1 ≤ Dn := one_le_pow₀ (by exact_mod_cast d.hD)
  refine ⟨d.good (κ * h) k A, inferInstance, fun i v a z => Af i v a (fun p => z p.1 p.2),
    fun _ => ((q : ℝ) / 2 ^ A) / Dn, fun x => m * Wz x + q * I x, ?_, ?_, ?_, ?_⟩
  · simp
  · intro i
    rw [abs_of_nonneg (div_nonneg ht0 hDn0.le)]
    exact (div_le_self ht0 hDn1).trans ht1
  · intro i v a z
    refine (hAf i v a _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_right₀ one_le_two (hP i.1 i.2)
  · intro x
    -- the good sum
    have hgs : ∑ i : d.good (κ * h) k A, ((q : ℝ) / 2 ^ A) / Dn *
        appR (fun v a (z : Fin n → Fin β → Ed (Lam κ) × (Fin u → Bool)) => Af i v a (fun p => z p.1 p.2))
          (tensorPower n (tensorPower β (netN (M := u) (Lw κ u)))) x =
        ((q : ℝ) / 2 ^ A) / Dn * ((∑ Kv ∈ d.good (κ * h) k A,
          GC (fun c => d.cellSum (k := k) (Kv c)) (bdE (k := k) hh x false) (bdE (k := k) hh x true) : ℤ) : ℝ) := by
      rw [← mul_sum]
      congr 1
      push_cast
      rw [← Finset.sum_coe_sort (d.good (κ * h) k A)]
      refine sum_congr rfl fun i _ => ?_
      rw [hAx i x, appR_curry]
      congr 1
      funext z
      exact (powN_curry (Λ := Lam κ) (M := u) (n := n) (β := β) (Lw κ u) z).symm
    rw [hgs]
    -- the decomposition
    have hreg := regroup (κ := κ) d hh hn x
    have hdec := d.decomp A (bdE (k := k) hh x false) (bdE (k := k) hh x true)
    rw [d.good_eq] at hdec
    rw [hdec, hI x, hWz x] at hreg
    have key : Dn * (Wz x : ℝ) = Dn * 2 ^ A * (I x : ℝ) +
        ((∑ sv ∈ (Fintype.piFinset fun _ : Fin (κ * h) × Fin (κ * h) => range (k + 1)).filter
          (fun sv => ∑ c, sv c < A),
          ∑ Kv ∈ (Fintype.piFinset fun c => d.keysS k (sv c)).filter (fun Kv => A ≤ ∑ c, (Kv c).2.1),
            GC (fun c => d.cellSum (Kv c)) (bdE (k := k) hh x false) (bdE (k := k) hh x true) : ℤ) : ℝ) +
        ((∑ Kv ∈ d.good (κ * h) k A,
          GC (fun c => d.cellSum (k := k) (Kv c)) (bdE (k := k) hh x false) (bdE (k := k) hh x true) : ℤ) : ℝ) := by
      have := congrArg (fun r : ℚ => (r : ℝ)) hreg
      simp only [hDn]
      push_cast at this ⊢
      linarith
    rw [hWz x, Rat.cast_intCast]
    rw [show ((m * Wz x + q * I x : ℤ) : ℝ) = (m : ℝ) * (Wz x : ℝ) + (q : ℝ) * (I x : ℝ) by push_cast; ring]
    rw [split_err θ _ Dn _ _ _ A hDn0 key m q]
    -- the bad part
    set bad := (∑ sv ∈ (Fintype.piFinset fun _ : Fin (κ * h) × Fin (κ * h) => range (k + 1)).filter
          (fun sv => ∑ c, sv c < A),
          ∑ Kv ∈ (Fintype.piFinset fun c => d.keysS k (sv c)).filter (fun Kv => A ≤ ∑ c, (Kv c).2.1),
            GC (fun c => d.cellSum (Kv c)) (bdE (k := k) hh x false) (bdE (k := k) hh x true)) with hbad
    have hbl := d.bad_le A lamC hlamC hg1 (bdE (k := k) hh x false) (bdE (k := k) hh x true)
    have habs : |bad| ≤ ∑ sv ∈ (Fintype.piFinset fun _ : Fin (κ * h) × Fin (κ * h) => range (k + 1)).filter
          (fun sv => ∑ c, sv c < A),
          ∑ Kv ∈ (Fintype.piFinset fun c => d.keysS k (sv c)).filter (fun Kv => A ≤ ∑ c, (Kv c).2.1),
            |GC (fun c => d.cellSum (Kv c)) (bdE (k := k) hh x false) (bdE (k := k) hh x true)| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    have hlA : (0 : ℝ) < (lamC : ℝ) ^ A := pow_pos (by exact_mod_cast hlamC) _
    have hbadR : |(bad : ℝ)| * (lamC : ℝ) ^ A ≤
        (((∑ ℓ : Fin (d.J + 2), (if ℓ = 1 then (lamC : ℤ) else 1) * mass (d.letF ℓ)) ^
          (k * ((κ * h) * (κ * h))) : ℤ) : ℝ) := by
      have h3 : |bad| * (lamC : ℤ) ^ A ≤ (∑ ℓ : Fin (d.J + 2), (if ℓ = 1 then (lamC : ℤ) else 1) *
          mass (d.letF ℓ)) ^ (k * ((κ * h) * (κ * h))) := by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans hbl
      exact_mod_cast h3
    set Ms : ℝ := (((∑ ℓ : Fin (d.J + 2), (if ℓ = 1 then (lamC : ℤ) else 1) * mass (d.letF ℓ)) ^
          (k * ((κ * h) * (κ * h))) : ℤ) : ℝ) with hMs
    have hWx : |(Wz x : ℝ)| ≤ 1 := by
      have := tensorPower_edgesT_mem (cen κ) (Fin u → Bool) n x
      change |((tensorPower n (Wt κ u) x : ℚ) : ℝ)| ≤ 1 at this
      rw [hWz x, Rat.cast_intCast] at this
      exact this
    exact err_bound _ _ _ _ _ _ _ _ hr hWx ht0 ht1 hDn0 hlA hbadR

end RData

end OwnAbc.Step9.Rer
