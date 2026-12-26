import OwnAbc.Statement

/-!
# Step 2a. Grouping prime powers

Status: **ours** (Mathlib only). Human proof §2, the grouping lemma.

Every `x > 0` and `r > 0`: `x = w · ∏_{e<r} u_e^(e+1)` with the `u_e` pairwise coprime and
`(1 − 2/r) log x − log rad x ≤ Σ_e e · log u_e`.

Our construction, one prime at a time. If `p^v ∥ x`, put `k = ⌈v/r⌉` and `d = ⌊v/k⌋`, so `1 ≤ d ≤ r`. The prime
contributes `p^k` to `u_(d−1)` (so `p^(kd)` to the product) and `p^(v − kd)` to `w`. Its share of the right side is
`(d − 1) k log p`, and `(d − 1) k = dk − k ≥ (v − k + 1) − k ≥ v − 2v/r − 1`, because `k < v/r + 1`. Each prime
sits in exactly one `u_e`, which gives coprimality. Summing over primes gives the inequality, since
`log x = Σ v_p log p` and `log rad x = Σ log p`.
-/

namespace OwnAbc

/-- The release's grouping statement, verbatim up to names. -/
def PrimePowerGroupingBound : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ),
  x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (rad x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

section PerPrime
variable (r v : ℕ)

/-- `k = ⌈v / r⌉`. -/
def grpK : ℕ := (v + r - 1) / r
/-- `d = ⌊v / k⌋`. -/
def grpD : ℕ := v / grpK r v

variable {r v}

lemma grpK_pos (hr : 0 < r) (hv : 0 < v) : 0 < grpK r v :=
  Nat.div_pos (by omega) hr

lemma grpK_le (hr : 0 < r) (hv : 0 < v) : grpK r v ≤ v := by
  unfold grpK
  rw [Nat.div_le_iff_le_mul_add_pred hr]
  have : v ≤ r * v := Nat.le_mul_of_pos_left v hr
  omega

lemma le_mul_grpK (hr : 0 < r) : v ≤ r * grpK r v := by
  unfold grpK
  have := Nat.lt_mul_div_succ (v + r - 1) hr
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  have h2 := Nat.div_mul_le_self (v + r - 1) r
  -- `r * ⌈v/r⌉ ≥ v`
  by_contra h
  push Not at h
  have : r * ((v + r - 1) / r) + r ≤ v + r - 1 := by omega
  have h3 := Nat.mod_add_div (v + r - 1) r
  have h4 := Nat.mod_lt (v + r - 1) hr
  omega

lemma grpD_pos (hr : 0 < r) (hv : 0 < v) : 0 < grpD r v :=
  Nat.div_pos (grpK_le hr hv) (grpK_pos hr hv)

lemma grpD_le (hr : 0 < r) (hv : 0 < v) : grpD r v ≤ r := by
  unfold grpD
  rw [Nat.div_le_iff_le_mul_add_pred (grpK_pos hr hv)]
  have := le_mul_grpK (v := v) hr
  rw [mul_comm] at this
  omega

lemma grpK_mul_grpD_le : grpK r v * grpD r v ≤ v := Nat.mul_div_le v _

/-- The per-prime inequality `(1 − 2/r) v − 1 ≤ (d − 1) k`. -/
lemma grp_ineq (hr : 0 < r) (hv : 0 < v) :
    (1 - 2 / (r : ℝ)) * v - 1 ≤ ((grpD r v : ℕ) - 1 : ℝ) * grpK r v := by
  set k := grpK r v
  set d := grpD r v
  have hk := grpK_pos hr hv
  -- `kd ≥ v − k + 1`
  have h1 : v + 1 ≤ k * d + k := by
    have := Nat.lt_div_mul_add (a := v) hk
    simp only [d, grpD]; nlinarith [Nat.div_add_mod v k, Nat.mod_lt v hk]
  -- `r k ≤ v + r − 1`
  have h2 : r * k ≤ v + r - 1 := Nat.mul_div_le (v + r - 1) r
  have h2' : (r : ℝ) * k ≤ v + r - 1 := by
    have : r * k + 1 ≤ v + r := by omega
    have : ((r * k + 1 : ℕ) : ℝ) ≤ ((v + r : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have h1' : (v : ℝ) + 1 ≤ k * d + k := by exact_mod_cast h1
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  -- `k ≤ (v + r − 1)/r`, so `2k ≤ 2v/r + 2 − 2/r`
  have hk' : (k : ℝ) ≤ (v + r - 1) / r := by rw [le_div_iff₀ hr']; linarith
  have e : (1 - 2 / (r : ℝ)) * v - 1 = v - 2 * ((v + r - 1) / r) + 1 - 2 / r := by
    field_simp; ring
  rw [e]
  have : (2 : ℝ) / r ≥ 0 := by positivity
  nlinarith

end PerPrime

/-- The slot of a prime `p` of `x`: `d_p − 1 ∈ Fin r`. -/
def slot (x r : ℕ) (hr : 0 < r) (p : ℕ) : Fin r :=
  ⟨grpD r (x.factorization p) - 1, by
    rcases Nat.eq_zero_or_pos (x.factorization p) with h | h
    · simp [h, grpD, grpK]; omega
    · have := grpD_le hr h; omega⟩

/-- `u_e`: the product of `p^(k_p)` over primes in slot `e`. -/
def grpU (x r : ℕ) (hr : 0 < r) (e : Fin r) : ℕ :=
  ∏ p ∈ x.primeFactors with slot x r hr p = e, p ^ grpK r (x.factorization p)

/-- `w`: the leftover `∏ p^(v_p − k_p d_p)`. -/
def grpW (x r : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors, p ^ (x.factorization p - grpK r (x.factorization p) * grpD r (x.factorization p))

lemma slot_succ (x r : ℕ) (hr : 0 < r) {p : ℕ} (hp : p ∈ x.primeFactors) :
    ((slot x r hr p : ℕ) + 1) = grpD r (x.factorization p) := by
  have hv : 0 < x.factorization p := Nat.Prime.factorization_pos_of_dvd
    (Nat.prime_of_mem_primeFactors hp) (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
  have := grpD_pos hr hv
  simp only [slot]; omega

lemma x_eq_prod (x : ℕ) (hx : 0 < x) : x = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx.ne']
  rfl

lemma prod_grpU_pow (x r : ℕ) (hr : 0 < r) :
    ∏ e, grpU x r hr e ^ ((e : ℕ) + 1) =
      ∏ p ∈ x.primeFactors, p ^ (grpK r (x.factorization p) * grpD r (x.factorization p)) := by
  unfold grpU
  have : ∀ e : Fin r, (∏ p ∈ x.primeFactors with slot x r hr p = e, p ^ grpK r (x.factorization p)) ^ ((e : ℕ) + 1)
      = ∏ p ∈ x.primeFactors with slot x r hr p = e,
          p ^ (grpK r (x.factorization p) * grpD r (x.factorization p)) := by
    intro e
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [← pow_mul, ← hp.2, slot_succ x r hr hp.1]
  simp_rw [this]
  exact Finset.prod_fiberwise _ _ _

lemma grouping_eq (x r : ℕ) (hx : 0 < x) (hr : 0 < r) :
    x = grpW x r * ∏ e, grpU x r hr e ^ ((e : ℕ) + 1) := by
  rw [prod_grpU_pow, grpW, ← Finset.prod_mul_distrib]
  conv_lhs => rw [x_eq_prod x hx]
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_add, Nat.sub_add_cancel grpK_mul_grpD_le]

lemma grouping_coprime (x r : ℕ) (hr : 0 < r) :
    Pairwise (fun e e' => (grpU x r hr e).Coprime (grpU x r hr e')) := by
  intro e e' hne
  unfold grpU
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_filter] at hp hq
  have hpq : p ≠ q := by
    rintro rfl; exact hne (hp.2.symm.trans hq.2)
  exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp.1)
    (Nat.prime_of_mem_primeFactors hq.1) hpq

lemma log_prod_pow (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ) :
    Real.log ((∏ p ∈ s, p ^ f p : ℕ) : ℝ) = ∑ p ∈ s, (f p : ℝ) * Real.log p := by
  push_cast
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl; intro p _; rw [Real.log_pow]
  · intro p hp; exact pow_ne_zero _ (by exact_mod_cast (hs p hp).ne_zero)

theorem primePowerGrouping : PrimePowerGroupingBound := by
  intro x r hx hr
  refine ⟨grpW x r, grpU x r hr, grouping_eq x r hx hr, grouping_coprime x r hr, ?_⟩
  have hP : ∀ p ∈ x.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  -- the three logarithms as sums over primes
  have hlx : Real.log x = ∑ p ∈ x.primeFactors, (x.factorization p : ℝ) * Real.log p := by
    conv_lhs => rw [x_eq_prod x hx]
    exact log_prod_pow _ hP _
  have hlr : Real.log (rad x) = ∑ p ∈ x.primeFactors, Real.log p := by
    have := log_prod_pow x.primeFactors hP (fun _ => 1)
    simpa [rad] using this
  have hlu : ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (grpU x r hr e)
      = ∑ p ∈ x.primeFactors, (((grpD r (x.factorization p) : ℕ) : ℝ) - 1) *
          ((grpK r (x.factorization p) : ℝ) * Real.log p) := by
    have h1 : ∀ e : Fin r, ((e : ℕ) : ℝ) * Real.log (grpU x r hr e) =
        ∑ p ∈ x.primeFactors with slot x r hr p = e,
          (((grpD r (x.factorization p) : ℕ) : ℝ) - 1) * ((grpK r (x.factorization p) : ℝ) * Real.log p) := by
      intro e
      unfold grpU
      rw [log_prod_pow _ (fun p hp => hP p (Finset.mem_filter.mp hp).1), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mem_filter] at hp
      have := slot_succ x r hr hp.1
      rw [hp.2] at this
      rw [← this]; push_cast; ring
    simp_rw [h1]
    exact Finset.sum_fiberwise _ _ _
  rw [hlx, hlr, hlu, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hv : 0 < x.factorization p := Nat.Prime.factorization_pos_of_dvd (hP p hp)
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
  have := grp_ineq hr hv
  have e : (1 - 2 / (r : ℝ)) * ((x.factorization p : ℝ) * Real.log p) - Real.log p =
      ((1 - 2 / (r : ℝ)) * x.factorization p - 1) * Real.log p := by ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right this hlog

end OwnAbc
