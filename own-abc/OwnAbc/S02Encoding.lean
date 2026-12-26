import OwnAbc.S02Grouping
import OwnAbc.EncodingDefs

/-!
# Step 2b. A small radical becomes high multiplicity

Status: **ours** (Mathlib only). Human proof §2, the encoding.

Given a coprime `a ≤ b`, `a + b = c ≥ 4` with `log rad(abc) ≤ (1 − 1/j) log c`, group each of `x = (a, b, c)`
(step 2a): `x_v = w_v ∏_e u_(v,e)^(e+1)`. The point `z` records `a, b`, the `w_v` and the `u_(v,e)`; the weights are
`τ_l = h(z_l)/(4 log c)`. All the work is two inequalities.

* Stage 0 (the `u_(v,e)`, multiplicity `eD − 4(m+1)²(e+1)`). Writing `L = log c`, `Σ = log a + log b + log c ≤ 3L`,
  grouping gives `Σ_e e log u_(v,e) ≥ (1 − 2/r) log x_v − log rad x_v`, the radicals multiply over the coprime
  `a, b, c`, and `Σ_e (e+1) log u_(v,e) ≤ log x_v`. After multiplying by `4L`, what is needed reduces to
  `D/j − 6D/r − 12(m+1)² − N + 2D ≥ 4/k`, which is the admissibility hypothesis divided by `jr` (and `k ≥ 4`).
* Stage 1 (`b` and `c`, multiplicity `3κ + 2`). Since `b ≥ c/2` and `c ≥ 4`, `log b + log c ≥ 3L/2`, so the right
  side is at least `(9κ + 6)/8 ≥ κ + 1/2 + 1/4`.
-/

open MvPolynomial

namespace OwnAbc

lemma intLogHeight_natCast {n : ℕ} (hn : 0 < n) : intLogHeight (n : ℤ) = Real.log n := by
  unfold intLogHeight
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rw [abs_of_nonneg (by linarith), max_eq_right this]

lemma intLogHeight_one : intLogHeight 1 = 0 := by simp [intLogHeight]

lemma rad_mul_of_coprime {a b : ℕ} (h : a.Coprime b) : rad (a * b) = rad a * rad b := by
  unfold rad
  rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union (Nat.Coprime.disjoint_primeFactors h)]

/-- The arithmetic heart of stage 0. -/
lemma stage0_arith {D N M j r k L la lb lc S T Rd : ℝ} (hL : 0 < L) (hj : 0 < j) (hr : 0 < r) (hk : 4 ≤ k)
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hadm : (N + 12 * M + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r))
    (hS : (1 - 2 / r) * (la + lb + lc) - Rd ≤ S) (hT : T ≤ la + lb + lc) (hRd : Rd ≤ (1 - 1 / j) * L)
    (hsum : la + lb + lc ≤ 3 * L) (hlc : lc = L) :
    (la / (4 * L) + lb / (4 * L)) * D + (N - 2 * D) / 4 + 1 / k ≤ (D * S - 4 * M * T) / (4 * L) := by
  have hk0 : 0 < k := by linarith
  -- the admissibility inequality divided by `jr`
  have h1 : 4 / k ≤ D / j - 6 * D / r - 12 * M - N + 2 * D := by
    have hjr : 0 < j * r := mul_pos hj hr
    have : 1 ≤ D / j - 6 * D / r - 12 * M - N + 2 * D := by
      have e : D / j - 6 * D / r - 12 * M - N + 2 * D =
          (r * D + 2 * D * (j * r) - 6 * j * D - (N + 12 * M) * (j * r)) / (j * r) := by
        field_simp; ring
      rw [e, le_div_iff₀ hjr]; linarith
    have : 4 / k ≤ 1 := by rw [div_le_one hk0]; exact hk
    linarith
  rw [le_div_iff₀ (show (0 : ℝ) < 4 * L by positivity)]
  have hSig : D * ((1 - 2 / r) * (la + lb + lc) - Rd) ≤ D * S := mul_le_mul_of_nonneg_left hS hD
  have hT' : 4 * M * T ≤ 4 * M * (la + lb + lc) := mul_le_mul_of_nonneg_left hT (by positivity)
  have hRd' : D * Rd ≤ D * ((1 - 1 / j) * L) := mul_le_mul_of_nonneg_left hRd hD
  have h6 : 2 * D / r * (la + lb + lc) ≤ 2 * D / r * (3 * L) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have hM3 : 4 * M * (la + lb + lc) ≤ 4 * M * (3 * L) := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hfin : 4 / k * L ≤ (D / j - 6 * D / r - 12 * M - N + 2 * D) * L := mul_le_mul_of_nonneg_right h1 hL.le
  have e1 : ((la / (4 * L) + lb / (4 * L)) * D + (N - 2 * D) / 4 + 1 / k) * (4 * L) =
      (la + lb) * D + (N - 2 * D) * L + 4 / k * L := by
    field_simp
  rw [e1]
  have e2 : D / j * L = D * L / j := by ring
  have e3 : D * ((1 - 1 / j) * L) = D * L - D * L / j := by ring
  have e4 : D * ((1 - 2 / r) * (la + lb + lc) - Rd) = D * (la + lb + lc) - 2 * D / r * (la + lb + lc) - D * Rd := by ring
  have e5 : 2 * D / r * (3 * L) = 6 * D / r * L := by ring
  rw [e4] at hSig; rw [e3] at hRd'; rw [e5] at h6
  subst hlc
  nlinarith

/-- The arithmetic of stage 1. -/
lemma stage1_arith {κ k L lb : ℝ} (hL : 0 < L) (hk : 4 ≤ k) (hκ : 0 ≤ κ) (hlb : L - Real.log 2 ≤ lb)
    (h2 : Real.log 2 ≤ L / 2) :
    (2 * κ + 1) / 2 + 1 / k ≤ (3 * κ + 2) * (lb / (4 * L)) + (3 * κ + 2) * (L / (4 * L)) := by
  have hk1 : 1 / k ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk
  have hlb' : 3 * L / 2 ≤ lb + L := by linarith
  have : (3 * κ + 2) * (lb / (4 * L)) + (3 * κ + 2) * (L / (4 * L)) = (3 * κ + 2) * ((lb + L) / (4 * L)) := by ring
  rw [this]
  have h3 : 3 / 8 ≤ (lb + L) / (4 * L) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  nlinarith

lemma natCast_sub_ge (n m : ℕ) : (n : ℝ) - m ≤ ((n - m : ℕ) : ℝ) := by
  rcases le_total m n with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h

lemma log_prod_pow_le {r : ℕ} (u : Fin r → ℕ) (hu : ∀ e, 0 < u e) (X : ℕ) (hX : 0 < X)
    (hd : (∏ e : Fin r, u e ^ ((e : ℕ) + 1)) ∣ X) :
    ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (u e) ≤ Real.log X := by
  have hle : ((∏ e : Fin r, u e ^ ((e : ℕ) + 1) : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.le_of_dvd hX hd
  have hpos : (0 : ℝ) < ((∏ e : Fin r, u e ^ ((e : ℕ) + 1) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun e _ => pow_pos (hu e) _
  calc ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (u e)
      = Real.log ((∏ e : Fin r, u e ^ ((e : ℕ) + 1) : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_prod]
        · apply Finset.sum_congr rfl; intro e _; rw [Real.log_pow]; push_cast; ring
        · intro e _; exact pow_ne_zero _ (by exact_mod_cast (hu e).ne')
    _ ≤ Real.log X := Real.log_le_log hpos hle

theorem smallRadicalEncoding : SmallRadicalEncoding := by
  intro j r m D N κ k a b c hj hr hDN hadm hk ha hab hcop habc hc4 hrad
  set x : Fin 3 → ℕ := ![a, b, c] with hxdef
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hxpos : ∀ v, 0 < x v := by intro v; fin_cases v <;> simp [x] <;> omega
  have hxle : ∀ v, x v ≤ c := by intro v; fin_cases v <;> simp [x] <;> omega
  choose w u hwu hcopu hineq using fun v => primePowerGrouping (x v) r (hxpos v) hr
  -- divisibility facts
  have hprod_dvd : ∀ v, (∏ e, u v e ^ ((e : ℕ) + 1)) ∣ x v := fun v => ⟨w v, by rw [hwu v]; ring⟩
  have hu_dvd : ∀ v e, u v e ∣ x v := fun v e =>
    (dvd_pow_self (u v e) (Nat.succ_ne_zero _)).trans ((Finset.dvd_prod_of_mem _ (Finset.mem_univ e)).trans (hprod_dvd v))
  have hw_dvd : ∀ v, w v ∣ x v := fun v => ⟨_, hwu v⟩
  have hupos : ∀ v e, 0 < u v e := fun v e => Nat.pos_of_dvd_of_pos (hu_dvd v e) (hxpos v)
  have hwpos : ∀ v, 0 < w v := fun v => Nat.pos_of_dvd_of_pos (hw_dvd v) (hxpos v)
  have hule : ∀ v e, u v e ≤ c := fun v e => (Nat.le_of_dvd (hxpos v) (hu_dvd v e)).trans (hxle v)
  have hwle : ∀ v, w v ≤ c := fun v => (Nat.le_of_dvd (hxpos v) (hw_dvd v)).trans (hxle v)
  -- pairwise coprimality of `a, b, c`
  have hac : a.Coprime c := by rw [← habc, add_comm]; exact Nat.coprime_add_self_right.mpr hcop
  have hbc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hxcop : ∀ v v', v ≠ v' → (x v).Coprime (x v') := by
    intro v v' h
    have hx0 : x 0 = a := rfl
    have hx1 : x 1 = b := rfl
    have hx2 : x 2 = c := rfl
    have h3 : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
    rcases h3 v with rfl | rfl | rfl <;> rcases h3 v' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl h
        | (simp only [hx0, hx1, hx2]
           first | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm)
  -- the point and the weights
  set L := Real.log c with hLdef
  have hc1 : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hL : 0 < L := Real.log_pos hc1
  let z : EncodingVar r → ℤ := fun l => match l with
    | .inl i => (x i.castSucc : ℤ)
    | .inr (.inl v) => (w v : ℤ)
    | .inr (.inr (v, e)) => (u v e : ℤ)
  have hz : ∀ l, ∃ n : ℕ, z l = n ∧ 0 < n ∧ n ≤ c := by
    rintro (i | v | ⟨v, e⟩)
    · exact ⟨_, rfl, hxpos _, hxle _⟩
    · exact ⟨_, rfl, hwpos v, hwle v⟩
    · exact ⟨_, rfl, hupos v e, hule v e⟩
  have hhz : ∀ l, 0 ≤ intLogHeight (z l) ∧ intLogHeight (z l) ≤ L := by
    intro l
    obtain ⟨n, hn, hn0, hnc⟩ := hz l
    rw [hn, intLogHeight_natCast hn0]
    exact ⟨Real.log_nonneg (by exact_mod_cast hn0), Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hnc)⟩
  let τ : EncodingVar r → ℝ := fun l => intLogHeight (z l) / (4 * L)
  have hk4 : (4 : ℝ) ≤ k := by
    have h8 : 2 ^ 3 ≤ (r + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : 4 ≤ k := le_trans (by unfold minSize; nlinarith) hk
    exact_mod_cast this
  refine ⟨z, τ, by simp [z, x], by simp [z, x], ?_, ?_, ?_⟩
  · -- weights
    intro l
    obtain ⟨h0, h1⟩ := hhz l
    refine ⟨by positivity, ?_, ?_⟩
    · simp only [τ]; rw [div_mul_cancel₀ _ (by positivity)]
    · simp only [τ]; rw [div_le_iff₀ (by positivity)]; linarith
  · -- factorization relations
    intro v
    have hcast : ((x v : ℕ) : ℤ) = (w v : ℤ) * ∏ e, ((u v e : ℕ) : ℤ) ^ ((e : ℕ) + 1) := by
      rw [hwu v]; push_cast; ring
    have hc' : ((a : ℤ) + b) = c := by exact_mod_cast habc
    have heval : eval z (abcForm r v) = (x v : ℤ) := by
      fin_cases v
      · simp [abcForm, z, x]
      · simp [abcForm, z, x]
      · simp [abcForm, z, x, hc']
    simp only [factorizationRelation, map_sub, map_mul, map_prod, map_pow, eval_X, heval]
    rw [hcast]
    simp [z]
  · -- the two stages
    intro s hs
    have hc' : ((a : ℤ) + b) = c := by exact_mod_cast habc
    have hkmin := hk
    unfold minSize at hkmin
    have hu_eval : ∀ v e, eval z (stageFactor r 0 (.inl (v, e))) = (u v e : ℤ) := by
      intro v e; simp [stageFactor, z]
    have hhu : ∀ v e, intLogHeight (u v e : ℤ) = Real.log (u v e) := fun v e => intLogHeight_natCast (hupos v e)
    have hlogx : ∀ v, Real.log (x v) ≤ L := fun v =>
      Real.log_le_log (by exact_mod_cast hxpos v) (by exact_mod_cast hxle v)
    have hτa : τ (.inl 0) = Real.log a / (4 * L) := by
      simp only [τ]; rw [show z (.inl 0) = (a : ℤ) by simp [z, x], intLogHeight_natCast ha]
    have hτb : τ (.inl 1) = Real.log b / (4 * L) := by
      simp only [τ]; rw [show z (.inl 1) = (b : ℤ) by simp [z, x], intLogHeight_natCast hb]
    interval_cases s
    · -- stage 0: the grouping factors
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (⟨v, e⟩ | i)
        · refine ⟨?_, ?_, ?_⟩
          · simp only [stageMultiplicity]
            have h1 : (e : ℕ) * D ≤ r * N := Nat.mul_le_mul e.isLt.le (by omega)
            have h2 : r ≤ (r + 2) ^ 3 := le_trans (Nat.le_add_right r 2) (Nat.le_self_pow (by norm_num) _)
            have h3 : r * N ≤ (r + 2) ^ 3 * (N + 1) := Nat.mul_le_mul h2 (Nat.le_succ N)
            omega
          · rw [hu_eval]; exact_mod_cast hupos v e
          · rw [hu_eval, hhu]
            exact Real.log_le_log (by exact_mod_cast hupos v e) (by exact_mod_cast hule v e)
        · simp [stageMultiplicity, stageFactor, intLogHeight_one, hL.le]
      · rintro (⟨v, e⟩ | i) (⟨v', e'⟩ | i') hne
        · simp only [hu_eval]
          rw [Nat.isCoprime_iff_coprime]
          by_cases hv : v = v'
          · subst hv
            have : e ≠ e' := fun h => hne (by rw [h])
            exact hcopu v this
          · exact Nat.Coprime.coprime_dvd_left (hu_dvd v e)
              (Nat.Coprime.coprime_dvd_right (hu_dvd v' e') (hxcop v v' hv))
        · simp only [hu_eval, stageFactor, map_one]; exact isCoprime_one_right
        · simp only [hu_eval, stageFactor, map_one]; exact isCoprime_one_left
        · simp only [stageFactor, map_one]; exact isCoprime_one_left
      · simp only [stageDegreeBound]
        have := (hhz (.inl 0)).1; have := (hhz (.inl 1)).1
        have hτ0 : 0 ≤ τ (.inl 0) := by simp only [τ]; positivity
        have hτ1 : 0 ≤ τ (.inl 1) := by simp only [τ]; positivity
        have : (2 * D : ℝ) ≤ N := by exact_mod_cast hDN
        positivity
      · simp only [stageDegreeBound, hτa, hτb]
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [stageMultiplicity, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, hu_eval, hhu]
        set M : ℝ := (((m + 1) ^ 2 : ℕ) : ℝ) with hMdef
        -- the lower bound, term by term
        have hterm : ∀ v (e : Fin r),
            (((e : ℕ) : ℝ) * D * Real.log (u v e) - 4 * M * ((((e : ℕ) : ℝ) + 1) * Real.log (u v e))) / (4 * L) ≤
              (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ) * (Real.log (u v e) / (4 * L)) := by
          intro v e
          have hlu : 0 ≤ Real.log (u v e) := Real.log_nonneg (by exact_mod_cast hupos v e)
          have hge := natCast_sub_ge ((e : ℕ) * D) (4 * (m + 1) ^ 2 * ((e : ℕ) + 1))
          push_cast at hge
          rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
          have := mul_le_mul_of_nonneg_right hge hlu
          rw [hMdef]; push_cast; nlinarith
        refine le_trans ?_ (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => hterm v e)
        set S : ℝ := ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (u v e) with hSdef
        set T : ℝ := ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (u v e) with hTdef
        have hsplit : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) * D * Real.log (u v e) -
            4 * M * ((((e : ℕ) : ℝ) + 1) * Real.log (u v e))) / (4 * L) = (D * S - 4 * M * T) / (4 * L) := by
          rw [hSdef, hTdef, sub_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
            ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro e _
          ring
        rw [hsplit]
        -- the inputs of the arithmetic lemma
        have hx0 : x 0 = a := rfl
        have hx1 : x 1 = b := rfl
        have hx2 : x 2 = c := rfl
        have hΛ : ∑ v, Real.log (x v) = Real.log a + Real.log b + Real.log c := by
          rw [Fin.sum_univ_three, hx0, hx1, hx2]
        have hradsum : ∑ v, Real.log (rad (x v)) = Real.log (rad (a * b * c)) := by
          have hcop3 : (a * b).Coprime c := Nat.coprime_mul_iff_left.mpr ⟨hac, hbc⟩
          rw [rad_mul_of_coprime hcop3, rad_mul_of_coprime hcop, Fin.sum_univ_three, hx0, hx1, hx2]
          push_cast
          rw [Real.log_mul (by have := rad_pos a; have := rad_pos b; positivity) (by have := rad_pos c; positivity),
            Real.log_mul (by have := rad_pos a; positivity) (by have := rad_pos b; positivity)]
        have hS : (1 - 2 / (r : ℝ)) * (Real.log a + Real.log b + Real.log c) - Real.log (rad (a * b * c)) ≤ S := by
          rw [← hΛ, ← hradsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_le_sum fun v _ => hineq v
        have hT : T ≤ Real.log a + Real.log b + Real.log c := by
          rw [← hΛ]
          exact Finset.sum_le_sum fun v _ => log_prod_pow_le (u v) (hupos v) (x v) (hxpos v) (hprod_dvd v)
        have hsum : Real.log a + Real.log b + Real.log c ≤ 3 * L := by
          have := hlogx 0; have := hlogx 1; have := hlogx 2
          rw [hx0] at *; rw [hx1] at *; rw [hx2] at *; linarith
        have hadm' : ((N : ℝ) + 12 * M + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r) := by
          have := hadm; unfold IsFirstStageAdmissible at this
          rw [hMdef]; exact_mod_cast this
        exact stage0_arith hL (by exact_mod_cast hj) (by exact_mod_cast hr) hk4 (by positivity)
          (by positivity) hadm' hS hT hrad hsum rfl
    · -- stage 1: `b` and `c`
      have hb_eval : eval z (stageFactor r 1 (.inr 0)) = (b : ℤ) := by
        simp [stageFactor, abcForm, z, x]
      have hc_eval : eval z (stageFactor r 1 (.inr 1)) = (c : ℤ) := by
        simp [stageFactor, abcForm, z, x, hc']
      have hone : ∀ y, eval z (stageFactor r 1 (.inl y)) = 1 := by intro y; simp [stageFactor]
      have hblog : Real.log b ≤ L := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (show b ≤ c by omega))
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (y | i)
        · simp [stageMultiplicity, hone, intLogHeight_one, hL.le]
        · fin_cases i
          · refine ⟨by simp only [stageMultiplicity]; omega, ?_, ?_⟩
            · simp only [Fin.zero_eta, hb_eval]; exact_mod_cast hb
            · simp only [Fin.zero_eta, hb_eval, intLogHeight_natCast hb]; exact hblog
          · refine ⟨by simp only [stageMultiplicity]; omega, ?_, ?_⟩
            · simp only [Fin.mk_one, hc_eval]; exact_mod_cast (show 0 < c by omega)
            · simp only [Fin.mk_one, hc_eval, intLogHeight_natCast (show 0 < c by omega)]; exact le_rfl
      · rintro (y | i) (y' | i') hne
        · rw [hone, hone]; exact isCoprime_one_left
        · rw [hone]; exact isCoprime_one_left
        · rw [hone]; exact isCoprime_one_right
        · have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
          rcases h2 i with rfl | rfl <;> rcases h2 i' with rfl | rfl
          · exact absurd rfl hne
          · rw [hb_eval, hc_eval, Nat.isCoprime_iff_coprime]; exact hbc
          · rw [hb_eval, hc_eval, Nat.isCoprime_iff_coprime]; exact hbc.symm
          · exact absurd rfl hne
      · simp only [stageDegreeBound]; positivity
      · simp only [stageDegreeBound]
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        simp only [stageMultiplicity, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, hb_eval, hc_eval,
          intLogHeight_natCast hb, intLogHeight_natCast (show 0 < c by omega)]
        push_cast
        have hlb : L - Real.log 2 ≤ Real.log b := by
          have : (c : ℝ) ≤ 2 * b := by exact_mod_cast (show c ≤ 2 * b by omega)
          have := Real.log_le_log (by positivity) this
          rw [Real.log_mul (by norm_num) (by exact_mod_cast hb.ne')] at this
          linarith
        have h2 : Real.log 2 ≤ L / 2 := by
          have : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hc4)
          have h4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          linarith
        exact stage1_arith hL hk4 (by positivity) hlb h2

end OwnAbc
