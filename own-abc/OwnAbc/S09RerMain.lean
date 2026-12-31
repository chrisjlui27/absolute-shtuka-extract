import OwnAbc.S09RerCore
import OwnAbc.S09RerFlat
import OwnAbc.S09DualFinal

/-!
# Step 9, rerouting part 14: the rerouting bound

Status: **ours** (Mathlib + release *definitions*). Memo §11 ("Count, size, conversion", "Flat").

`flat_bound`: if `W ≲_memC N^{⊗β}` and the flat obeys `distLeAdd memC`, then
`F(W) = 2κ · u log 2 · κ√2 ≤ β (log 2 · (u + 4κ) + |E| · ghz)`.
`mem_main`: with `κ = 100`, `β = 21 000` and data at precision `C' = 8000`, `W ≲_memC N^{⊗β}`.
`rerouting_own : Rerouting`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace OwnAbc.Step9.Rer
open Finset ArithmeticProofFramework OwnAbc.Step9.Dual

variable {κ : ℕ}

theorem cen_dist (hκ : 1 ≤ κ) (e : CW κ) :
    dist (ypos κ (cen κ e false)) (ypos κ (cen κ e true)) = κ * Real.sqrt 2 := by
  rw [dist_ypos]
  have h2 : Real.sqrt ((κ : ℝ) ^ 2 + (κ : ℝ) ^ 2) = κ * Real.sqrt 2 := by
    rw [show (κ : ℝ) ^ 2 + (κ : ℝ) ^ 2 = (κ : ℝ) ^ 2 * 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rcases e with ⟨b, j⟩
  have hj := j.2
  cases b
  · simp only [cen]
    rw [← h2]
    congr 1
    push_cast [Nat.cast_sub (show (j : ℕ) ≤ κ by omega), Nat.cast_sub (show (j : ℕ) ≤ 2 * κ by omega)]
    ring
  · simp only [cen]
    rw [← h2]
    congr 1
    push_cast
    ring

theorem dist_le_diam (p q : Lam κ) : dist (ypos κ p) (ypos κ q) ≤ 4 * κ := by
  refine (dist_ypos_le p q).trans ?_
  have a1 := p.1.2; have a2 := p.2.2; have b1 := q.1.2; have b2 := q.2.2
  have h1 : |((p.1 : ℕ) : ℝ) - ((q.1 : ℕ) : ℝ)| ≤ 2 * κ := by
    rw [abs_le]
    constructor
    · have : ((p.1 : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
      have : ((q.1 : ℕ) : ℝ) ≤ 2 * κ := by exact_mod_cast (show (q.1 : ℕ) ≤ 2 * κ by omega)
      linarith
    · have : ((q.1 : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
      have : ((p.1 : ℕ) : ℝ) ≤ 2 * κ := by exact_mod_cast (show (p.1 : ℕ) ≤ 2 * κ by omega)
      linarith
  have h2 : |((p.2 : ℕ) : ℝ) - ((q.2 : ℕ) : ℝ)| ≤ 2 * κ := by
    rw [abs_le]
    constructor
    · have : ((p.2 : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
      have : ((q.2 : ℕ) : ℝ) ≤ 2 * κ := by exact_mod_cast (show (q.2 : ℕ) ≤ 2 * κ by omega)
      linarith
    · have : ((q.2 : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
      have : ((p.2 : ℕ) : ℝ) ≤ 2 * κ := by exact_mod_cast (show (p.2 : ℕ) ≤ 2 * κ by omega)
      linarith
  linarith

theorem Lw_mul_le {u : ℕ} (e : Ed (Lam κ)) :
    (Lw κ u e : ℝ) * dist (ypos κ e.1.1) (ypos κ e.1.2) ≤ u + 4 * κ := by
  have hd : 0 < dist (ypos κ e.1.1) (ypos κ e.1.2) := lt_of_lt_of_le one_pos (one_le_dist e.2)
  have hc : (Lw κ u e : ℝ) < u / dist (ypos κ e.1.1) (ypos κ e.1.2) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) hd.le)
  have := dist_le_diam (κ := κ) e.1.1 e.1.2
  calc (Lw κ u e : ℝ) * dist (ypos κ e.1.1) (ypos κ e.1.2)
      ≤ (u / dist (ypos κ e.1.1) (ypos κ e.1.2) + 1) * dist (ypos κ e.1.1) (ypos κ e.1.2) :=
        mul_le_mul_of_nonneg_right hc.le hd.le
    _ = u + dist (ypos κ e.1.1) (ypos κ e.1.2) := by field_simp
    _ ≤ u + 4 * κ := by linarith

/-- **The flat side.** -/
theorem flat_bound (F : TensorValuation EuclideanPlane) (hd : ∀ p q, F.d p q = dist p q)
    (hF : F.distLeAdd memC) (hκ : 1 ≤ κ) {u : ℕ} (β : ℕ)
    (hmem : MemExpCondition memC (Wt κ u) (tensorPower β (netN (M := u) (Lw κ u)))) :
    2 * κ * (u * (Real.log 2 * (κ * Real.sqrt 2))) ≤
      β * (Real.log 2 * (u + 4 * κ) + Fintype.card (Ed (Lam κ)) * ghzV F (ypos κ)) := by
  classical
  have : Nonempty (Ed (Lam κ)) :=
    ⟨⟨((0, 0), (⟨1, by omega⟩, 0)), fun h0 => by
      have := congrArg (fun p : Lam κ => (p.1 : ℕ)) h0; simp at this⟩⟩
  have : Inhabited (Fin u → Bool) := ⟨fun _ => false⟩
  have h1 := hF (Wt κ u) (tensorPower β (netN (M := u) (Lw κ u))) (ypos κ) (integral_edgesT _ _)
    (integral_pow (integral_netN _) β) (Step9.edgesT_ne_zero _ _) (tensorPower_ne (netN_ne_zero _) β) hmem
  rw [val_pow F _ (netN_ne_zero _) β] at h1
  have h2 := val_netN_le (M := u) F (ypos κ) (Lw κ u) (Lw_le u) (Real.log 2 * (u + 4 * κ)) (fun e => by
    rw [hd]
    have := Lw_mul_le (u := u) e
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith)
  have h3 : F.val (labelledTensor (Wt κ u) (ypos κ)) = 2 * κ * (u * (Real.log 2 * (κ * Real.sqrt 2))) := by
    unfold Wt
    rw [Step9.val_edgesT]
    simp only [hd, cen_dist hκ, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  rw [h3] at h1
  calc _ ≤ (β : ℝ) * F.val (labelledTensor (netN (M := u) (Lw κ u)) (ypos κ)) := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

theorem card_PVar (g k u : ℕ) (nb : Fin g × Fin g → Fin 4 → ℕ) :
    Fintype.card (PVar g k u nb) = 2 * (g + 1) * g * k * u + ∑ c, ∑ i, nb c i := by
  simp only [PVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool, Fintype.card_fin, Pt]
  ring

/-- The cost arithmetic (κ = 100, β = 21 000). -/
theorem cost_num {u h k n bits lam lb A E : ℕ} (hu : 8000 ≤ u) (hh : 1 ≤ h) (hkn : h * k ≤ n + h)
    (hhn : 10 ^ 6 * h ≤ n) (hn : 10 ^ 8 ≤ n) (hE : E ≤ 201 ^ 4)
    (hbits : bits ≤ 2 * u * k * ((100 * h) * (100 * h)) + 4 * u * A)
    (hA : 1000 * A ≤ k * ((100 * h) * (100 * h)) + 1000) (hlb : 1000 * lb ≤ u + 2000) (hlam : lam = lb * k) :
    ((bits + (100 * h) * (100 * h) * 4 * lam : ℕ) : ℝ) / (u * h) + 8 * ((100 * h : ℕ) : ℝ) * k + E ≤
      n * 21000 := by
  subst hlam
  have hu' : (8000 : ℝ) ≤ u := by exact_mod_cast hu
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hkn' : (h : ℝ) * k ≤ n + h := by exact_mod_cast hkn
  have hhn' : (10 : ℝ) ^ 6 * h ≤ n := by exact_mod_cast hhn
  have hn' : (10 : ℝ) ^ 8 ≤ n := by exact_mod_cast hn
  have hE' : (E : ℝ) ≤ 201 ^ 4 := by exact_mod_cast hE
  have hbits' : (bits : ℝ) ≤ 2 * u * k * ((100 * h) * (100 * h)) + 4 * u * A := by exact_mod_cast hbits
  have hA' : 1000 * (A : ℝ) ≤ k * ((100 * h) * (100 * h)) + 1000 := by exact_mod_cast hA
  have hlb' : 1000 * (lb : ℝ) ≤ u + 2000 := by exact_mod_cast hlb
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ h * k := by positivity
  have huh : (0 : ℝ) < u * h := by positivity
  have hnum : ((bits + (100 * h) * (100 * h) * 4 * (lb * k) : ℕ) : ℝ) ≤ u * h * (20090 * (h * k) + 4) := by
    push_cast
    have e1 : 4 * (u : ℝ) * A ≤ 4 * u * (10 * h * h * k + 1) := by
      have : (A : ℝ) ≤ 10 * h * h * k + 1 := by nlinarith
      have : (0 : ℝ) ≤ 4 * u := by positivity
      nlinarith
    have e2 : (100 * (h : ℝ)) * (100 * h) * 4 * (lb * k) ≤ 50 * u * (h * h * k) := by
      have hhk : (0 : ℝ) ≤ h * h * k := by positivity
      have : (lb : ℝ) * (h * h * k) ≤ (u + 2000) / 1000 * (h * h * k) :=
        mul_le_mul_of_nonneg_right (by linarith) hhk
      nlinarith
    have e3 : 4 * (u : ℝ) ≤ u * h * 4 := by nlinarith
    nlinarith
  have hc1 : ((bits + (100 * h) * (100 * h) * 4 * (lb * k) : ℕ) : ℝ) / (u * h) ≤ 20090 * (h * k) + 4 := by
    rw [div_le_iff₀ huh]; linarith
  push_cast at hc1 ⊢
  nlinarith

/-- The error arithmetic (precision `C' = 8000`). -/
theorem err_num {u A N n : ℕ} {D Ms C : ℝ} (hu : 8000 ≤ u) (hD : 1 ≤ D) (hMs0 : 0 ≤ Ms)
    (hMs : Ms ≤ D * 2 ^ (7 * u + 4)) (hAN : N < 1000 * A) (hAC : 10 * C * n ≤ A) (hC : 1 ≤ C) (hn : 1 ≤ n) :
    1 / 2 ^ A + Ms ^ N / (((2 ^ (8000 * u) : ℕ) : ℝ) ^ A * D ^ N) ≤ Real.exp (-(C + 1) * n) := by
  have hDN : (0 : ℝ) < D ^ N := pow_pos (by linarith) _
  have h1 : Ms ^ N ≤ D ^ N * (2 : ℝ) ^ ((7 * u + 4) * N) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ hMs0 hMs N
  have hexp : (7 * u + 4) * N + A ≤ 8000 * u * A := by
    have : (7 * u + 4) * N ≤ (7 * u + 4) * (1000 * A) := Nat.mul_le_mul_left _ hAN.le
    nlinarith
  have h2 : (((2 ^ (8000 * u) : ℕ) : ℝ) ^ A) = (2 : ℝ) ^ ((7 * u + 4) * N) * 2 ^ A * 2 ^ (8000 * u * A - ((7 * u + 4) * N + A)) := by
    push_cast
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have h3 : Ms ^ N / (((2 ^ (8000 * u) : ℕ) : ℝ) ^ A * D ^ N) ≤ 1 / 2 ^ A := by
    rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ (8000 * u * A - ((7 * u + 4) * N + A)) := one_le_pow₀ one_le_two
    calc Ms ^ N * 2 ^ A ≤ D ^ N * (2 : ℝ) ^ ((7 * u + 4) * N) * 2 ^ A :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ D ^ N * (2 : ℝ) ^ ((7 * u + 4) * N) * 2 ^ A * 2 ^ (8000 * u * A - ((7 * u + 4) * N + A)) := by
          nlinarith [show (0 : ℝ) ≤ D ^ N * (2 : ℝ) ^ ((7 * u + 4) * N) * 2 ^ A by positivity]
      _ = 1 * ((2 : ℝ) ^ ((7 * u + 4) * N) * 2 ^ A * 2 ^ (8000 * u * A - ((7 * u + 4) * N + A)) * D ^ N) := by
          ring
  have h4 : (2 : ℝ) ^ A = Real.exp (A * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have hl := Real.log_two_gt_d9
  have hl1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCn : 1 ≤ C * n := by nlinarith
  calc 1 / 2 ^ A + Ms ^ N / (((2 ^ (8000 * u) : ℕ) : ℝ) ^ A * D ^ N) ≤ 1 / 2 ^ A + 1 / 2 ^ A := by linarith
    _ = Real.exp (Real.log 2 - A * Real.log 2) := by
        rw [Real.exp_sub, Real.exp_log two_pos, ← h4]; ring
    _ ≤ Real.exp (-(C + 1) * n) := by
        apply Real.exp_le_exp.2
        have : 10 * C * n * Real.log 2 ≤ A * Real.log 2 := mul_le_mul_of_nonneg_right hAC (by linarith)
        nlinarith

/-- The entry arithmetic. -/
theorem entry_num {H : ℝ} (hH : 1 ≤ H) {u h k n : ℕ} (hkn : h * k ≤ n + h) (hhn : h ≤ n) :
    (2 : ℝ) ^ (18 * u * ((100 * h) * (100 * h)) * k) * (H ^ k) ^ ((100 * h) * (100 * h) * 4) ≤
      ((2 ^ (18 * u) * H ^ 4) ^ (2 * 10 ^ 4)) ^ ((h + 1) * n) := by
  have hB : (1 : ℝ) ≤ 2 ^ (18 * u) * H ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hH)
  have e : (2 : ℝ) ^ (18 * u * ((100 * h) * (100 * h)) * k) * (H ^ k) ^ ((100 * h) * (100 * h) * 4) =
      (2 ^ (18 * u) * H ^ 4) ^ ((100 * h) * (100 * h) * k) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 2 <;> ring
  rw [e, ← pow_mul]
  apply pow_le_pow_right₀ hB
  have : h * (h * k) ≤ h * (n + h) := Nat.mul_le_mul_left _ hkn
  have : h * (n + h) ≤ h * (n + n) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- Polynomial against `C² log`. -/
theorem poly_log {K L C a n : ℝ} (hK : 0 < K) (ha : 1 ≤ a) (hC : 1 ≤ C) (hn : a * C ^ 3 ≤ n) (hL0 : 0 ≤ L)
    (hbig : (K * L) ^ 3 ≤ n) : K * C ^ 2 * L ≤ n := by
  by_cases hc : K * L ≤ a * C
  · calc K * C ^ 2 * L = C ^ 2 * (K * L) := by ring
      _ ≤ C ^ 2 * (a * C) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = a * C ^ 3 := by ring
      _ ≤ n := hn
  · push Not at hc
    have hCK : C ≤ K * L := by nlinarith
    have hKL : 0 ≤ K * L := by positivity
    calc K * C ^ 2 * L = C ^ 2 * (K * L) := by ring
      _ ≤ (K * L) ^ 2 * (K * L) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hCK 2) hKL
      _ = (K * L) ^ 3 := by ring
      _ ≤ n := hbig

/-- Eventually `(K log (10 u x))³ ≤ x`. -/
theorem eventually_log {K : ℝ} (hK : 0 < K) (u : ℕ) (hu : 1 ≤ u) :
    ∃ N₀ : ℝ, ∀ x : ℝ, N₀ ≤ x → (K * Real.log (10 * u * x)) ^ 3 ≤ x := by
  have hc : (0 : ℝ) < 1 / (8 * K ^ 3) := by positivity
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((Real.isLittleO_pow_log_id_atTop (n := 3)).def hc)
  refine ⟨max N₁ (10 * u), fun x hx => ?_⟩
  have hx1 : N₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 10 * (u : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hx0 : 1 ≤ x := by linarith
  have h1 := hN₁ x hx1
  simp only [Real.norm_eq_abs, id] at h1
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx0
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)] at h1
  have hl : Real.log (10 * u * x) ≤ 2 * Real.log x := by
    rw [show 2 * Real.log x = Real.log (x * x) by rw [Real.log_mul (by linarith) (by linarith)]; ring]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hl0 : 0 ≤ Real.log (10 * u * x) := Real.log_nonneg (by nlinarith)
  calc (K * Real.log (10 * u * x)) ^ 3 ≤ (K * (2 * Real.log x)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hl hK.le) 3
    _ = 8 * K ^ 3 * Real.log x ^ 3 := by ring
    _ ≤ 8 * K ^ 3 * (1 / (8 * K ^ 3) * x) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = x := by field_simp

/-- The count arithmetic. -/
theorem count_num {c u h k n : ℕ} {η C a : ℝ} (hη : 0 < η) (hu : 1 ≤ u) (hk1 : 1 ≤ k) (hk : k ≤ 2 * n)
    (hhC : (h : ℝ) ≤ 2 * C) (hC : 1 ≤ C) (ha : 1 ≤ a) (hn : a * C ^ 3 ≤ n)
    (hbig : (24 * 10 ^ 4 / η * Real.log (10 * u * n)) ^ 3 ≤ n)
    (hc : c ≤ ((k + 1) * (k + 1) * (4 * u * k + 1) ^ 4) ^ ((100 * h) * (100 * h))) :
    (c : ℝ) ≤ Real.exp (η * n) := by
  have hn1 : 1 ≤ n := by omega
  have hb : (k + 1) * (k + 1) * (4 * u * k + 1) ^ 4 ≤ (10 * u * n) ^ 6 := by
    have h1 : k + 1 ≤ 10 * u * n := by nlinarith
    have h2 : 4 * u * k + 1 ≤ 10 * u * n := by nlinarith
    calc (k + 1) * (k + 1) * (4 * u * k + 1) ^ 4 ≤ (10 * u * n) * (10 * u * n) * (10 * u * n) ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h1) (Nat.pow_le_pow_left h2 4)
      _ = (10 * u * n) ^ 6 := by ring
  have hc' : c ≤ (10 * u * n) ^ (6 * ((100 * h) * (100 * h))) := by
    rw [pow_mul]; exact hc.trans (Nat.pow_le_pow_left hb _)
  have hx : (0 : ℝ) < 10 * u * n := by
    have : (1 : ℝ) ≤ u := by exact_mod_cast hu
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    positivity
  have hcR : (c : ℝ) ≤ Real.exp ((6 * ((100 * h) * (100 * h)) : ℕ) * Real.log (10 * u * n)) := by
    rw [Real.exp_nat_mul, Real.exp_log hx]
    exact_mod_cast hc'
  refine hcR.trans (Real.exp_le_exp.2 ?_)
  have hL0 : 0 ≤ Real.log (10 * u * n) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ u := by exact_mod_cast hu
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith)
  have hP := poly_log (K := 24 * 10 ^ 4 / η) (by positivity) ha hC hn hL0 hbig
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hh2 : (h : ℝ) ^ 2 ≤ 4 * C ^ 2 := by nlinarith
  push_cast
  have : 6 * (100 * (h : ℝ) * (100 * h)) * Real.log (10 * u * n) ≤ 24 * 10 ^ 4 * C ^ 2 * Real.log (10 * u * n) := by
    have : 6 * (100 * (h : ℝ) * (100 * h)) ≤ 24 * 10 ^ 4 * C ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hL0
  have e : 24 * 10 ^ 4 * C ^ 2 * Real.log (10 * u * n) = η * (24 * 10 ^ 4 / η * C ^ 2 * Real.log (10 * u * n)) := by
    field_simp
  rw [e] at this
  nlinarith

namespace RData
variable {u : ℕ} (d : RData u)

theorem nbL_le (ℓ : Fin (d.J + 2)) (i : Fin 4) : d.nbL ℓ i ≤ 4 * u := by
  have h1 : d.nbL ℓ i ≤ ∑ i, d.nbL ℓ i := single_le_sum (f := d.nbL ℓ) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [d.sum_nbL] at h1
  split_ifs at h1 <;> omega

theorem key_snd_le {k : ℕ} (ω : Fin k → Fin (d.J + 2)) : (d.key ω).2.1 ≤ k := by
  show (univ.filter fun t => ω t = 1).card ≤ k
  exact (card_le_univ _).trans (le_of_eq (Fintype.card_fin k))

theorem key_side_le {k : ℕ} (ω : Fin k → Fin (d.J + 2)) (i : Fin 4) : (d.key ω).2.2 i ≤ 4 * u * k := by
  show ∑ t, d.nbL (ω t) i ≤ 4 * u * k
  calc ∑ t, d.nbL (ω t) i ≤ ∑ _t : Fin k, 4 * u := sum_le_sum fun t _ => d.nbL_le _ i
    _ = 4 * u * k := by simp [mul_comm]

theorem keys_card (k : ℕ) : (d.keys k).card ≤ (k + 1) * (k + 1) * (4 * u * k + 1) ^ 4 := by
  have hsub : d.keys k ⊆ range (k + 1) ×ˢ range (k + 1) ×ˢ Fintype.piFinset fun _ : Fin 4 => range (4 * u * k + 1) := by
    intro K hK
    obtain ⟨ω, -, rfl⟩ := mem_image.1 hK
    simp only [mem_product, mem_range, Fintype.mem_piFinset]
    exact ⟨Nat.lt_succ_of_le (d.key_fst_le ω), Nat.lt_succ_of_le (d.key_snd_le ω),
      fun i => Nat.lt_succ_of_le (d.key_side_le ω i)⟩
  refine (card_le_card hsub).trans (le_of_eq ?_)
  simp [card_product, Fintype.card_piFinset, mul_assoc]

theorem good_card (g k A : ℕ) :
    (d.good g k A).card ≤ ((k + 1) * (k + 1) * (4 * u * k + 1) ^ 4) ^ (g * g) := by
  refine (card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin]
  exact Nat.pow_le_pow_left (d.keys_card k) _

theorem good_bits {g k A : ℕ} {Kv : Fin g × Fin g → ℕ × ℕ × (Fin 4 → ℕ)} (hKv : Kv ∈ d.good g k A) :
    ∑ c, ∑ i, (Kv c).2.2 i ≤ 2 * u * k * (g * g) + 4 * u * A := by
  simp only [good, mem_filter, Fintype.mem_piFinset] at hKv
  obtain ⟨hK, hs, ht⟩ := hKv
  have hc : ∀ c, ∑ i, (Kv c).2.2 i = 2 * u * k + 2 * u * ((Kv c).1 + (Kv c).2.1) := fun c => by
    obtain ⟨ω, -, hω⟩ := mem_image.1 (hK c)
    rw [← hω]; exact d.bits_key ω
  simp only [hc, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul]
  nlinarith

theorem mass_le (f : (Fin 4 → Fin (2 ^ u)) → ℤ) (M : ℝ) (hf : ∀ x, |(f x : ℝ)| ≤ M) :
    (mass f : ℝ) ≤ ((2 : ℝ) ^ u) ^ 4 * M := by
  unfold mass
  push_cast
  calc ∑ x, |(f x : ℝ)| ≤ ∑ _x : Fin 4 → Fin (2 ^ u), M := sum_le_sum fun x _ => hf x
    _ = ((2 : ℝ) ^ u) ^ 4 * M := by simp

theorem letF_zero : d.letF 0 = d.nL2 := rfl
theorem letF_one : d.letF (Fin.succ 0) = d.nL1 := rfl
theorem letF_ss (j : Fin d.J) : d.letF j.succ.succ = fun x => (d.co j : ℤ) * d.sq j x := rfl

/-- **The masses.** -/
theorem massSum_le (C' : ℕ) (h1 : ∀ x, |(d.nL1 x : ℝ)| ≤ d.D / 2 ^ (C' * u)) (hJ : (d.J : ℝ) ≤ 2 ^ u) :
    (((∑ ℓ : Fin (d.J + 2), (if ℓ = 1 then ((2 ^ (C' * u) : ℕ) : ℤ) else 1) * mass (d.letF ℓ) : ℤ)) : ℝ) ≤
      d.D * 2 ^ (7 * u + 4) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have e0 : ((0 : Fin (d.J + 2)) = 1) = False := by
    apply propext; constructor
    · intro h; exact absurd (congrArg Fin.val h) (by simp)
    · intro h; exact h.elim
  have e1 : ((Fin.succ (0 : Fin (d.J + 1)) : Fin (d.J + 2)) = 1) = True := propext ⟨fun _ => trivial, fun _ => rfl⟩
  have e2 : ∀ j : Fin d.J, ((Fin.succ (Fin.succ j) : Fin (d.J + 2)) = 1) = False := fun j => by
    apply propext; constructor
    · intro h; have := congrArg Fin.val h; simp at this
    · intro h; exact h.elim
  simp only [e0, e1, e2, if_false, if_true, one_mul, letF_zero, letF_one, letF_ss]
  push_cast
  set t : ℝ := (2 : ℝ) ^ u with ht
  have ht1 : 1 ≤ t := one_le_pow₀ one_le_two
  have hD : (1 : ℝ) ≤ d.D := by exact_mod_cast d.hD
  have hZ : ∀ x, |(d.Z x : ℝ)| ≤ 2 + d.J * t ^ 2 := fun x => by
    have := d.hZ x
    have h4 : ((4 : ℕ) : ℝ) ^ u = t ^ 2 := by rw [ht, ← pow_mul, mul_comm, pow_mul]; norm_num
    have : |(d.Z x : ℝ)| ≤ ((2 + d.J * 4 ^ u : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this
    rw [show (4 : ℝ) ^ u = t ^ 2 by rw [ht, ← pow_mul, mul_comm, pow_mul]; norm_num] at this
    exact this
  have m0 := mass_le d.nL2 (2 * d.D * (2 + d.J * t ^ 2)) fun x => by
    unfold nL2; push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * d.D)]
    exact mul_le_mul_of_nonneg_left (hZ x) (by positivity)
  have m1 := mass_le d.nL1 (d.D / 2 ^ (C' * u)) h1
  have mj : ∀ j : Fin d.J, (mass (fun x => (d.co j : ℤ) * d.sq j x) : ℝ) ≤ t ^ 4 * (2 * d.D * t ^ 2) := fun j =>
    mass_le _ _ fun x => by
      push_cast
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hc : (d.co j : ℝ) ≤ 2 * d.D := by exact_mod_cast d.hco j
      have hs : |(d.sq j x : ℝ)| ≤ t ^ 2 := by
        have := d.abs_sq_le j x
        have : |(d.sq j x : ℝ)| ≤ ((4 ^ u : ℤ) : ℝ) := by exact_mod_cast this
        push_cast at this
        rw [show (4 : ℝ) ^ u = t ^ 2 by rw [ht, ← pow_mul, mul_comm, pow_mul]; norm_num] at this
        exact this
      exact mul_le_mul hc hs (abs_nonneg _) (by positivity)
  have hsum : ∑ j : Fin d.J, (mass (fun x => (d.co j : ℤ) * d.sq j x) : ℝ) ≤ d.J * (t ^ 4 * (2 * d.D * t ^ 2)) := by
    calc _ ≤ ∑ _j : Fin d.J, t ^ 4 * (2 * d.D * t ^ 2) := sum_le_sum fun j _ => mj j
      _ = _ := by simp
  have hl1 : ((2 : ℝ) ^ (C' * u)) * (mass d.nL1 : ℝ) ≤ t ^ 4 * d.D := by
    have h2 : (0 : ℝ) < 2 ^ (C' * u) := by positivity
    calc ((2 : ℝ) ^ (C' * u)) * (mass d.nL1 : ℝ) ≤ 2 ^ (C' * u) * (t ^ 4 * (d.D / 2 ^ (C' * u))) :=
          mul_le_mul_of_nonneg_left m1 h2.le
      _ = t ^ 4 * d.D := by field_simp
  have h7 : (2 : ℝ) ^ (7 * u + 4) = 16 * t ^ 7 := by rw [ht, pow_add, ← pow_mul, mul_comm 7 u]; norm_num; ring
  rw [h7]
  have hJ0 : (0 : ℝ) ≤ d.J := Nat.cast_nonneg _
  have ht4 : (0 : ℝ) ≤ t ^ 4 := by positivity
  -- t⁴ (4D + 2DJt² + D + 2DJt²) ≤ 16 D t⁷
  have hJt : (d.J : ℝ) * t ^ 2 ≤ t ^ 3 := by nlinarith
  have hfin : t ^ 4 * (2 * d.D * (2 + d.J * t ^ 2)) + t ^ 4 * d.D + d.J * (t ^ 4 * (2 * d.D * t ^ 2)) ≤
      d.D * (16 * t ^ 7) := by
    have h3 : t ^ 4 * (2 * d.D * (2 + d.J * t ^ 2)) + t ^ 4 * d.D + d.J * (t ^ 4 * (2 * d.D * t ^ 2)) =
        d.D * t ^ 4 * (5 + 4 * (d.J * t ^ 2)) := by ring
    rw [h3]
    have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht1
    have : 5 + 4 * (d.J * t ^ 2) ≤ 16 * t ^ 3 := by nlinarith
    have hDt : 0 ≤ (d.D : ℝ) * t ^ 4 := by positivity
    calc (d.D : ℝ) * t ^ 4 * (5 + 4 * (d.J * t ^ 2)) ≤ d.D * t ^ 4 * (16 * t ^ 3) :=
          mul_le_mul_of_nonneg_left this hDt
      _ = d.D * (16 * t ^ 7) := by ring
  linarith

/-- The entry bound constant. -/
def Hc : ℝ := 2 * d.D * (2 + d.J * 4 ^ u) + 2 * d.D

theorem Hc_bounds (C' : ℕ) (h1 : ∀ x, |(d.nL1 x : ℝ)| ≤ d.D / 2 ^ (C' * u)) :
    1 ≤ d.Hc ∧ (∀ x, |(d.nL2 x : ℝ)| ≤ d.Hc) ∧ (∀ x, |(d.nL1 x : ℝ)| ≤ d.Hc) ∧ (∀ j, (d.co j : ℝ) ≤ d.Hc) := by
  have hD : (1 : ℝ) ≤ d.D := by exact_mod_cast d.hD
  have hJ0 : (0 : ℝ) ≤ d.J * 4 ^ u := by positivity
  have hHD : 2 * (d.D : ℝ) ≤ d.Hc := by unfold Hc; nlinarith
  refine ⟨by linarith, fun x => ?_, fun x => ?_, fun j => ?_⟩
  · unfold nL2 Hc
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * d.D)]
    have hZ : |(d.Z x : ℝ)| ≤ 2 + d.J * 4 ^ u := by
      have := d.hZ x
      have : |(d.Z x : ℝ)| ≤ ((2 + d.J * 4 ^ u : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    nlinarith [mul_le_mul_of_nonneg_left hZ (by positivity : (0 : ℝ) ≤ 2 * d.D)]
  · refine (h1 x).trans ?_
    have : (d.D : ℝ) / 2 ^ (C' * u) ≤ d.D := div_le_self (by linarith) (one_le_pow₀ one_le_two)
    linarith
  · have : (d.co j : ℝ) ≤ 2 * d.D := by exact_mod_cast d.hco j
    linarith

theorem massSum_nonneg (lamC : ℕ) :
    (0 : ℝ) ≤ (((∑ ℓ : Fin (d.J + 2), (if ℓ = 1 then (lamC : ℤ) else 1) * mass (d.letF ℓ) : ℤ)) : ℝ) := by
  have : (0 : ℤ) ≤ ∑ ℓ : Fin (d.J + 2), (if ℓ = 1 then (lamC : ℤ) else 1) * mass (d.letF ℓ) :=
    sum_nonneg fun ℓ _ => mul_nonneg (by split_ifs <;> positivity) (mass_nonneg _)
  exact_mod_cast this

theorem J_le (hJ : (d.J : ℝ) ≤ 2 ^ ((1 / 1000 : ℝ) * u)) : (d.J : ℝ) ≤ 2 ^ u ∧ d.J + 2 ≤ 2 ^ (u / 1000 + 2) := by
  constructor
  · refine hJ.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by
      have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      linarith)
  · have h1 : (1 / 1000 : ℝ) * u ≤ ((u / 1000 + 1 : ℕ) : ℝ) := by
      have : u < 1000 * (u / 1000 + 1) := by omega
      have : (u : ℝ) < 1000 * ((u / 1000 + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (d.J : ℝ) ≤ ((2 ^ (u / 1000 + 1) : ℕ) : ℝ) := by
      refine hJ.trans ?_
      push_cast
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast h1)
    have h3 : d.J ≤ 2 ^ (u / 1000 + 1) := by exact_mod_cast h2
    have h4 : 2 ≤ 2 ^ (u / 1000 + 1) := Nat.le_self_pow (by omega) 2 |>.trans' (by norm_num)
    rw [pow_succ]
    omega

theorem card_Ed_le : Fintype.card (Ed (Lam 100)) ≤ 201 ^ 4 :=
  (Fintype.card_subtype_le _).trans (le_of_eq (by simp))

theorem sum_nb (g : ℕ) (x : Fin g × Fin g → Fin 4 → ℕ) (lam : ℕ) :
    ∑ c, ∑ i, (x c i + lam) = ∑ c, ∑ i, x c i + g * g * 4 * lam := by
  simp [sum_add_distrib, mul_comm, mul_left_comm]

set_option maxHeartbeats 1000000 in
/-- **Loose approximations at every `n`** (κ = 100, β = 21 000, precision 8000). -/
theorem loose_all (hu : 8000 ≤ u) (hJ : (d.J : ℝ) ≤ 2 ^ ((1 / 1000 : ℝ) * u))
    (h1 : ∀ x, |(d.nL1 x : ℝ)| ≤ d.D / 2 ^ (8000 * u)) (η : ℝ) (hη : 0 < η) :
    ∃ a : ℝ, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, a * C ^ 3 ≤ n → ∀ θ : ℝ,
      Loose θ (Real.exp (-(C + 1) * n)) (Real.exp (η * n)) (((2 ^ (18 * u) * d.Hc ^ 4) ^ (2 * 10 ^ 4)) ^ ((⌈C⌉₊ + 1) * n))
        (tensorPower n (Wt 100 u)) (tensorPower n (tensorPower 21000 (netN (M := u) (Lw 100 u)))) := by
  obtain ⟨N₀, hN₀⟩ := eventually_log (K := 24 * 10 ^ 4 / η) (by positivity) u (by omega)
  obtain ⟨hHc1, hH2, hH1, hHco⟩ := d.Hc_bounds 8000 h1
  obtain ⟨hJu, hJlb⟩ := d.J_le hJ
  refine ⟨max (10 ^ 8) N₀, fun C hC n hn θ => ?_⟩
  have ha1 : (10 : ℝ) ^ 8 ≤ max (10 ^ 8) N₀ := le_max_left _ _
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hC3 : C ≤ C ^ 3 := by nlinarith
  have hC3' : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hnR : max (10 ^ 8) N₀ ≤ (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hC3' (le_trans (by norm_num) ha1)
    linarith
  have hn8 : 10 ^ 8 ≤ n := by exact_mod_cast ha1.trans hnR
  set h := ⌈C⌉₊ with hh
  have hCh : C ≤ h := Nat.le_ceil C
  have hhC : (h : ℝ) ≤ 2 * C := by have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ C); linarith
  have hh1 : 1 ≤ h := by exact_mod_cast (show (1 : ℝ) ≤ h by linarith)
  have hhn : 10 ^ 6 * h ≤ n := by
    have : (10 : ℝ) ^ 6 * h ≤ n := by nlinarith
    exact_mod_cast this
  set k := n / h + 1 with hk
  have hkn1 : n ≤ h * k := by rw [hk]; exact (Nat.lt_mul_div_succ n (by omega)).le
  have hkn2 : h * k ≤ n + h := by rw [hk, mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n h) h
  have hk1 : 1 ≤ k := by rw [hk]; exact Nat.le_add_left 1 _
  have hk2 : k ≤ 2 * n := by
    have : n / h ≤ n := Nat.div_le_self n h
    rw [hk]; generalize n / h = f at this; omega
  clear_value h k
  set A := k * ((100 * h) * (100 * h)) / 1000 + 1 with hA
  have hAN : k * ((100 * h) * (100 * h)) < 1000 * A := by rw [hA]; exact Nat.lt_mul_div_succ _ (by norm_num)
  have hA2 : 1000 * A ≤ k * ((100 * h) * (100 * h)) + 1000 := by
    rw [hA, mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  clear_value A
  have hAC : 10 * C * n ≤ A := by
    have e1 : (k * ((100 * h) * (100 * h)) : ℝ) < 1000 * A := by exact_mod_cast hAN
    have e2 : (n : ℝ) ≤ h * k := by exact_mod_cast hkn1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have e3 : 10 ^ 4 * C * n ≤ 10 ^ 4 * h * (h * k) := by
      have : C * n ≤ h * (h * k) := mul_le_mul hCh e2 hn0 (Nat.cast_nonneg _)
      nlinarith
    nlinarith
  set lb := u / 1000 + 2 with hlb
  have hlb1 : 1000 * lb ≤ u + 2000 := by omega
  have hlbu : lb ≤ u := by omega
  clear_value lb
  have hlam : (d.J + 2) ^ k ≤ 2 ^ (lb * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hJlb k
  have hlamC : 1 ≤ 2 ^ (8000 * u) := Nat.one_le_two_pow
  have hcore := d.core_loose (κ := 100) (h := h) (k := k) (n := n) (by norm_num) (by omega) (by omega) hkn1 hlam
    d.Hc hHc1 hH2 hH1 hHco A 21000 (18 * u * ((100 * h) * (100 * h)) * k) (2 ^ (8000 * u)) hlamC
    (fun Kv hKv => by
      have hb := d.good_bits hKv
      rw [show (∑ c, ∑ i : Fin 4, (((Kv c).2.2 i + lb * k : ℕ) : ℝ)) =
          ((∑ c, ∑ i : Fin 4, (Kv c).2.2 i + (100 * h) * (100 * h) * 4 * (lb * k) : ℕ) : ℝ) by
        rw [← sum_nb]; push_cast; rfl]
      exact cost_num hu hh1 hkn2 hhn hn8 card_Ed_le hb hA2 hlb1 rfl)
    (fun Kv hKv => by
      have hb := d.good_bits hKv
      rw [card_PVar, sum_nb]
      have hN1 : 1 ≤ k * ((100 * h) * (100 * h)) := Nat.one_le_iff_ne_zero.2 (by positivity)
      have hA3 : A ≤ 2 * (k * ((100 * h) * (100 * h))) := by omega
      have e1 : 4 * u * A ≤ 8 * u * (k * ((100 * h) * (100 * h))) := by nlinarith
      have e2 : (100 * h) * (100 * h) * 4 * (lb * k) ≤ 4 * u * (k * ((100 * h) * (100 * h))) := by
        have := Nat.mul_le_mul_left ((100 * h) * (100 * h) * 4 * k) hlbu
        nlinarith
      have e3 : 2 * (100 * h + 1) * (100 * h) * k * u ≤ 4 * u * (k * ((100 * h) * (100 * h))) := by
        have : 100 * h + 1 ≤ 2 * (100 * h) := by omega
        have := Nat.mul_le_mul_right ((100 * h) * k * u) this
        nlinarith
      nlinarith) θ
  refine loose_mono hcore ?_ ?_ ?_
  · rw [Int.cast_pow]
    exact err_num hu (by exact_mod_cast d.hD) (d.massSum_nonneg _) (d.massSum_le 8000 h1 hJu) hAN hAC hC
      (by omega)
  · exact count_num hη (by omega) hk1 hk2 hhC hC (by nlinarith [le_max_left (10 ^ 8 : ℝ) N₀]) hn
      (hN₀ n (le_trans (le_max_right _ _) hnR)) (d.good_card _ _ _)
  · exact entry_num hHc1 hkn2 (by omega)

/-- **`W ≲_memC N^{⊗β}`.** -/
theorem mem_main (hu : 8000 ≤ u) (hJ : (d.J : ℝ) ≤ 2 ^ ((1 / 1000 : ℝ) * u))
    (h1 : ∀ x, |(d.nL1 x : ℝ)| ≤ d.D / 2 ^ (8000 * u)) :
    MemExpCondition memC (Wt 100 u) (tensorPower 21000 (netN (M := u) (Lw 100 u))) := by
  obtain ⟨hHc1, -⟩ := d.Hc_bounds 8000 h1
  have hB : (1 : ℝ) ≤ (2 ^ (18 * u) * d.Hc ^ 4) ^ (2 * 10 ^ 4) :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hHc1))
  exact mem_of_loose' (integral_pow (integral_netN _) _) _ hB fun η hη => d.loose_all hu hJ h1 η hη

end RData

/-- **The rerouting bound, ours.** Without LB there is no flat obeying `distLeAdd memC`. -/
theorem rerouting_own : Rerouting := by
  intro hLB hFl
  obtain ⟨⟨F, hd⟩, hF⟩ := hFl
  have hF' : F.distLeAdd memC := hF
  set c : ℝ := Fintype.card (Ed (Lam 100)) * ghzV F (ypos 100) with hc
  have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (ghz_nonneg _ _)
  obtain ⟨u, ⟨d, hJ, h1⟩, hu⟩ :=
    ((data_of_notLB hLB 8000).and (Filter.eventually_ge_atTop (8000 + ⌈5 * c⌉₊))).exists
  have hmem := d.mem_main (by omega) hJ h1
  have hfl := flat_bound F hd hF' (κ := 100) (by norm_num) 21000 hmem
  rw [← hc] at hfl
  have hu' : (8000 : ℝ) + 5 * c ≤ u := by
    have : ((8000 + ⌈5 * c⌉₊ : ℕ) : ℝ) ≤ u := by exact_mod_cast hu
    push_cast at this
    have := Nat.le_ceil (5 * c)
    linarith
  have hs : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hl := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  push_cast at hfl
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have key : 2 * 100 * (u * (Real.log 2 * (100 * 1.414))) < 2 * 100 * (u * (Real.log 2 * (100 * Real.sqrt 2))) ∨
      (u : ℝ) = 0 := by
    left
    have : (0 : ℝ) < u := by linarith
    have : 0 < Real.log 2 := by linarith
    nlinarith [mul_pos this ‹(0 : ℝ) < u›]
  rcases key with key | key
  · nlinarith [mul_nonneg hu0 (show (0 : ℝ) ≤ Real.log 2 by linarith)]
  · linarith

end OwnAbc.Step9.Rer

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound OwnAbc.Step9.Dual

/-- **Step 9 with duality, routing and rerouting ours**: LB from step 8, given four-point ⇒ flat (step 10). -/
theorem step9_own''' (hFP : FourPointFlat memC) (h8 : PermCondition_2 → SubmoduleSpanCondition_8 → False) :
    DyadicCycleLowerBound :=
  step9_own'' hFP Rer.rerouting_own h8

end OwnAbc.Step9
