import OwnAbc.S09House
import P.Framework.TensorValuations.DyadicCycleApproximation.MemConst

/-!
# Step 9, part 6: cheap crossing (C1) from the comparison `crossT ≲ sumT`

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §5.

Input: for every alphabet `Fin L → Bool`, `crossT ≲ sumT` in the release's sense (`MemExpCondition` for the
polynomial class `n₀(C) ≲ C³`). Given `ρ`, take `L = 4ρ`, `η = log 2`, write `n = L·l + r`, and approximate at
power `l` with accuracy `e^(−C₁ l)`, `C₁ = 2L(C + C′) + 1`. The unpacking gives `J·2^l·4^r ≤ 2^(2l+2r) ≤ 2^(n/ρ)`
square networks once `l ≥ 4ρ`; the dyadic conversion finishes with `β = 5`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound

/-- The polynomial threshold class `n₀(C) ≤ a·C³` (the release's `memConst`). -/
abbrev memC : MemConstMaxMaxData := MemConstMaxMaxData.memConst_2 3 (by norm_num)

theorem cycleApprox_mono {n : ℕ} {K : Type} [Fintype K] {θ a b : ℝ} (hab : a ≤ b) (h : CycleApprox n K θ a) :
    CycleApprox n K θ b := by
  obtain ⟨s, hk, Z, h1, h2, h3⟩ := h
  exact ⟨s, hk, Z, h1, h2, fun x => (h3 x).trans hab⟩

theorem two_pow_le_exp (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp m := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) m

/-- **Cheap crossing (C1).** -/
theorem crossing_of_le (hS : ∀ L : ℕ, MemExpCondition memC (crossT (Fin L → Bool)) (sumT (Fin L → Bool))) :
    PermCondition_2 := by
  intro ρ hρ
  set L := 4 * ρ with hLdef
  have hL : 0 < L := by omega
  obtain ⟨f, hf, H⟩ := hS L (Real.log 2) (Real.log_pos one_lt_two)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ C ≥ 1, f C ≤ a * C ^ 3 := hf
  set A := ⌈a⌉₊
  set M := 27 * A * L ^ 3 + 4 * ρ + 1
  refine ⟨L * (M + 1), 5, fun C C' n hC hC' hn => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < L ∧ n = L * l + r := ⟨n / L, n % L, Nat.mod_lt _ hL, (Nat.div_add_mod n L).symm⟩
  set c3 := (C + C') ^ 3
  have hc3 : 1 ≤ c3 := Nat.one_le_pow _ _ (by omega)
  -- `l` is large
  have hl : M * c3 ≤ l := by
    have h1 : L * ((M + 1) * c3) ≤ L * l + r := by rw [← mul_assoc]; exact hn
    have h2 : L * (M * c3) < L * (l + 1) := by
      have : L * ((M + 1) * c3) = L * (M * c3) + L * c3 := by ring
      have : L ≤ L * c3 := Nat.le_mul_of_pos_right _ hc3
      nlinarith
    have := Nat.lt_of_mul_lt_mul_left h2
    omega
  have hl1 : 1 ≤ l := le_trans (Nat.le_mul_of_pos_right _ hc3 |>.trans' (by omega)) hl
  have hlρ : L ≤ l := le_trans (by omega) ((Nat.le_mul_of_pos_right M hc3).trans hl)
  set n := L * l + r with hn'
  have hn1 : 1 ≤ n := le_trans (by nlinarith) (Nat.le_add_right _ r)
  -- the accuracy constant
  set C₁ : ℕ := 2 * L * (C + C') + 1 with hC1def
  have hC₁ : (1 : ℝ) ≤ C₁ := by exact_mod_cast (by omega : 1 ≤ C₁)
  have hfl : f C₁ ≤ l := by
    refine (ha _ hC₁).trans ?_
    have hCC : (C₁ : ℝ) ≤ 3 * L * (C + C') := by
      have h1 : 1 ≤ L * (C + C') := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h2 : C₁ = 2 * (L * (C + C')) + 1 := by rw [hC1def]; ring
      have h3 : 3 * L * (C + C') = 3 * (L * (C + C')) := by ring
      exact_mod_cast (by omega : C₁ ≤ 3 * L * (C + C'))
    have hA : a ≤ A := Nat.le_ceil a
    have hl' : ((27 * A * L ^ 3 * c3 : ℕ) : ℝ) ≤ l := by
      exact_mod_cast le_trans (Nat.mul_le_mul_right c3 (by omega)) hl
    push_cast at hl'
    calc a * (C₁ : ℝ) ^ 3 ≤ A * (3 * L * (C + C')) ^ 3 := by
          gcongr
      _ = 27 * A * L ^ 3 * ((C + C' : ℕ) : ℝ) ^ 3 := by push_cast; ring
      _ ≤ l := by simpa [c3] using hl'
  obtain ⟨J, hJ, hA⟩ := H C₁ hC₁ l hfl (1 / 2 ^ (C' * n))
  -- the networks
  have hcyc := cycleApprox_of (r := r) hA
  have hacc : Real.exp (-C₁ * l) ≤ 1 / 2 ^ (C' * n + C * n + 1) := by
    have hm : C' * n + C * n + 1 ≤ C₁ * l := by
      have hLl : L ≤ L * l := Nat.le_mul_of_pos_right _ hl1
      have e2 : 2 * L * l = L * l + L * l := by ring
      have h2 : n ≤ 2 * L * l := by omega
      have h3 : (C + C') * n ≤ (C + C') * (2 * L * l) := Nat.mul_le_mul_left _ h2
      have e : C₁ * l = (C + C') * (2 * L * l) + l := by rw [hC1def]; ring
      have e3 : C' * n + C * n = (C + C') * n := by ring
      omega
    rw [neg_mul, Real.exp_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    calc (2 : ℝ) ^ (C' * n + C * n + 1) ≤ 2 ^ (C₁ * l) := pow_le_pow_right₀ one_le_two hm
      _ ≤ Real.exp ((C₁ * l : ℕ) : ℝ) := two_pow_le_exp _
      _ = Real.exp (C₁ * l) := by push_cast; ring_nf
  have hcyc' := cycleApprox_mono hacc hcyc
  -- the count
  have hJ' : J ≤ 2 ^ l := by
    have : Real.exp (Real.log 2 * l) = 2 ^ l := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]
    exact_mod_cast hJ.trans this.le
  have hcard : Fintype.card (Fin J × (Fin l → Bool) × Fin (2 ^ r) × Fin (2 ^ r)) ≤ 2 ^ (n / ρ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    have h4 : 4 * l ≤ n / ρ := (Nat.le_div_iff_mul_le hρ).2 (by rw [hn']; nlinarith)
    calc J * (2 ^ l * (2 ^ r * 2 ^ r)) ≤ 2 ^ l * (2 ^ l * (2 ^ r * 2 ^ r)) := by gcongr
      _ = 2 ^ (2 * l + 2 * r) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (n / ρ) := Nat.pow_le_pow_right two_pos (by omega)
  have hJn : 2 ^ (n / ρ) ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)
  exact house_of_cycle hcard hJn (Nat.mul_pos (by omega) hn1) (by nlinarith) (by nlinarith) hcyc'

end OwnAbc.Step9
