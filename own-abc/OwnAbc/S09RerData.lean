import OwnAbc.S09DualComp
import P.Framework.TensorValuations.DyadicCycleApproximation.DyadicFourCycleTable

/-!
# Step 9, rerouting part 3: what the failure of LB gives at one scale

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §11 ("Input").

If LB fails then for every `C` and all large `u` there are `J ≤ 2^{u/1000}` square tables and an integer `Z` with
`|2^{-(C+1)u} E − Σ t_j − Z| ≤ 2^{-2(C+1)u}`. Multiplying by `2^m`, `m = (C+1)u − 1`: a table with `h ≥ m` becomes a
table with `h − m`; a table with `h < m` becomes an integer and joins `Z`. Clearing the remaining denominators by
`D = 2^{Σ h_j}` gives integer tensors (`RData`):

* `nL0 = Σ_j co_j · sq_j` (square networks with sign tables, `0 ≤ co_j ≤ 2D`),
* `nL2 = 2D·Z` with `|Z| ≤ 2 + J·4^u`,
* `nL1 = D·E − nL0 − nL2`, and `|nL1| ≤ D·2^{-Cu}` (`data_of_notLB`).

So `D·E = nL0 + nL1 + nL2`, `nL2 ∈ 2Dℤ`, `nL0 + nL1 = D(E − 2Z) ∈ Dℤ`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Rer
open Finset ArithmeticProofFramework OwnAbc.Step9.Dual Filter

/-- The crossing `[x₀ = x₂][x₁ = x₃]`. -/
def crossE {Q : Type} [DecidableEq Q] (x : Fin 4 → Q) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

/-- The integer data of one scale. -/
structure RData (u : ℕ) where
  J : ℕ
  p : Fin J → ℕ
  hp : ∀ j, p j ≤ u
  tb : ∀ j, Fin 4 → Fin (2 ^ u) → Fin (2 ^ p j) → Fin (2 ^ (u - p j)) → SignType
  co : Fin J → ℕ
  D : ℕ
  hD : 1 ≤ D
  hco : ∀ j, co j ≤ 2 * D
  Z : (Fin 4 → Fin (2 ^ u)) → ℤ
  hZ : ∀ x, |Z x| ≤ 2 + J * 4 ^ u

/-- The square network of a sign table. -/
def sqv {u p : ℕ} (tb : Fin 4 → Fin (2 ^ u) → Fin (2 ^ p) → Fin (2 ^ (u - p)) → SignType)
    (x : Fin 4 → Fin (2 ^ u)) : ℤ :=
  ∑ a : Fin (2 ^ p), ∑ b : Fin (2 ^ p), ∑ c : Fin (2 ^ (u - p)), ∑ e : Fin (2 ^ (u - p)),
    (tb 0 (x 0) a c : ℤ) * (tb 1 (x 1) a e : ℤ) * (tb 2 (x 2) b e : ℤ) * (tb 3 (x 3) b c : ℤ)

theorem abs_sqv_le {u p : ℕ} (hp : p ≤ u) (tb : Fin 4 → Fin (2 ^ u) → Fin (2 ^ p) → Fin (2 ^ (u - p)) → SignType)
    (x : Fin 4 → Fin (2 ^ u)) : |sqv tb x| ≤ 4 ^ u := by
  have hs : ∀ s : SignType, |(s : ℤ)| ≤ 1 := fun s => by cases s <;> simp
  unfold sqv
  calc _ ≤ ∑ a : Fin (2 ^ p), ∑ b : Fin (2 ^ p), ∑ c : Fin (2 ^ (u - p)), ∑ e : Fin (2 ^ (u - p)), (1 : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [abs_mul, abs_mul, abs_mul]
        exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hs _) (abs_nonneg _) (hs _)) (abs_nonneg _) (hs _))
          (abs_nonneg _) (hs _)
    _ = 4 ^ u := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        have : (4 : ℤ) ^ u = 2 ^ (p + p + (u - p) + (u - p)) := by
          rw [show p + p + (u - p) + (u - p) = 2 * u by omega, pow_mul]; norm_num
        rw [this, pow_add, pow_add, pow_add]
        ring

namespace RData
variable {u : ℕ} (d : RData u)

/-- The square network of table `j`. -/
def sq (j : Fin d.J) (x : Fin 4 → Fin (2 ^ u)) : ℤ := sqv (d.tb j) x

def nL0 (x : Fin 4 → Fin (2 ^ u)) : ℤ := ∑ j, (d.co j : ℤ) * d.sq j x

def nL2 (x : Fin 4 → Fin (2 ^ u)) : ℤ := 2 * d.D * d.Z x

def nL1 (x : Fin 4 → Fin (2 ^ u)) : ℤ := d.D * crossE x - d.nL0 x - d.nL2 x

theorem split (x : Fin 4 → Fin (2 ^ u)) : (d.D : ℤ) * crossE x = d.nL0 x + d.nL1 x + d.nL2 x := by
  unfold nL1; ring

theorem abs_sq_le (j : Fin d.J) (x : Fin 4 → Fin (2 ^ u)) : |d.sq j x| ≤ 4 ^ u := abs_sqv_le (d.hp j) _ x

end RData

/-- **The input.** Without LB, every scale far enough out carries integer data with a small error term. -/
theorem data_of_notLB (h : ¬ DyadicCycleLowerBound) (C : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ d : RData u, (d.J : ℝ) ≤ 2 ^ ((1 / 1000 : ℝ) * u) ∧
      ∀ x, |(d.nL1 x : ℝ)| ≤ d.D / 2 ^ (C * u) := by
  have key : ∀ᶠ N : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ 2 ^ ((1 / 1000 : ℝ) * N) ∧
      HasDyadicCycleApproximation N J (1 / 2 ^ ((C + 1) * N)) (1 / 2 ^ (2 * (C + 1) * N)) := by
    by_contra hc
    rw [Filter.not_eventually] at hc
    exact h ⟨1 / 1000, C + 1, by norm_num, hc.mono fun N hN J hJ hH => hN ⟨J, hJ, hH⟩⟩
  filter_upwards [key, eventually_ge_atTop 1] with u ⟨J, hJ, t, Z₀, happ⟩ hu
  have hpj : ∀ j, (t j).p ≤ u := fun j => by
    rcases e : t j with ⟨p, hp, h, tb⟩
    exact hp
  set m := (C + 1) * u - 1 with hm
  have hm1 : (C + 1) * u = m + 1 := by
    have : 1 ≤ (C + 1) * u := Nat.mul_pos (Nat.succ_pos C) hu
    omega
  set Hs := ∑ j, (t j).h with hHs
  have hHj : ∀ j, (t j).h ≤ Hs := fun j => by
    rw [hHs]; exact single_le_sum (f := fun j => (t j).h) (fun _ _ => Nat.zero_le _) (mem_univ j)
  let sqI : Fin J → (Fin 4 → Fin (2 ^ u)) → ℤ := fun j x =>
    ∑ a : Fin (2 ^ (t j).p), ∑ b : Fin (2 ^ (t j).p), ∑ c : Fin (2 ^ (u - (t j).p)), ∑ e : Fin (2 ^ (u - (t j).p)),
      ((t j).table 0 (x 0) a c : ℤ) * ((t j).table 1 (x 1) a e : ℤ) * ((t j).table 2 (x 2) b e : ℤ) *
        ((t j).table 3 (x 3) b c : ℤ)
  have hcon : ∀ j x, (t j).contract x = (sqI j x : ℝ) / 2 ^ (t j).h := by
    intro j x
    show (∑ a, ∑ b, ∑ c, ∑ e, ((t j).table 0 (x 0) a c : ℝ) * ((t j).table 1 (x 1) a e : ℝ) *
      ((t j).table 2 (x 2) b e : ℝ) * ((t j).table 3 (x 3) b c : ℝ)) / 2 ^ (t j).h = _
    simp only [sqI]
    push_cast
    rfl
  -- the kept and the dropped tables
  let kept : Fin J → (Fin 4 → Fin (2 ^ u)) → ℝ := fun j x =>
    if m ≤ (t j).h then (sqI j x : ℝ) / 2 ^ ((t j).h - m) else 0
  let drop : Fin J → (Fin 4 → Fin (2 ^ u)) → ℤ := fun j x =>
    if m ≤ (t j).h then 0 else 2 ^ (m - (t j).h) * sqI j x
  have hkd : ∀ j x, (2 : ℝ) ^ m * (t j).contract x = kept j x + drop j x := by
    intro j x
    rw [hcon]
    simp only [kept, drop]
    split_ifs with hmh
    · push_cast
      rw [add_zero, pow_sub₀ (2 : ℝ) two_ne_zero hmh]
      field_simp
    · push_cast
      rw [zero_add, pow_sub₀ (2 : ℝ) two_ne_zero (le_of_not_ge hmh)]
      field_simp
  let Z : (Fin 4 → Fin (2 ^ u)) → ℤ := fun x => 2 ^ m * Z₀ x + ∑ j, drop j x
  let co : Fin J → ℕ := fun j => if m ≤ (t j).h then 2 * 2 ^ (Hs - ((t j).h - m)) else 0
  -- the error, scaled
  have herr : ∀ x, (1 / 2 : ℝ) * crossE x - ∑ j, kept j x - Z x =
      2 ^ m * (1 / 2 ^ ((C + 1) * u) * (oppositePairIndicator u x : ℝ) - ∑ j, (t j).contract x - Z₀ x) := by
    intro x
    have e1 : (2 : ℝ) ^ m * (1 / 2 ^ ((C + 1) * u)) = 1 / 2 := by
      rw [hm1, pow_succ]; field_simp
    have e2 : (oppositePairIndicator u x : ℝ) = crossE x := rfl
    rw [mul_sub, mul_sub, ← mul_assoc, e1, e2, mul_sum]
    simp only [hkd, sum_add_distrib, Z]
    push_cast
    ring
  have hsmall : ∀ x, |(1 / 2 : ℝ) * crossE x - ∑ j, kept j x - Z x| ≤ 1 / 2 ^ ((C + 1) * u + 1) := by
    intro x
    rw [herr, abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ m * |_| ≤ 2 ^ m * (1 / 2 ^ (2 * (C + 1) * u)) := by gcongr; exact happ x
      _ = 1 / 2 ^ ((C + 1) * u + 1) := by
        rw [show 2 * (C + 1) * u = m + ((C + 1) * u + 1) by rw [show 2 * (C + 1) * u = 2 * ((C + 1) * u) by ring]; omega,
          pow_add]
        field_simp
  have hkept : ∀ j x, |kept j x| ≤ 4 ^ u := by
    intro j x
    simp only [kept]
    split_ifs
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((t j).h - m))]
      have hsq : |(sqI j x : ℝ)| ≤ 4 ^ u := by
        have := abs_sqv_le (hpj j) (t j).table x
        exact_mod_cast this
      calc |(sqI j x : ℝ)| / 2 ^ ((t j).h - m) ≤ |(sqI j x : ℝ)| := div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))
        _ ≤ 4 ^ u := hsq
    · simp
  have hco : ∀ j, co j ≤ 2 * 2 ^ Hs := by
    intro j
    simp only [co]
    split_ifs
    · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    · exact Nat.zero_le _
  have hco' : ∀ j x, ((co j : ℤ) : ℝ) * (sqI j x : ℝ) = 2 * 2 ^ Hs * kept j x := by
    intro j x
    simp only [co, kept]
    split_ifs with hmh
    · push_cast
      rw [pow_sub₀ (2 : ℝ) two_ne_zero ((Nat.sub_le _ _).trans (hHj j))]
      field_simp
    · simp
  have hZ : ∀ x, |Z x| ≤ 2 + J * 4 ^ u := by
    intro x
    have h1 := hsmall x
    have h2 : |∑ j, kept j x| ≤ J * 4 ^ u := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |kept j x| ≤ ∑ _j : Fin J, (4 : ℝ) ^ u := sum_le_sum fun j _ => hkept j x
        _ = J * 4 ^ u := by simp
    have h3 : |(1 / 2 : ℝ) * crossE x| ≤ 1 := by
      unfold crossE; split_ifs <;> norm_num
    have h4 : (1 : ℝ) / 2 ^ ((C + 1) * u + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have : |(Z x : ℝ)| ≤ 2 + J * 4 ^ u := by
      have e : (Z x : ℝ) = (1 / 2 : ℝ) * crossE x - ∑ j, kept j x - ((1 / 2 : ℝ) * crossE x - ∑ j, kept j x - Z x) := by
        ring
      rw [e]
      calc _ ≤ |(1 / 2 : ℝ) * crossE x - ∑ j, kept j x| + |(1 / 2 : ℝ) * crossE x - ∑ j, kept j x - Z x| :=
            abs_sub _ _
        _ ≤ |(1 / 2 : ℝ) * crossE x| + |∑ j, kept j x| + |(1 / 2 : ℝ) * crossE x - ∑ j, kept j x - Z x| := by
            gcongr; exact abs_sub _ _
        _ ≤ 1 + J * 4 ^ u + 1 := by linarith
        _ = 2 + J * 4 ^ u := by ring
    exact_mod_cast this
  refine ⟨⟨J, fun j => (t j).p, hpj, fun j => (t j).table, co, 2 ^ Hs, Nat.one_le_two_pow, hco, Z, hZ⟩, hJ,
    fun x => ?_⟩
  show |((2 ^ Hs * crossE x - ∑ j, (co j : ℤ) * sqv (t j).table x - 2 * 2 ^ Hs * Z x : ℤ) : ℝ)| ≤
    (2 ^ Hs : ℕ) / 2 ^ (C * u)
  have e : ((2 ^ Hs * crossE x - ∑ j, (co j : ℤ) * sqv (t j).table x - 2 * 2 ^ Hs * Z x : ℤ) : ℝ) =
      2 * 2 ^ Hs * ((1 / 2 : ℝ) * crossE x - ∑ j, kept j x - Z x) := by
    push_cast
    have : ∑ j, ((co j : ℤ) : ℝ) * (sqv (t j).table x : ℝ) = ∑ j, 2 * 2 ^ Hs * kept j x :=
      sum_congr rfl fun j _ => hco' j x
    push_cast at this
    rw [this, ← mul_sum]
    ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc (2 * 2 ^ Hs : ℝ) * |_| ≤ 2 * 2 ^ Hs * (1 / 2 ^ ((C + 1) * u + 1)) := by gcongr; exact hsmall x
    _ = (2 ^ Hs : ℕ) / 2 ^ ((C + 1) * u) := by push_cast; rw [pow_succ]; field_simp
    _ ≤ (2 ^ Hs : ℕ) / 2 ^ (C * u) := by
        gcongr
        · norm_num
        · exact Nat.le_succ C

end OwnAbc.Step9.Rer
