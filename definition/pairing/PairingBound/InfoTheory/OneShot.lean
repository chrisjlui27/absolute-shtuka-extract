import PairingBound.InfoTheory.Colouring
import PairingBound.InfoTheory.Fano

/-!
# One round of the coding construction

`Ω` is a finite set with the uniform law, `Z : Ω → A` and `Y : Ω → B` two maps, `B` finite. Write
`F(x)` for the fibre of `Z` through `x` and `p_t(y)` for the probability of `Y = y` on a set `t`
(`lawOn`). For a colouring `w : B → Fin M`, `tv Y t w` is the distance `∑ₘ |P_t(w(Y) = m) - 1/M|`
of the law of the colour from the uniform law on `t`.

* `tv_le`: the part of `p_t` above `q` costs at most twice its mass.
* `exists_colouring` (step 2): some `w` has `𝔼ₓ tv(F(x)) ≤ √(M q) + 2 P(p_{F(x)}(Y x) > q)`.
* `exists_coupling` (step 3, the coupling): on `Ω × Fin M` there is `ω` that is exactly uniform on
  every fibre of `Z` and differs from `w(Y)` with probability at most `𝔼ₓ tv(F(x))`.
-/

open Function Finset Real Discrete
open scoped BigOperators

namespace PairingBound

variable {Ω A B : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq A] [Fintype B] [DecidableEq B]
  {M : ℕ} [NeZero M]

/-- The law of `Y` on the set `t`. -/
noncomputable def lawOn (Y : Ω → B) (t : Finset Ω) (y : B) : ℝ := t.prob (Y · = y)

/-- The distance of the law of the colour `w(Y)` on `t` from the uniform law on `M` colours. -/
noncomputable def tv (Y : Ω → B) (t : Finset Ω) (w : B → Fin M) : ℝ :=
  ∑ m, |∑ y, (if w y = m then lawOn Y t y else 0) - 1 / (M : ℝ)|

/-- The law truncated at `q`. -/
noncomputable def lawCut (Y : Ω → B) (t : Finset Ω) (q : ℝ) (y : B) : ℝ :=
  if lawOn Y t y ≤ q then lawOn Y t y else 0

omit [DecidableEq Ω] [Fintype B] [DecidableEq B] in
theorem lawOn_nonneg (Y : Ω → B) (t : Finset Ω) (y : B) : 0 ≤ lawOn Y t y := prob_nonneg

omit [DecidableEq Ω] [DecidableEq B] in
theorem sum_lawOn (Y : Ω → B) {t : Finset Ω} (ht : t.Nonempty) : ∑ y, lawOn Y t y = 1 :=
  sum_prob_eq_one ht fun _ _ => mem_univ _

omit [DecidableEq Ω] [DecidableEq B] in
/-- The mass of the law above `q` is the probability that the observed value has probability
above `q`. -/
theorem sum_sub_lawCut (Y : Ω → B) (t : Finset Ω) (q : ℝ) :
    ∑ y, (lawOn Y t y - lawCut Y t q y) = t.prob fun x => q < lawOn Y t (Y x) := by
  classical
  have : ∀ y, lawOn Y t y - lawCut Y t q y = lawOn Y t y * if q < lawOn Y t y then 1 else 0 := by
    intro y; simp only [lawCut]; split_ifs <;> first | linarith | ring
  simp_rw [this]
  rw [prob_eq_expect, expect_comp_eq_sum (t := univ) (fun _ _ => mem_univ _)
    fun y => if q < lawOn Y t y then (1 : ℝ) else 0]
  rfl

omit [DecidableEq Ω] in
/-- The part of the law above `q` costs at most twice its mass. -/
theorem tv_le (Y : Ω → B) {t : Finset Ω} (ht : t.Nonempty) (w : B → Fin M) (q : ℝ) :
    tv Y t w ≤ ∑ m, |∑ y, (if w y = m then lawCut Y t q y else 0) -
        (∑ y, lawCut Y t q y) / M| + 2 * t.prob (fun x => q < lawOn Y t (Y x)) := by
  set p := lawOn Y t
  set Q := lawCut Y t q
  set R : B → ℝ := fun y => p y - Q y
  have hR0 : ∀ y, 0 ≤ R y := fun y => by
    simp only [R, Q, p, lawCut]; split_ifs <;> simp [lawOn_nonneg]
  have hsum : ∑ y, Q y + ∑ y, R y = 1 := by
    rw [← sum_add_distrib]; simp only [R, add_sub_cancel]; exact sum_lawOn Y ht
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have each : ∀ m, |∑ y, (if w y = m then p y else 0) - 1 / M| ≤
      |∑ y, (if w y = m then Q y else 0) - (∑ y, Q y) / M| +
        ∑ y, (if w y = m then R y else 0) + (∑ y, R y) / M := by
    intro m
    have split : ∑ y, (if w y = m then p y else 0) - 1 / M =
        (∑ y, (if w y = m then Q y else 0) - (∑ y, Q y) / M) +
          (∑ y, (if w y = m then R y else 0) - (∑ y, R y) / M) := by
      rw [← hsum, add_div]
      have : ∑ y, (if w y = m then p y else 0) =
          ∑ y, (if w y = m then Q y else 0) + ∑ y, (if w y = m then R y else 0) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun y _ => ?_
        simp only [R]; split_ifs <;> ring
      rw [this]; ring
    rw [split]
    have h1 := abs_add_le (∑ y, (if w y = m then Q y else 0) - (∑ y, Q y) / M)
      (∑ y, (if w y = m then R y else 0) - (∑ y, R y) / M)
    have h2 := abs_sub (∑ y, (if w y = m then R y else 0)) ((∑ y, R y) / M)
    have h3 : |∑ y, (if w y = m then R y else 0)| = ∑ y, (if w y = m then R y else 0) :=
      abs_of_nonneg (sum_nonneg fun y _ => by split_ifs <;> simp [hR0])
    have h4 : |(∑ y, R y) / M| = (∑ y, R y) / M :=
      abs_of_nonneg (div_nonneg (sum_nonneg fun y _ => hR0 y) hM.le)
    linarith
  have hRm : ∑ m : Fin M, ∑ y, (if w y = m then R y else 0) = ∑ y, R y := by
    rw [sum_comm]; simp
  refine (sum_le_sum fun m _ => each m).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, hRm, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hM.ne',
    show ∑ y, R y = t.prob (fun x => q < lawOn Y t (Y x)) from sum_sub_lawCut Y t q]
  ring

/-- **Step 2: a good colouring.** -/
theorem exists_colouring [Nonempty Ω] (Z : Ω → A) (Y : Ω → B) {q : ℝ} (hq : 0 ≤ q) :
    ∃ w : B → Fin M, 𝔼 x, tv Y (univ.fibre Z x) w ≤
      √(M * q) + 2 * (univ : Finset Ω).prob (fun x => q < lawOn Y (univ.fibre Z x) (Y x)) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have bound : ∀ x, 𝔼 w : B → Fin M, tv Y (univ.fibre Z x) w ≤
      √(M * q) + 2 * (univ.fibre Z x).prob (fun x' => q < lawOn Y (univ.fibre Z x) (Y x')) := by
    intro x
    set t := univ.fibre Z x
    have ht : t.Nonempty := fibre_nonempty (mem_univ x)
    have hQ0 : ∀ y, 0 ≤ lawCut Y t q y := fun y => by
      simp only [lawCut]; split_ifs <;> simp [lawOn_nonneg]
    have hQq : ∀ y, lawCut Y t q y ≤ q := fun y => by
      simp only [lawCut]; split_ifs with h <;> simp [h, hq]
    have hQ1 : ∑ y, lawCut Y t q y ≤ 1 := by
      rw [← sum_lawOn Y ht]
      exact sum_le_sum fun y _ => by
        simp only [lawCut]; split_ifs <;> simp [lawOn_nonneg]
    have col := expect_sum_abs_sub_le (M := M) (lawCut Y t q) hQ0 hQq
    calc 𝔼 w : B → Fin M, tv Y t w
      _ ≤ 𝔼 w : B → Fin M, (∑ m, |∑ y, (if w y = m then lawCut Y t q y else 0) -
            (∑ y, lawCut Y t q y) / M| + 2 * t.prob (fun x' => q < lawOn Y t (Y x'))) :=
          expect_le_expect fun w _ => tv_le Y ht w q
      _ = 𝔼 w : B → Fin M, ∑ m, |∑ y, (if w y = m then lawCut Y t q y else 0) -
            (∑ y, lawCut Y t q y) / M| + 2 * t.prob (fun x' => q < lawOn Y t (Y x')) := by
          rw [expect_add_distrib, expect_const univ_nonempty]
      _ ≤ √(M * q * ∑ y, lawCut Y t q y) + 2 * t.prob (fun x' => q < lawOn Y t (Y x')) := by
          gcongr
      _ ≤ √(M * q) + 2 * t.prob (fun x' => q < lawOn Y t (Y x')) := by
          have : √(M * q * ∑ y, lawCut Y t q y) ≤ √(M * q) := Real.sqrt_le_sqrt (by
            calc M * q * ∑ y, lawCut Y t q y ≤ M * q * 1 :=
                  mul_le_mul_of_nonneg_left hQ1 (mul_nonneg hM.le hq)
              _ = M * q := mul_one _)
          linarith
  have avg : 𝔼 w : B → Fin M, 𝔼 x, tv Y (univ.fibre Z x) w ≤
      √(M * q) + 2 * (univ : Finset Ω).prob (fun x => q < lawOn Y (univ.fibre Z x) (Y x)) := by
    rw [expect_comm]
    calc 𝔼 x, 𝔼 w : B → Fin M, tv Y (univ.fibre Z x) w
      _ ≤ 𝔼 x : Ω, (√(M * q) + 2 * (univ.fibre Z x).prob
            (fun x' => q < lawOn Y (univ.fibre Z x) (Y x'))) := expect_le_expect fun x _ => bound x
      _ = _ := by
          rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect,
            expect_prob_fibre Z fun t x' => q < lawOn Y t (Y x')]
  obtain ⟨w, -, hw⟩ := exists_le_of_expect_le univ_nonempty avg
  exact ⟨w, hw⟩

omit [DecidableEq A] [Fintype B] [DecidableEq B] [NeZero M] in
theorem card_filter_product (t : Finset Ω) (P : Ω × Fin M → Prop) [DecidablePred P] :
    #((t ×ˢ univ).filter P) = ∑ x ∈ t, #(univ.filter fun l : Fin M => P (x, l)) := by
  simp only [card_filter, sum_product]

omit [DecidableEq Ω] [DecidableEq A] [DecidableEq B] in
/-- The law of the colour on `t`. -/
theorem sum_ite_lawOn (Y : Ω → B) (t : Finset Ω) (w : B → Fin M) (m : Fin M) :
    ∑ y, (if w y = m then lawOn Y t y else 0) = (#(t.filter fun x => w (Y x) = m) : ℝ) / #t := by
  classical
  have := expect_comp_eq_sum (s := t) (X := Y) (t := univ) (fun _ _ => mem_univ _)
    fun y => if w y = m then (1 : ℝ) else 0
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [show (∑ y, if w y = m then lawOn Y t y else 0) = ∑ a, if w a = m then t.prob (Y · = a) else 0
    from rfl, ← this, ← prob_eq_expect, prob]
  congr

/-- **The coupling, glued over the fibres of `Z`.** -/
theorem exists_coupling [Nonempty Ω] (Z : Ω → A) (Y : Ω → B) (w : B → Fin M) :
    ∃ ω : Ω × Fin M → Fin M,
      (∀ x m, #((univ : Finset (Ω × Fin M)).filter fun p => Z p.1 = Z x ∧ ω p = m) =
        #(univ.fibre Z x)) ∧
      (univ : Finset (Ω × Fin M)).prob (fun p => ω p ≠ w (Y p.1)) ≤ 𝔼 x, tv Y (univ.fibre Z x) w := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have choice : ∀ t : Finset Ω, ∃ ω : Ω × Fin M → Fin M,
      (∀ m, #((t ×ˢ univ).filter fun p => ω p = m) = #t) ∧
      (#((t ×ˢ univ).filter fun p => ω p ≠ w (Y p.1)) : ℝ) ≤
        ∑ m, |(#((t ×ˢ univ).filter fun p => w (Y p.1) = m) : ℝ) - #t| := fun t =>
    exists_balanced_on_finset (t ×ˢ univ)
      (by rw [card_product, card_univ, Fintype.card_fin, mul_comm]) _
  choose ωt hbal hne using choice
  let ω : Ω × Fin M → Fin M := fun p => ωt (univ.fibre Z p.1) p
  refine ⟨ω, fun x m => ?_, ?_⟩
  · rw [← hbal (univ.fibre Z x) m]
    congr 1; ext p
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_fibre, and_true, ω]
    constructor
    · rintro ⟨h, hm⟩; exact ⟨h, by rwa [fibre_congr h] at hm⟩
    · rintro ⟨h, hm⟩; exact ⟨h, by rwa [fibre_congr h]⟩
  · let g : Finset Ω → Ω → ℝ := fun t x =>
      (#(univ.filter fun l : Fin M => ωt t (x, l) ≠ w (Y x)) : ℝ) / M
    have lhs : (univ : Finset (Ω × Fin M)).prob (fun p => ω p ≠ w (Y p.1)) =
        𝔼 x, g (univ.fibre Z x) x := by
      classical
      rw [prob_eq_expect, ← univ_product_univ, expect_product]
      refine expect_congr rfl fun x _ => ?_
      simp only [g, ω]
      rw [← prob_eq_expect, prob, card_univ, Fintype.card_fin]
      congr
    rw [lhs, ← expect_expect_fibre_self Z g]
    refine expect_le_expect fun x _ => ?_
    set t := univ.fibre Z x
    have ht : (0 : ℝ) < #t := by exact_mod_cast (fibre_nonempty (mem_univ x)).card_pos
    calc 𝔼 x' ∈ t, g t x'
      _ = (#((t ×ˢ univ).filter fun p => ωt t p ≠ w (Y p.1)) : ℝ) / (M * #t) := by
          rw [expect_eq_sum_div_card, card_filter_product]
          simp only [g, ← sum_div, Nat.cast_sum]
          rw [div_div, mul_comm]
      _ ≤ (∑ m, |(#((t ×ˢ univ).filter fun p => w (Y p.1) = m) : ℝ) - #t|) / (M * #t) :=
          div_le_div_of_nonneg_right (hne t) (by positivity)
      _ = tv Y t w := by
          rw [tv, sum_div]
          refine sum_congr rfl fun m _ => ?_
          rw [sum_ite_lawOn, filter_product_left (fun x => w (Y x) = m), card_product, card_univ,
            Fintype.card_fin, Nat.cast_mul, ← abs_of_pos (mul_pos hM ht), ← abs_div]
          congr 1
          field_simp

end PairingBound
