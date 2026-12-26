import Mathlib
import AdelesModPrimes.CommutativeNoGo

/-!
# Affine layer (round 2): full Theorem B against function-of-X and Hilbert layers

Part 1 (`zmod8_scalar_no_go`): a *scalar* function-of-X layer `f_X = φ_X ∘ X` on uniform
`ℤ/8` with the FULL bound `|E f_X f_Y| ≤ c·I(X;Y)` for all pairs of coins and `E f_X² = c·H(X)`
has `c = 0`.  No invariance or relabelling hypothesis.  Four coins suffice: the binary digits
`d1, d2` and the two majorities `maj(d0,d1,d2)`, `maj(¬d0,d1,d2)`.
Mechanism: linear (in the correlation ρ = 1/2) pairing of centred coins vs `I < ρ·log 2`.

Part 2 (`cs3`, `zmod4_gram_no_go`, `zmod3_gram_no_go`): a Hilbert "one direction per
σ-algebra" layer `X ↦ v X ∈ V` with `‖v X‖² = c·H(X)`, Theorem B `⟪v X, v Y⟫ ≤ c·I(X;Y)` and
the chain lower bound `⟪v X, v Y⟫ ≥ c·H(X)` for `X` a function of `Y` has `c = 0` on uniform
`ℤ/4` and on uniform `ℤ/3` (Cauchy–Schwarz against the finest variable).  No invariance is
assumed, so in particular no `Aff(ℤ/4) = ℤ/4 ⋊ (ℤ/4)^×`-invariant layer with `c > 0` exists.
-/

set_option linter.unusedSimpArgs false

open Finset

namespace AdelesModPrimes.AffineLayer
open AdelesModPrimes.CommutativeNoGo

variable {Ω : Type*} [Fintype Ω]

/-- Mutual information `I(X;Y) = H(X) + H(Y) - H(X,Y)`. -/
noncomputable def mi (P : FinProb Ω) {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (X : Ω → α) (Y : Ω → β) : ℝ :=
  P.entropy X + P.entropy Y - P.entropy (fun ω => (X ω, Y ω))

/-- A scalar function-of-X layer on Bool variables with the full Theorem-B bound.
No invariance of any kind is assumed: `φ X` is an arbitrary function of the variable `X`. -/
structure ScalarLayer (P : FinProb Ω) (c : ℝ) where
  φ : (Ω → Bool) → Bool → ℝ
  norm_eq : ∀ X, ∑ ω, P.w ω * (φ X (X ω)) ^ 2 = c * P.entropy X
  bound : ∀ X Y, |∑ ω, P.w ω * (φ X (X ω) * φ Y (Y ω))| ≤ c * mi P X Y

/-! ### Algebraic core -/

/-- Two centred fair coins with correlation `1/2`: the pairing is `a₁y₁/2`, linear in ρ,
while `I < log 2 / 2`; with both norms `c log 2` this forces `c = 0`. -/
lemma core (c L J a1 a0 y1 y0 : ℝ) (_hL : 0 < L) (hJ : 2 * J < L) (hc : 0 ≤ c)
    (ha : a1 + a0 = 0) (hy : y1 + y0 = 0)
    (na : (a1 ^ 2 + a0 ^ 2) / 2 = c * L) (ny : (y1 ^ 2 + y0 ^ 2) / 2 = c * L)
    (hp : |(3 * a1 * y1 + a1 * y0 + a0 * y1 + 3 * a0 * y0) / 8| ≤ c * J) : c = 0 := by
  have ha0 : a0 = -a1 := by linarith
  have hy0 : y0 = -y1 := by linarith
  subst ha0 hy0
  have e : (3 * a1 * y1 + a1 * -y1 + -a1 * y1 + 3 * -a1 * -y1) / 8 = a1 * y1 / 2 := by ring
  rw [e] at hp
  have na' : a1 ^ 2 = c * L := by nlinarith
  have ny' : y1 ^ 2 = c * L := by nlinarith
  have habs : |a1 * y1| ≤ 2 * (c * J) := by
    rw [abs_div, abs_two] at hp; linarith
  have hJ0 : 0 ≤ c * J := le_trans (by positivity) hp
  have hsq : (a1 * y1) ^ 2 ≤ (2 * (c * J)) ^ 2 := by
    rw [← sq_abs (a1 * y1)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have : (a1 * y1) ^ 2 = (c * L) ^ 2 := by rw [mul_pow, na', ny']; ring
  rw [this] at hsq
  -- (cL)^2 ≤ (2cJ)^2 with 0 ≤ 2cJ < cL unless c = 0
  by_contra hne
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
  have h1 : 2 * (c * J) < c * L := by nlinarith
  have h2 : 0 ≤ 2 * (c * J) := by linarith
  nlinarith

/-! ### The four coins on ℤ/8 -/

/-- binary digits of `n ∈ ℤ/8` (finite level of `Ẑ ⊂ 𝔸/ℚ`) -/
def d0 (n : ZMod 8) : Bool := decide (n.val % 2 = 1)
def d1 (n : ZMod 8) : Bool := decide ((n.val / 2) % 2 = 1)
def d2 (n : ZMod 8) : Bool := decide (4 ≤ n.val)
/-- majority of three bits -/
def maj (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)
def mY (n : ZMod 8) : Bool := maj (d0 n) (d1 n) (d2 n)
def mY' (n : ZMod 8) : Bool := maj (!d0 n) (d1 n) (d2 n)

lemma sum8 (f : ZMod 8 → ℝ) : ∑ ω, f ω = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 :=
  Fin.sum_univ_eight f

/-- uniform probability on ℤ/8 -/
noncomputable abbrev U8 : FinProb (ZMod 8) := FinProb.uniform (ZMod 8)

lemma w8 (ω : ZMod 8) : (U8).w ω = 1 / 8 := by
  simp [FinProb.uniform, ZMod.card]

macro "eval8" : tactic => `(tactic|
  (simp (config := {decide := true}) only [sum8, w8, d0, d1, d2, mY, mY', maj, decide_true,
    decide_false, Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_true, Bool.true_and,
    Bool.false_and, Bool.false_or, Bool.true_or, Bool.not_true, Bool.not_false]))

/-- pairing of two coins agreeing with probability 3/4 -/
lemma pair_34 (φ ψ : Bool → ℝ) (X Y : ZMod 8 → Bool)
    (h : (X, Y) = (d1, mY) ∨ (X, Y) = (d1, mY') ∨ (X, Y) = (d2, mY) ∨ (X, Y) = (d2, mY')) :
    ∑ ω, (U8).w ω * (φ (X ω) * ψ (Y ω)) =
    (3 * φ true * ψ true + φ true * ψ false + φ false * ψ true + 3 * φ false * ψ false) / 8 := by
  rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    eval8 <;> ring

/-- pairing of two independent coins -/
lemma pair_ind (φ ψ : Bool → ℝ) (X Y : ZMod 8 → Bool)
    (h : (X, Y) = (d1, d2) ∨ (X, Y) = (mY, mY')) :
    ∑ ω, (U8).w ω * (φ (X ω) * ψ (Y ω)) = (φ true + φ false) * (ψ true + ψ false) / 4 := by
  rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    eval8 <;> ring

lemma norm_fair (φ : Bool → ℝ) (X : ZMod 8 → Bool) (h : X = d1 ∨ X = d2 ∨ X = mY ∨ X = mY') :
    ∑ ω, (U8).w ω * (φ (X ω)) ^ 2 = (φ true ^ 2 + φ false ^ 2) / 2 := by
  rcases h with rfl | rfl | rfl | rfl <;> eval8 <;> ring

lemma entropy_fair (X : ZMod 8 → Bool) (h : X = d1 ∨ X = d2 ∨ X = mY ∨ X = mY') :
    (U8).entropy X = Real.log 2 := by
  apply entropy_bool_half
  all_goals (rcases h with rfl | rfl | rfl | rfl <;> simp only [FinProb.law] <;> eval8 <;> norm_num)

lemma negMulLog_quarter : Real.negMulLog (1 / 4) = Real.log 2 / 2 := by
  unfold Real.negMulLog
  rw [show (1 : ℝ) / 4 = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring

lemma mi_ind (X Y : ZMod 8 → Bool) (h : (X, Y) = (d1, d2) ∨ (X, Y) = (mY, mY')) :
    mi U8 X Y = 0 := by
  have hX : X = d1 ∨ X = d2 ∨ X = mY ∨ X = mY' := by
    rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> tauto
  have hY : Y = d1 ∨ Y = d2 ∨ Y = mY ∨ Y = mY' := by
    rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> tauto
  unfold mi
  rw [entropy_fair X hX, entropy_fair Y hY]
  have : (U8).entropy (fun ω => (X ω, Y ω)) = 2 * Real.log 2 := by
    unfold FinProb.entropy
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp only [FinProb.law, Prod.mk.injEq] <;> eval8 <;> norm_num <;>
      rw [negMulLog_quarter] <;> ring
  rw [this]; ring

lemma mi_34 (X Y : ZMod 8 → Bool)
    (h : (X, Y) = (d1, mY) ∨ (X, Y) = (d1, mY') ∨ (X, Y) = (d2, mY) ∨ (X, Y) = (d2, mY')) :
    mi U8 X Y = 3 / 4 * Real.log 3 - Real.log 2 := by
  have hX : X = d1 ∨ X = d2 ∨ X = mY ∨ X = mY' := by
    rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> tauto
  have hY : Y = d1 ∨ Y = d2 ∨ Y = mY ∨ Y = mY' := by
    rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> tauto
  unfold mi
  rw [entropy_fair X hX, entropy_fair Y hY]
  have h38 : Real.negMulLog (3 / 8) = -(3 / 8) * (Real.log 3 - 3 * Real.log 2) := by
    unfold Real.negMulLog
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow]; push_cast; ring
  have h18 : Real.negMulLog (1 / 8) = 3 / 8 * Real.log 2 := by
    unfold Real.negMulLog
    rw [show (1 : ℝ) / 8 = (2 ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
  have : (U8).entropy (fun ω => (X ω, Y ω)) = 3 * Real.log 2 - 3 / 4 * Real.log 3 := by
    unfold FinProb.entropy
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp only [FinProb.law, Prod.mk.injEq] <;> eval8 <;> norm_num <;>
      rw [h38, h18] <;> ring
  rw [this]; ring

lemma log3_lt : Real.log 3 < 2 * Real.log 2 := by
  rw [← Real.log_rpow (by norm_num)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- **Part 1: scalar no-go with the full Theorem-B bound, no invariance.**
A scalar function-of-X layer on uniform `ℤ/8` with `E f_X² = c·H(X)` and
`|E f_X f_Y| ≤ c·I(X;Y)` for all pairs of coins has `c = 0`.
Only four coins are used: `d1 ⊥ d2`, `maj(d0,d1,d2) ⊥ maj(¬d0,d1,d2)`, and each digit agrees
with each majority with probability `3/4` (ρ = 1/2, I = ¾ log 3 − log 2 < ½ log 2). -/
theorem zmod8_scalar_no_go {c : ℝ} (Lay : ScalarLayer U8 c) : c = 0 := by
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  set J := 3 / 4 * Real.log 3 - Real.log 2 with hJdef
  have hJ : 2 * J < L := by rw [hJdef]; linarith [log3_lt]
  -- norms
  have nrm : ∀ X, (X = d1 ∨ X = d2 ∨ X = mY ∨ X = mY') →
      ((Lay.φ X true) ^ 2 + (Lay.φ X false) ^ 2) / 2 = c * L := by
    intro X hX
    have h := Lay.norm_eq X
    rw [norm_fair (Lay.φ X) X hX, entropy_fair X hX] at h
    exact h
  have hc : 0 ≤ c := by
    have h := nrm d1 (Or.inl rfl)
    by_contra hneg
    have hneg := not_le.mp hneg
    have : c * L < 0 := mul_neg_of_neg_of_pos hneg hL
    nlinarith [sq_nonneg (Lay.φ d1 true), sq_nonneg (Lay.φ d1 false)]
  -- independent pairs: one member of each is centred
  have ind : ∀ X Y, ((X, Y) = (d1, d2) ∨ (X, Y) = (mY, mY')) →
      (Lay.φ X true + Lay.φ X false) * (Lay.φ Y true + Lay.φ Y false) = 0 := by
    intro X Y h
    have hb := Lay.bound X Y
    rw [pair_ind (Lay.φ X) (Lay.φ Y) X Y h, mi_ind X Y h, mul_zero] at hb
    have := abs_nonpos_iff.mp hb
    linarith
  -- correlated pairs
  have cor : ∀ X Y, ((X, Y) = (d1, mY) ∨ (X, Y) = (d1, mY') ∨ (X, Y) = (d2, mY) ∨
      (X, Y) = (d2, mY')) →
      (Lay.φ X true + Lay.φ X false = 0) → (Lay.φ Y true + Lay.φ Y false = 0) → c = 0 := by
    intro X Y h hX hY
    have hb := Lay.bound X Y
    rw [pair_34 (Lay.φ X) (Lay.φ Y) X Y h, mi_34 X Y h] at hb
    have hXm : X = d1 ∨ X = d2 ∨ X = mY ∨ X = mY' := by
      rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> tauto
    have hYm : Y = d1 ∨ Y = d2 ∨ Y = mY ∨ Y = mY' := by
      rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> tauto
    exact core c L J _ _ _ _ hL hJ hc hX hY (nrm X hXm) (nrm Y hYm) hb
  rcases mul_eq_zero.mp (ind d1 d2 (Or.inl rfl)) with ha | ha <;>
  rcases mul_eq_zero.mp (ind mY mY' (Or.inr rfl)) with hy | hy
  · exact cor d1 mY (Or.inl rfl) ha hy
  · exact cor d1 mY' (Or.inr (Or.inl rfl)) ha hy
  · exact cor d2 mY (Or.inr (Or.inr (Or.inl rfl))) ha hy
  · exact cor d2 mY' (Or.inr (Or.inr (Or.inr rfl))) ha hy

/-! ## Part 2: Hilbert ("one direction per σ-algebra") layers

A Gram layer assigns to every variable `X` (any finite value type) a vector `v X` in a real
inner product space, with
* (norm)  `‖v X‖² = c·H(X)`;
* (B)     `⟪v X, v Y⟫ ≤ c·I(X;Y)` for all pairs (Theorem B, one-sided, as in Sernau's cone);
* (chain) `c·H(X) ≤ ⟪v X, v Y⟫` whenever `X` is a function of `Y`
  (the lower half of the nested law, `norm_sq_le_inner_info` in Sernau's cone).
Without (chain) the orthogonal model `v X = √(cH(X))·e_X` satisfies (norm) and (B) for any
`c ≥ 0` and is invariant under every permutation of Ω (paper; needs `I ≥ 0`).
With (chain), Cauchy–Schwarz against the finest variable kills `c` on ℤ/3 and on ℤ/4. -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure GramLayer (P : FinProb Ω) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : ℝ) where
  v : ∀ {α : Type} [Fintype α] [DecidableEq α], (Ω → α) → V
  norm_eq : ∀ {α : Type} [Fintype α] [DecidableEq α] (X : Ω → α),
    ‖v X‖ ^ 2 = c * P.entropy X
  thmB : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β), inner ℝ (v X) (v Y) ≤ c * mi P X Y
  chain : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β) (g : β → α), (∀ ω, X ω = g (Y ω)) →
    c * P.entropy X ≤ inner ℝ (v X) (v Y)

/-- **Cauchy–Schwarz no-go (three variables under a common refinement).**
If `x, y, z` all pair with `d` at least `c·h`, pair with each other at most `c·i`, and
`h_D (S + 2 Σ i) < S²` (`S = h_x + h_y + h_z`), then `c = 0`. -/
lemma cs3 (x y z d : V) (c hx hy hz hD ixy ixz iyz : ℝ) (hD0 : 0 < hD)
    (nd : ‖d‖ ^ 2 = c * hD) (nx : ‖x‖ ^ 2 = c * hx) (ny : ‖y‖ ^ 2 = c * hy)
    (nz : ‖z‖ ^ 2 = c * hz)
    (cx : c * hx ≤ inner ℝ x d) (cy : c * hy ≤ inner ℝ y d) (cz : c * hz ≤ inner ℝ z d)
    (bxy : inner ℝ x y ≤ c * ixy) (bxz : inner ℝ x z ≤ c * ixz) (byz : inner ℝ y z ≤ c * iyz)
    (hS : 0 ≤ hx + hy + hz)
    (hgap : hD * (hx + hy + hz + 2 * (ixy + ixz + iyz)) < (hx + hy + hz) ^ 2) : c = 0 := by
  have hc : 0 ≤ c := by
    by_contra h
    have h := not_le.mp h
    have : c * hD < 0 := mul_neg_of_neg_of_pos h hD0
    nlinarith [sq_nonneg ‖d‖]
  set S := hx + hy + hz
  set Q := S + 2 * (ixy + ixz + iyz)
  have hs : ‖x + y + z‖ ^ 2 ≤ c * Q := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
    nlinarith
  have hsd : c * S ≤ inner ℝ (x + y + z) d := by
    rw [inner_add_left, inner_add_left]; linarith
  have hcs : |inner ℝ (x + y + z) d| ≤ ‖x + y + z‖ * ‖d‖ := abs_real_inner_le_norm _ _
  have h0 : 0 ≤ c * S := mul_nonneg hc hS
  have h1 : (c * S) ^ 2 ≤ (‖x + y + z‖ * ‖d‖) ^ 2 := by
    have : c * S ≤ ‖x + y + z‖ * ‖d‖ := le_trans hsd (le_trans (le_abs_self _) hcs)
    exact pow_le_pow_left₀ h0 this 2
  have h2 : (‖x + y + z‖ * ‖d‖) ^ 2 ≤ c * Q * (c * hD) := by
    rw [mul_pow, nd]
    exact mul_le_mul_of_nonneg_right hs (mul_nonneg hc hD0.le)
  have h3 : c ^ 2 * (S ^ 2 - hD * Q) ≤ 0 := by nlinarith
  have h4 : 0 < S ^ 2 - hD * Q := by linarith
  have : c ^ 2 ≤ 0 := by
    by_contra h
    have h := not_le.mp h
    have := mul_pos h h4
    linarith
  nlinarith [sq_nonneg c]

/-! ### Instance ℤ/4 (level 4 of `𝔸/(ℚ ⋊ ℚ^×)`): digits `a, b` and `a ⊕ b` under `id` -/

section zmod4

/-- uniform probability on ℤ/4 -/
noncomputable abbrev U4 : FinProb (ZMod 4) := FinProb.uniform (ZMod 4)

/-- `a ⊕ b` of the two binary digits -/
def dxor (n : ZMod 4) : Bool := xor (digit0 n) (digit1 n)

lemma w4 (ω : ZMod 4) : (U4).w ω = 1 / 4 := by simp [FinProb.uniform, ZMod.card]

macro "eval4" : tactic => `(tactic|
  (simp (config := {decide := true}) only [sum_zmod4, w4, digit0, digit1, dxor, decide_true,
    decide_false, Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_true, Bool.true_and,
    Bool.false_and, Bool.false_or, Bool.true_or, Bool.not_true, Bool.not_false,
    Bool.xor_true, Bool.xor_false, Bool.true_xor, Bool.false_xor, Bool.not_false, Bool.not_true]))

lemma entropy4_coin (X : ZMod 4 → Bool) (h : X = digit0 ∨ X = digit1 ∨ X = dxor) :
    (U4).entropy X = Real.log 2 := by
  apply entropy_bool_half
  all_goals (rcases h with rfl | rfl | rfl <;> simp only [FinProb.law] <;> eval4 <;> norm_num)

lemma entropy4_id : (U4).entropy (id : ZMod 4 → ZMod 4) = 2 * Real.log 2 := by
  have hl : ∀ a : ZMod 4, (U4).law id a = 1 / 4 := by
    intro a; simp only [FinProb.law, id, w4]; rw [Finset.sum_ite_eq']; simp
  unfold FinProb.entropy
  simp only [hl, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [negMulLog_quarter]; push_cast; ring

lemma mi4 (X Y : ZMod 4 → Bool)
    (h : (X, Y) = (digit0, digit1) ∨ (X, Y) = (digit0, dxor) ∨ (X, Y) = (digit1, dxor)) :
    mi U4 X Y = 0 := by
  have hX : X = digit0 ∨ X = digit1 ∨ X = dxor := by
    rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> tauto
  have hY : Y = digit0 ∨ Y = digit1 ∨ Y = dxor := by
    rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> tauto
  unfold mi
  rw [entropy4_coin X hX, entropy4_coin Y hY]
  have : (U4).entropy (fun ω => (X ω, Y ω)) = 2 * Real.log 2 := by
    unfold FinProb.entropy
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp only [FinProb.law, Prod.mk.injEq] <;> eval4 <;> norm_num <;>
      rw [negMulLog_quarter] <;> ring
  rw [this]; ring

/-- **Level-4 Gram no-go.** No Hilbert layer with (norm), Theorem B and (chain) on uniform
`ℤ/4` has `c ≠ 0`.  No invariance assumed; a fortiori no `Aff(ℤ/4)`-invariant one.
Certificate: `(Σ H)² = 9 log²2 > H(id)·Σ I = 2 log 2 · 3 log 2`. -/
theorem zmod4_gram_no_go {c : ℝ} (G : GramLayer U4 V c) : c = 0 := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ch : ∀ X : ZMod 4 → Bool, c * (U4).entropy X ≤ inner ℝ (G.v X) (G.v (id : ZMod 4 → ZMod 4)) :=
    fun X => G.chain X id X (fun _ => rfl)
  have b1 := G.thmB digit0 digit1
  have b2 := G.thmB digit0 dxor
  have b3 := G.thmB digit1 dxor
  rw [mi4 _ _ (Or.inl rfl)] at b1
  rw [mi4 _ _ (Or.inr (Or.inl rfl))] at b2
  rw [mi4 _ _ (Or.inr (Or.inr rfl))] at b3
  have c1 := ch digit0
  have c2 := ch digit1
  have c3 := ch dxor
  have n0 := G.norm_eq digit0
  have n1 := G.norm_eq digit1
  have n2 := G.norm_eq dxor
  have nd := G.norm_eq (id : ZMod 4 → ZMod 4)
  rw [entropy4_coin _ (Or.inl rfl)] at c1 n0
  rw [entropy4_coin _ (Or.inr (Or.inl rfl))] at c2 n1
  rw [entropy4_coin _ (Or.inr (Or.inr rfl))] at c3 n2
  rw [entropy4_id] at nd
  refine cs3 (G.v digit0) (G.v digit1) (G.v dxor) (G.v (id : ZMod 4 → ZMod 4)) c
    (Real.log 2) (Real.log 2) (Real.log 2) (2 * Real.log 2) 0 0 0 (by positivity)
    nd n0 n1 n2 c1 c2 c3 b1 b2 b3 (by positivity) ?_
  nlinarith

end zmod4

/-! ### Instance ℤ/3 (a prime level): the three point-indicators under `id` -/

section zmod3

noncomputable abbrev U3 : FinProb (ZMod 3) := FinProb.uniform (ZMod 3)

/-- indicator of the point `k` -/
def pt (k n : ZMod 3) : Bool := decide (n = k)

lemma w3 (ω : ZMod 3) : (U3).w ω = 1 / 3 := by simp [FinProb.uniform, ZMod.card]

lemma sum3 (f : ZMod 3 → ℝ) : ∑ ω, f ω = f 0 + f 1 + f 2 := Fin.sum_univ_three f

macro "eval3" : tactic => `(tactic|
  (simp (config := {decide := true}) only [sum3, w3, pt, decide_true, decide_false,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and]))

lemma nml_third : Real.negMulLog (1 / 3) = Real.log 3 / 3 := by
  unfold Real.negMulLog; rw [one_div, Real.log_inv]; ring

lemma nml_twothird : Real.negMulLog (2 / 3) = 2 / 3 * (Real.log 3 - Real.log 2) := by
  unfold Real.negMulLog; rw [Real.log_div (by norm_num) (by norm_num)]; ring

lemma entropy3_pt (k : ZMod 3) :
    (U3).entropy (pt k) = Real.log 3 - 2 / 3 * Real.log 2 := by
  unfold FinProb.entropy
  rw [Fintype.sum_bool]
  have ht : (U3).law (pt k) true = 1 / 3 := by
    simp only [FinProb.law]; fin_cases k <;> eval3 <;> norm_num
  have hf : (U3).law (pt k) false = 2 / 3 := by
    simp only [FinProb.law]; fin_cases k <;> eval3 <;> norm_num
  rw [ht, hf, nml_third, nml_twothird]; ring

lemma entropy3_id : (U3).entropy (id : ZMod 3 → ZMod 3) = Real.log 3 := by
  have hl : ∀ a : ZMod 3, (U3).law id a = 1 / 3 := by
    intro a; simp only [FinProb.law, id, w3]; rw [Finset.sum_ite_eq']; simp
  unfold FinProb.entropy
  simp only [hl, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [nml_third]; push_cast; ring

lemma mi3 (i j : ZMod 3) (hij : i ≠ j) :
    mi U3 (pt i) (pt j) = Real.log 3 - 4 / 3 * Real.log 2 := by
  unfold mi
  rw [entropy3_pt, entropy3_pt]
  have : (U3).entropy (fun ω => (pt i ω, pt j ω)) = Real.log 3 := by
    unfold FinProb.entropy
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [FinProb.law, Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> eval3 <;> norm_num <;>
      rw [nml_third] <;> ring
  rw [this]; ring

/-- **Level-3 Gram no-go (a prime level).** Even where no independent pair exists, a Hilbert
layer with (norm), Theorem B and (chain) on uniform `ℤ/3` has `c = 0`.
Certificate: `(3h)² − log 3·(3h + 6I) = 2 log 2 · (log 4 − log 3) > 0`,
`h = H(point) = log 3 − ⅔ log 2`, `I = log 3 − 4/3 log 2`. -/
theorem zmod3_gram_no_go {c : ℝ} (G : GramLayer U3 V c) : c = 0 := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 := log3_lt
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have ch : ∀ k : ZMod 3, c * (U3).entropy (pt k) ≤
      inner ℝ (G.v (pt k)) (G.v (id : ZMod 3 → ZMod 3)) :=
    fun k => G.chain (pt k) id (pt k) (fun _ => rfl)
  have b1 := G.thmB (pt 0) (pt 1)
  have b2 := G.thmB (pt 0) (pt 2)
  have b3 := G.thmB (pt 1) (pt 2)
  rw [mi3 _ _ (by decide)] at b1 b2 b3
  have c1 := ch 0
  have c2 := ch 1
  have c3 := ch 2
  have n0 := G.norm_eq (pt 0)
  have n1 := G.norm_eq (pt 1)
  have n2 := G.norm_eq (pt 2)
  have nd := G.norm_eq (id : ZMod 3 → ZMod 3)
  rw [entropy3_pt] at c1 c2 c3 n0 n1 n2
  rw [entropy3_id] at nd
  refine cs3 (G.v (pt 0)) (G.v (pt 1)) (G.v (pt 2)) (G.v (id : ZMod 3 → ZMod 3)) c
    _ _ _ (Real.log 3) _ _ _ hl3 nd n0 n1 n2 c1 c2 c3 b1 b2 b3 (by linarith) ?_
  nlinarith [mul_pos hL (sub_pos.mpr h3)]

end zmod3

end AdelesModPrimes.AffineLayer

#print axioms AdelesModPrimes.AffineLayer.zmod8_scalar_no_go
#print axioms AdelesModPrimes.AffineLayer.cs3
#print axioms AdelesModPrimes.AffineLayer.zmod4_gram_no_go
#print axioms AdelesModPrimes.AffineLayer.zmod3_gram_no_go
