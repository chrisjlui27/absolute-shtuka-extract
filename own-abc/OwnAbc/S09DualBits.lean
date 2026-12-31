import P.Framework.TensorValuations.LabelledTensors.LabelledTensor

/-!
# Step 9, duality part 1: integer restrictions become signed dyadic sums

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §9.

The release's approximation format `SignTypeCardCondition` only allows sign matrices with weights `2^{-h}`.
Compositions of approximations produce integer matrices with large entries and real weights. This file
converts back: an integer matrix with entries below `2^L` is a sum of `2^b` times sign matrices
(binary digits), a weight `c` with `|c| ≤ 1` is `m / 2^P` up to `2^{-P}`, and any term whose weight is a
nonnegative power of two is an integer when the target is integral, so it moves to the integer part.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

/-- Binary digits of a natural number below `2^L`. -/
theorem nat_bits : ∀ (L n : ℕ), n < 2 ^ L → ∃ s : Fin L → ℕ, (∀ b, s b ≤ 1) ∧ n = ∑ b : Fin L, 2 ^ (b : ℕ) * s b
  | 0, n, h => ⟨Fin.elim0, fun b => b.elim0, by simp at h; simp [h]⟩
  | L + 1, n, h => by
    obtain ⟨s, hs, e⟩ := nat_bits L (n / 2) (by rw [pow_succ] at h; omega)
    refine ⟨Fin.cons (n % 2) s, fun b => ?_, ?_⟩
    · refine Fin.cases ?_ (fun b => ?_) b
      · simp only [Fin.cons_zero]; omega
      · simp only [Fin.cons_succ]; exact hs b
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
      have : ∑ x : Fin L, 2 ^ (x : ℕ) * 2 * s x = 2 * ∑ x : Fin L, 2 ^ (x : ℕ) * s x := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [this, ← e]; omega

/-- Signed binary digits of an integer of absolute value below `2^L`. -/
theorem int_bits (L : ℕ) (a : ℤ) (h : |a| < 2 ^ L) :
    ∃ s : Fin L → SignType, (a : ℝ) = ∑ b : Fin L, (2 : ℝ) ^ (b : ℕ) * (s b : ℝ) := by
  obtain ⟨s, hs, e⟩ := nat_bits L a.natAbs (by
    have : (a.natAbs : ℤ) < 2 ^ L := by rw [Int.natCast_natAbs]; exact h
    exact_mod_cast this)
  have key : ((a.natAbs : ℕ) : ℝ) = ∑ b : Fin L, (2 : ℝ) ^ (b : ℕ) * (s b : ℝ) := by rw [e]; push_cast; rfl
  rcases le_or_gt 0 a with ha | ha
  · refine ⟨fun b => if s b = 0 then 0 else 1, ?_⟩
    have : (a : ℝ) = ((a.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs]; push_cast; rw [abs_of_nonneg (by exact_mod_cast ha)]
    rw [this, key]
    refine sum_congr rfl fun b _ => ?_
    have := hs b
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h0 | h0 <;> simp [h0]
  · refine ⟨fun b => if s b = 0 then 0 else -1, ?_⟩
    have : (a : ℝ) = -((a.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs]; push_cast; rw [abs_of_neg (by exact_mod_cast ha)]; ring
    rw [this, key, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    have := hs b
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h0 | h0 <;> simp [h0]

variable {V : Type} {X Y : V → Type} {T' : (∀ v, Y v) → ℚ} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

/-- The value of an integer restriction, over `ℝ`. -/
def appR (A : ∀ v, X v → Y v → ℤ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℝ :=
  ∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * (T y : ℝ)

theorem cardInProof_7_eq (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (cardInProof_7 A T x : ℝ) = ∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * (T y : ℝ) := by
  unfold cardInProof_7 applyTensorMaps
  push_cast
  refine sum_congr rfl fun y _ => ?_
  congr 1
  refine prod_congr rfl fun v _ => ?_
  cases A v (x v) (y v) <;> simp

/-- Multilinear expansion: an integer restriction with entries below `2^L` is a sum over digit choices. -/
theorem appR_bits (L : ℕ) (A : ∀ v, X v → Y v → ℤ) (hA : ∀ v a b, |A v a b| < 2 ^ L) :
    ∃ s : (V → Fin L) → ∀ v, X v → Y v → SignType, ∀ (T : (∀ v, Y v) → ℚ) x,
      appR A T x = ∑ β : V → Fin L, (2 : ℝ) ^ (∑ v, (β v : ℕ)) * (cardInProof_7 (s β) T x : ℝ) := by
  have hb : ∀ v a b, ∃ s : Fin L → SignType, (A v a b : ℝ) = ∑ k : Fin L, (2 : ℝ) ^ (k : ℕ) * (s k : ℝ) :=
    fun v a b => int_bits L _ (hA v a b)
  choose d hd using hb
  refine ⟨fun β v a b => d v a b (β v), fun T x => ?_⟩
  simp only [appR, cardInProof_7_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [hd]
  rw [Finset.prod_univ_sum, sum_mul]
  refine sum_congr rfl fun β _ => ?_
  rw [prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  ring


/-- Loose approximation: integer matrices with entries at most `H`, real weights in `[-1, 1]`. -/
def Loose (θ acc J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (A : ι → ∀ v, X v → Y v → ℤ) (c : ι → ℝ) (Z : (∀ v, X v) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, |c i| ≤ 1) ∧ (∀ i v a b, (|A i v a b| : ℝ) ≤ H) ∧
    ∀ x, |θ * S x - ∑ i, c i * appR (A i) T x - Z x| ≤ acc

theorem abs_appR_le {H : ℝ} (A : ∀ v, X v → Y v → ℤ) (hA : ∀ v a b, (|A v a b| : ℝ) ≤ H)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    |appR A T x| ≤ H ^ Fintype.card V * ∑ y, |(T y : ℝ)| := by
  unfold appR
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [abs_mul, abs_prod]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [← Finset.card_univ, ← prod_const]
  gcongr with v _
  exact hA v (x v) (y v)

/-- Scaling one leg scales the restriction. -/
theorem appR_scale (v₀ : V) (m : ℤ) (A : ∀ v, X v → Y v → ℤ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    appR (fun v a b => if v = v₀ then m * A v a b else A v a b) T x = m * appR A T x := by
  unfold appR
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc]
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ v₀), ← mul_prod_erase univ (fun v => (A v (x v) (y v) : ℝ)) (mem_univ v₀)]
  simp only [ite_true]
  push_cast
  rw [mul_assoc]
  congr 2
  refine prod_congr rfl fun v hv => ?_
  rw [if_neg (ne_of_mem_erase hv)]

theorem cardInProof_7_zero (v₀ : V) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (cardInProof_7 (fun _ _ _ => (0 : SignType)) T x : ℝ) = 0 := by
  rw [cardInProof_7_eq]
  refine sum_eq_zero fun y _ => ?_
  rw [prod_eq_zero (mem_univ v₀) (by simp), zero_mul]

theorem cardInProof_7_int (hT : Integral T') (A : ∀ v, X v → Y v → SignType) (x : ∀ v, X v) :
    ∃ n : ℤ, (cardInProof_7 A T' x : ℝ) = n := by
  choose t ht using hT
  refine ⟨∑ y : ∀ v, Y v, (∏ v, ((A v (x v) (y v) : ℤ))) * t y, ?_⟩
  rw [cardInProof_7_eq]
  push_cast
  refine sum_congr rfl fun y _ => ?_
  rw [ht y, Rat.cast_intCast]

theorem abs_sub_round_div (c : ℝ) (P : ℕ) :
    |c - (round (c * 2 ^ P) : ℝ) / 2 ^ P| ≤ (2 ^ P)⁻¹ := by
  have h2 : (0 : ℝ) < 2 ^ P := by positivity
  have e : c - (round (c * 2 ^ P) : ℝ) / 2 ^ P = (c * 2 ^ P - round (c * 2 ^ P)) / 2 ^ P := by
    field_simp
  rw [e, abs_div, abs_of_pos h2, div_eq_mul_inv]
  have := abs_sub_round (c * 2 ^ P)
  nlinarith [inv_pos.2 h2]

theorem abs_round_le (c : ℝ) (hc : |c| ≤ 1) (P : ℕ) : |round (c * 2 ^ P)| ≤ (2 : ℤ) ^ P := by
  have h2 : (0 : ℝ) < 2 ^ P := by positivity
  have h1 := abs_sub_round (c * 2 ^ P)
  have h3 : |c * 2 ^ P| ≤ 2 ^ P := by rw [abs_mul, abs_of_pos h2]; nlinarith [abs_nonneg c]
  have h4 : ((|round (c * 2 ^ P)| : ℤ) : ℝ) < 2 ^ P + 1 := by
    push_cast
    have := abs_sub_abs_le_abs_sub (round (c * 2 ^ P) : ℝ) (c * 2 ^ P)
    rw [abs_sub_comm] at h1
    linarith
  have h5 : |round (c * 2 ^ P)| < 2 ^ P + 1 := by exact_mod_cast h4
  omega

/-- **Conversion.** A loose approximation of an integral tensor gives the release's signed dyadic format,
at the price of `L^{|V|}` terms per term and an error `J · 2^{-P} · H^{|V|} · Σ|T|`. -/
theorem loose_sign [Nonempty V] {θ acc J H : ℝ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T)
    (L P : ℕ) (hH0 : 0 ≤ H) (hH : H < 2 ^ L) (h : Loose θ acc J H S T) :
    ∃ J' : ℕ, (J' : ℝ) ≤ J * (P + L : ℕ) ^ Fintype.card V ∧
      SignTypeCardCondition θ (acc + J * (2 ^ P)⁻¹ * (H ^ Fintype.card V * ∑ y, |(T y : ℝ)|)) J' S T := by
  obtain ⟨ι, _, A, c, Z, hcard, hc, hA, happ⟩ := h
  obtain ⟨v₀⟩ := ‹Nonempty V›
  set B := H ^ Fintype.card V * ∑ y, |(T y : ℝ)| with hB
  have hB0 : 0 ≤ B := by positivity
  set m : ι → ℤ := fun i => round (c i * 2 ^ P) with hm
  set A' : ι → ∀ v, X v → Y v → ℤ := fun i v a b => if v = v₀ then m i * A i v a b else A i v a b with hA'
  have hA'b : ∀ i v a b, |A' i v a b| < 2 ^ (P + L) := by
    intro i v a b
    have hr : ((|A' i v a b| : ℤ) : ℝ) < 2 ^ (P + L) := by
      have hmi' : |m i| ≤ 2 ^ P := abs_round_le (c i) (hc i) P
      have hmi : ((|m i| : ℤ) : ℝ) ≤ 2 ^ P := by exact_mod_cast hmi'
      have hAi := hA i v a b
      push_cast at hmi hAi ⊢
      rw [pow_add]
      simp only [hA']
      split_ifs
      · push_cast; rw [abs_mul]
        calc |(m i : ℝ)| * |(A i v a b : ℝ)| ≤ 2 ^ P * H := by
              exact mul_le_mul hmi hAi (abs_nonneg _) (by positivity)
          _ < 2 ^ P * 2 ^ L := by gcongr
      · calc |(A i v a b : ℝ)| ≤ H := hAi
          _ < 2 ^ L := hH
          _ ≤ 2 ^ P * 2 ^ L := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    exact_mod_cast hr
  choose s hs using fun i => appR_bits (P + L) (A' i) (hA'b i)
  set κ := ι × (V → Fin (P + L))
  set k : (V → Fin (P + L)) → ℕ := fun β => ∑ v, (β v : ℕ) with hk
  set Asg : κ → ∀ v, X v → Y v → SignType := fun p => if k p.2 ≤ P then s p.1 p.2 else fun _ _ _ => 0
  set hh : κ → ℕ := fun p => P - k p.2
  choose nint hn using fun (p : κ) x => cardInProof_7_int hT (s p.1 p.2) x
  set e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, ?_, fun j => Asg (e j), fun j => hh (e j),
    fun x => Z x + ∑ p : κ, (if P < k p.2 then 2 ^ (k p.2 - P) * nint p x else 0), fun x => ?_⟩
  · simp only [κ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  -- per-term identity
  have hp : ∀ p : κ, (cardInProof_7 (Asg p) T x : ℝ) / 2 ^ hh p +
      (((if P < k p.2 then 2 ^ (k p.2 - P) * nint p x else 0 : ℤ)) : ℝ) =
      (2 : ℝ) ^ k p.2 / 2 ^ P * (cardInProof_7 (s p.1 p.2) T x : ℝ) := by
    intro p
    by_cases hkp : k p.2 ≤ P
    · simp only [Asg, hh, if_pos hkp, if_neg (not_lt.2 hkp), Int.cast_zero, add_zero]
      rw [← pow_sub_mul_pow (2 : ℝ) hkp]
      field_simp
    · simp only [Asg, hh, if_neg hkp, if_pos (not_le.1 hkp), cardInProof_7_zero v₀, zero_div, zero_add]
      push_cast
      rw [← hn p x, pow_sub₀ (2 : ℝ) two_ne_zero (le_of_not_ge hkp), div_eq_mul_inv]
  have hsum : ∑ j, (cardInProof_7 (Asg (e j)) T x : ℝ) / 2 ^ hh (e j) +
      (((∑ p : κ, (if P < k p.2 then 2 ^ (k p.2 - P) * nint p x else 0) : ℤ)) : ℝ) =
      ∑ i, (m i : ℝ) / 2 ^ P * appR (A i) T x := by
    rw [Equiv.sum_comp e (fun p => (cardInProof_7 (Asg p) T x : ℝ) / 2 ^ hh p)]
    rw [Int.cast_sum, ← sum_add_distrib, sum_congr rfl fun p _ => hp p, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have := hs i T x
    rw [appR_scale v₀ (m i) (A i) T x] at this
    rw [div_mul_eq_mul_div, this, sum_div]
    refine sum_congr rfl fun β _ => ?_
    ring
  have key : θ * S x - ∑ j, (cardInProof_7 (Asg (e j)) T x : ℝ) / 2 ^ hh (e j) -
      ((Z x + ∑ p : κ, (if P < k p.2 then 2 ^ (k p.2 - P) * nint p x else 0) : ℤ) : ℝ) =
      (θ * S x - ∑ i, c i * appR (A i) T x - Z x) +
        ∑ i, (c i - (m i : ℝ) / 2 ^ P) * appR (A i) T x := by
    have := hsum
    push_cast at this ⊢
    simp only [sub_mul, sum_sub_distrib]
    linarith
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add (happ x) ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(c i - (m i : ℝ) / 2 ^ P) * appR (A i) T x| ≤ ∑ _i : ι, (2 ^ P)⁻¹ * B := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (abs_sub_round_div (c i) P) (abs_appR_le (A i) (hA i) T x) (abs_nonneg _)
          (by positivity)
    _ = Fintype.card ι * ((2 ^ P)⁻¹ * B) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ J * ((2 ^ P)⁻¹ * B) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = J * (2 ^ P)⁻¹ * B := by ring

end OwnAbc.Step9.Dual
