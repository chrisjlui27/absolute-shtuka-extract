import OwnAbc.S09RerPlace
import OwnAbc.S09RerCoarse

/-!
# Step 9, rerouting part 9: rounding with a random shift

Status: **ours** (Mathlib + release *definitions*). Memo §11 ("Placement").

Fine point positions `(X, Y) ∈ ℕ²`: `(false, a, i) ↦ (a − i + g, a + i)` and `(true, c, a) ↦ (a − c + 1 + g, a + c)`
(the memo's positions shifted by `g = κh` in the first coordinate). The shift `s < h` rounds a fine point to the
coarse point `(min(⌊(X+s)/h⌋, 2κ), min(⌊(Y+s)/h⌋, 2κ))`.

* `side_step`: the two legs of a cell side differ by one unit step in one coordinate;
* `card_shift_split_le`: for a unit step, at most one shift rounds its ends apart (`sum_split_le`: hence some shift
  splits at most a `1/h` share of any loads);
* `split_coord`: rounded ends of a unit step differ by at most one in one coordinate and agree in the other;
* `end_coord`: a fine wire end rounds within one of its coarse end in both coordinates.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Rer
open Finset

variable {κ h : ℕ}

/-- Fine positions. -/
def fpos (g : ℕ) (p : Pt g) : ℕ × ℕ :=
  if p.1 then ((p.2.2 : ℕ) + 1 + g - p.2.1, (p.2.2 : ℕ) + p.2.1) else ((p.2.1 : ℕ) + g - p.2.2, (p.2.1 : ℕ) + p.2.2)

/-- Rounding one coordinate. -/
def rc (κ h s m : ℕ) : Fin (2 * κ + 1) := ⟨min ((m + s) / h) (2 * κ), by omega⟩

/-- Rounding a fine point. -/
def rnd (κ h s : ℕ) (p : Pt (κ * h)) : Lam κ := (rc κ h s (fpos _ p).1, rc κ h s (fpos _ p).2)

/-- The check point of a fine wire end. -/
def cpl (hh : 0 < h) (b : Bool) (q : Bool × Fin (κ * h)) : Lam κ := cen κ (cwOf hh q) b

/-- A unit step: equal in one coordinate, `+1` in the other. -/
def UStep (P P' : ℕ × ℕ) : Prop :=
  (P.2 = P'.2 ∧ (P'.1 = P.1 + 1 ∨ P.1 = P'.1 + 1)) ∨ (P.1 = P'.1 ∧ (P'.2 = P.2 + 1 ∨ P.2 = P'.2 + 1))

theorem side_step (c : Fin (κ * h) × Fin (κ * h)) (i : Fin 4) :
    UStep (fpos _ (legs c i)) (fpos _ (legs c (i + 1))) := by
  obtain ⟨a, b⟩ := c
  have ha := a.2; have hb := b.2
  fin_cases i <;> simp [legs, fpos, UStep, Fin.castSucc, Fin.succ] <;> omega

theorem rc_eq_or (s m : ℕ) (hh : 0 < h) :
    rc κ h s m = rc κ h s (m + 1) ∨ (m + 1 + s) % h = 0 := by
  unfold rc
  by_cases hd : (m + 1 + s) % h = 0
  · exact Or.inr hd
  · left
    have : (m + s) / h = (m + 1 + s) / h := by
      have h1 := Nat.div_add_mod (m + s) h
      have h2 := Nat.div_add_mod (m + 1 + s) h
      have h3 := Nat.mod_lt (m + s) hh
      have h4 := Nat.mod_lt (m + 1 + s) hh
      have h5 : (m + s) / h ≤ (m + 1 + s) / h := Nat.div_le_div_right (by omega)
      by_contra hne
      have h6 : (m + s) / h + 1 ≤ (m + 1 + s) / h := by omega
      have h7 : h * ((m + s) / h) + h ≤ h * ((m + 1 + s) / h) := by
        rw [← mul_add_one]; exact Nat.mul_le_mul_left _ h6
      generalize h * ((m + s) / h) = A at *
      generalize h * ((m + 1 + s) / h) = B at *
      omega
    rw [Fin.mk.injEq, this]

/-- At most one shift splits a unit step of one coordinate. -/
theorem card_split_le (hh : 0 < h) (m : ℕ) :
    (univ.filter fun s : Fin h => rc κ h s m ≠ rc κ h s (m + 1)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro s hs s' hs'
  simp only [mem_filter, mem_univ, true_and] at hs hs'
  have e1 := (rc_eq_or (κ := κ) s m hh).resolve_left hs
  have e2 := (rc_eq_or (κ := κ) s' m hh).resolve_left hs'
  apply Fin.ext
  have := s.2; have := s'.2
  have h1 := Nat.mod_add_div (m + 1 + s) h
  have h2 := Nat.mod_add_div (m + 1 + s') h
  rw [e1] at h1; rw [e2] at h2
  rcases lt_trichotomy (s : ℕ) s' with hl | hl | hl
  · have : (m + 1 + s) / h < (m + 1 + s') / h := by nlinarith
    nlinarith
  · exact hl
  · have : (m + 1 + s') / h < (m + 1 + s) / h := by nlinarith
    nlinarith

/-- Splitting a unit step: at most one shift rounds the two ends apart. -/
theorem card_shift_split_le (hh : 0 < h) {P P' : ℕ × ℕ} (hP : UStep P P') :
    (univ.filter fun s : Fin h => (rc κ h s P.1, rc κ h s P.2) ≠ (rc κ h s P'.1, rc κ h s P'.2)).card ≤ 1 := by
  rcases hP with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
  · refine le_trans (card_le_card fun s hs => ?_) (card_split_le (κ := κ) hh P.1)
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    rw [h2, h1] at hs; exact fun h => hs (by rw [h])
  · refine le_trans (card_le_card fun s hs => ?_) (card_split_le (κ := κ) hh P'.1)
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    rw [h2, h1] at hs; exact fun h => hs (by rw [h])
  · refine le_trans (card_le_card fun s hs => ?_) (card_split_le (κ := κ) hh P.2)
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    rw [h1, h2] at hs; exact fun h => hs (by rw [h])
  · refine le_trans (card_le_card fun s hs => ?_) (card_split_le (κ := κ) hh P'.2)
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    rw [h1, h2] at hs; exact fun h => hs (by rw [h])

/-- **The random shift.** For any loads on the cell sides, some shift splits at most a `1/h` share. -/
theorem sum_split_le (hh : 0 < h) (nb : Fin (κ * h) × Fin (κ * h) → Fin 4 → ℕ) :
    ∃ s : Fin h, h * (∑ c, ∑ i : Fin 4,
      if rnd κ h s (legs c i) ≠ rnd κ h s (legs c (i + 1)) then nb c i else 0) ≤ ∑ c, ∑ i, nb c i := by
  by_contra hc
  push Not at hc
  have hsum : ∑ s : Fin h, (∑ c, ∑ i : Fin 4,
      if rnd κ h s (legs c i) ≠ rnd κ h s (legs c (i + 1)) then nb c i else 0) ≤ ∑ c, ∑ i, nb c i := by
    rw [Finset.sum_comm]
    refine sum_le_sum fun c _ => ?_
    rw [Finset.sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← Finset.sum_filter, sum_const, smul_eq_mul]
    calc _ ≤ 1 * nb c i := Nat.mul_le_mul_right _ (card_shift_split_le (κ := κ) hh (side_step c i))
      _ = nb c i := one_mul _
  have : h * (∑ c, ∑ i, nb c i) < ∑ s : Fin h, (∑ c, ∑ i : Fin 4,
      if rnd κ h s (legs c i) ≠ rnd κ h s (legs c (i + 1)) then nb c i else 0) * h := by
    calc h * (∑ c, ∑ i, nb c i) = ∑ _s : Fin h, ∑ c, ∑ i, nb c i := by simp
      _ < ∑ s : Fin h, h * (∑ c, ∑ i : Fin 4,
          if rnd κ h s (legs c i) ≠ rnd κ h s (legs c (i + 1)) then nb c i else 0) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh⟩, mem_univ _⟩ fun s _ => hc s
      _ = _ := by simp [mul_comm]
  have h2 : ∑ s : Fin h, (∑ c, ∑ i : Fin 4,
      if rnd κ h s (legs c i) ≠ rnd κ h s (legs c (i + 1)) then nb c i else 0) * h ≤ (∑ c, ∑ i, nb c i) * h := by
    rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hsum
  linarith [mul_comm h (∑ c, ∑ i, nb c i)]

/-! ### Coordinates of rounded points -/

theorem rc_succ (hh : 0 < h) (s m : ℕ) :
    (rc κ h s m : ℕ) ≤ rc κ h s (m + 1) ∧ (rc κ h s (m + 1) : ℕ) ≤ rc κ h s m + 1 := by
  unfold rc
  simp only
  have h1 : (m + s) / h ≤ (m + 1 + s) / h := Nat.div_le_div_right (by omega)
  have h2 : (m + 1 + s) / h ≤ (m + s) / h + 1 := by
    rw [show m + 1 + s = (m + s) + 1 by ring]
    rw [Nat.div_le_iff_le_mul_add_pred hh]
    have := Nat.lt_div_mul_add (a := m + s) hh
    nlinarith [Nat.div_mul_le_self (m + s) h]
  omega

/-- Rounded ends of a unit step differ by at most one in total. -/
theorem split_coord (hh : 0 < h) (s : ℕ) {P P' : ℕ × ℕ} (hP : UStep P P') :
    |((rc κ h s P.1 : ℕ) : ℤ) - (rc κ h s P'.1 : ℕ)| + |((rc κ h s P.2 : ℕ) : ℤ) - (rc κ h s P'.2 : ℕ)| ≤ 1 := by
  rcases hP with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
  · have := rc_succ (κ := κ) hh s P.1; rw [h2, h1, sub_self, abs_zero, add_zero, abs_le]; omega
  · have := rc_succ (κ := κ) hh s P'.1; rw [h2, h1, sub_self, abs_zero, add_zero, abs_le]; omega
  · have := rc_succ (κ := κ) hh s P.2; rw [h1, h2, sub_self, abs_zero, zero_add, abs_le]; omega
  · have := rc_succ (κ := κ) hh s P'.2; rw [h1, h2, sub_self, abs_zero, zero_add, abs_le]; omega

theorem rc_near (hh : 0 < h) {s m A B t : ℕ} (hm : m + s = h * A + B) (hB : B < 2 * h) (ht : t = A ∨ t = A + 1)
    (ht2 : t ≤ 2 * κ) : |((rc κ h s m : ℕ) : ℤ) - t| ≤ 1 := by
  show |((min ((m + s) / h) (2 * κ) : ℕ) : ℤ) - t| ≤ 1
  have hd : (m + s) / h = A + B / h := by rw [hm, Nat.mul_add_div hh]
  have hB1 : B / h ≤ 1 := by
    have : B / h < 2 := (Nat.div_lt_iff_lt_mul hh).2 (by linarith)
    omega
  rw [hd]
  generalize B / h = f at hB1 ⊢
  have key : min (A + f) (2 * κ) ≤ t + 1 ∧ t ≤ min (A + f) (2 * κ) + 1 := by omega
  generalize min (A + f) (2 * κ) = v at key ⊢
  rw [abs_le]; omega

/-- A fine wire end rounds within one of its coarse end, in both coordinates. -/
theorem end_coord (hh : 0 < h) (s : Fin h) (q : Bool × Fin (κ * h)) (b : Bool) :
    |(((rnd κ h s (endPt q b)).1 : ℕ) : ℤ) - (cpl hh b q).1| ≤ 1 ∧
      |(((rnd κ h s (endPt q b)).2 : ℕ) : ℤ) - (cpl hh b q).2| ≤ 1 := by
  obtain ⟨dir, i⟩ := q
  have hs := s.2
  set j := (i : ℕ) / h with hj
  set r := (i : ℕ) % h with hr
  have hir : (i : ℕ) = h * j + r := (Nat.div_add_mod _ _).symm
  have hrh : r < h := Nat.mod_lt _ hh
  have hjk : j < κ := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.2 (mul_comm _ _))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hjk
  have hg : κ * h = h * j + h + h * d := by rw [hd]; ring
  have hcw : cwOf hh (dir, i) = (dir, ⟨j, hjk⟩) := rfl
  clear_value j r
  have E1 : h * (j + 1 + 2 * d) = h * j + h + 2 * (h * d) := by ring
  have E2 : h * (j + 1 + d + j) = 2 * (h * j) + h + h * d := by ring
  have E3 : h * (j + j + 1 + d) = 2 * (h * j) + h + h * d := by ring
  unfold rnd cpl
  rw [hcw]
  cases dir <;> cases b <;>
    simp only [endPt, fpos, cen, Bool.false_eq_true, if_false, if_true, Fin.val_zero, Fin.val_last, Fin.val_mk] <;>
    constructor
  -- (false, start): X = g − i, Y = i
  · exact rc_near hh (A := d) (B := h - r + s) (by omega) (by omega) (Or.inr (by omega)) (by omega)
  · exact rc_near hh (A := j) (B := r + s) (by omega) (by omega) (Or.inl rfl) (by omega)
  -- (false, end): X = 2g − i, Y = g + i
  · exact rc_near hh (A := j + 1 + 2 * d) (B := h - r + s) (by omega) (by omega)
      (Or.inr (by omega)) (by omega)
  · exact rc_near hh (A := j + 1 + d + j) (B := r + s) (by omega) (by omega) (Or.inl (by omega))
      (by omega)
  -- (true, start): X = i + 1 + g, Y = i
  · exact rc_near hh (A := j + j + 1 + d) (B := r + 1 + s) (by omega) (by omega)
      (Or.inl (by omega)) (by omega)
  · exact rc_near hh (A := j) (B := r + s) (by omega) (by omega) (Or.inl rfl) (by omega)
  -- (true, end): X = i + 1, Y = i + g
  · exact rc_near hh (A := j) (B := r + 1 + s) (by omega) (by omega) (Or.inl rfl) (by omega)
  · exact rc_near hh (A := j + j + 1 + d) (B := r + s) (by omega) (by omega) (Or.inl (by omega))
      (by omega)

end OwnAbc.Step9.Rer
