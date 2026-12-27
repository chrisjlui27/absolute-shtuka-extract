import OwnAbc.S04Homogenize
import OwnAbc.S04Height

/-!
# Step 4: the extended system

Status: **ours** (Mathlib + release *definitions*). §6 of `step4-math.md`.

The extended variables are `x̃_l` (`l ∈ ι`), one variable `t`, and four gadget variables `X₀, X₁, X₂, X₃` for each
stage factor `(j, f)`, `j < s`. The relations are
* `ρ̃_i`, the weighted homogenization of `ρ_i` at weight `D`;
* `ũ_{jf} − X₀ X₁`;
* `X₂ t + X₃ X₀ − 1`.
At the integer point `y` with exponents `e` (below) all of them vanish at `y/q^e`.
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial Finset
open Arithmetic (intLogHeight)

section
variable (ι κ φ : Type) (s : ℕ)

/-- The extended variables. -/
abbrev Ext : Type := ι ⊕ Unit ⊕ (Fin s × φ × Fin 4)

/-- The extended relation indices. -/
abbrev ExtR : Type := κ ⊕ (Fin s × φ × Fin 2)

variable {ι φ}

/-- The homogenizing variable `t`. -/
def tvE : Ext ι φ s := Sum.inr (Sum.inl ())

/-- The gadget variable `X_i` of the stage factor `(j, f)` (and `t` for `j ≥ s`, never used). -/
def gad (i : Fin 4) (j : ℕ) (f : φ) : Ext ι φ s :=
  if h : j < s then Sum.inr (Sum.inr (⟨j, h⟩, f, i)) else tvE s

theorem gad_of_lt (i : Fin 4) (j : Fin s) (f : φ) : gad (ι := ι) s i j f = Sum.inr (Sum.inr (j, f, i)) := by
  rw [gad, dite_eq_left_of_eq_true (eq_true j.2)]

theorem inl_ne_tvE (l : ι) : (Sum.inl l : Ext ι φ s) ≠ tvE s := by simp [tvE]

variable {κ}

/-- **The extended relations.** -/
def rhoE (d : ι → ℕ) (D : ℕ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    ExtR κ φ s → MvPolynomial (Ext ι φ s) ℤ
  | Sum.inl i => homogenize Sum.inl (tvE s) d D (ρ i)
  | Sum.inr (j, f, ⟨0, _⟩) => homogenize Sum.inl (tvE s) d D (u j f) - X (gad s 0 j f) * X (gad s 1 j f)
  | Sum.inr (j, f, ⟨_ + 1, _⟩) => X (gad s 2 j f) * X (tvE s) + X (gad s 3 j f) * X (gad s 0 j f) - 1

/-- `μ = ⌊log_q w⌋`. -/
def muE (q : ℕ) (w : ℤ) : ℕ := Nat.log q w.toNat

/-- **The integer point.** -/
def yE (q L : ℕ) (z : ι → ℤ) (w : ℕ → φ → ℤ) : Ext ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (j, f, ⟨0, _⟩)) => w j f
  | Sum.inr (Sum.inr (j, f, ⟨1, _⟩)) => (q : ℤ) ^ muE q (w j f)
  | Sum.inr (Sum.inr (j, f, ⟨2, _⟩)) => (q : ℤ) ^ (L + muE q (w j f) + 1) % w j f
  | Sum.inr (Sum.inr (j, f, ⟨_ + 3, _⟩)) => (q : ℤ) ^ (L + muE q (w j f) + 1) / w j f

/-- **The exponents.** -/
def eE (q L : ℕ) (d : ι → ℕ) (D : ℕ) (w : ℕ → φ → ℤ) : Ext ι φ s → ℕ
  | Sum.inl l => L * d l
  | Sum.inr (Sum.inl _) => L
  | Sum.inr (Sum.inr (j, f, ⟨0, _⟩)) => muE q (w j f)
  | Sum.inr (Sum.inr (_, _, ⟨1, _⟩)) => L * D
  | Sum.inr (Sum.inr (j, f, ⟨2, _⟩)) => muE q (w j f) + 1
  | Sum.inr (Sum.inr (_, _, ⟨_ + 3, _⟩)) => L + 1

end

section Vanish
variable {ι κ φ : Type} (s : ℕ)

/-- The homogenized polynomial at the rescaled point. -/
theorem aeval_hom_point (d : ι → ℕ) (D : ℕ) (P : MvPolynomial ι ℤ)
    (hD : ∀ a ∈ P.support, Finsupp.weight d a ≤ D) (q L : ℕ) (hq : (q : ℚ) ≠ 0) (z : ι → ℤ)
    (Y : Ext ι φ s → ℚ) (hY : ∀ l, Y (Sum.inl l) = z l / (q : ℚ) ^ (L * d l)) (ht : Y (tvE s) = 1 / (q : ℚ) ^ L) :
    aeval Y (homogenize Sum.inl (tvE s) d D P) = ((eval z P : ℤ) : ℚ) / (q : ℚ) ^ (L * D) := by
  have hqL : (q : ℚ) ^ L ≠ 0 := pow_ne_zero _ hq
  set u : ℚˣ := Units.mk0 (1 / (q : ℚ) ^ L) (by simpa using hqL) with hu
  have h := aeval_scale_unit Sum.inl (tvE s) d D P hD Y u (by rw [ht, hu, Units.val_mk0])
  have hinv : ((u⁻¹ : ℚˣ) : ℚ) = (q : ℚ) ^ L := by rw [hu, Units.val_inv_eq_inv_val, Units.val_mk0]; simp
  rw [hinv] at h
  have hz : (fun l => Y (Sum.inl l) * ((q : ℚ) ^ L) ^ d l) = fun l => ((z l : ℤ) : ℚ) := by
    funext l; rw [hY, ← pow_mul]; field_simp
  rw [hz] at h
  have he : aeval (fun l => ((z l : ℤ) : ℚ)) P = ((eval z P : ℤ) : ℚ) := by
    rw [aeval_def, algebraMap_int_eq]
    show _ = Int.castRingHom ℚ (eval₂ (RingHom.id ℤ) z P)
    rw [eval₂_comp_left]; rfl
  rw [he] at h
  rw [h, ← pow_mul, mul_comm L D]
  field_simp

/-- **The extended relations vanish at `y/q^e`.** -/
theorem rhoE_vanish (d : ι → ℕ) (D : ℕ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (hDρ : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight d a ≤ D)
    (hDu : ∀ j f, ∀ a ∈ (u j f).support, Finsupp.weight d a ≤ D)
    (q L : ℕ) (hq : 0 < q) (z : ι → ℤ) (hρ : ∀ i, eval z (ρ i) = 0) (w : ℕ → φ → ℤ)
    (hw : ∀ j < s, ∀ f, eval z (u j f) = w j f) (hw0 : ∀ j < s, ∀ f, 0 < w j f) (i : ExtR κ φ s) :
    aeval (fun v => (yE s q L z w v : ℚ) / (q : ℚ) ^ eE s q L d D w v) (rhoE s d D ρ u i) = 0 := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpt := aeval_hom_point (φ := φ) s d D
  rcases i with i | ⟨j, f, ⟨_ | m, hm⟩⟩
  · rw [rhoE, hpt (ρ i) (hDρ i) q L hq' z _ (fun l => rfl) (by simp [yE, eE, tvE]), hρ i]; simp
  · rw [rhoE, map_sub, map_mul, aeval_X, aeval_X, hpt (u j f) (hDu j f) q L hq' z _ (fun l => rfl)
      (by simp [yE, eE, tvE]), hw j j.2 f, gad_of_lt, gad_of_lt]
    simp only [yE, eE]
    push_cast
    rw [mul_comm L D, pow_mul]
    field_simp
    ring
  · rw [rhoE, map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, gad_of_lt, gad_of_lt,
      gad_of_lt]
    simp only [yE, eE, tvE, Int.cast_one]
    have hw0' : w j f ≠ 0 := (hw0 j j.2 f).ne'
    have hdiv := Int.emod_add_mul_ediv ((q : ℤ) ^ (L + muE q (w j f) + 1)) (w j f)
    have hdivQ : (((q : ℤ) ^ (L + muE q (w j f) + 1) % w j f : ℤ) : ℚ) +
        (w j f : ℚ) * (((q : ℤ) ^ (L + muE q (w j f) + 1) / w j f : ℤ) : ℚ) = (q : ℚ) ^ (L + muE q (w j f) + 1) := by
      exact_mod_cast hdiv
    have e1 : (q : ℚ) ^ (muE q (w j f) + 1) * (q : ℚ) ^ L = (q : ℚ) ^ (L + muE q (w j f) + 1) := by ring
    have e2 : (q : ℚ) ^ (L + 1) * (q : ℚ) ^ muE q (w j f) = (q : ℚ) ^ (L + muE q (w j f) + 1) := by ring
    generalize (((q : ℤ) ^ (L + muE q (w j f) + 1) % w j f : ℤ) : ℚ) = A at hdivQ ⊢
    generalize (((q : ℤ) ^ (L + muE q (w j f) + 1) / w j f : ℤ) : ℚ) = B at hdivQ ⊢
    rw [div_mul_div_comm, div_mul_div_comm, e1, e2, mul_one, ← add_div, mul_comm B, hdivQ,
      div_self (pow_ne_zero _ hq'), sub_self]

end Vanish

section Degree
variable {ι κ φ : Type} (s : ℕ)

theorem weight_le_degree (d : ι → ℕ) {C0 : ℕ} (hd : ∀ l, d l ≤ C0) (a : ι →₀ ℕ) :
    Finsupp.weight d a ≤ C0 * (a.sum fun _ e => e) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by rw [smul_eq_mul, mul_comm C0]; exact Nat.mul_le_mul_left _ (hd l)

theorem totalDegree_homogenize (d : ι → ℕ) (D : ℕ) (P : MvPolynomial ι ℤ) {k : ℕ} (hP : P.totalDegree ≤ k) :
    (homogenize Sum.inl (tvE (φ := φ) s) d D P).totalDegree ≤ k + D := by
  rw [homogenize]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans ?_)
  have h1 := (le_totalDegree ha).trans hP
  have h2 : ((Finsupp.mapDomain Sum.inl a + Finsupp.single (tvE (φ := φ) s) (D - Finsupp.weight d a)).sum
      fun _ => id) = (a.sum fun _ e => e) + (D - Finsupp.weight d a) := by
    have := Finsupp.degree_mapDomain (Sum.inl : ι → Ext ι φ s) a
    rw [Finsupp.degree_apply, Finsupp.degree_apply] at this
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    simp only [Finsupp.sum, id]
    rw [this]
  rw [h2]; omega

/-- The coefficients of `homogenize` are coefficients of the original polynomial (or zero). -/
theorem coeff_homogenize (d : ι → ℕ) (D : ℕ) (P : MvPolynomial ι ℤ) (b : Ext ι φ s →₀ ℕ) :
    (homogenize Sum.inl (tvE s) d D P).coeff b = 0 ∨ ∃ a, (homogenize Sum.inl (tvE s) d D P).coeff b = P.coeff a := by
  classical
  rw [homogenize, coeff_sum]
  simp only [coeff_monomial]
  set img : (ι →₀ ℕ) → (Ext ι φ s →₀ ℕ) := fun a =>
    Finsupp.mapDomain Sum.inl a + Finsupp.single (tvE s) (D - Finsupp.weight d a) with himg
  have hinj : ∀ a a', img a = img a' → a = a' := by
    intro a a' h
    ext l
    have := congrArg (fun F => F (Sum.inl l)) h
    simp only [img, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.single_eq_of_ne (inl_ne_tvE s l), add_zero] at this
    exact this
  rcases Classical.em (∃ a ∈ P.support, img a = b) with ⟨a₀, ha₀, hb⟩ | hn
  · right; refine ⟨a₀, ?_⟩
    rw [Finset.sum_eq_single a₀ (fun a _ hne => if_neg fun h => hne (hinj _ _ (h.trans hb.symm)))
      (fun h => absurd ha₀ h), if_pos hb]
  · left
    exact Finset.sum_eq_zero fun a ha => if_neg fun h => hn ⟨a, ha, h⟩

theorem ih_coeff_homogenize (d : ι → ℕ) (D : ℕ) (P : MvPolynomial ι ℤ) {H0 : ℝ} (hH0 : 0 ≤ H0)
    (hP : ∀ a, intLogHeight (P.coeff a) ≤ H0) (b : Ext ι φ s →₀ ℕ) :
    intLogHeight ((homogenize Sum.inl (tvE s) d D P).coeff b) ≤ H0 := by
  rcases coeff_homogenize s d D P b with h | ⟨a, h⟩
  · rw [h]; simpa [ih_eq] using hH0
  · rw [h]; exact hP a

theorem abs_coeff_X_mul_X_le (v v' : Ext ι φ s) (b : Ext ι φ s →₀ ℕ) : |(X v * X v' : MvPolynomial _ ℤ).coeff b| ≤ 1 := by
  classical
  rw [X, X, monomial_mul_monomial, coeff_monomial]
  split_ifs <;> simp

/-- **Degree and coefficient bounds of the extended relations.** -/
theorem rhoE_charZero (d : ι → ℕ) (D : ℕ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) {k : ℕ}
    (hkD : 2 ≤ k + D) (hρk : ∀ i, (ρ i).totalDegree ≤ k) (huk : ∀ j < s, ∀ f, (u j f).totalDegree ≤ k)
    {H0 : ℝ} (hH0 : 0 ≤ H0) (hρH : ∀ i a, intLogHeight ((ρ i).coeff a) ≤ H0)
    (huH : ∀ j < s, ∀ f a, intLogHeight ((u j f).coeff a) ≤ H0) (i : ExtR κ φ s) :
    (rhoE s d D ρ u i).totalDegree ≤ k + D ∧ ∀ b, intLogHeight ((rhoE s d D ρ u i).coeff b) ≤ H0 + 2 := by
  rcases i with i | ⟨j, f, ⟨_ | m, hm⟩⟩
  · exact ⟨totalDegree_homogenize s d D _ (hρk i),
      fun b => (ih_coeff_homogenize s d D _ hH0 (hρH i) b).trans (by linarith)⟩
  · refine ⟨?_, fun b => ?_⟩
    · rw [rhoE]
      refine (totalDegree_sub _ _).trans (max_le (totalDegree_homogenize s d D _ (huk j j.2 f)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]; omega
    · rw [rhoE, coeff_sub, sub_eq_add_neg]
      refine (ih_add_small _ _ (by rw [abs_neg]; exact abs_coeff_X_mul_X_le s _ _ b)).trans ?_
      have h2 : Real.log 2 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have := ih_coeff_homogenize s d D _ hH0 (huH j j.2 f) b
      linarith
  · refine ⟨?_, fun b => ?_⟩
    · rw [rhoE]
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
      · refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_X, totalDegree_X]; omega
      · refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_X, totalDegree_X]; omega
      · rw [totalDegree_one]; omega
    · rw [rhoE, coeff_sub, MvPolynomial.coeff_add]
      refine (ih_le_two ?_).trans (by linarith)
      have h1 := abs_coeff_X_mul_X_le s (gad s 2 j f) (tvE s) b
      have h2 := abs_coeff_X_mul_X_le s (gad s 3 j f) (gad s 0 j f) b
      have h3 : |(1 : MvPolynomial (Ext ι φ s) ℤ).coeff b| ≤ 1 := by
        classical
        rw [coeff_one]; split_ifs <;> simp
      set c1 := (X (gad s 2 j f) * X (tvE s) : MvPolynomial (Ext ι φ s) ℤ).coeff b
      set c2 := (X (gad s 3 j f) * X (gad s 0 j f) : MvPolynomial (Ext ι φ s) ℤ).coeff b
      set c3 := (1 : MvPolynomial (Ext ι φ s) ℤ).coeff b
      have h4 := abs_sub (c1 + c2) c3
      have h5 := abs_add_le c1 c2
      linarith

end Degree

end OwnAbc.Step4
