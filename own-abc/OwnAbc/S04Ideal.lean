import OwnAbc.S04RelMap
import OwnAbc.S04WittHom
import OwnAbc.S04Weight
import OwnAbc.S04HomogOne

/-!
# Step 4: the substitution on the relation part of the null space

Status: **ours** (Mathlib + release *definitions*). §4.3 of `step4-math.md`. An element of the original relation
submodule is `C(r)` with `C` a polynomial in the relation digits. Under `Φ`, each relation digit becomes a sum of
terms `Y · σ₁(G)` where `G` is a monomial in the homogenized relation digits (of the same relation weight) and `Y`
is a polynomial in the digits of `t^(−D)` (of weight `(n − 1)` times the relation weight). Products of such sums are
again such sums, which is all we need: the generating set is closed under multiplication.
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial WittVector Finset OwnAbc.WittTaylor OwnAbc.WittWeight OwnAbc.Encoding
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [hp : Fact p.Prime]

section Gen
variable (K : Type) [Field K] {σ κ : Type} (n : ℕ)
  (rt : κ → WittVector p (idealMvPowerSeries K (fun _ : σ => n)))
  (sg : idealMvPowerSeries K (fun _ : σ => n) →ₐ[K] idealMvPowerSeries K (fun _ : σ => n))
  (wE wE1 : elimInr (fun _ : σ => n) → ℝ) (a : ℝ)

/-- The relation weight of a monomial in the relation digits (digit `j` weighs `p^(j+1)/p^n`). -/
abbrev relWt (M : elimInr (fun _ : κ => n) →₀ ℕ) : ℝ := wt (wW p (fun _ : κ => n) (fun _ => 1)) M

/-- Monomials in the digits of `rt`, of relation weight `w`. -/
def RM (w : ℝ) : Set (idealMvPowerSeries K (fun _ : σ => n)) :=
  {G | ∃ (M : elimInr (fun _ : κ => n) →₀ ℕ) (c : K), relWt (p := p) n M = w ∧
    G = ev K (fun _ : κ => n) rt (monomial M c)}

/-- The generators `Y · sg(G)`. -/
def genSet (w : ℝ) : Set (idealMvPowerSeries K (fun _ : σ => n)) :=
  {F | ∃ Y G, Y ∈ polyF wE (a * w) ∧ Y ∈ polyF wE1 (a * w) ∧ G ∈ RM (p := p) K n rt w ∧ F = Y * sg G}

/-- The span of the generators. -/
def Gd (w : ℝ) : Submodule K (idealMvPowerSeries K (fun _ : σ => n)) :=
  Submodule.span K (genSet (p := p) K n rt sg wE wE1 a w)

theorem RM_mul {w w' : ℝ} {G G' : idealMvPowerSeries K (fun _ : σ => n)} (hG : G ∈ RM (p := p) K n rt w)
    (hG' : G' ∈ RM (p := p) K n rt w') : G * G' ∈ RM (p := p) K n rt (w + w') := by
  obtain ⟨M, c, hM, rfl⟩ := hG
  obtain ⟨M', c', hM', rfl⟩ := hG'
  exact ⟨M + M', c * c', by rw [relWt, wt_add, ← hM, ← hM'], by rw [← map_mul, monomial_mul]⟩

theorem RM_one : (1 : idealMvPowerSeries K (fun _ : σ => n)) ∈ RM (p := p) K n rt 0 :=
  ⟨0, 1, wt_zero _, by rw [← C_apply, map_one, map_one]⟩

theorem RM_digit (i : κ) {j : ℕ} (hj : j < n) :
    (rt i).coeff j ∈ RM (p := p) K n rt ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  refine ⟨Finsupp.single (⟨(i, j), hj⟩ : elimInr (fun _ : κ => n)) 1, 1, ?_, ?_⟩
  · rw [relWt]; erw [wt_single]; simp only [wW, natDegreeBound]; push_cast; ring
  · rw [ev_def, aeval_monomial, map_one, one_mul]
    erw [Finsupp.prod_single_index (by simp)]; rw [pow_one]

theorem RM_prod {α : Type*} (s : Finset α) (f : α → idealMvPowerSeries K (fun _ : σ => n)) (w : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ RM (p := p) K n rt (w i)) :
    ∏ i ∈ s, f i ∈ RM (p := p) K n rt (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RM_one K n rt
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact RM_mul K n rt (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem RM_pow {w : ℝ} {G : idealMvPowerSeries K (fun _ : σ => n)} (hG : G ∈ RM (p := p) K n rt w) (e : ℕ) :
    G ^ e ∈ RM (p := p) K n rt (e * w) := by
  have := RM_prod K n rt (range e) (fun _ => G) (fun _ => w) (fun _ _ => hG)
  simpa using this

theorem Gd_mul {w w' : ℝ} {x y : idealMvPowerSeries K (fun _ : σ => n)}
    (hx : x ∈ Gd (p := p) K n rt sg wE wE1 a w) (hy : y ∈ Gd (p := p) K n rt sg wE wE1 a w') :
    x * y ∈ Gd (p := p) K n rt sg wE wE1 a (w + w') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Gd, Gd, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨F, ⟨Y, G, hY, hY1, hG, rfl⟩, F', ⟨Y', G', hY', hY1', hG', rfl⟩, rfl⟩
  refine ⟨Y * Y', G * G', ?_, ?_, RM_mul K n rt hG hG', by rw [map_mul]; ring⟩
  · rw [mul_add]; exact (polyFil _ K wE).mul_mem hY hY'
  · rw [mul_add]; exact (polyFil _ K wE1).mul_mem hY1 hY1'

theorem Gd_one : (1 : idealMvPowerSeries K (fun _ : σ => n)) ∈ Gd (p := p) K n rt sg wE wE1 a 0 :=
  Submodule.subset_span ⟨1, 1, by rw [mul_zero]; exact (polyFil _ K wE).one_mem,
    by rw [mul_zero]; exact (polyFil _ K wE1).one_mem, RM_one K n rt,
    by rw [map_one, one_mul]⟩

theorem Gd_prod {α : Type*} (s : Finset α) (f : α → idealMvPowerSeries K (fun _ : σ => n)) (w : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ Gd (p := p) K n rt sg wE wE1 a (w i)) :
    ∏ i ∈ s, f i ∈ Gd (p := p) K n rt sg wE wE1 a (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gd_one K n rt sg wE wE1 a
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact Gd_mul K n rt sg wE wE1 a (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Gd_pow {w : ℝ} {x : idealMvPowerSeries K (fun _ : σ => n)} (hx : x ∈ Gd (p := p) K n rt sg wE wE1 a w)
    (e : ℕ) : x ^ e ∈ Gd (p := p) K n rt sg wE wE1 a (e * w) := by
  have := Gd_prod K n rt sg wE wE1 a (range e) (fun _ => x) (fun _ => w) (fun _ _ => hx)
  simpa using this

theorem weight_wA_eq (d : Fin 2 × ℕ →₀ ℕ) :
    ((Finsupp.weight (wA (p := p)) d : ℕ) : ℝ) = ∑ v ∈ d.support with v.1 = 0, (d v : ℝ) * (p : ℝ) ^ v.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum, sum_filter]
  push_cast
  refine sum_congr rfl fun v _ => ?_
  simp only [wA, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem weight_wB_eq (d : Fin 2 × ℕ →₀ ℕ) :
    ((Finsupp.weight (wB (p := p)) d : ℕ) : ℝ) = ∑ v ∈ d.support with ¬ v.1 = 0, (d v : ℝ) * (p : ℝ) ^ v.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum, sum_filter]
  push_cast
  refine sum_congr rfl fun v _ => ?_
  simp only [wB, smul_eq_mul]
  rcases v with ⟨b, i⟩
  fin_cases b <;> simp

/-- **A Witt product digit with the substituted relation is a sum of generators.** -/
theorem Gd_mulDigit (A : WittVector p (idealMvPowerSeries K (fun _ : σ => n)))
    (hA : DigitsIn p (polyFil _ K wE) (a * ((p : ℝ) / (p : ℝ) ^ n)) A)
    (hA1 : DigitsIn p (polyFil _ K wE1) (a * ((p : ℝ) / (p : ℝ) ^ n)) A) (i : κ) {j : ℕ} (hj : j < n) :
    (A * WittVector.map (sg : _ →+* _) (rt i)).coeff j ∈
      Gd (p := p) K n rt sg wE wE1 a ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  rw [mul_coeff, peval, aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← prod_filter_mul_prod_filter_not d.support (fun v => v.1 = 0)]
  have hvar : ∀ v ∈ d.support, v.2 < n := fun v hv => by
    have := wittMul_vars p j ((mem_vars_iff_mem_support v).2 ⟨d, hd, hv⟩)
    rw [mem_product, mem_range] at this
    omega
  refine Submodule.subset_span ⟨algebraMap ℤ _ ((wittMul p j).coeff d) *
      ∏ v ∈ d.support with v.1 = 0, A.coeff v.2 ^ d v,
    ∏ v ∈ d.support with ¬ v.1 = 0, (rt i).coeff v.2 ^ d v, ?_, ?_, ?_, ?_⟩
  · have h0 : algebraMap ℤ (idealMvPowerSeries K (fun _ : σ => n)) ((wittMul p j).coeff d) ∈ polyF wE 0 := by
      rw [eq_intCast, ← map_intCast (C : K →+* idealMvPowerSeries K (fun _ : σ => n))]
      exact C_mem_polyF _ _
    have h1 := (polyFil _ K wE).prod_mem (d.support.filter fun v => v.1 = 0) (fun v => A.coeff v.2 ^ d v) (fun v => (d v : ℝ) * (a * ((p : ℝ) / (p : ℝ) ^ n) * (p : ℝ) ^ v.2))
      (fun v _ => (polyFil _ K wE).pow_mem (hA v.2) (d v))
    have h2 := (polyFil _ K wE).mul_mem h0 h1
    refine (polyFil _ K wE).mono (le_of_eq ?_) h2
    rw [zero_add]
    have hw := weight_wA_eq (p := p) d
    rw [wittMul_homA j hd] at hw
    rw [show ∑ v ∈ d.support with v.1 = 0, (d v : ℝ) * (a * ((p : ℝ) / (p : ℝ) ^ n) * (p : ℝ) ^ v.2) =
        a * ((p : ℝ) / (p : ℝ) ^ n) * ∑ v ∈ d.support with v.1 = 0, (d v : ℝ) * (p : ℝ) ^ v.2 by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, ← hw]
    push_cast; rw [pow_succ]; ring
  · have h0 : algebraMap ℤ (idealMvPowerSeries K (fun _ : σ => n)) ((wittMul p j).coeff d) ∈ polyF wE1 0 := by
      rw [eq_intCast, ← map_intCast (C : K →+* idealMvPowerSeries K (fun _ : σ => n))]
      exact C_mem_polyF _ _
    have h1 := (polyFil _ K wE1).prod_mem (d.support.filter fun v => v.1 = 0) (fun v => A.coeff v.2 ^ d v) (fun v => (d v : ℝ) * (a * ((p : ℝ) / (p : ℝ) ^ n) * (p : ℝ) ^ v.2))
      (fun v _ => (polyFil _ K wE1).pow_mem (hA1 v.2) (d v))
    have h2 := (polyFil _ K wE1).mul_mem h0 h1
    refine (polyFil _ K wE1).mono (le_of_eq ?_) h2
    rw [zero_add]
    have hw := weight_wA_eq (p := p) d
    rw [wittMul_homA j hd] at hw
    rw [show ∑ v ∈ d.support with v.1 = 0, (d v : ℝ) * (a * ((p : ℝ) / (p : ℝ) ^ n) * (p : ℝ) ^ v.2) =
        a * ((p : ℝ) / (p : ℝ) ^ n) * ∑ v ∈ d.support with v.1 = 0, (d v : ℝ) * (p : ℝ) ^ v.2 by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, ← hw]
    push_cast; rw [pow_succ]; ring
  · have := RM_prod K n rt (d.support.filter fun v => ¬ v.1 = 0) (fun v => (rt i).coeff v.2 ^ d v)
      (fun v => (d v : ℝ) * ((p : ℝ) ^ (v.2 + 1) / (p : ℝ) ^ n))
      (fun v hv => RM_pow K n rt (RM_digit K n rt i (hvar v (mem_filter.1 hv).1)) (d v))
    convert this using 1
    have hw := weight_wB_eq (p := p) d
    rw [wittMul_hom j hd] at hw
    rw [show ∑ v ∈ d.support with ¬ v.1 = 0, (d v : ℝ) * ((p : ℝ) ^ (v.2 + 1) / (p : ℝ) ^ n) =
        ((p : ℝ) / (p : ℝ) ^ n) * ∑ v ∈ d.support with ¬ v.1 = 0, (d v : ℝ) * (p : ℝ) ^ v.2 by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by rw [pow_succ]; ring, ← hw]
    push_cast; rw [pow_succ]; ring
  · rw [map_prod, mul_assoc]
    congr 2
    · refine prod_congr rfl fun v hv => ?_
      rcases v with ⟨b, k⟩
      have hb : b = 0 := (mem_filter.1 hv).2
      subst hb; rfl
    · refine prod_congr rfl fun v hv => ?_
      rcases v with ⟨b, k⟩
      have hb : b = 1 := by
        have := (mem_filter.1 hv).2; fin_cases b <;> simp_all
      subst hb
      rw [map_pow]; rfl

end Gen

end OwnAbc.Step4
