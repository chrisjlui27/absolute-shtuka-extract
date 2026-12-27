import OwnAbc.S03Box

/-!
# Step 3, E1: division by a weighted box, with a weight bound

Status: **ours** (Mathlib + the release's *statement* `MvPolynomialPolynomialCondition_4`). `step3-math.md`, §8.

Same setting as `S03Box`, but the coefficient ring `B` carries a weight filtration `W_m` (for E1:
`B = (K[σ])[t]` and `W_m` = polynomials in `t` whose coefficients have `w`-weight `≤ m`), and a polynomial has
*total weight* `≤ y` when each term `c x^δ` has `c ∈ W_{y − u(δ)}`. If every `G_v` has total weight `≤ g` and `F` has
total weight `≤ y`, then `F` has a reduced remainder of total weight `≤ y`.

Proof: the spanning induction of `S03Box`, keeping the bound. A term `c x^γ` with `γ` not reduced is
`c · G^e x^β − c · (G^e x^β − x^γ)`; the first part lies in the ideal, the second has total weight `≤ y` (the product
`G^e x^β` has total weight `≤ u(γ)`) and only terms of smaller `u`-weight.
-/

noncomputable section

namespace OwnAbc.Box
open MvPolynomial Finsupp

section Bound
variable {φ B : Type} [CommRing B] (W : ℕ → AddSubgroup B) (u : φ → ℕ)

/-- Total weight `≤ y`: each term `c x^δ` has `u(δ) ≤ y` and `c ∈ W_{y − u(δ)}`. -/
def Bnd (y : ℕ) (P : MvPolynomial φ B) : Prop := ∀ δ ∈ P.support, weight u δ ≤ y ∧ P.coeff δ ∈ W (y - weight u δ)

variable {W u}

theorem bnd_zero (y : ℕ) : Bnd W u y (0 : MvPolynomial φ B) := fun δ hδ => by simp at hδ

theorem bnd_add {y : ℕ} {P Q : MvPolynomial φ B} (hP : Bnd W u y P) (hQ : Bnd W u y Q) : Bnd W u y (P + Q) := by
  classical
  intro δ hδ
  have hle : weight u δ ≤ y := by
    rcases Finset.mem_union.1 (MvPolynomial.support_add hδ) with h | h
    · exact (hP δ h).1
    · exact (hQ δ h).1
  refine ⟨hle, ?_⟩
  rw [MvPolynomial.coeff_add]
  have h1 : P.coeff δ ∈ W (y - weight u δ) := by
    by_cases h : δ ∈ P.support
    · exact (hP δ h).2
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  have h2 : Q.coeff δ ∈ W (y - weight u δ) := by
    by_cases h : δ ∈ Q.support
    · exact (hQ δ h).2
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  exact add_mem h1 h2

theorem bnd_neg {y : ℕ} {P : MvPolynomial φ B} (hP : Bnd W u y P) : Bnd W u y (-P) := by
  intro δ hδ
  rw [support_neg] at hδ
  rw [MvPolynomial.coeff_neg]
  exact ⟨(hP δ hδ).1, neg_mem (hP δ hδ).2⟩

theorem bnd_sub {y : ℕ} {P Q : MvPolynomial φ B} (hP : Bnd W u y P) (hQ : Bnd W u y Q) : Bnd W u y (P - Q) := by
  rw [sub_eq_add_neg]; exact bnd_add hP (bnd_neg hQ)

theorem bnd_sum {ι : Type} (s : Finset ι) {y : ℕ} (P : ι → MvPolynomial φ B) (h : ∀ i ∈ s, Bnd W u y (P i)) :
    Bnd W u y (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact bnd_zero y
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact bnd_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem bnd_monomial {y : ℕ} {δ : φ →₀ ℕ} {c : B} (hδ : weight u δ ≤ y) (hc : c ∈ W (y - weight u δ)) :
    Bnd W u y (monomial δ c) := by
  classical
  intro δ' hδ'
  rw [Finset.mem_singleton.1 (support_monomial_subset hδ'), coeff_monomial, if_pos rfl]
  exact ⟨hδ, hc⟩

variable (Wmono : ∀ {m n : ℕ}, m ≤ n → W m ≤ W n)
  (Wmul : ∀ {m n : ℕ} {x y : B}, x ∈ W m → y ∈ W n → x * y ∈ W (m + n)) (Wone : (1 : B) ∈ W 0)
include Wmono Wmul

theorem bnd_mul {m n : ℕ} {P Q : MvPolynomial φ B} (hP : Bnd W u m P) (hQ : Bnd W u n Q) :
    Bnd W u (m + n) (P * Q) := by
  classical
  intro δ hδ
  rw [MvPolynomial.mem_support_iff, coeff_mul] at hδ
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal δ, P.coeff x.1 * Q.coeff x.2 ≠ 0 →
      weight u δ ≤ m + n ∧ P.coeff x.1 * Q.coeff x.2 ∈ W (m + n - weight u δ) := by
    rintro ⟨x, z⟩ hxz hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxz
    have hx : x ∈ P.support := MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hne)
    have hz : z ∈ Q.support := MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hne)
    obtain ⟨hx1, hx2⟩ := hP x hx
    obtain ⟨hz1, hz2⟩ := hQ z hz
    have hw : weight u δ = weight u x + weight u z := by rw [← hxz, map_add]
    refine ⟨by omega, ?_⟩
    have := Wmul hx2 hz2
    refine Wmono (le_of_eq ?_) this
    omega
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hδ
  refine ⟨(hterm x hx hne).1, ?_⟩
  rw [coeff_mul]
  refine AddSubgroup.sum_mem _ fun z hz => ?_
  by_cases h : P.coeff z.1 * Q.coeff z.2 = 0
  · rw [h]; exact zero_mem _
  · exact (hterm z hz h).2

include Wone in
theorem bnd_one : Bnd W u 0 (1 : MvPolynomial φ B) := by
  rw [← C_1, ← monomial_zero']
  exact bnd_monomial (by simp) (by simpa using Wone)

include Wone in
theorem bnd_pow {m : ℕ} {P : MvPolynomial φ B} (hP : Bnd W u m P) (k : ℕ) : Bnd W u (k * m) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact bnd_one Wmono Wmul Wone
  | succ k ih => rw [pow_succ, add_mul, one_mul]; exact bnd_mul Wmono Wmul ih hP

include Wone in
theorem bnd_prod {ι : Type} (s : Finset ι) (P : ι → MvPolynomial φ B) (m : ι → ℕ) (h : ∀ i ∈ s, Bnd W u (m i) (P i)) :
    Bnd W u (∑ i ∈ s, m i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact bnd_one Wmono Wmul Wone
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bnd_mul Wmono Wmul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Bound

section Division
variable {φ B : Type} [Fintype φ] [CommRing B] (W : ℕ → AddSubgroup B) {u a : φ → ℕ} {g : ℕ}
  {G : φ → MvPolynomial φ B}
  (Wmono : ∀ {m n : ℕ}, m ≤ n → W m ≤ W n)
  (Wmul : ∀ {m n : ℕ} {x y : B}, x ∈ W m → y ∈ W n → x * y ∈ W (m + n)) (Wone : (1 : B) ∈ W 0)
include Wmono Wmul Wone

/-- What we want for one polynomial: a reduced remainder of total weight `≤ y`. -/
def Good (G : φ → MvPolynomial φ B) (a : φ → ℕ) (y : ℕ) (P : MvPolynomial φ B) : Prop :=
  ∃ R : MvPolynomial φ B, R ∈ restrictSupport B {β | Red a β} ∧ Bnd W u y R ∧ P - R ∈ Ideal.span (Set.range G)

omit Wmono Wmul Wone in
theorem good_of_support {y : ℕ} {P : MvPolynomial φ B} (h : ∀ δ ∈ P.support, Good W (u := u) G a y (monomial δ (P.coeff δ))) :
    Good W (u := u) G a y P := by
  classical
  choose R hR using h
  refine ⟨∑ δ ∈ P.support.attach, R δ.1 δ.2, Submodule.sum_mem _ fun δ _ => (hR δ.1 δ.2).1,
    bnd_sum _ _ fun δ _ => (hR δ.1 δ.2).2.1, ?_⟩
  rw [show P - ∑ δ ∈ P.support.attach, R δ.1 δ.2 = ∑ δ ∈ P.support.attach, (monomial δ.1 (P.coeff δ.1) - R δ.1 δ.2) by
    rw [Finset.sum_sub_distrib, Finset.sum_attach P.support (fun δ => monomial δ (P.coeff δ)), ← P.as_sum]]
  exact Ideal.sum_mem _ fun δ _ => (hR δ.1 δ.2).2.2

omit Wmono Wmul Wone in
theorem weight_top (hG : Arithmetic.WittCoordinateVanishing.SupportWeightCondition u a g G) (e β : φ →₀ ℕ) :
    weight u (top a e β) = (∑ v, e v * g) + weight u β := by
  rw [top, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_nsmul, weight_single, smul_eq_mul, smul_eq_mul, (hG.2 v).1]

theorem bnd_elt (hG : Arithmetic.WittCoordinateVanishing.SupportWeightCondition u a g G) (hGb : ∀ v, Bnd W u g (G v))
    (e β : φ →₀ ℕ) : Bnd W u (weight u (top a e β)) (elt G (e, β)) := by
  rw [weight_top hG]
  refine bnd_mul Wmono Wmul (bnd_prod Wmono Wmul Wone _ _ _ fun v _ => bnd_pow Wmono Wmul Wone (hGb v) (e v)) ?_
  exact bnd_monomial le_rfl (by rw [Nat.sub_self]; exact Wone)

/-- **Division with a weight bound**, one term at a time, by induction on the `u`-weight of the term. -/
theorem good_monomial (hG : Arithmetic.WittCoordinateVanishing.SupportWeightCondition u a g G) (hGb : ∀ v, Bnd W u g (G v)) :
    ∀ n (γ : φ →₀ ℕ), weight u γ = n → ∀ (y : ℕ) (c : B), weight u γ ≤ y → c ∈ W (y - weight u γ) →
      Good W (u := u) G a y (monomial γ c) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro γ hγ y c hy hc
    let e : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v / a v
    let β : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v % a v
    have hβ : Red a β := fun v => Nat.mod_lt _ (a_pos a hG v)
    have htop : top a e β = γ := Finsupp.ext fun w => by
      rw [top_apply]
      show γ w / a w * a w + γ w % a w = γ w
      rw [mul_comm]; exact Nat.div_add_mod _ _
    by_cases he : e = 0
    · -- `γ` is already reduced
      have hγβ : γ = β := by
        rw [← htop, he]; simp [top]
      refine ⟨monomial γ c, ?_, bnd_monomial hy hc, by rw [sub_self]; exact zero_mem _⟩
      rw [mem_restrictSupport_iff]
      intro δ hδ
      rw [Finset.mem_singleton.1 (support_monomial_subset hδ), hγβ]
      exact hβ
    · set H := elt G (e, β) - monomial γ 1 with hH
      have hT := top_elt a hG e β
      rw [htop] at hT
      have hEb := bnd_elt W Wmono Wmul Wone hG hGb e β
      rw [htop] at hEb
      have hHb : Bnd W u (weight u γ) H :=
        bnd_sub hEb (bnd_monomial le_rfl (by rw [Nat.sub_self]; exact Wone))
      -- `c • H` has total weight `≤ y`
      have hcH : Bnd W u y (-(monomial 0 c * H)) := by
        have := bnd_mul Wmono Wmul (bnd_monomial (u := u) (δ := 0) (by simp) (by simpa using hc)) hHb
        rw [show y - weight u γ + weight u γ = y by omega] at this
        exact bnd_neg this
      have hgood : Good W (u := u) G a y (-(monomial 0 c * H)) := by
        refine good_of_support W fun δ hδ => ?_
        have hδH : δ ∈ H.support := by
          rw [support_neg] at hδ
          obtain ⟨x, hx, z, hz, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hδ)
          rw [Finset.mem_singleton.1 (support_monomial_subset hx), zero_add]; exact hz
        have hlt : weight u δ < n := hγ ▸ hT δ hδH
        exact ih _ hlt δ rfl y _ (hcH δ hδ).1 (hcH δ hδ).2
      obtain ⟨R, hR1, hR2, hR3⟩ := hgood
      refine ⟨R, hR1, hR2, ?_⟩
      have hI : monomial 0 c * elt G (e, β) ∈ Ideal.span (Set.range G) := by
        refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ ?_)
        obtain ⟨v, hv⟩ : ∃ v, e v ≠ 0 := by
          by_contra h
          push Not at h
          exact he (Finsupp.ext h)
        rw [Gpow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
        refine Ideal.mul_mem_right _ _ ?_
        rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hv), pow_succ]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
      have e1 : monomial γ c - R = monomial 0 c * elt G (e, β) + (-(monomial 0 c * H) - R) := by
        rw [hH, mul_sub, monomial_mul, zero_add, mul_one]; ring
      rw [e1]
      exact add_mem hI hR3

theorem good_all (hG : Arithmetic.WittCoordinateVanishing.SupportWeightCondition u a g G) (hGb : ∀ v, Bnd W u g (G v))
    {y : ℕ} {F : MvPolynomial φ B} (hF : Bnd W u y F) : Good W (u := u) G a y F :=
  good_of_support W fun δ hδ =>
    good_monomial W Wmono Wmul Wone hG hGb _ δ rfl y _ (hF δ hδ).1 (hF δ hδ).2

end Division

section E1
variable {σ K : Type} [Field K] (w : σ → ℕ)

/-- The weight filtration of `(K[σ])[t]`: every coefficient has `w`-weight `≤ m`. -/
def Wt (m : ℕ) : AddSubgroup (Polynomial (MvPolynomial σ K)) where
  carrier := {c | ∀ i, ∀ s ∈ (c.coeff i).support, weight w s ≤ m}
  zero_mem' := fun i s hs => by simp at hs
  add_mem' := by
    classical
    intro c d hc hd i s hs
    rw [Polynomial.coeff_add] at hs
    rcases Finset.mem_union.1 (MvPolynomial.support_add hs) with h | h
    · exact hc i s h
    · exact hd i s h
  neg_mem' := by
    intro c hc i s hs
    rw [Polynomial.coeff_neg, support_neg] at hs
    exact hc i s hs

theorem Wt_mono {m n : ℕ} (h : m ≤ n) : Wt (K := K) w m ≤ Wt w n := fun _ hc i s hs => (hc i s hs).trans h

theorem Wt_mul {m n : ℕ} {x y : Polynomial (MvPolynomial σ K)} (hx : x ∈ Wt w m) (hy : y ∈ Wt w n) :
    x * y ∈ Wt w (m + n) := by
  classical
  intro i s hs
  rw [Polynomial.coeff_mul] at hs
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hs)
  obtain ⟨s1, h1, s2, h2, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hk)
  rw [map_add]
  exact add_le_add (hx _ s1 h1) (hy _ s2 h2)

theorem Wt_one : (1 : Polynomial (MvPolynomial σ K)) ∈ Wt w 0 := by
  intro i s hs
  rw [Polynomial.coeff_one] at hs
  split_ifs at hs
  · have : s = 0 := by simpa using hs
    rw [this]; simp
  · simp at hs

variable {φ : Type} (u : φ → ℕ)

theorem bnd_iff {y : ℕ} (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) :
    Bnd (Wt w) u y F ↔ Arithmetic.WittCoordinateVanishing.CoeffSupportCondition_3 w u F y := by
  constructor
  · intro h β i s hs
    have hβ : β ∈ F.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, Polynomial.coeff_zero] at hs
      simp at hs
    obtain ⟨h1, h2⟩ := h β hβ
    have := h2 i s hs
    omega
  · intro h δ hδ
    obtain ⟨i, hi⟩ : ∃ i, (F.coeff δ).coeff i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact (MvPolynomial.mem_support_iff.1 hδ) (Polynomial.ext fun i => by rw [hc i, Polynomial.coeff_zero])
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hi
    have h0 := h δ i s (MvPolynomial.mem_support_iff.2 hs)
    refine ⟨by omega, fun j s' hs' => ?_⟩
    have := h δ j s' hs'
    omega

end E1

/-- **Division by a weighted box, with a weight bound** (`MvPolynomialPolynomialCondition_4`). -/
theorem box_division_bound : Arithmetic.WittCoordinateVanishing.MvPolynomialPolynomialCondition_4 := by
  intro σ φ K _ _ w u a g y G F hG hGb hF
  classical
  obtain ⟨R, hR1, hR2, hR3⟩ := good_all (Wt w) (Wt_mono w) (Wt_mul w) (Wt_one w) hG
    (fun v => (bnd_iff w u (G v)).2 (hGb v)) ((bnd_iff w u F).2 hF)
  exact ⟨R, fun β hβ => (mem_restrictSupport_iff _).1 hR1 (Finset.mem_coe.2 hβ), hR3, (bnd_iff w u R).1 hR2⟩

end OwnAbc.Box
