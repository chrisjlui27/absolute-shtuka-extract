import P.AbcPolynomialMethod.DerivativeIdealElimination.ArithmeticCondition

/-!
# Step 3, E1: division by a weighted box

Status: **ours** (Mathlib + the release's *statement* `MvPolynomialSupportCondition`). `step3-math.md`, §8.

Setting: weights `u_v`, exponents `a_v` with `a_v u_v = g > 0`, and polynomials `G_v = X_v^{a_v} + (terms of weight < g)`
over any commutative ring `B`. Claim: every `F` has exactly one *reduced* remainder `R` (every exponent `β_v < a_v`)
with `F − R ∈ (G_v)_v`.

Proof. Consider the products `G^e x^β = (∏_v G_v^{e_v}) x^β` with `β` reduced. Each one is its *top monomial*
`x^{a e + β}` plus terms of smaller weight, and `(e, β) ↦ a e + β` is a bijection onto all exponents (division with
remainder, coordinate by coordinate). So:

* **spanning**: every monomial `x^γ` is `G^e x^β` (with `a e + β = γ`) minus terms of smaller weight; by induction on
  the weight, the products span all polynomials;
* **existence**: split a combination of products into `e = 0` (reduced monomials, the remainder) and `e ≠ 0` (in
  the ideal);
* **uniqueness**: the ideal lies in the span of the products with `e ≠ 0` (multiply the spanning set by `G_v`). If a
  reduced `R` were a nonzero combination of those, the product of largest top weight would contribute its top
  monomial `x^{a e + β}` to `R` with nothing to cancel it, and that monomial is not reduced since `e ≠ 0`.
-/

noncomputable section

namespace OwnAbc.Box
open MvPolynomial Finsupp

variable {φ B : Type} [Fintype φ] [CommRing B] (u a : φ → ℕ)

/-- `P` is `x^t` plus terms of smaller weight. -/
def Top (P : MvPolynomial φ B) (t : φ →₀ ℕ) : Prop :=
  ∀ δ ∈ (P - monomial t 1).support, weight u δ < weight u t

variable {u}

theorem le_of_top {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : Top u P t) : ∀ δ ∈ P.support, weight u δ ≤ weight u t := by
  classical
  intro δ hδ
  have hP : P = monomial t 1 + (P - monomial t 1) := by ring
  rw [hP] at hδ
  rcases Finset.mem_union.1 (MvPolynomial.support_add hδ) with h1 | h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset h1)]
  · exact (h δ h1).le

theorem top_mul {P Q : MvPolynomial φ B} {t s : φ →₀ ℕ} (hP : Top u P t) (hQ : Top u Q s) : Top u (P * Q) (t + s) := by
  classical
  intro δ hδ
  have e : P * Q - monomial (t + s) 1 = (P - monomial t 1) * Q + monomial t 1 * (Q - monomial s 1) := by
    rw [mul_sub, monomial_mul, one_mul]; ring
  rw [e] at hδ
  rw [map_add]
  rcases Finset.mem_union.1 (MvPolynomial.support_add hδ) with h1 | h1
  · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h1)
    have := hP x hx
    have := le_of_top hQ y hy
    rw [map_add]; omega
  · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h1)
    rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
    have := hQ y hy
    rw [map_add]; omega

theorem top_one : Top u (1 : MvPolynomial φ B) 0 := by
  intro δ hδ
  rw [← C_1, ← monomial_zero', sub_self] at hδ
  simp at hδ

theorem top_monomial (β : φ →₀ ℕ) : Top u (monomial β (1 : B)) β := by
  intro δ hδ
  simp at hδ

theorem top_pow {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : Top u P t) (k : ℕ) : Top u (P ^ k) (k • t) := by
  induction k with
  | zero => rw [pow_zero, zero_smul]; exact top_one
  | succ k ih => rw [pow_succ, succ_nsmul]; exact top_mul ih h

theorem top_prod {ι : Type} (s : Finset ι) (P : ι → MvPolynomial φ B) (t : ι → φ →₀ ℕ) (h : ∀ i ∈ s, Top u (P i) (t i)) :
    Top u (∏ i ∈ s, P i) (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact top_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact top_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The products `G^e = ∏_v G_v^{e_v}`. -/
def Gpow (G : φ → MvPolynomial φ B) (e : φ →₀ ℕ) : MvPolynomial φ B := ∏ v, G v ^ e v

/-- The top exponent `a e + β`. -/
def top (a : φ → ℕ) (e β : φ →₀ ℕ) : φ →₀ ℕ := (∑ v, e v • Finsupp.single v (a v)) + β

theorem top_apply (e β : φ →₀ ℕ) (w : φ) : top a e β w = e w * a w + β w := by
  classical
  simp only [top, Finsupp.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A reduced exponent: `β_v < a_v` for every `v`. -/
def Red (a : φ → ℕ) (β : φ →₀ ℕ) : Prop := ∀ v, β v < a v

theorem top_inj {e β e' β' : φ →₀ ℕ} (hβ : Red a β) (hβ' : Red a β') (h : top a e β = top a e' β') :
    e = e' ∧ β = β' := by
  have key : ∀ w, e w = e' w ∧ β w = β' w := by
    intro w
    have hw := congrArg (fun f => f w) h
    simp only [top_apply] at hw
    have ha : 0 < a w := lt_of_le_of_lt (Nat.zero_le _) (hβ w)
    have h1 : (a w * e w + β w) / a w = e w := by
      rw [Nat.mul_add_div ha, Nat.div_eq_of_lt (hβ w), add_zero]
    have h2 : (a w * e' w + β' w) / a w = e' w := by
      rw [Nat.mul_add_div ha, Nat.div_eq_of_lt (hβ' w), add_zero]
    have h3 : (a w * e w + β w) % a w = β w := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hβ w)]
    have h4 : (a w * e' w + β' w) % a w = β' w := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hβ' w)]
    rw [mul_comm (e w), mul_comm (e' w)] at hw
    rw [hw] at h1 h3
    exact ⟨h1.symm.trans h2, h3.symm.trans h4⟩
  exact ⟨Finsupp.ext fun w => (key w).1, Finsupp.ext fun w => (key w).2⟩

variable {g : ℕ} {G : φ → MvPolynomial φ B}

theorem top_G (hG : Arithmetic.WittCoordinateVanishing.SupportWeightCondition u a g G) (v : φ) :
    Top u (G v) (Finsupp.single v (a v)) := by
  intro δ hδ
  rw [← X_pow_eq_monomial] at hδ
  rw [weight_single, smul_eq_mul, (hG.2 v).1]
  exact (hG.2 v).2 δ hδ

/-- The product `G^e x^β` is its top monomial `x^{a e + β}` plus terms of smaller weight. -/
theorem top_elt (hG : Arithmetic.WittCoordinateVanishing.SupportWeightCondition u a g G) (e β : φ →₀ ℕ) :
    Top u (Gpow G e * monomial β 1) (top a e β) :=
  top_mul (top_prod _ _ _ fun v _ => top_pow (top_G a hG v) (e v)) (top_monomial β)

/-- The indexing set of the products: pairs `(e, β)` with `β` reduced. -/
def Fam (a : φ → ℕ) : Set ((φ →₀ ℕ) × (φ →₀ ℕ)) := {p | Red a p.2}

/-- The product attached to a pair. -/
def elt (G : φ → MvPolynomial φ B) (p : (φ →₀ ℕ) × (φ →₀ ℕ)) : MvPolynomial φ B := Gpow G p.1 * monomial p.2 1

theorem a_pos (hG : Arithmetic.WittCoordinateVanishing.SupportWeightCondition u a g G) (v : φ) : 0 < a v := by
  have h := (hG.2 v).1
  rcases Nat.eq_zero_or_pos (a v) with h0 | h0
  · rw [h0, zero_mul] at h; exact absurd h.symm hG.1.ne'
  · exact h0

theorem mem_span_of_support {S : Submodule B (MvPolynomial φ B)} {H : MvPolynomial φ B}
    (h : ∀ δ ∈ H.support, monomial δ (1 : B) ∈ S) : H ∈ S := by
  rw [H.as_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  rw [show monomial δ (H.coeff δ) = H.coeff δ • monomial δ (1 : B) by rw [smul_monomial, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ _ (h δ hδ)

/-- **Spanning**: the products `G^e x^β`, `β` reduced, span all polynomials. -/
theorem span_all (hG : Arithmetic.WittCoordinateVanishing.SupportWeightCondition u a g G) (P : MvPolynomial φ B) :
    P ∈ Submodule.span B (elt G '' Fam a) := by
  classical
  set S := Submodule.span B (elt G '' Fam a)
  suffices hmon : ∀ n, ∀ γ : φ →₀ ℕ, weight u γ = n → monomial γ (1 : B) ∈ S from
    mem_span_of_support fun δ _ => hmon _ δ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro γ hγ
    let e : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v / a v
    let β : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v % a v
    have hβ : Red a β := fun v => Nat.mod_lt _ (a_pos a hG v)
    have htop : top a e β = γ := Finsupp.ext fun w => by
      rw [top_apply]
      show γ w / a w * a w + γ w % a w = γ w
      rw [mul_comm]; exact Nat.div_add_mod _ _
    have hT := top_elt a hG e β
    rw [htop] at hT
    have hE : elt G (e, β) ∈ S := Submodule.subset_span ⟨(e, β), hβ, rfl⟩
    have hR : elt G (e, β) - monomial γ 1 ∈ S :=
      mem_span_of_support fun δ hδ => ih _ (hγ ▸ hT δ hδ) δ rfl
    have := S.sub_mem hE hR
    rwa [sub_sub_cancel] at this

/-- The products with `e ≠ 0`. -/
def Fam1 (a : φ → ℕ) : Set ((φ →₀ ℕ) × (φ →₀ ℕ)) := {p | Red a p.2 ∧ p.1 ≠ 0}

theorem Gpow_add (e e' : φ →₀ ℕ) : Gpow G (e + e') = Gpow G e * Gpow G e' := by
  simp only [Gpow, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem Gpow_single (v : φ) : Gpow G (Finsupp.single v 1) = G v := by
  classical
  simp only [Gpow, Finsupp.single_apply]
  rw [Finset.prod_eq_single v (fun w _ hw => by rw [if_neg (Ne.symm hw), pow_zero]) (by simp), if_pos rfl, pow_one]

/-- The ideal lies in the span of the products with `e ≠ 0`. -/
theorem ideal_le (hG : Arithmetic.WittCoordinateVanishing.SupportWeightCondition u a g G) {F : MvPolynomial φ B}
    (hF : F ∈ Ideal.span (Set.range G)) : F ∈ Submodule.span B (elt G '' Fam1 a) := by
  classical
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hF
  refine Submodule.sum_mem _ fun v _ => ?_
  suffices key : ∀ x ∈ Submodule.span B (elt G '' Fam a), x * G v ∈ Submodule.span B (elt G '' Fam1 a) from
    key _ (span_all a hG (c v))
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨e, β⟩, hp, rfl⟩ := hx
    refine Submodule.subset_span ⟨(e + Finsupp.single v 1, β), ⟨hp, ?_⟩, ?_⟩
    · intro h0
      have := congrArg (fun f => f v) h0
      simp at this
    · simp only [elt, Gpow_add, Gpow_single]; ring
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- **Triangularity**: a reduced polynomial in the span of the products with `e ≠ 0` is zero. -/
theorem eq_zero_of_red (hG : Arithmetic.WittCoordinateVanishing.SupportWeightCondition u a g G) {R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, Red a β) (h : R ∈ Submodule.span B (elt G '' Fam1 a)) : R = 0 := by
  classical
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination B).1 h
  by_contra hne
  have hsupp : l.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [Finsupp.support_eq_empty.1 h0, map_zero] at hne
    exact hne rfl
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image l.support (fun p => weight u (top a p.1 p.2)) hsupp
  have hF1 : ∀ p ∈ l.support, p ∈ Fam1 a := fun p hp => hl hp
  -- the coefficient of the top monomial of `q`
  have hcoef : ∀ p ∈ l.support, (elt G p).coeff (top a q.1 q.2) = if p = q then 1 else 0 := by
    intro p hp
    have hT := top_elt a hG p.1 p.2
    have hsplit : elt G p = monomial (top a p.1 p.2) 1 + (elt G p - monomial (top a p.1 p.2) 1) := by ring
    rw [hsplit, MvPolynomial.coeff_add, coeff_monomial]
    have hrest : (elt G p - monomial (top a p.1 p.2) 1).coeff (top a q.1 q.2) = 0 := by
      by_contra hc
      have := hT _ (MvPolynomial.mem_support_iff.2 hc)
      have := hmax p hp
      omega
    rw [hrest, add_zero]
    by_cases hpq : p = q
    · rw [if_pos (by rw [hpq]), if_pos hpq]
    · rw [if_neg, if_neg hpq]
      intro ht
      obtain ⟨h1, h2⟩ := top_inj a (hF1 p hp).1 (hF1 q hq).1 ht
      exact hpq (Prod.ext h1 h2)
  have hc : (Finsupp.linearCombination B (elt G) l).coeff (top a q.1 q.2) = l q := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum]
    simp only [coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single q (fun p hp hpq => by rw [hcoef p hp, if_neg hpq, mul_zero])
      (fun h => absurd hq h), hcoef q hq, if_pos rfl, mul_one]
  have hmem : top a q.1 q.2 ∈ (Finsupp.linearCombination B (elt G) l).support := by
    rw [MvPolynomial.mem_support_iff, hc]
    exact Finsupp.mem_support_iff.1 hq
  obtain ⟨v, hv⟩ : ∃ v, q.1 v ≠ 0 := by
    by_contra h
    push Not at h
    exact (hF1 q hq).2 (Finsupp.ext h)
  have := hR _ hmem v
  rw [top_apply] at this
  have : a v ≤ q.1 v * a v := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hv)
  omega

/-- **Division by a weighted box** (`MvPolynomialSupportCondition`). -/
theorem box_division : Arithmetic.WittCoordinateVanishing.MvPolynomialSupportCondition := by
  intro φ B _ _ u a g G hG F
  classical
  set I := Ideal.span (Set.range G)
  -- existence: split a combination of products into `e = 0` and `e ≠ 0`
  have hsplit : Fam a = {p | Red a p.2 ∧ p.1 = 0} ∪ Fam1 a := by
    ext p
    simp only [Fam, Fam1, Set.mem_union, Set.mem_setOf_eq]
    tauto
  have hF := span_all a hG F
  rw [hsplit, Set.image_union, Submodule.span_union, Submodule.mem_sup] at hF
  obtain ⟨R, hR, H, hH, hRH⟩ := hF
  have hRred : R ∈ restrictSupport B {β | Red a β} := by
    refine Submodule.span_le.2 ?_ hR
    rintro _ ⟨⟨e, β⟩, ⟨hβ, he⟩, rfl⟩
    simp only at he
    subst he
    rw [SetLike.mem_coe, mem_restrictSupport_iff B]
    simp only [elt, Gpow, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
    intro δ hδ
    rw [Finset.mem_singleton.1 (support_monomial_subset hδ)]
    exact hβ
  have hHI : H ∈ I := by
    refine (Submodule.span_le (p := I.restrictScalars B)).2 ?_ hH
    rintro _ ⟨⟨e, β⟩, ⟨_, he⟩, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, e v ≠ 0 := by
      by_contra h
      push Not at h
      exact he (Finsupp.ext h)
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem]
    refine Ideal.mul_mem_right _ _ ?_
    rw [Gpow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    refine Ideal.mul_mem_right _ _ ?_
    rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hv), pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
  refine ⟨R, ⟨fun β hβ => (mem_restrictSupport_iff B).1 hRred (Finset.mem_coe.2 hβ), ?_⟩, ?_⟩
  · rw [← hRH, add_sub_cancel_left]; exact hHI
  · -- uniqueness
    rintro R' ⟨hR', hR'I⟩
    have hd : R' - R ∈ I := by
      have := I.sub_mem (show F - R ∈ I by rw [← hRH, add_sub_cancel_left]; exact hHI) hR'I
      rwa [sub_sub_sub_cancel_left] at this
    have hdred : ∀ β ∈ (R' - R).support, Red a β := by
      intro β hβ
      rcases Finset.mem_union.1 (support_sub _ _ _ hβ) with h | h
      · exact hR' β h
      · exact (mem_restrictSupport_iff B).1 hRred (Finset.mem_coe.2 h)
    exact sub_eq_zero.1 (eq_zero_of_red a hG hdred (ideal_le a hG hd))

end OwnAbc.Box
