import OwnAbc.S03BoxW

/-!
# Step 3, E1b: the norm

Status: **ours** (Mathlib + release *statements*). `step3-math.md`, §4' (E1b).

Over `A = K[σ][X]`, let `G_v = T_v^(a_v) + X τ(h_v)` and `g₀ = X τ(f₀)`, and let `M ∈ (g₀, G_v)` have leading
`X`-coefficient `lc(M) ≠ 0` supported on `S` (E1a). By box division `A[T]/(G)` is free over `A` with basis the box
monomials `T^i`, `i < a`. Let `N` be the norm of multiplication by `g₀`.

1. `M^(#box) = Norm(M) = Norm(q) · N` since `M ≡ q g₀`; so `lc(N)` divides `lc(M)^(#box)`: nonzero, `S`-supported.
2. The polynomials whose `T^β`-coefficients lie in `J[X]` for `w(β) ≤ δ` form an ideal containing `g₀` and each
   `G_v`; so the matrix entry `(g₀ T^i)_{i'}` lies in `J[X]` when `w(i') ≤ δ`. Each term of the determinant meets
   every box position once: `N ∈ J[X]^ρ`, `ρ = #{β : w(β) ≤ δ}`, so `lc(N) ∈ J^ρ`.
3. The entry `(g₀ T^i)_{i'}` has weight `≤ γ + w(i) − w(i')` (weighted box division), and over a permutation the
   `w(i)` and `w(i')` cancel: `lc(N)` has weight `≤ γ ∏ a_v`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.Box
open MvPolynomial Finsupp
open Arithmetic.WittCoordinateVanishing

section Free
variable {φ B : Type} [Fintype φ] [DecidableEq φ] [CommRing B] (a : φ → ℕ) (G : φ → MvPolynomial φ B)

/-- The box exponent of `i : Π v, Fin (a v)`. -/
def bx (i : (v : φ) → Fin (a v)) : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => (i v : ℕ)

theorem bx_apply (i : (v : φ) → Fin (a v)) (v : φ) : bx a i v = i v := rfl

theorem bx_inj : Function.Injective (bx a) := fun i j h =>
  funext fun v => Fin.ext (by rw [← bx_apply a i v, ← bx_apply a j v, h])

/-- A reduced polynomial is the sum of its box terms. -/
theorem eq_sum_bx {R : MvPolynomial φ B} (hR : ∀ β ∈ R.support, ∀ v, β v < a v) :
    R = ∑ i, monomial (bx a i) (R.coeff (bx a i)) := by
  classical
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_sum]
  by_cases hm : ∀ v, m v < a v
  · let i : (v : φ) → Fin (a v) := fun v => ⟨m v, hm v⟩
    have hi : bx a i = m := Finsupp.ext fun v => rfl
    rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [coeff_monomial, if_neg]; intro h; exact hj (bx_inj a (h.trans hi.symm))) (by simp), coeff_monomial,
      if_pos hi, hi]
  · rw [Finset.sum_eq_zero fun j _ => by
      rw [coeff_monomial, if_neg]; rintro rfl; exact hm fun v => (j v).2]
    by_contra h
    exact hm (hR m (MvPolynomial.mem_support_iff.2 h))

/-- Unique reduced remainders (what box division gives). -/
def BoxUnique : Prop := ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
  (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

variable {a G}

/-- The box coordinates `B^box ≃ A[T]/(G)`. -/
def boxEquiv (hG : BoxUnique a G) :
    (((v : φ) → Fin (a v)) → B) ≃ₗ[B] MvPolynomial φ B ⧸ Ideal.span (Set.range G) :=
  LinearEquiv.ofBijective
    (Fintype.linearCombination B fun i => Ideal.Quotient.mk _ (monomial (bx a i) (1 : B))) <| by
    classical
    have hlc : ∀ c : ((v : φ) → Fin (a v)) → B, Fintype.linearCombination B
        (fun i => Ideal.Quotient.mk (Ideal.span (Set.range G)) (monomial (bx a i) (1 : B))) c =
        Ideal.Quotient.mk _ (∑ i, monomial (bx a i) (c i)) := fun c => by
      rw [Fintype.linearCombination_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Ideal.Quotient.mkₐ_eq_mk B, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
    have hcoef : ∀ (c : ((v : φ) → Fin (a v)) → B) (j : (v : φ) → Fin (a v)),
        (∑ i, monomial (bx a i) (c i)).coeff (bx a j) = c j := fun c j => by
      rw [coeff_sum, Finset.sum_eq_single j (fun i _ hij => by
        rw [coeff_monomial, if_neg]; intro h; exact hij (bx_inj a h)) (by simp), coeff_monomial, if_pos rfl]
    have hred : ∀ c : ((v : φ) → Fin (a v)) → B, ∀ β ∈ (∑ i, monomial (bx a i) (c i)).support, ∀ v, β v < a v := by
      intro c β hβ
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hβ)
      rw [Finset.mem_singleton.1 (support_monomial_subset hi)]
      exact fun v => (i v).2
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun y => ?_⟩
    · rw [hlc, Ideal.Quotient.eq_zero_iff_mem] at hc
      have hP : ∑ i, monomial (bx a i) (c i) = 0 :=
        (hG _).unique ⟨hred c, by rw [sub_self]; exact zero_mem _⟩ ⟨fun β hβ => by simp at hβ, by rwa [sub_zero]⟩
      funext j
      rw [← hcoef c j, hP, MvPolynomial.coeff_zero]; rfl
    · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨R, ⟨hR, hFR⟩, -⟩ := hG F
      refine ⟨fun i => R.coeff (bx a i), ?_⟩
      rw [hlc, ← eq_sum_bx a hR]
      exact (Ideal.Quotient.eq.2 hFR).symm

/-- The box basis of `A[T]/(G)`. -/
def boxBasis (hG : BoxUnique a G) : Module.Basis ((v : φ) → Fin (a v)) B (MvPolynomial φ B ⧸ Ideal.span (Set.range G)) :=
  Module.Basis.ofEquivFun (boxEquiv hG).symm

theorem boxEquiv_apply (hG : BoxUnique a G) (c : ((v : φ) → Fin (a v)) → B) :
    boxEquiv hG c = Ideal.Quotient.mk _ (∑ i, monomial (bx a i) (c i)) := by
  show Fintype.linearCombination B _ c = _
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Ideal.Quotient.mkₐ_eq_mk B, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem boxBasis_apply (hG : BoxUnique a G) (i : (v : φ) → Fin (a v)) :
    boxBasis hG i = Ideal.Quotient.mk _ (monomial (bx a i) (1 : B)) := by
  classical
  rw [boxBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  show boxEquiv hG (Pi.single i 1) = _
  rw [boxEquiv_apply]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp), Pi.single_eq_same]

theorem boxBasis_repr (hG : BoxUnique a G) {F R : MvPolynomial φ B} (hR : ∀ β ∈ R.support, ∀ v, β v < a v)
    (hFR : F - R ∈ Ideal.span (Set.range G)) (i : (v : φ) → Fin (a v)) :
    (boxBasis hG).repr (Ideal.Quotient.mk _ F) i = R.coeff (bx a i) := by
  have : Ideal.Quotient.mk (Ideal.span (Set.range G)) F = boxEquiv hG fun i => R.coeff (bx a i) := by
    rw [boxEquiv_apply, ← eq_sum_bx a hR]
    exact Ideal.Quotient.eq.2 hFR
  rw [boxBasis, Module.Basis.ofEquivFun_repr_apply, this, LinearEquiv.symm_apply_apply]

end Free

section Wts
variable {σ K : Type} [Field K] (w : σ → ℕ)

/-- `P ∈ K[σ][X]` has every coefficient of `w`-weight `≤ y − c`. -/
def CW (c y : ℕ) (P : Polynomial (MvPolynomial σ K)) : Prop := ∀ i, ∀ m ∈ (P.coeff i).support, weight w m + c ≤ y

variable {w}

theorem cw_add {c y : ℕ} {P Q : Polynomial (MvPolynomial σ K)} (hP : CW w c y P) (hQ : CW w c y Q) : CW w c y (P + Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_add] at hm
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  · exact hP i m h
  · exact hQ i m h

theorem cw_mul {c₁ c₂ y₁ y₂ : ℕ} {P Q : Polynomial (MvPolynomial σ K)} (hP : CW w c₁ y₁ P) (hQ : CW w c₂ y₂ Q) :
    CW w (c₁ + c₂) (y₁ + y₂) (P * Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
  obtain ⟨m1, h1, m2, h2, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hk)
  have := hP _ m1 h1
  have := hQ _ m2 h2
  rw [map_add]; omega

theorem cw_one : CW w 0 0 (1 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  rw [Polynomial.coeff_one] at hm
  split_ifs at hm
  · have : m = 0 := by simpa using hm
    rw [this]; simp
  · simp at hm

theorem cw_zsmul {c y : ℕ} {P : Polynomial (MvPolynomial σ K)} (s : ℤˣ) (hP : CW w c y P) : CW w c y (s • P) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rwa [one_smul]
  · intro i m hm
    rw [Units.neg_smul, one_smul, Polynomial.coeff_neg, MvPolynomial.support_neg] at hm
    exact hP i m hm

theorem cw_sum {ι : Type} (s : Finset ι) {c y : ℕ} {P : ι → Polynomial (MvPolynomial σ K)} (h : ∀ i ∈ s, CW w c y (P i)) :
    CW w c y (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i m hm; simp at hm
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact cw_add (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cw_prod {ι : Type} (s : Finset ι) {c y : ι → ℕ} {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ i ∈ s, CW w (c i) (y i) (P i)) : CW w (∑ i ∈ s, c i) (∑ i ∈ s, y i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, Finset.sum_empty]; exact cw_one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    exact cw_mul (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Wts

/-- **E1b, the norm** (`ArithmeticCondition_25`). -/
theorem e1b : ArithmeticCondition_25 := by
  intro hU hW hD hM σ φ K _ _ _ _ w f τ U a γ g δ J hF hδ hJ
  classical
  obtain ⟨f₀, hf₀, h, M, hh, hlc, hlcS, hMI⟩ := hM σ φ K w f τ U a γ g hF
  obtain ⟨⟨-, -, htotal⟩, -, hFw, hFlt, hFbox, -⟩ := hF
  set G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)) := fun v => X v ^ a v + mvPolynomialPolynomial_4 τ (h v)
  -- coefficients of `X τ Q`
  have hcoef4 : ∀ Q β, (mvPolynomialPolynomial_4 τ Q).coeff β = Polynomial.X * Polynomial.C ((τ Q).coeff β) := by
    intro Q β
    show (C Polynomial.X * MvPolynomial.map Polynomial.C (τ Q)).coeff β = _
    rw [coeff_C_mul, coeff_map]
  have hwt : ∀ Q ∈ U, ∀ β i, ∀ m ∈ (((mvPolynomialPolynomial_4 τ Q).coeff β).coeff i).support,
      weight w m + weight (w ∘ f) β ≤ γ := by
    intro Q hQ β i m hm
    rw [hcoef4] at hm
    rcases i with _ | i
    · simp at hm
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_C] at hm
      split_ifs at hm
      · exact htotal Q γ (hFw Q hQ) β m hm
      · simp at hm
  have hGw : SupportWeightCondition (w ∘ f) a g G := by
    refine ⟨(Nat.zero_le γ).trans_lt hFlt, fun v => ⟨hFbox v, fun β hβ => ?_⟩⟩
    have hne : (mvPolynomialPolynomial_4 τ (h v)).coeff β ≠ 0 := by
      simpa only [G, add_sub_cancel_left, MvPolynomial.mem_support_iff] using hβ
    obtain ⟨i, hi⟩ : ∃ i, ((mvPolynomialPolynomial_4 τ (h v)).coeff β).coeff i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (Polynomial.ext fun n => by rw [hc n, Polynomial.coeff_zero])
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hi
    have := hwt _ (hh v) β i m (MvPolynomial.mem_support_iff.2 hm)
    exact (le_add_self.trans this).trans_lt hFlt
  have hGb : ∀ v, CoeffSupportCondition_3 w (w ∘ f) (G v) g := by
    intro v β i m hm
    rw [MvPolynomial.coeff_add, Polynomial.coeff_add] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with hX | hX
    · rw [coeff_X_pow] at hX
      split_ifs at hX with hβ
      · subst hβ
        rw [Polynomial.coeff_one] at hX
        split_ifs at hX
        · have : m = 0 := by simpa using hX
          rw [this, map_zero, zero_add, weight_single, smul_eq_mul, Function.comp_apply, hFbox v]
        · simp at hX
      · simp at hX
    · exact (hwt _ (hh v) β i m hX).trans hFlt.le
  have hG : BoxUnique a G := hU φ _ (w ∘ f) a g G hGw
  set g₀ := mvPolynomialPolynomial_4 τ f₀
  have hg₀i : ∀ i : (v : φ) → Fin (a v), CoeffSupportCondition_3 w (w ∘ f) (g₀ * monomial (bx a i) 1)
      (γ + weight (w ∘ f) (bx a i)) := by
    intro i β j m hm
    rw [coeff_mul_monomial'] at hm
    split_ifs at hm with hle
    · rw [mul_one] at hm
      have h₁ := hwt f₀ hf₀ _ j m hm
      have h₂ : weight (w ∘ f) β = weight (w ∘ f) (β - bx a i) + weight (w ∘ f) (bx a i) := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      omega
    · simp at hm
  choose R hRred hRI hRw using fun i : (v : φ) → Fin (a v) =>
    hW σ φ K w (w ∘ f) a g _ G (g₀ * monomial (bx a i) 1) hGw hGb (hg₀i i)
  set N := Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) g₀)
  have hentry : ∀ i' i, Algebra.leftMulMatrix (boxBasis hG) (Ideal.Quotient.mk _ g₀) i' i = (R i).coeff (bx a i') := by
    intro i' i
    rw [Algebra.leftMulMatrix_eq_repr_mul, boxBasis_apply, ← map_mul, boxBasis_repr hG (hRred i) (hRI i)]
  have hdet : N = ∑ π : Equiv.Perm ((v : φ) → Fin (a v)), Equiv.Perm.sign π • ∏ i, (R i).coeff (bx a (π i)) := by
    simp only [N, Algebra.norm_eq_matrix_det (boxBasis hG), Matrix.det_apply, hentry]
  -- 1. the leading coefficient divides `lc(M)^#box`
  obtain ⟨q, z, hz, hMqz⟩ := Ideal.mem_span_insert.1 hMI
  have hpow : M ^ Fintype.card ((v : φ) → Fin (a v)) =
      Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) q) * N := by
    rw [← Algebra.norm_algebraMap_of_basis (boxBasis hG), ← map_mul]
    have e : algebraMap (Polynomial (MvPolynomial σ K))
        (MvPolynomial φ (Polynomial (MvPolynomial σ K)) ⧸ Ideal.span (Set.range G)) M =
        Ideal.Quotient.mk _ q * Ideal.Quotient.mk _ g₀ := by
      rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, hMqz, map_add, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.2 hz, add_zero]
    rw [e]
  have hlcpow : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) =
      (Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) q)).leadingCoeff *
        N.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_pow, hpow, Polynomial.leadingCoeff_mul]
  have hne : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) ≠ 0 := pow_ne_zero _ hlc
  have hN0 : N.leadingCoeff ≠ 0 := fun h0 => hne (by rw [hlcpow, h0, mul_zero])
  have hNS : N.leadingCoeff ∈ supported K (Set.range f)ᶜ :=
    hD σ K _ _ _ hne (Subalgebra.pow_mem _ hlcS _) (Dvd.intro_left _ hlcpow.symm)
  -- 2. low box positions lie in `J[X]`
  set J' : Ideal (Polynomial (MvPolynomial σ K)) := J.map Polynomial.C
  let I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    { carrier := {F | ∀ β, weight (w ∘ f) β ≤ δ → F.coeff β ∈ J'}
      add_mem' := fun hF hG β hβ => by rw [MvPolynomial.coeff_add]; exact J'.add_mem (hF β hβ) (hG β hβ)
      zero_mem' := fun β _ => by rw [MvPolynomial.coeff_zero]; exact J'.zero_mem
      smul_mem' := fun c F hF β hβ => by
        rw [smul_eq_mul, coeff_mul]
        refine J'.sum_mem fun x hx => J'.mul_mem_left _ (hF _ ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        calc weight (w ∘ f) x.2 ≤ weight (w ∘ f) x.1 + weight (w ∘ f) x.2 := Nat.le_add_left _ _
          _ = weight (w ∘ f) β := by rw [← map_add, hx]
          _ ≤ δ := hβ }
  have hUI : ∀ Q ∈ U, mvPolynomialPolynomial_4 τ Q ∈ I := fun Q hQ β hβ => by
    rw [hcoef4]
    exact J'.mul_mem_left _ (Ideal.mem_map_of_mem _ (hJ Q hQ β hβ))
  have hGI : ∀ v, G v ∈ I := fun v β hβ => by
    have hne : Finsupp.single v (a v) ≠ β := by
      rintro rfl
      rw [weight_single, smul_eq_mul, Function.comp_apply, hFbox v] at hβ
      omega
    show (X v ^ a v + mvPolynomialPolynomial_4 τ (h v)).coeff β ∈ J'
    rw [MvPolynomial.coeff_add, coeff_X_pow, if_neg hne, zero_add]
    exact hUI _ (hh v) β hβ
  have hspan : Ideal.span (Set.range G) ≤ I := Ideal.span_le.2 (by rintro _ ⟨v, rfl⟩; exact hGI v)
  have hlow : ∀ i' i, weight (w ∘ f) (bx a i') ≤ δ → (R i).coeff (bx a i') ∈ J' := by
    intro i' i hi'
    have h₁ : g₀ * monomial (bx a i) 1 ∈ I := I.mul_mem_right _ (hUI f₀ hf₀)
    have h₂ : g₀ * monomial (bx a i) 1 - (g₀ * monomial (bx a i) 1 - R i) ∈ I := sub_mem h₁ (hspan (hRI i))
    rw [sub_sub_cancel] at h₂
    exact h₂ _ hi'
  set L := Finset.univ.filter fun i : (v : φ) → Fin (a v) => weight (w ∘ f) (bx a i) ≤ δ
  have hNJ : N ∈ J' ^ L.card := by
    rw [hdet]
    refine Ideal.sum_mem _ fun π _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i => weight (w ∘ f) (bx a (π i)) ≤ δ]
    refine Ideal.mul_mem_right _ _ ?_
    have hc : (Finset.univ.filter fun i => weight (w ∘ f) (bx a (π i)) ≤ δ).card = L.card :=
      Finset.card_bij (fun i _ => π i) (by simp [L]) (fun _ _ _ _ h => π.injective h)
        (fun j hj => ⟨π.symm j, by simpa [L] using hj, by simp⟩)
    have := Ideal.prod_mem_prod (s := Finset.univ.filter fun i => weight (w ∘ f) (bx a (π i)) ≤ δ)
      (I := fun _ => J') (x := fun i => (R i).coeff (bx a (π i))) fun i hi => hlow _ _ (Finset.mem_filter.1 hi).2
    rwa [Finset.prod_const, hc] at this
  have hNJ' : N.leadingCoeff ∈ J ^ L.card := by
    have : N ∈ (J ^ L.card).map Polynomial.C := by rw [Ideal.map_pow]; exact hNJ
    exact Ideal.mem_map_C_iff.1 this _
  have hρ : {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard = L.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (bx_inj a)]
    congr 1
    ext β
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, L]
    constructor
    · intro hβ
      have hlt : ∀ v, β v < a v := fun v => by
        have h₁ : β v * w (f v) ≤ weight (w ∘ f) β := by
          rw [weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          have := Finset.single_le_sum (f := fun v => β v • (w ∘ f) v) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ v)
          simpa using this
        have h₂ := hFbox v
        have h₃ := hFlt
        by_contra hc
        have := Nat.mul_le_mul_right (w (f v)) (not_lt.1 hc)
        omega
      refine ⟨fun v => ⟨β v, hlt v⟩, ?_, Finsupp.ext fun v => rfl⟩
      have : (bx a fun v => (⟨β v, hlt v⟩ : Fin (a v))) = β := Finsupp.ext fun v => rfl
      rwa [this]
    · rintro ⟨i, hi, rfl⟩
      exact hi
  -- 3. weights
  have hNw : CW w (∑ i, weight (w ∘ f) (bx a i))
      (Fintype.card ((v : φ) → Fin (a v)) * γ + ∑ i, weight (w ∘ f) (bx a i)) N := by
    rw [hdet]
    refine cw_sum _ fun π _ => cw_zsmul _ ?_
    have := cw_prod Finset.univ (c := fun i => weight (w ∘ f) (bx a (π i)))
      (y := fun i => γ + weight (w ∘ f) (bx a i)) fun i _ => fun j m hm => hRw i _ j m hm
    rwa [Equiv.sum_comp π (fun i => weight (w ∘ f) (bx a i)), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at this
  have hcard : Fintype.card ((v : φ) → Fin (a v)) = ∏ v, a v := by simp [Fintype.card_pi]
  refine ⟨N.leadingCoeff, hN0, hNS, by rw [hρ]; exact hNJ', fun m hm => ?_⟩
  have := Nat.le_of_add_le_add_right (hNw N.natDegree m hm)
  rwa [hcard, mul_comm] at this

end OwnAbc.Box
