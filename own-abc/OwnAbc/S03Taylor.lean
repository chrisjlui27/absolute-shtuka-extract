import OwnAbc.S05Encoding
import OwnAbc.S04Witt

/-!
# Step 3, tools: Taylor coefficients of Taylor coefficients

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, §1, T1. The Taylor coefficient `D_J (D_I P)`
is a combination of Taylor coefficients `D_K P` of `P` itself, with the digit weight of `K` in each variable equal to
the sum of those of `I` and `J`.

Proof: expand `P((x + y) + y')` and `P(x + (y + y'))` and compare the coefficients of `y^J y'^I`. The coefficient
of `y^J y'^I` in `(y + y')^K` vanishes unless the weights match, because Witt addition commutes with Teichmüller
scaling `[a] · (y + y') = [a] y + [a] y'`, and `[a]` scales digit `i` by `a^(p^i)` (`coeff_teichmuller_mul`).
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

/-- The digit weight of an exponent, variable by variable: digit `i` of variable `l` counts `p^i`. -/
def wv (p : ℕ) (I : ProjectiveVarietiesCondition dep) : ι →₀ ℕ :=
  I.sum fun v k => k • Finsupp.single v.1.1 (p ^ v.1.2)

theorem wv_add (I J : ProjectiveVarietiesCondition dep) : wv p (I + J) = wv p I + wv p J :=
  Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _)

theorem wv_zero : wv p (0 : ProjectiveVarietiesCondition dep) = 0 := by simp [wv]

/-- The same weight on two copies of the digits. -/
def wv2 (p : ℕ) (m : (elimInr dep ⊕ elimInr dep) →₀ ℕ) : ι →₀ ℕ :=
  m.sum fun s k => k • Finsupp.single (s.elim id id).1.1 (p ^ (s.elim id id).1.2)

theorem wv2_add (m m' : (elimInr dep ⊕ elimInr dep) →₀ ℕ) : wv2 p (m + m') = wv2 p m + wv2 p m' :=
  Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _)

theorem wv2_inl (J : ProjectiveVarietiesCondition dep) :
    wv2 p (J.mapDomain Sum.inl) = wv p J := by
  rw [wv2, Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _)]; rfl

theorem wv2_inr (J : ProjectiveVarietiesCondition dep) :
    wv2 p (J.mapDomain Sum.inr) = wv p J := by
  rw [wv2, Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _)]; rfl

theorem inl_add_inr_apply_inl (J I : ProjectiveVarietiesCondition dep) (v : elimInr dep) :
    (J.mapDomain Sum.inl + I.mapDomain Sum.inr : (elimInr dep ⊕ elimInr dep) →₀ ℕ) (Sum.inl v) = J v := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range (f := Sum.inr) _ _ (by simp),
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective]; simp

theorem inl_add_inr_apply_inr (J I : ProjectiveVarietiesCondition dep) (v : elimInr dep) :
    (J.mapDomain Sum.inl + I.mapDomain Sum.inr : (elimInr dep ⊕ elimInr dep) →₀ ℕ) (Sum.inr v) = I v := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range (f := Sum.inl) _ _ (by simp),
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective]; simp

theorem inl_add_inr_inj {J I J' I' : ProjectiveVarietiesCondition dep}
    (h : J.mapDomain Sum.inl + I.mapDomain Sum.inr = J'.mapDomain Sum.inl + I'.mapDomain Sum.inr) :
    J = J' ∧ I = I' :=
  ⟨Finsupp.ext fun v => by rw [← inl_add_inr_apply_inl J I v, h, inl_add_inr_apply_inl],
    Finsupp.ext fun v => by rw [← inl_add_inr_apply_inr J I v, h, inl_add_inr_apply_inr]⟩

section Scaling
variable [hp : Fact p.Prime]
variable (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S]

/-- **Teichmüller scaling of a monomial.** Scaling variable `l` of the point by `[X_l]` multiplies the value of
`x^I` by `X^(wv I)`. -/
theorem ev_teich_monomial (z : Pt p ι S) (I : ProjectiveVarietiesCondition dep) (c : K) :
    ev K dep (fun l => WittVector.teichmuller p (X l : MvPolynomial ι S) *
        WittVector.map (algebraMap S (MvPolynomial ι S)) (z l)) (monomial I c) =
      monomial (wv p I) (ev K dep z (monomial I c)) := by
  classical
  rw [ev_def, ev_def, aeval_monomial, aeval_monomial]
  simp only [Step4.coeff_teichmuller_mul, WittVector.map_coeff, mul_pow, Finsupp.prod_mul,
    MvPolynomial.algebraMap_eq]
  have h1 : (I.prod fun v k => ((X v.1.1 : MvPolynomial ι S) ^ p ^ v.1.2) ^ k) = monomial (wv p I) 1 := by
    rw [wv, Finsupp.sum, monomial_sum_one, Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, X_pow_eq_monomial, Finsupp.smul_single, smul_eq_mul, mul_comm]
  have h2 : (I.prod fun v k => (C ((z v.1.1).coeff v.1.2) : MvPolynomial ι S) ^ k) =
      C (I.prod fun v k => (z v.1.1).coeff v.1.2 ^ k) := by
    rw [Finsupp.prod, Finsupp.prod, map_prod]; simp only [map_pow]
  rw [h1, h2, MvPolynomial.algebraMap_apply, mul_comm (monomial _ _) (C _), ← mul_assoc, ← map_mul,
    C_mul_monomial, mul_one]

/-- Evaluating at the identity point of another coefficient ring is the coefficient change. -/
theorem ev_aevalIdentity (K' : Type) [CommRing K'] [Algebra K K'] (P : idealMvPowerSeries K dep) :
    ev K dep (aevalIdentity p dep K') P = MvPolynomial.map (algebraMap K K') P := by
  have : ev K dep (aevalIdentity p dep K') = MvPolynomial.mapAlgHom (Algebra.ofId K K') := by
    apply MvPolynomial.algHom_ext; intro v
    rw [ev_def, aeval_X, aevalIdentity_coeff, dite_eq_left v.2, mapAlgHom_apply, map_X]; rfl
  rw [this, mapAlgHom_apply]; rfl

end Scaling

section TaylorTaylor
variable [hp : Fact p.Prime] (K : Type) [Field K]

/-- Two copies of the digits, over the coefficient ring `K[x]`. -/
abbrev S2 (K : Type) [Field K] (dep : ι → ℕ) : Type :=
  MvPolynomial (elimInr dep ⊕ elimInr dep) (idealMvPowerSeries K dep)

/-- The generic point `x`, as constants. -/
def X0 : Pt p ι (S2 K dep) :=
  Pt.map (IsScalarTower.toAlgHom K (idealMvPowerSeries K dep) (S2 K dep) : idealMvPowerSeries K dep →+* S2 K dep)
    (aevalIdentity p dep K)

/-- The generic point `y` (first copy of the digits). -/
def Yl : Pt p ι (S2 K dep) :=
  Pt.map (((rename Sum.inl : MvPolynomial (elimInr dep) (idealMvPowerSeries K dep) →ₐ[idealMvPowerSeries K dep]
    S2 K dep).restrictScalars K : _ →ₐ[K] S2 K dep) : _ →+* S2 K dep) (aevalIdentity p dep (idealMvPowerSeries K dep))

/-- The generic point `y'` (second copy of the digits). -/
def Yr : Pt p ι (S2 K dep) :=
  Pt.map (((rename Sum.inr : MvPolynomial (elimInr dep) (idealMvPowerSeries K dep) →ₐ[idealMvPowerSeries K dep]
    S2 K dep).restrictScalars K : _ →ₐ[K] S2 K dep) : _ →+* S2 K dep) (aevalIdentity p dep (idealMvPowerSeries K dep))

theorem ev_X0 (Q : idealMvPowerSeries K dep) : ev K dep (X0 (p := p) K) Q = C Q := by
  rw [X0, Encoding.ev_map, ev_aevalIdentity, Algebra.algebraMap_self, MvPolynomial.map_id]; rfl

theorem ev_Yl (J : ProjectiveVarietiesCondition dep) :
    ev K dep (Yl (p := p) K) (monomial J 1) = monomial (J.mapDomain Sum.inl) 1 := by
  rw [Yl, Encoding.ev_map, ev_aevalIdentity, map_monomial, map_one]
  simp [rename_monomial]

theorem ev_Yr (J : ProjectiveVarietiesCondition dep) :
    ev K dep (Yr (p := p) K) (monomial J 1) = monomial (J.mapDomain Sum.inr) 1 := by
  rw [Yr, Encoding.ev_map, ev_aevalIdentity, map_monomial, map_one]
  simp [rename_monomial]

/-- The scaling map on two copies of the digits: digit `i` of variable `l` is multiplied by `X_l^(p^i)`. -/
def φs : S2 K dep →ₐ[idealMvPowerSeries K dep] MvPolynomial ι (S2 K dep) :=
  aeval fun s => (X (s.elim id id).1.1 : MvPolynomial ι (S2 K dep)) ^ p ^ (s.elim id id).1.2 * C (X s)

theorem φs_monomial (m : (elimInr dep ⊕ elimInr dep) →₀ ℕ) (r : idealMvPowerSeries K dep) :
    φs (p := p) (ι := ι) (dep := dep) K (monomial m r) = monomial (wv2 p m) (monomial m r) := by
  classical
  rw [φs, aeval_monomial]
  simp only [mul_pow, Finsupp.prod_mul]
  have h1 : (m.prod fun s k => ((X (s.elim id id).1.1 : MvPolynomial ι (S2 K dep)) ^ p ^ (s.elim id id).1.2) ^ k) =
      monomial (wv2 p m) 1 := by
    rw [wv2, Finsupp.sum, monomial_sum_one, Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, X_pow_eq_monomial, Finsupp.smul_single, smul_eq_mul, mul_comm]
  have h2 : (m.prod fun s k => (C (X s) : MvPolynomial ι (S2 K dep)) ^ k) = C (monomial m 1) := by
    rw [Finsupp.prod, monomial_eq, Finsupp.prod, C_1, one_mul, map_prod]; simp only [map_pow]
  rw [h1, h2, MvPolynomial.algebraMap_apply, mul_comm (monomial _ _) (C _), ← mul_assoc, ← map_mul,
    C_mul_monomial, mul_one, MvPolynomial.algebraMap_eq, C_mul_monomial, mul_one]

theorem map_φs_Yl (l : ι) :
    WittVector.map (((φs (p := p) (ι := ι) (dep := dep) K).restrictScalars K : S2 K dep →ₐ[K] MvPolynomial ι (S2 K dep)) : S2 K dep →+* MvPolynomial ι (S2 K dep)) (Yl (p := p) (dep := dep) K l) =
      WittVector.teichmuller p (X l) * WittVector.map (p := p) (R := S2 K dep) (S := MvPolynomial ι (S2 K dep)) (algebraMap (S2 K dep) (MvPolynomial ι (S2 K dep))) (Yl K l) := by
  refine WittVector.ext fun i => ?_
  rw [WittVector.map_coeff, Step4.coeff_teichmuller_mul, WittVector.map_coeff]
  simp only [Yl, Pt.map, WittVector.map_coeff, aevalIdentity_coeff]
  split_ifs with h
  · simp only [φs, AlgHom.coe_restrictScalars', AlgHom.coe_toRingHom, RingHom.coe_coe]
    erw [rename_X, aeval_X]; rfl
  · simp

theorem map_φs_Yr (l : ι) :
    WittVector.map (((φs (p := p) (ι := ι) (dep := dep) K).restrictScalars K : S2 K dep →ₐ[K] MvPolynomial ι (S2 K dep)) : S2 K dep →+* MvPolynomial ι (S2 K dep)) (Yr (p := p) (dep := dep) K l) =
      WittVector.teichmuller p (X l) * WittVector.map (p := p) (R := S2 K dep) (S := MvPolynomial ι (S2 K dep)) (algebraMap (S2 K dep) (MvPolynomial ι (S2 K dep))) (Yr K l) := by
  refine WittVector.ext fun i => ?_
  rw [WittVector.map_coeff, Step4.coeff_teichmuller_mul, WittVector.map_coeff]
  simp only [Yr, Pt.map, WittVector.map_coeff, aevalIdentity_coeff]
  split_ifs with h
  · simp only [φs, AlgHom.coe_restrictScalars', AlgHom.coe_toRingHom, RingHom.coe_coe]
    erw [rename_X, aeval_X]; rfl
  · simp

/-- **Isobaric.** A monomial `y^J y'^I` occurs in `(y + y')^K` only if the digit weights match. -/
theorem wv_eq_of_coeff_ne_zero (L : ProjectiveVarietiesCondition dep) (m : (elimInr dep ⊕ elimInr dep) →₀ ℕ)
    (h : (ev K dep (Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K) (monomial L 1)).coeff m ≠ 0) : wv p L = wv2 p m := by
  classical
  set E := ev K dep (Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K) (monomial L 1) with hE
  have h1 : φs (p := p) (ι := ι) (dep := dep) K E = monomial (wv p L) E := by
    have hmap : Pt.map ((φs (p := p) (ι := ι) (dep := dep) K).restrictScalars K : S2 K dep →+* MvPolynomial ι (S2 K dep))
        (Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K) = fun l => WittVector.teichmuller p (X l) *
          WittVector.map (p := p) (R := S2 K dep) (S := MvPolynomial ι (S2 K dep)) (algebraMap (S2 K dep) (MvPolynomial ι (S2 K dep))) ((Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K) l) := by
      funext l
      simp only [Pt.map, Pi.add_apply]
      rw [map_add, map_φs_Yl, map_φs_Yr, map_add]; ring
    have := Encoding.ev_map (p := p) (S := S2 K dep) (S' := MvPolynomial ι (S2 K dep)) K ((φs (p := p) (ι := ι) (dep := dep) K).restrictScalars K) (Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K) (monomial L 1)
    rw [hmap, ev_teich_monomial] at this
    exact this.symm
  have h2 : φs (p := p) (ι := ι) (dep := dep) K E = ∑ m' ∈ E.support, monomial (wv2 p m') (monomial m' (E.coeff m')) := by
    conv_lhs => rw [E.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m' _ => φs_monomial K m' _
  have h3 := congrArg (fun F => (F.coeff (wv2 p m)).coeff m) (h1.symm.trans h2)
  simp only [coeff_sum, coeff_monomial] at h3
  by_contra hne
  rw [if_neg hne, AddMonoidAlgebra.coeff_zero] at h3
  rw [Finset.sum_eq_single m (fun b _ hb => by split_ifs <;> simp_all) (fun hm => by simp_all)] at h3
  simp at h3
  exact h h3.symm

theorem ev_X0_add_Yl (Q : idealMvPowerSeries K dep) :
    ev K dep (X0 (p := p) K + Yl (p := p) (dep := dep) K) Q =
      ∑ J ∈ (isRelPrimeBind p dep K Q).support, monomial (J.mapDomain Sum.inl) (D p K J Q) := by
  rw [ev_add_eq_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [ev_X0, ev_Yl, C_mul_monomial, mul_one]

theorem D_eq_zero_of_not_mem {Q : idealMvPowerSeries K dep} {J : ProjectiveVarietiesCondition dep}
    (h : J ∉ (isRelPrimeBind p dep K Q).support) : D p K J Q = 0 := by
  rw [D_apply]; exact MvPolynomial.notMem_support_iff.1 h

/-- **Taylor of Taylor**, as a formula: `D_J (D_I P) = Σ_L D_L P · c_L`, with `c_L` the coefficient of `y^J y'^I` in
`(y + y')^L`. -/
theorem D_D_eq (P : idealMvPowerSeries K dep) (I J : ProjectiveVarietiesCondition dep) :
    D p K J (D p K I P) = ∑ L ∈ (isRelPrimeBind p dep K P).support, D p K L P *
      (ev K dep (Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K) (monomial L 1)).coeff
        (J.mapDomain Sum.inl + I.mapDomain Sum.inr) := by
  classical
  set m0 : (elimInr dep ⊕ elimInr dep) →₀ ℕ := J.mapDomain Sum.inl + I.mapDomain Sum.inr with hm0
  have hassoc : ev K dep ((X0 (p := p) K + Yl (p := p) (dep := dep) K) + Yr (p := p) (dep := dep) K) P =
      ev K dep (X0 (p := p) K + (Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K)) P := by
    rw [add_assoc]
  -- the left side
  have hL : (ev K dep ((X0 (p := p) K + Yl (p := p) (dep := dep) K) + Yr (p := p) (dep := dep) K) P).coeff m0 =
      D p K J (D p K I P) := by
    rw [ev_add_eq_sum, coeff_sum]
    have hterm : ∀ I' : ProjectiveVarietiesCondition dep,
        ((ev K dep (X0 (p := p) K + Yl (p := p) (dep := dep) K) (D p K I' P) *
          ev K dep (Yr (p := p) (dep := dep) K) (monomial I' 1)).coeff m0) =
          if I' = I then D p K J (D p K I' P) else 0 := by
      intro I'
      rw [ev_X0_add_Yl, ev_Yr, Finset.sum_mul, coeff_sum]
      simp only [monomial_mul, mul_one, coeff_monomial]
      rw [Finset.sum_eq_single J]
      · by_cases hI : I' = I
        · rw [if_pos (by rw [hI, hm0]), if_pos hI]
        · rw [if_neg (fun h => hI (inl_add_inr_inj (h.trans hm0)).2), if_neg hI]
      · intro J' _ hJ
        rw [if_neg (fun h => hJ (inl_add_inr_inj (h.trans hm0)).1)]
      · intro hJ
        rw [D_eq_zero_of_not_mem K hJ]; simp
    simp only [hterm]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [D_eq_zero_of_not_mem K hI, map_zero]
  -- the right side
  have hR : (ev K dep (X0 (p := p) K + (Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K)) P).coeff m0 =
      ∑ L ∈ (isRelPrimeBind p dep K P).support, D p K L P *
        (ev K dep (Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K) (monomial L 1)).coeff m0 := by
    rw [ev_add_eq_sum, coeff_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [ev_X0, coeff_C_mul]
  rw [← hL, hassoc, hR]

/-- **Taylor of Taylor** (T1): `D_J (D_I P)` lies in the ideal of the `D_L P` with `wv L = wv J + wv I`. -/
theorem D_D_mem (P : idealMvPowerSeries K dep) (I J : ProjectiveVarietiesCondition dep) :
    D p K J (D p K I P) ∈ Ideal.span {Q | ∃ L, wv p L = wv p J + wv p I ∧ Q = D p K L P} := by
  classical
  rw [D_D_eq]
  set m0 : (elimInr dep ⊕ elimInr dep) →₀ ℕ := J.mapDomain Sum.inl + I.mapDomain Sum.inr with hm0
  refine Ideal.sum_mem _ fun L _ => ?_
  by_cases hc : (ev K dep (Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K) (monomial L 1)).coeff m0 = 0
  · rw [hc, mul_zero]; exact zero_mem _
  · refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨L, ?_, rfl⟩)
    rw [wv_eq_of_coeff_ne_zero K L m0 hc, hm0, wv2_add, wv2_inl, wv2_inr]

end TaylorTaylor

end OwnAbc.Step3
