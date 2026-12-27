import OwnAbc.S03Ideal
import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition

/-!
# Step 3a: the root count at level 0

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, §2.3 step 4; this is the release's
`PrimeCharPCondition_64`. A polynomial `R` in the level-0 digit `x_0` of one Witt variable of length `m + 1` is a
one-variable polynomial `r(x_0)`. Digit 0 of a Witt sum is the sum of digits 0, so `R(y(ω) + x) = r(ω + x_0)`, and
vanishing to order `> θ` at `y(ω)` says that `r` has a root of multiplicity `> θ p^m` at `ω`. The `B + 1 ≤ p`
points of the box are distinct mod `p`, while `deg r ≤ B θ p^m`: so `r = 0`.
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K]

/-- The level-0 digit of the single Witt variable of length `m + 1`. -/
def v0 (m : ℕ) : elimInr (depInProof 1 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

theorem eq_v0 {m : ℕ} {v : elimInr (depInProof 1 (m + 1))} (hv : v.1.2 = 0) : v = v0 m := by
  obtain ⟨⟨l, j⟩, h⟩ := v
  simp only at hv; subst hv
  have : l = 0 := Subsingleton.elim _ _
  subst this; rfl

/-- A polynomial in the level-0 digit is a one-variable polynomial. -/
theorem eq_aeval_of_supported (m : ℕ) (R : idealMvPowerSeries K (depInProof 1 (m + 1)))
    (hR : R ∈ supported K {v | v.1.2 = 0}) :
    R = Polynomial.aeval (X (v0 m)) (MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial K)) R) := by
  rw [supported_eq_range_rename] at hR
  obtain ⟨R', rfl⟩ := hR
  have h : (rename (Subtype.val : {v // v ∈ {v : elimInr (depInProof 1 (m + 1)) | v.1.2 = 0}} → _) :
      _ →ₐ[K] idealMvPowerSeries K (depInProof 1 (m + 1))) =
      ((Polynomial.aeval (X (v0 m))).comp (MvPolynomial.aeval fun _ => (Polynomial.X : Polynomial K))).comp
        (rename Subtype.val) := by
    apply MvPolynomial.algHom_ext; intro s
    simp only [AlgHom.comp_apply, rename_X, aeval_X, Polynomial.aeval_X]
    exact congrArg X (eq_v0 s.2)
  exact DFunLike.congr_fun h R'

theorem coeff_aeval_v0 (m : ℕ) (s : Polynomial K) (k : ℕ) :
    (Polynomial.aeval (X (v0 m) : idealMvPowerSeries K (depInProof 1 (m + 1))) s).coeff
      (Finsupp.single (v0 m) k) = s.coeff k := by
  classical
  conv_lhs => rw [s.as_sum_support_C_mul_X_pow]
  rw [map_sum, coeff_sum]
  simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
    X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_eq_single k (fun n _ hn => by rw [if_neg]; intro h; exact hn (Finsupp.single_injective _ h))
    (fun hk => by rw [if_pos rfl]; exact Polynomial.notMem_support_iff.1 hk)]
  rw [if_pos rfl]

/-- The shift at the Witt point of an integer, on a polynomial in the level-0 digit. -/
theorem shift_aeval_v0 (m : ℕ) (ω : Fin 1 → ℤ) (s : Polynomial K) :
    algebraicIndependentEqZero (depInProof 1 (m + 1)) K (wittVector_2 p K ω)
        (Polynomial.aeval (X (v0 m)) s) =
      Polynomial.aeval (X (v0 m)) (Polynomial.taylor ((ω 0 : ℤ) : K) s) := by
  rw [← Polynomial.aeval_algHom_apply]
  have hX : algebraicIndependentEqZero (depInProof 1 (m + 1)) K (wittVector_2 p K ω) (X (v0 m)) =
      X (v0 m) + C ((ω 0 : ℤ) : K) := by
    rw [shift_def, ev_def, aeval_X]
    simp only [v0, Pi.add_apply, WittVector.add_coeff_zero, Pt.map, WittVector.map_coeff, aevalIdentity_coeff,
      dif_pos (Nat.succ_pos m), wittVector_2]
    rw [show ((ω 0 : WittVector p K)).coeff 0 = ((ω 0 : ℤ) : K) from
      map_intCast (WittVector.constantCoeff (p := p) (R := K)) (ω 0)]
    exact add_comm _ _
  rw [hX, Polynomial.taylor_apply, Polynomial.aeval_comp]
  simp [MvPolynomial.algebraMap_eq]

/-- **The root count at level 0** (`PrimeCharPCondition_64`). -/
theorem root_count {m B : ℕ} {θ : ℝ} [CharP K p] (R : idealMvPowerSeries K (depInProof 1 (m + 1)))
    (hB : B < p) (hθ : 0 ≤ θ) (hR0 : R ∈ supported K {v | v.1.2 = 0})
    (hRw : R ∈ submoduleDep p _ K 1 (B * θ))
    (hvan : ∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      R ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 θ) : R = 0 := by
  classical
  set r := MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial K)) R with hr
  have hRr := eq_aeval_of_supported K m R hR0
  rw [← hr] at hRr
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := by have := hp.out.pos; positivity
  have hw : ∀ k, asIdealEqP p 1 (Finsupp.single (v0 m) k) = k / (p : ℝ) ^ m := by
    intro k
    rw [asIdealEqP_eq, wt_single, wW, natDegreeBound_eq]
    simp only [Pi.one_apply, one_mul, v0, depInProof, pow_zero, mul_one]
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    rw [pow_succ]; field_simp
  -- the degree bound
  have hdeg : ∀ k, r.coeff k ≠ 0 → (k : ℝ) ≤ B * θ * (p : ℝ) ^ m := by
    intro k hk
    rw [← coeff_aeval_v0 K m r k, ← hRr] at hk
    have := (mem_submoduleDep_iff p _ K 1 _ R).1 hRw
    rw [mem_polyF] at this
    have h2 := this _ (MvPolynomial.mem_support_iff.2 hk)
    rw [← asIdealEqP_eq, hw, div_le_iff₀ hpm] at h2
    exact h2
  -- the multiplicities
  set M := ⌊θ * (p : ℝ) ^ m⌋₊ + 1 with hM
  have hroot : ∀ i ∈ Finset.range (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ M ∣ r := by
    intro i hi
    have hi' : i ≤ B := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hv := hvan (fun _ => (i : ℤ)) (fun _ => ⟨by positivity, by exact_mod_cast hi'⟩)
    rw [ord_iff] at hv
    have hX : Polynomial.X ^ M ∣ Polynomial.taylor ((i : ℕ) : K) r := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      have h1 := hv (Finsupp.single (v0 m) d) (by
        rw [hw, div_le_iff₀ hpm]
        have : d ≤ ⌊θ * (p : ℝ) ^ m⌋₊ := Nat.lt_succ_iff.1 hd
        calc (d : ℝ) ≤ ⌊θ * (p : ℝ) ^ m⌋₊ := by exact_mod_cast this
          _ ≤ θ * (p : ℝ) ^ m := Nat.floor_le (by positivity))
      rw [← coeff_shift, hRr, shift_aeval_v0, coeff_aeval_v0] at h1
      simpa using h1
    obtain ⟨s, hs⟩ := hX
    refine ⟨Polynomial.taylor (-((i : ℕ) : K)) s, ?_⟩
    have := congrArg (Polynomial.taylor (-((i : ℕ) : K))) hs
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero, Polynomial.taylor_mul,
      Polynomial.taylor_pow, Polynomial.taylor_X] at this
    rw [this, map_neg, ← sub_eq_add_neg]
  have hprod : (∏ i ∈ Finset.range (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ M) ∣ r := by
    refine Finset.prod_dvd_of_coprime ?_ hroot
    intro i hi j hj hij
    refine IsCoprime.pow (Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_)
    have hne : ((i : ℕ) : K) - ((j : ℕ) : K) ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      have hi' := Finset.mem_range.1 hi; have hj' := Finset.mem_range.1 hj
      have := (CharP.natCast_eq_natCast K p).1 h
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact hij this
    exact Ne.isUnit hne
  by_contra hR
  have hr0 : r ≠ 0 := fun h => hR (by rw [hRr, h, map_zero])
  have hle := Polynomial.natDegree_le_of_dvd hprod hr0
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    Finset.card_range, smul_eq_mul] at hle
  have hlc := hdeg r.natDegree (by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.2 hr0)
  have h1 : ((B + 1) * M : ℝ) ≤ B * θ * (p : ℝ) ^ m := by
    calc ((B + 1) * M : ℝ) = (((B + 1) * M : ℕ) : ℝ) := by push_cast; ring
      _ ≤ r.natDegree := by exact_mod_cast hle
      _ ≤ _ := hlc
  have h2 : θ * (p : ℝ) ^ m < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have h3 : (B : ℝ) * (θ * (p : ℝ) ^ m) ≤ B * M := mul_le_mul_of_nonneg_left h2.le (by positivity)
  nlinarith [mul_nonneg hθ hpm.le]

/-- The release's input, discharged by our proof. -/
theorem primeCharPCondition_64 : Arithmetic.WittCoordinateVanishing.PrimeCharPCondition_64 :=
  fun _ _ K _ _ _ _ _ R hB hθ hR0 hRw hvan => root_count K R hB hθ hR0 hRw hvan

end OwnAbc.Step3
