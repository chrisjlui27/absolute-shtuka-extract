import OwnAbc.S03Graded

/-!
# Step 3b: from the algebraic closure down to `K` (`FactorialConditionMonicCondition_2`)

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, §4'' step 5.

The conditions on `h` are linear over `K`. Given `h` over `L = K̄` with `h ≠ 0`, pick a coefficient `h_a ≠ 0` and a
`K`-linear functional `ℓ : L → K` with `ℓ(h_a) ≠ 0`, and apply `ℓ` to every coefficient. This keeps `h` nonzero and
homogeneous of the same degree, commutes with `h ↦ h(x^(p^m))` (a monomial map), and maps the derivative ideal of `Q`
over `L` into the one over `K`, because Taylor coefficients commute with base change (`D_map`) and
`ℓ(F · G) = F · ℓ(G)` for `F` over `K`.

The release's proof (`AlgebraicClosureCharP.lean`) was read after this step was understood; it uses the same functional.
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing

section Coeffwise
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

/-- Apply a `K`-linear functional to every coefficient. -/
def cf (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K := ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

theorem coeff_cf (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (a : σ →₀ ℕ) : (cf ℓ F).coeff a = ℓ (F.coeff a) := by
  classical
  simp only [cf, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

theorem cf_add (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) : cf ℓ (F + G) = cf ℓ F + cf ℓ G := by
  ext a; simp only [coeff_cf, MvPolynomial.coeff_add, map_add]

theorem cf_zero (ℓ : L →ₗ[K] K) : cf ℓ (0 : MvPolynomial σ L) = 0 := by
  ext a; rw [coeff_cf]; exact ℓ.map_zero

theorem cf_monomial (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) : cf ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b; rw [coeff_cf, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact ℓ.map_zero

/-- `ℓ(F · G) = F · ℓ(G)` for `F` over `K`. -/
theorem cf_map_mul (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    cf ℓ (map (algebraMap K L) F * G) = F * cf ℓ G := by
  classical
  ext b
  rw [coeff_cf, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_cf, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- `ℓ` commutes with monomial maps `x^a ↦ x^(f a)`. -/
theorem cf_monomial_map {τ : Type} (ℓ : L →ₗ[K] K) (fK : MvPolynomial σ K →+ MvPolynomial τ K)
    (fL : MvPolynomial σ L →+ MvPolynomial τ L) (g : (σ →₀ ℕ) → (τ →₀ ℕ))
    (hK : ∀ a c, fK (monomial a c) = monomial (g a) c) (hL : ∀ a c, fL (monomial a c) = monomial (g a) c)
    (h : MvPolynomial σ L) : cf ℓ (fL h) = fK (cf ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c => rw [hL, cf_monomial, cf_monomial, hK]
  | add f g hf hg => rw [map_add, cf_add, hf, hg, cf_add, map_add]

end Coeffwise

section BaseChange
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The identity Witt point is defined over the integers: it commutes with base change. -/
theorem map_aevalIdentity_C (l : ι) :
    WittVector.map (map (map (algebraMap K L)) : idealMvPowerSeries (idealMvPowerSeries K dep) dep →+* _)
      (Pt.map (C : idealMvPowerSeries K dep →+* _) (aevalIdentity p dep K) l) =
      Pt.map (C : idealMvPowerSeries L dep →+* _) (aevalIdentity p dep L) l := by
  refine WittVector.ext fun i => ?_
  rw [WittVector.map_coeff, pt_map_apply, pt_map_apply, WittVector.map_coeff, WittVector.map_coeff,
    aevalIdentity_coeff, aevalIdentity_coeff]
  split_ifs
  · rw [map_C]; congr 1; exact map_X _ _
  · simp

theorem map_aevalIdentity_X (l : ι) :
    WittVector.map (map (map (algebraMap K L)) : idealMvPowerSeries (idealMvPowerSeries K dep) dep →+* _)
      (aevalIdentity p dep (idealMvPowerSeries K dep) l) = aevalIdentity p dep (idealMvPowerSeries L dep) l := by
  refine WittVector.ext fun i => ?_
  rw [WittVector.map_coeff, aevalIdentity_coeff, aevalIdentity_coeff]
  split_ifs
  · exact map_X _ _
  · simp

/-- **Taylor expansion commutes with base change.** -/
theorem irb_map (Q : idealMvPowerSeries K dep) :
    isRelPrimeBind p dep L (map (algebraMap K L) Q) = map (map (algebraMap K L)) (isRelPrimeBind p dep K Q) := by
  have key : (isRelPrimeBind p dep L).toRingHom.comp (map (algebraMap K L)) =
      (map (map (algebraMap K L)) : idealMvPowerSeries (idealMvPowerSeries K dep) dep →+*
        idealMvPowerSeries (idealMvPowerSeries L dep) dep).comp (isRelPrimeBind p dep K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro k
      show isRelPrimeBind p dep L (map (algebraMap K L) (C k)) =
        map (map (algebraMap K L)) (isRelPrimeBind p dep K (C k))
      have e : ∀ (R : Type) [Field R] (c : R), isRelPrimeBind p dep R (C c) = C (C c) := fun R _ c => by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      rw [map_C, e, e, map_C, map_C]
    · intro v
      show isRelPrimeBind p dep L (map (algebraMap K L) (X v)) =
        map (map (algebraMap K L)) (isRelPrimeBind p dep K (X v))
      rw [map_X, isRelPrimeBind_def, isRelPrimeBind_def, ev_def, ev_def, aeval_X, aeval_X, Pi.add_apply, Pi.add_apply,
        ← WittVector.map_coeff, map_add, map_aevalIdentity_C, map_aevalIdentity_X]
  exact congrArg (fun f => f Q) key

theorem D_map (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    D p L I (map (algebraMap K L) Q) = map (algebraMap K L) (D p K I Q) := by
  rw [D_apply, D_apply, irb_map, coeff_map]

/-- `ℓ` maps the derivative ideal of `Q` over `L` into the one over `K`. -/
theorem cf_mem_idealDep (ℓ : L →ₗ[K] K) {c : ℝ} {Q : idealMvPowerSeries K dep} {x : idealMvPowerSeries L dep}
    (hx : x ∈ idealDep p c (map (algebraMap K L) Q)) : cf ℓ x ∈ idealDep p c Q := by
  suffices h : ∀ G : idealMvPowerSeries L dep, cf ℓ (G * x) ∈ idealDep p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [D_map, mul_comm, cf_map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero => intro G; rw [mul_zero, cf_zero]; exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, cf_add]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

end BaseChange

/-- **Descent from the algebraic closure** (the release's `algebraicClosureCharP`). -/
theorem closure_descent : FactorialConditionMonicCondition_2 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ hγN
  classical
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ submoduleDep_2 p _ L 1 γ := by
    have h : Q ∈ restrictSupport K {a | asIdealEqP p 1 a = γ} := hγ
    show map (algebraMap K L) Q ∈ restrictSupport L {a | asIdealEqP p 1 a = γ}
    rw [mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 h
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' hγN
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨cf ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← coeff_cf, e]; rfl
  · rw [coeff_cf, e, map_zero]
  · have hmono : ∀ (R : Type) [Field R] (a : Fin r →₀ ℕ) (c : R),
        grpOver p (depInProof r (m + 1)) R (monomial a c) = monomial (Finsupp.mapDomain emb0 ((p ^ m) • a)) c := by
      intro R _ a c
      rw [grpOver_eq, expand_monomial, rename_monomial]
    have e : cf ℓ (grpOver p (depInProof r (m + 1)) L h) = grpOver p (depInProof r (m + 1)) K (cf ℓ h) :=
      cf_monomial_map ℓ (grpOver p (depInProof r (m + 1)) K).toAddMonoidHom
        (grpOver p (depInProof r (m + 1)) L).toAddMonoidHom _ (hmono K) (hmono L) h
    rw [← e]
    exact cf_mem_idealDep K L ℓ hmem

end OwnAbc.Step3
