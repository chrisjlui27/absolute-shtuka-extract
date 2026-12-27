import OwnAbc.S03E2Factor

/-!
# Step 3, E2: the resultant step (`MvPolynomialIrreducibleCondition`)

Status: **ours** (Mathlib, including its resultants and Gauss's lemma). `step3-math.md`, §3 (E2), step 6.

`F` irreducible in `K[S]`, `F ∤ G`. If `F` does not use `y`, take `H = F`. Otherwise view `F, G` as polynomials in `y`
over `B = K[S ∖ y]`. `F` is irreducible of positive degree, hence primitive, hence (Gauss) irreducible over
`Frac(B)`, where it does not divide `G` either; so `F, G` are coprime over `Frac(B)` and their resultant `Res ∈ B` is
nonzero. And `Res = F P + G Q` (Sylvester). So `H = Res` works.
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial
open Arithmetic.WittCoordinateVanishing

section Core
variable {σ K : Type} [Field K] [DecidableEq σ]

/-- The resultant in one variable `y` of an irreducible `F` using `y` and a `G` it does not divide: a nonzero element
of `(F, G)` without `y`. -/
theorem resultant_core (y : σ) {F G : MvPolynomial σ K} (hF : Irreducible F) (hy : degreeOf y F ≠ 0)
    (hFG : ¬ F ∣ G) : ∃ H ∈ Ideal.span {F, G}, H ≠ 0 ∧ degreeOf y H = 0 := by
  classical
  set T := {b // b ≠ y}
  let e : MvPolynomial σ K ≃ₐ[K] Polynomial (MvPolynomial T K) :=
    (renameEquiv K (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft K T)
  have he : ∀ P, e P = optionEquivLeft K T (rename (Equiv.optionSubtypeNe y).symm P) := fun P => rfl
  have hdeg : ∀ P, (e P).natDegree = degreeOf y P := fun P => by rw [he, ← degreeOf_eq_natDegree]
  set f := e F
  set g := e G
  have hf : Irreducible f := (MulEquiv.irreducible_iff (f := e.toMulEquiv)).2 hF
  have hf0 : f.natDegree ≠ 0 := by rw [hdeg]; exact hy
  have hprim : f.IsPrimitive := hf.isPrimitive hf0
  set L := FractionRing (MvPolynomial T K)
  have hfL : Irreducible (f.map (algebraMap _ L)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := L)).1 hf
  have hndvd : ¬ f.map (algebraMap _ L) ∣ g.map (algebraMap _ L) := by
    intro h
    have h1 : f ∣ g := (hprim.dvd_iff_fraction_map_dvd_fraction_map (K := L)).2 h
    apply hFG
    have := map_dvd e.symm.toRingHom h1
    simpa [f, g] using this
  have hcop : IsCoprime (f.map (algebraMap _ L)) (g.map (algebraMap _ L)) :=
    (Irreducible.coprime_iff_not_dvd hfL).2 hndvd
  have hinj : Function.Injective (algebraMap (MvPolynomial T K) L) := IsFractionRing.injective _ _
  have hRes : Polynomial.resultant f g ≠ 0 := by
    intro h
    have h1 := Polynomial.resultant_map_map f g f.natDegree g.natDegree (algebraMap _ L)
    rw [h, map_zero] at h1
    rw [← Polynomial.natDegree_map_eq_of_injective hinj f, ← Polynomial.natDegree_map_eq_of_injective hinj g] at h1
    exact ((Polynomial.resultant_eq_zero_iff.1 h1).2 hcop)
  obtain ⟨P, Q, -, -, hPQ⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hf0)
  refine ⟨e.symm (Polynomial.C (Polynomial.resultant f g)), ?_, ?_, ?_⟩
  · rw [← hPQ, map_add, map_mul, map_mul]
    simp only [f, g, AlgEquiv.symm_apply_apply]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · intro h
    apply hRes
    have := congrArg e h
    rw [AlgEquiv.apply_symm_apply, map_zero] at this
    exact Polynomial.C_eq_zero.1 this
  · rw [← hdeg, AlgEquiv.apply_symm_apply, Polynomial.natDegree_C]

end Core

theorem isUnit_of_rename {σ τ K : Type} [Field K] {f : σ → τ} (hf : Function.Injective f) {a : MvPolynomial σ K}
    (ha : IsUnit (rename f a)) : IsUnit a := by
  obtain ⟨c, hc, h⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 ha
  have : a = C c := rename_injective f hf (by rw [h, rename_C])
  rw [this]; exact hc.map C

/-- **The resultant step** (no finiteness needed). -/
theorem resultant_step' {σ K : Type} [Field K] (S : Set σ) (y : σ) (F G : MvPolynomial σ K) (hF : Irreducible F)
    (hFS : F ∈ supported K S) (hGS : G ∈ supported K S) (hFG : ¬ F ∣ G) :
    ∃ H ∈ Ideal.span {F, G}, H ≠ 0 ∧ H ∈ supported K (S \ {y}) := by
  classical
  by_cases hy : degreeOf y F = 0
  · refine ⟨F, Ideal.subset_span (by simp), hF.ne_zero, ?_⟩
    rw [mem_supported] at hFS ⊢
    intro v hv
    refine ⟨hFS hv, fun h => ?_⟩
    rw [Set.mem_singleton_iff] at h
    subst h
    exact (mem_vars_iff_degreeOf_ne_zero.1 hv) hy
  · have hyS : y ∈ S := (mem_supported.1 hFS) (mem_vars_iff_degreeOf_ne_zero.2 hy)
    rw [supported_eq_range_rename] at hFS hGS
    obtain ⟨F₀, rfl⟩ := hFS
    obtain ⟨G₀, rfl⟩ := hGS
    have hinj : Function.Injective (Subtype.val : S → σ) := Subtype.val_injective
    set ι := (rename (Subtype.val : S → σ) : MvPolynomial S K →ₐ[K] MvPolynomial σ K)
    have hF₀ : Irreducible F₀ := by
      refine ⟨fun h => hF.not_isUnit (h.map ι), fun a b hab => ?_⟩
      have := hF.isUnit_or_isUnit (show ι F₀ = ι a * ι b by rw [hab, map_mul])
      exact this.imp (isUnit_of_rename hinj) (isUnit_of_rename hinj)
    have hFG₀ : ¬ F₀ ∣ G₀ := fun h => hFG (map_dvd ι h)
    have hy₀ : degreeOf ⟨y, hyS⟩ F₀ ≠ 0 := by
      rwa [← degreeOf_rename_of_injective hinj]
    obtain ⟨H₀, hH₀, hH₀0, hH₀y⟩ := resultant_core ⟨y, hyS⟩ hF₀ hy₀ hFG₀
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hH₀
    refine ⟨ι H₀, Ideal.mem_span_pair.2 ⟨ι a, ι b, by rw [← hab, map_add, map_mul, map_mul]; rfl⟩, ?_, ?_⟩
    · intro h; exact hH₀0 (rename_injective _ hinj (by rw [map_zero]; exact h))
    · rw [mem_supported]
      intro v hv
      have := vars_rename (Subtype.val : S → σ) H₀ hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 this
      refine ⟨u.2, fun h => ?_⟩
      rw [Set.mem_singleton_iff] at h
      have hu' : u = ⟨y, hyS⟩ := Subtype.ext h
      rw [hu'] at hu
      exact (mem_vars_iff_degreeOf_ne_zero.1 hu) hH₀y

/-- **The resultant step.** -/
theorem resultant_step : MvPolynomialIrreducibleCondition := fun _ _ _ _ S y F G hF hFS hGS hFG =>
  resultant_step' S y F G hF hFS hGS hFG

end OwnAbc.Step3
