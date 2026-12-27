import OwnAbc.S03Descent

/-!
# Step 3, E2: four small inputs

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, §3 (E2) and §5.

* **T5** (`PrimeIdealCondition`): if `idealDep(c + δ, Q) ≤ q` and `R ∈ idealDep(c, Q)^ρ`, then `D_I R ∈ q` for
  `wt I ≤ ρδ`. This is `D_mem_pow`.
* **Derivatives keep supports closed downwards** (`PrimeSupportedCondition`): digit `i` of a Witt sum only reads digits
  `≤ i`, so if `S` is closed downwards in each Witt variable, `D_I` maps `K[S]` to `K[S]`.
* **Factors of an `S`-supported polynomial are `S`-supported** (`MvPolynomialSupportedCondition`): degrees in a variable
  add over a domain.
* **Extreme weights add** (`IsDomainMvPolynomialCondition`): over a domain, the top weight components of `F` and `G`
  multiply to the top weight component of `FG`, which is nonzero; same for the bottom (negate the weights).
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing

/-- **T5.** -/
theorem t5 : PrimeIdealCondition := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR I hI
  obtain ⟨k, rfl⟩ : ∃ k, ρ = k + 1 := ⟨ρ - 1, by omega⟩
  refine hq (D_mem_pow (p := p) K 1 (fun _ => zero_le_one) Q k hR ?_)
  push_cast at hI ⊢; linarith

section Supp
variable {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] {r n : ℕ}

local notation "Vr" => elimInr (depInProof r n)
local notation "Rr" => idealMvPowerSeries K (depInProof r n)

/-- **Derivatives keep supports that are closed downwards.** -/
theorem D_supported (S : Set Vr) (hS : ElimInrCondition S) (I : ProjectiveVarietiesCondition (depInProof r n))
    {F : Rr} (hF : F ∈ supported K S) : D p K I F ∈ supported K S := by
  classical
  set A := supported K S
  set B := (mapAlgHom (σ := Vr) (A.val)).range
  have hB : ∀ P ∈ B, ∀ J, P.coeff J ∈ A := by
    rintro _ ⟨P', rfl⟩ J
    show (mapAlgHom (σ := Vr) A.val P').coeff J ∈ A
    rw [mapAlgHom_apply, coeff_map]
    exact (P'.coeff J).2
  have hC : ∀ u ∈ S, (C (X u) : MvPolynomial Vr Rr) ∈ B := fun u hu =>
    ⟨C ⟨X u, X_mem_supported.2 hu⟩, by
      show mapAlgHom (σ := Vr) A.val (C ⟨X u, X_mem_supported.2 hu⟩) = _
      rw [mapAlgHom_apply, map_C]; rfl⟩
  have hX : ∀ u : Vr, (X u : MvPolynomial Vr Rr) ∈ B := fun u => ⟨X u, by
    show mapAlgHom (σ := Vr) A.val (X u) = _
    rw [mapAlgHom_apply, map_X]⟩
  have hgen : ∀ v ∈ S, isRelPrimeBind p (depInProof r n) K (X v) ∈ B := by
    intro v hv
    rw [isRelPrimeBind_def, ev_def, aeval_X, Pi.add_apply]
    set i := v.1.2
    rw [add_agree (p := p) (m := i + 1) (a' := trunc p (i + 1) (Pt.map (C : Rr →+* _) (aevalIdentity p (depInProof r n) K) v.1.1))
      (b' := trunc p (i + 1) (aevalIdentity p (depInProof r n) (idealMvPowerSeries K (depInProof r n)) v.1.1))
      (fun j hj => by simp only [trunc, WittVector.coeff_mk, if_pos hj]) (fun j hj => by simp only [trunc, WittVector.coeff_mk, if_pos hj]) i (Nat.lt_succ_self i)]
    rw [WittVector.add_coeff]
    refine aeval_int_mem B.toSubring _ (fun x => ?_) _
    obtain ⟨b, j⟩ := x
    have hmem : ∀ h : j < depInProof r n v.1.1, j < i + 1 → (⟨(v.1.1, j), h⟩ : Vr) ∈ S := fun h hj =>
      hS v hv _ rfl (by show j ≤ v.1.2; omega)
    fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, Function.uncurry_apply_pair, Matrix.cons_val_zero]
      show (if j < i + 1 then _ else 0) ∈ _
      split_ifs with hj
      · rw [pt_map_apply, WittVector.map_coeff, aevalIdentity_coeff]
        split_ifs with h
        · exact hC _ (hmem h hj)
        · rw [map_zero]; exact zero_mem _
      · exact zero_mem _
    · simp only [Fin.mk_one, Fin.isValue, Function.uncurry_apply_pair, Matrix.cons_val_one]
      show (if j < i + 1 then _ else 0) ∈ _
      split_ifs with hj
      · rw [aevalIdentity_coeff]
        split_ifs with h
        · exact hX _
        · exact zero_mem _
      · exact zero_mem _
  have hall : isRelPrimeBind p (depInProof r n) K F ∈ B := by
    have hF' : F ∈ Algebra.adjoin K (X '' S) := by rw [← supported_eq_adjoin_X]; exact hF
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun k => ?_) (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun x y _ _ hx hy => by rw [map_mul]; exact mul_mem hx hy) hF'
    · obtain ⟨v, hv, rfl⟩ := hx
      exact hgen v hv
    · rw [AlgHom.commutes]; exact B.algebraMap_mem k
  rw [D_apply]
  exact hB _ hall I

theorem dsupp : PrimeSupportedCondition := fun _ _ K _ _ _ S hS I _ hF => D_supported K S hS I hF

end Supp

/-- **Factors of an `S`-supported polynomial are `S`-supported.** -/
theorem dvd_supported : MvPolynomialSupportedCondition := by
  intro σ K _ S F R hR hRS hdvd
  obtain ⟨G, rfl⟩ := hdvd
  have hF : F ≠ 0 := left_ne_zero_of_mul hR
  have hG : G ≠ 0 := right_ne_zero_of_mul hR
  rw [mem_supported] at hRS ⊢
  intro v hv
  apply hRS
  rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hv ⊢
  rw [degreeOf_mul_eq hF hG]
  omega

section Extreme
variable {σ A : Type} [CommRing A] [IsDomain A] (w : σ → ℝ)

theorem coeff_mul_eq_zero_of_lt {X Y : MvPolynomial σ A} {α β : ℝ}
    (hX : ∀ d ∈ X.support, Finsupp.weight w d ≤ α) (hY : ∀ e ∈ Y.support, Finsupp.weight w e ≤ β)
    (hlt : (∀ d ∈ X.support, Finsupp.weight w d < α) ∨ ∀ e ∈ Y.support, Finsupp.weight w e < β)
    {c : σ →₀ ℕ} (hc : Finsupp.weight w c = α + β) : (X * Y).coeff c = 0 := by
  classical
  by_contra h
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.1 (support_mul X Y (mem_support_iff.2 h))
  rw [map_add] at hc
  rcases hlt with h1 | h1
  · linarith [h1 d hd, hY e he]
  · linarith [hX d hd, h1 e he]

/-- The top weight component of `F * G` is the product of the top components. -/
theorem exists_top (F G : MvPolynomial σ A) {a b : σ →₀ ℕ} (ha : a ∈ F.support) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, Finsupp.weight w a + Finsupp.weight w b ≤ Finsupp.weight w c := by
  classical
  obtain ⟨a', ha', hmaxa⟩ := F.support.exists_max_image (Finsupp.weight w) ⟨a, ha⟩
  obtain ⟨b', hb', hmaxb⟩ := G.support.exists_max_image (Finsupp.weight w) ⟨b, hb⟩
  set α := Finsupp.weight w a'
  set β := Finsupp.weight w b'
  set Ft := weightedHomogeneousComponent w α F
  set Gt := weightedHomogeneousComponent w β G
  have hcF : ∀ d, Ft.coeff d = if Finsupp.weight w d = α then F.coeff d else 0 := fun d => by
    rw [coeff_weightedHomogeneousComponent]
  have hcG : ∀ d, Gt.coeff d = if Finsupp.weight w d = β then G.coeff d else 0 := fun d => by
    rw [coeff_weightedHomogeneousComponent]
  have hFt : Ft ≠ 0 := fun h => by
    have := hcF a'; rw [h, if_pos rfl] at this; exact mem_support_iff.1 ha' (this.symm.trans rfl)
  have hGt : Gt ≠ 0 := fun h => by
    have := hcG b'; rw [h, if_pos rfl] at this; exact mem_support_iff.1 hb' (this.symm.trans rfl)
  have hP : Ft * Gt ≠ 0 := mul_ne_zero hFt hGt
  have hhom : IsWeightedHomogeneous w (Ft * Gt) (α + β) :=
    (weightedHomogeneousComponent_isWeightedHomogeneous α F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous β G)
  obtain ⟨c, hc⟩ := ne_zero_iff.1 hP
  have hwc : Finsupp.weight w c = α + β := hhom hc
  -- the rest has weight below the top
  have hFle : ∀ d ∈ F.support, Finsupp.weight w d ≤ α := fun d hd => hmaxa d hd
  have hGle : ∀ e ∈ G.support, Finsupp.weight w e ≤ β := fun e he => hmaxb e he
  have hF'lt : ∀ d ∈ (F - Ft).support, Finsupp.weight w d < α := by
    intro d hd
    rw [mem_support_iff, coeff_sub, hcF] at hd
    split_ifs at hd with h
    · exact absurd (sub_self _) hd
    · rw [sub_zero] at hd; exact lt_of_le_of_ne (hFle d (mem_support_iff.2 hd)) h
  have hG'lt : ∀ e ∈ (G - Gt).support, Finsupp.weight w e < β := by
    intro e he
    rw [mem_support_iff, coeff_sub, hcG] at he
    split_ifs at he with h
    · exact absurd (sub_self _) he
    · rw [sub_zero] at he; exact lt_of_le_of_ne (hGle e (mem_support_iff.2 he)) h
  have hFtle : ∀ d ∈ Ft.support, Finsupp.weight w d ≤ α := fun d hd => by
    rw [mem_support_iff, hcF] at hd; split_ifs at hd with h
    · exact h.le
    · exact absurd rfl hd
  have hGtle : ∀ e ∈ Gt.support, Finsupp.weight w e ≤ β := fun e he => by
    rw [mem_support_iff, hcG] at he; split_ifs at he with h
    · exact h.le
    · exact absurd rfl he
  have hsplit : F * G = Ft * Gt + (Ft * (G - Gt) + (F - Ft) * Gt + (F - Ft) * (G - Gt)) := by ring
  have hcoeff : (F * G).coeff c = (Ft * Gt).coeff c := by
    rw [hsplit, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      coeff_mul_eq_zero_of_lt w hFtle (fun e he => (hG'lt e he).le) (Or.inr hG'lt) hwc,
      coeff_mul_eq_zero_of_lt w (fun d hd => (hF'lt d hd).le) hGtle (Or.inl hF'lt) hwc,
      coeff_mul_eq_zero_of_lt w (fun d hd => (hF'lt d hd).le) (fun e he => (hG'lt e he).le) (Or.inl hF'lt) hwc]
    ring
  refine ⟨c, mem_support_iff.2 (by rw [hcoeff]; exact hc), ?_⟩
  rw [hwc]
  exact add_le_add (hmaxa a ha) (hmaxb b hb)

end Extreme

theorem weight_neg {σ : Type} (w : σ → ℝ) (c : σ →₀ ℕ) : Finsupp.weight (fun s => -w s) c = -Finsupp.weight w c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_neg]

/-- **Extreme weights add.** -/
theorem extreme : IsDomainMvPolynomialCondition := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨?_, exists_top w F G ha hb⟩
  obtain ⟨c, hc, h⟩ := exists_top (fun s => -w s) F G ha hb
  rw [weight_neg, weight_neg, weight_neg] at h
  exact ⟨c, hc, by linarith⟩

end OwnAbc.Step3
