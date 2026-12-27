import OwnAbc.S03G1

/-!
# Step 3a: iterating the one-digit removal (E3 from E1 and E2)

Status: **ours, given E1 and E2** (the release's `PrimeInfiniteCondition_4` and `PrimeIsAlgClosedCondition_5`, taken
as hypotheses). `step3-math.md`, §3.

Start from `S` = all digits, where `Q = D_0 Q ∈ idealDep(0, Q)`. Remove a higher digit of maximal level, which keeps
`S` closed downwards in each variable; each removal costs `2δ` in the ideal (E2). After the `rm` higher digits are gone,
one more application of E1 on the level-0 digits gives `R`.
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing

section DZero
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [Field K]

/-- `D_0` is the identity: the constant term of `Q(x + T)` in `T` is `Q(x)`. -/
theorem D_zero (Q : idealMvPowerSeries K dep) : D p K 0 Q = Q := by
  classical
  set A := idealMvPowerSeries K dep
  let f : MvPolynomial (elimInr dep) A →ₐ[K] A := (aeval fun _ => (0 : A)).restrictScalars K
  have hf : ∀ g : MvPolynomial (elimInr dep) A, f g = g.coeff 0 := by
    intro g
    show aeval (fun _ => (0 : A)) g = _
    rw [← Pi.zero_def, MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply,
      MvPolynomial.constantCoeff_eq]
  have hz : Pt.map (f : MvPolynomial (elimInr dep) A →+* A)
      (Pt.map (C : A →+* MvPolynomial (elimInr dep) A) (aevalIdentity p dep K) + aevalIdentity p dep A) =
      aevalIdentity p dep K := by
    funext l
    simp only [Pt.map, Pi.add_apply, map_add]
    have h1 : WittVector.map (f : MvPolynomial (elimInr dep) A →+* A)
        (WittVector.map (C : A →+* MvPolynomial (elimInr dep) A) (aevalIdentity p dep K l)) = aevalIdentity p dep K l := by
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, WittVector.map_coeff]; erw [hf]; rw [coeff_C, if_pos rfl]
    have h2 : WittVector.map (f : MvPolynomial (elimInr dep) A →+* A) (aevalIdentity p dep A l) = 0 := by
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]; erw [hf]; rw [aevalIdentity_coeff, WittVector.zero_coeff]
      split_ifs
      · exact MvPolynomial.coeff_zero_X _
      · simp
    rw [h1, h2, add_zero]
  have hdef : ∀ P, isRelPrimeBind p dep K P = ev K dep (Pt.map (C : A →+* MvPolynomial (elimInr dep) A)
      (aevalIdentity p dep K) + aevalIdentity p dep A) P := fun _ => rfl
  rw [D_apply, ← hf, hdef, ← Encoding.ev_map, hz, ev_aevalIdentity, Algebra.algebraMap_self,
    MvPolynomial.map_id]

theorem self_mem_idealDep [Fintype ι] [DecidableEq ι] (Q : idealMvPowerSeries K dep) {c : ℝ} (hc : 0 ≤ c) :
    Q ∈ idealDep p c Q := by
  refine Ideal.subset_span ⟨0, ?_, (D_zero K Q).symm⟩
  rw [asIdealEqP_eq, wt_zero]; exact hc

end DZero

section Count

/-- Finiteness of the digits, by our own injection (not the release's instance). -/
instance (priority := high) finite_elimInr (r n : ℕ) : Finite (elimInr (depInProof r n)) :=
  Finite.of_injective (fun v : elimInr (depInProof r n) => (v.1.1, (⟨v.1.2, v.2⟩ : Fin n))) (by
    intro a b h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2))

/-- The higher digits: `r m` of them. -/
theorem ncard_higher (r m : ℕ) :
    ({v : elimInr (depInProof r (m + 1)) | v.1.2 = 0}ᶜ).ncard = r * m := by
  rw [← Nat.card_coe_set_eq]
  have e : ({v : elimInr (depInProof r (m + 1)) | v.1.2 = 0}ᶜ : Set _) ≃ Fin r × Fin m :=
    { toFun := fun v => (v.1.1.1, ⟨v.1.1.2 - 1, by
          have h1 := v.1.2; have h2 : v.1.1.2 ≠ 0 := v.2
          simp only [depInProof] at h1; omega⟩)
      invFun := fun x => ⟨⟨(x.1, x.2.1 + 1), by simp only [depInProof]; omega⟩, Nat.succ_ne_zero _⟩
      left_inv := by
        intro v
        have h2 : v.1.1.2 ≠ 0 := v.2
        apply Subtype.ext; apply Subtype.ext
        simp only
        ext
        · rfl
        · simp only; omega
      right_inv := by intro x; simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_fin]

end Count

section Iterate

/-- Removing a higher digit of maximal level keeps the support closed downwards. -/
theorem elimInr_diff {r n : ℕ} {S : Set (elimInr (depInProof r n))} (hS : ElimInrCondition S)
    {y : elimInr (depInProof r n)} (hy0 : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v | v.1.2 = 0}, v.1.2 ≤ y.1.2) : ElimInrCondition (S \ {y}) := by
  intro v hv u hu hle
  refine ⟨hS v hv.1 u hu hle, fun huy => ?_⟩
  rw [Set.mem_singleton_iff] at huy
  subst huy
  have hvS : v ∈ S \ {v | v.1.2 = 0} := ⟨hv.1, fun h => hy0 (by simp only [Set.mem_setOf_eq] at h; omega)⟩
  have := hmax v hvS
  exact hv.2 (Set.mem_singleton_iff.2 (Subtype.ext (Prod.ext hu.symm (by omega))))

/-- **E3 from E1 and E2.** -/
theorem e3_of (hE1 : PrimeInfiniteCondition_4) (hE2 : PrimeIsAlgClosedCondition_5) : PrimeIsAlgClosedCondition_2 := by
  intro p _ K _ _ _ r m Q γ δ e hQ hQγ hδ hδγ hγe hp
  set L0 : Set (elimInr (depInProof r (m + 1))) := {v | v.1.2 = 0} with hL0
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at hγe; omega
    · exact h
  have claim : ∀ k (S : Set (elimInr (depInProof r (m + 1)))), ElimInrCondition S → L0 ⊆ S →
      (S \ L0).ncard = k → Sᶜ.ncard + k = r * m → ∀ c : ℝ, SupportedCondition (idealDep p c Q) S →
      SupportedCondition (idealDep p (c + 2 * k * δ) Q) L0 := by
    intro k
    induction k with
    | zero =>
      intro S _ hL0S hk _ c hc
      have hsub : S ⊆ L0 := by
        have := (Set.ncard_eq_zero (Set.toFinite _)).1 hk
        intro v hv; by_contra hn; exact (Set.eq_empty_iff_forall_notMem.1 this) v ⟨hv, hn⟩
      rw [Set.Subset.antisymm hsub hL0S] at hc
      rw [show c + 2 * ((0 : ℕ) : ℝ) * (δ : ℝ) = c by push_cast; ring]
      exact hc
    | succ k ih =>
      intro S hS hL0S hk hcard c hc
      have hne : (S \ L0).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨y, hy, hmax⟩ := Set.exists_max_image (S \ L0) (fun v => v.1.2) (Set.toFinite _) hne
      have hy0 : y.1.2 ≠ 0 := hy.2
      have hS' := elimInr_diff hS hy0 hmax
      have hL0S' : L0 ⊆ S \ {y} := fun x hx => ⟨hL0S hx, fun h => hy.2 (by rw [Set.mem_singleton_iff] at h; rw [← h]; exact hx)⟩
      have hk' : ((S \ {y}) \ L0).ncard = k := by
        rw [Set.diff_diff_comm, Set.ncard_diff_singleton_of_mem hy, hk]; rfl
      have hcomp : (S \ {y})ᶜ = insert y Sᶜ := by
        ext v; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, not_and, not_not]
        tauto
      have hcard' : (S \ {y})ᶜ.ncard + k = r * m := by
        rw [hcomp, Set.ncard_insert_of_notMem (fun h => h hy.1 : y ∉ Sᶜ)]; omega
      have hpS : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p := by
        refine le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega : Sᶜ.ncard ≤ r * m))
          (Nat.pow_le_pow_right he1 (by omega : Sᶜ.ncard + 1 ≤ r * m))) ?_
        exact hp
      have h2 := hE2 p K r m S y Q c γ δ e hS hy0 hQγ hδ hδγ hγe hpS hc
      have := ih (S \ {y}) hS' hL0S' hk' hcard' (c + 2 * δ) h2
      rw [show c + 2 * ((k + 1 : ℕ) : ℝ) * (δ : ℝ) = c + 2 * δ + 2 * k * δ by push_cast; ring]
      exact this
  have h0 : SupportedCondition (idealDep p 0 Q) Set.univ :=
    ⟨Q, self_mem_idealDep K Q le_rfl, hQ, by rw [supported_univ]; trivial⟩
  have hcount := ncard_higher r m
  have hL := claim (r * m) Set.univ (fun _ _ _ _ _ => trivial) (Set.subset_univ _)
    (by rw [← Set.compl_eq_univ_diff]; exact hcount) (by simp) 0 h0
  have hL0 : ElimInrCondition L0 := by
    intro v hv u _ hle; simp only [hL0, Set.mem_setOf_eq] at hv ⊢; omega
  obtain ⟨ρ, R, hρ, hR0, hRL, hRI, hRw⟩ := hE1 p K r m L0 Q _ γ δ e hL0 hQγ hδ hδγ hγe hL
  rw [hcount] at hRw
  refine ⟨ρ, R, hρ, hR0, hRL, ?_, hRw⟩
  rw [show ((2 * ((r : ℝ) * (m : ℝ)) + 1) * (δ : ℝ)) = 0 + 2 * ((r * m : ℕ) : ℝ) * δ + δ by push_cast; ring]
  exact hRI

end Iterate

end OwnAbc.Step3
