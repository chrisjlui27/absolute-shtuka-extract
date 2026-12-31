import OwnAbc.S09DualSumMem

/-!
# Step 9, duality part 12: the algebra of exact (rational) restrictions

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §10.

`S ≼ T` (`IsRationalTensorRestriction`): `S = (⊗_v A_v) T` for rational matrices. Reindexing along leg-wise maps,
composition, Kronecker products, zero, scalars, the unit, and pushing labels all respect `≼`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

variable {V : Type} {X Y W X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (W v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

/-- Reindexing along leg-wise maps is a restriction. -/
theorem rs_reindex (g : ∀ v, X v → Y v) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ x, S x = T fun v => g v (x v)) : IsRationalTensorRestriction S T := by
  classical
  refine ⟨fun v a b => if g v a = b then 1 else 0, fun x => ?_⟩
  unfold applyTensorMaps
  rw [Fintype.sum_eq_single (fun v => g v (x v)), h x]
  · simp
  · intro y hy
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [Ne.symm hv]), zero_mul]

theorem rs_refl (S : (∀ v, X v) → ℚ) : IsRationalTensorRestriction S S :=
  rs_reindex (fun _ a => a) fun _ => rfl

theorem rs_trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, W v) → ℚ}
    (h : IsRationalTensorRestriction S T) (h' : IsRationalTensorRestriction T U) :
    IsRationalTensorRestriction S U := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v a c => ∑ b, A v a b * B v b c, fun x => ?_⟩
  rw [hA x]
  unfold applyTensorMaps
  simp only [hB, applyTensorMaps, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_univ_sum, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib]
  ring

theorem rs_kron {S : (∀ v, X v) → ℚ} {S' : (∀ v, Y v) → ℚ} {T : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : IsRationalTensorRestriction S S') (h' : IsRationalTensorRestriction T T') :
    IsRationalTensorRestriction (tensorKroneckerProduct S T) (tensorKroneckerProduct S' T') := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v a b => A v a.1 b.1 * B v a.2 b.2, fun x => ?_⟩
  unfold tensorKroneckerProduct
  rw [hA, hB]
  unfold applyTensorMaps
  rw [← Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm
    (fun p : (∀ v, Y v) × (∀ v, Y' v) => (∏ v, (A v (x v).1 (p.1 v) * B v (x v).2 (p.2 v))) *
      (S' p.1 * T' p.2)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y₂ _ => ?_
  rw [prod_mul_distrib]
  ring

theorem rs_zero [Nonempty V] (T : (∀ v, Y v) → ℚ) : IsRationalTensorRestriction (0 : (∀ v, X v) → ℚ) T := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨fun _ _ _ => 0, fun x => ?_⟩
  unfold applyTensorMaps
  simp only [Pi.zero_apply]
  refine (sum_eq_zero fun y _ => ?_).symm
  rw [prod_eq_zero (mem_univ v₀) rfl, zero_mul]

/-- Scalar multiples are restrictions. -/
theorem rs_smul (v₀ : V) (c : ℚ) (S : (∀ v, X v) → ℚ) :
    IsRationalTensorRestriction (fun x => c * S x) S := by
  classical
  refine ⟨fun v a b => (if v = v₀ then c else 1) * (if a = b then 1 else 0), fun x => ?_⟩
  unfold applyTensorMaps
  rw [Fintype.sum_eq_single x]
  · rw [prod_mul_distrib, Finset.prod_ite_eq' univ v₀ (fun _ => c)]
    simp
  · intro y hy
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [Ne.symm hv]), zero_mul]

theorem rs_smul' (v₀ : V) {c : ℚ} (hc : c ≠ 0) (S : (∀ v, X v) → ℚ) :
    IsRationalTensorRestriction S (fun x => c * S x) := by
  have h := rs_smul v₀ c⁻¹ (fun x => c * S x)
  have e : (fun x => c⁻¹ * (c * S x)) = S := funext fun x => by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [e] at h
  exact h

/-- The unit tensor is a restriction of any nonzero tensor. -/
theorem rs_unit (v₀ : V) {T : (∀ v, Y v) → ℚ} {t : ∀ v, Y v} (ht : T t ≠ 0) :
    IsRationalTensorRestriction (fun _ : ∀ _ : V, Unit => (1 : ℚ)) T := by
  classical
  refine ⟨fun v _ b => (if v = v₀ then (T t)⁻¹ else 1) * (if t v = b then 1 else 0), fun x => ?_⟩
  unfold applyTensorMaps
  rw [Fintype.sum_eq_single t]
  · rw [prod_mul_distrib, Finset.prod_ite_eq' univ v₀ (fun _ => (T t)⁻¹)]
    simp [ht]
  · intro y hy
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [Ne.symm hv]), zero_mul]

/-- A tensor reading one leg only is a restriction of the unit. -/
theorem rs_leg (p : V) {A : Type} [Fintype A] (g : A → ℚ) :
    IsRationalTensorRestriction (fun z : V → A => g (z p)) (fun _ : ∀ _ : V, Unit => (1 : ℚ)) := by
  classical
  refine ⟨fun v a _ => if v = p then g a else 1, fun x => ?_⟩
  unfold applyTensorMaps
  rw [Fintype.sum_unique, Finset.prod_ite_eq' univ p (fun v => g (x v))]
  simp


/-- **Pushing labels** respects restrictions. -/
theorem rs_push {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] (y : V → P) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : IsRationalTensorRestriction S T) :
    IsRationalTensorRestriction (push y S) (push y T) := by
  classical
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty (∀ v, Y v) with hE | ⟨⟨t₀⟩⟩
  · have : push y S = 0 := funext fun z => by
      simp only [push, hA, applyTensorMaps, Pi.zero_apply]
      exact sum_eq_zero fun t _ => (IsEmpty.false t).elim
    rw [this]
    exact rs_zero _
  refine ⟨fun p s t => ∏ v, if y v = p then A v (s v) (t v) else (if t v = t₀ v then 1 else 0), fun z => ?_⟩
  simp only [push, hA, applyTensorMaps]
  refine Fintype.sum_of_injective (fun t p v => if y v = p then t v else t₀ v) ?_ _ _ ?_ ?_
  · intro a b e
    funext v
    simpa using congrFun (congrFun e (y v)) v
  · intro w hw
    by_contra hc
    apply hw
    refine ⟨fun v => w (y v) v, funext fun p => funext fun v => ?_⟩
    have := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul hc) p (mem_univ _)) v (mem_univ _)
    by_cases q : y v = p
    · subst q; simp
    · simp only [q, if_false] at this ⊢
      rcases eq_or_ne (w p v) (t₀ v) with e | e
      · exact e.symm
      · exact absurd (if_neg e) this
  · intro t
    congr 1
    · rw [prod_comm]
      refine prod_congr rfl fun v _ => ?_
      rw [Fintype.prod_eq_single (y v) fun p hp => by simp [Ne.symm hp]]
      simp
    · congr 1
      funext v
      simp

theorem dsum_left (F : (∀ v, X v) → ℚ) (F' : (∀ v, X' v) → ℚ) (x : ∀ v, X v) :
    dsum F F' (fun v => Sum.inl (x v)) = F x := by
  simp [dsum]

theorem dsum_right [Nonempty V] (F : (∀ v, X v) → ℚ) (F' : (∀ v, X' v) → ℚ) (x : ∀ v, X' v) :
    dsum F F' (fun v => Sum.inr (x v)) = F' x := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  simp [dsum]

/-- A sum is a restriction of the direct sum. -/
theorem rs_add_dsum [Nonempty V] (F G : (∀ v, X v) → ℚ) : IsRationalTensorRestriction (F + G) (dsum F G) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨fun v a b => if b = Sum.inl a ∨ b = Sum.inr a then 1 else 0, fun x => ?_⟩
  unfold applyTensorMaps
  rw [Fintype.sum_eq_add (fun v => Sum.inl (x v)) (fun v => Sum.inr (x v))
    (fun e => by simpa using congrFun e v₀)]
  · simp [dsum_left, dsum_right]
  · rintro z ⟨h1, h2⟩
    by_cases hz : ∀ v, z v = Sum.inl (x v) ∨ z v = Sum.inr (x v)
    · obtain ⟨u, hu⟩ := Function.ne_iff.1 h1
      obtain ⟨v, hv⟩ := Function.ne_iff.1 h2
      have hu' : z u = Sum.inr (x u) := (hz u).resolve_left hu
      have hv' : z v = Sum.inl (x v) := (hz v).resolve_right hv
      rw [dsum_mixed F G z u v (by rw [hu', hv']; simp), mul_zero]
    · push Not at hz
      obtain ⟨v, hv1, hv2⟩ := hz
      rw [prod_eq_zero (mem_univ v) (by simp [hv1, hv2]), zero_mul]

/-- `U ≼ GHZ_J ⊗ B` as soon as `J` exceeds the number of entries of `U`. -/
theorem rs_ghz [Nonempty V] (U : (∀ v, X v) → ℚ) {J : ℕ} (hJ : Fintype.card (∀ v, X v) ≤ J)
    {B : (∀ v, Y v) → ℚ} {t : ∀ v, Y v} (hB : B t ≠ 0) :
    IsRationalTensorRestriction U (tensorKroneckerProduct (equalityTensor (A := Fin J) (univ : Finset V)) B) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  -- `U` is a restriction of the diagonal tensor on the alphabet `∀ v, X v`
  have h1 : IsRationalTensorRestriction U (equalityTensor (A := ∀ w, X w) (univ : Finset V)) := by
    refine ⟨fun v a α => (if v = v₀ then U α else 1) * (if α v = a then 1 else 0), fun x => ?_⟩
    unfold applyTensorMaps
    rw [Fintype.sum_eq_single (fun _ => x)]
    · rw [prod_mul_distrib, Finset.prod_ite_eq' univ v₀ (fun _ => U x)]
      simp [equalityTensor]
    · intro z hz
      by_cases hc : ∀ u v, z u = z v
      · obtain ⟨w, hw⟩ : ∃ w, z v₀ w ≠ x w := by
          by_contra hne
          push Not at hne
          exact hz (funext fun u => by rw [hc u v₀]; exact funext hne)
        rw [prod_eq_zero (mem_univ w) (by rw [hc w v₀]; simp [hw]), zero_mul]
      · have : equalityTensor (A := ∀ w, X w) (univ : Finset V) z = 0 := by
          unfold equalityTensor
          rw [if_neg (fun h => hc fun u v => h u (mem_univ u) v (mem_univ v))]
        rw [this, mul_zero]
  -- the diagonal tensor embeds into `GHZ_J`
  set e : (∀ w, X w) → Fin J := fun α => Fin.castLE hJ (Fintype.equivFin _ α)
  have he : Function.Injective e := fun a b h => by
    simpa [e] using h
  have h2 : IsRationalTensorRestriction (equalityTensor (A := ∀ w, X w) (univ : Finset V))
      (equalityTensor (A := Fin J) (univ : Finset V)) := by
    refine rs_reindex (fun _ α => e α) fun z => ?_
    unfold equalityTensor
    congr 1
    exact propext ⟨fun h u hu v hv => congrArg e (h u hu v hv), fun h u hu v hv => he (h u hu v hv)⟩
  have h3 : IsRationalTensorRestriction (equalityTensor (A := Fin J) (univ : Finset V))
      (tensorKroneckerProduct (equalityTensor (A := Fin J) (univ : Finset V)) (fun _ : ∀ _ : V, Unit => (1 : ℚ))) :=
    rs_reindex (fun _ j => (j, ())) fun z => by simp [tensorKroneckerProduct]
  exact rs_trans h1 (rs_trans h2 (rs_trans h3 (rs_kron (rs_refl _) (rs_unit v₀ hB))))

/-- Direct sum of `GHZ_J ⊗ B` and `GHZ_J' ⊗ B` is a restriction of `GHZ_{J+J'} ⊗ B`. -/
theorem rs_dsum_ghz [Nonempty V] (J J' : ℕ) (B : (∀ v, Y v) → ℚ) :
    IsRationalTensorRestriction
      (dsum (tensorKroneckerProduct (equalityTensor (A := Fin J) (univ : Finset V)) B)
        (tensorKroneckerProduct (equalityTensor (A := Fin J') (univ : Finset V)) B))
      (tensorKroneckerProduct (equalityTensor (A := Fin (J + J')) (univ : Finset V)) B) := by
  classical
  refine rs_reindex (fun _ a => Sum.elim (fun p => (Fin.castAdd J' p.1, p.2)) (fun p => (Fin.natAdd J p.1, p.2)) a)
    fun x => ?_
  by_cases hl : ∀ v, (x v).isLeft = true
  · have : x = fun v => Sum.inl ((x v).getLeft (hl v)) := funext fun v => by simp
    rw [this, dsum_left]
    simp only [Sum.elim_inl, tensorKroneckerProduct, equalityTensor]
    congr 1
    simp [Fin.castAdd_inj]
  by_cases hr : ∀ v, (x v).isLeft = false
  · have : x = fun v => Sum.inr ((x v).getRight (by simpa using hr v)) := funext fun v =>
      (Sum.inr_getRight _ _).symm
    rw [this, dsum_right]
    simp only [Sum.elim_inr, tensorKroneckerProduct, equalityTensor]
    congr 1
    simp [Fin.natAdd_inj]
  push Not at hl hr
  obtain ⟨u, hu⟩ := hl
  obtain ⟨v, hv⟩ := hr
  rcases hxu : x u with a | a
  · simp [hxu] at hu
  rcases hxv : x v with b | b
  swap
  · simp [hxv] at hv
  rw [dsum_mixed _ _ x u v (by rw [hxu, hxv]; simp)]
  simp only [tensorKroneckerProduct, equalityTensor]
  rw [if_neg, zero_mul]
  intro h
  have := congrArg Fin.val (h u (mem_univ u) v (mem_univ v))
  rw [hxu, hxv] at this
  simp at this
  omega

end OwnAbc.Step9.Dual
