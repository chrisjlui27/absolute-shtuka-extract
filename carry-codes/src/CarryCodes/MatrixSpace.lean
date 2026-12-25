import CarryCodes.Counterexample
import CarryCodes.SliceCost

/-!
# Carries seen through a flattening: the matrix-space conjecture is false, and cost ≤ codimension

Flatten a one-carry dependency `∑ₙ aₙ ⊗ bₙ ⊗ cₙ = 0` over `𝔽₂` along `B ⊗ C`: the terms become
the rank-one matrices `Mₙ = bₙ ⊗ cₙ`, spanning `W ⊆ 𝔽₂^{s×t}`. Two consequences.

* **Flattening lemma** (used in `not_LStar_fano`). If some saturated `ℤ/4`-submodule `P` reducing
  into `W` contains rank-one lifts of all the `Mₙ`, the dependency lifts mod 4. So every carry
  obstruction is a matrix-space lifting obstruction, in each of the three flattenings.
* `not_LStar_fano`: the conjecture L* of the carry-readings thread ("every matrix space `W` has a
  lift containing rank-one lifts of all its rank-one points") is **false**. The `(A, C)`
  flattening of the 49-term Fano dependency gives `W = {X ∈ 𝔽₂^{3×7} : p · X_p = 0 for every
  Fano point p}` (dimension 14), and no saturated lift of `W` contains rank-one lifts of its 49
  points `Aₙ ⊗ Cₙ`; otherwise the Fano dependency would lift, contradicting `no_lift_mod4`.
* `cost_le_codim`: if `q` rank-one matrices `y_l ⊗ z_l` span `𝔽₂^{s×t}` modulo `W`, the cost of the
  dependency is at most `q`. The carry lies in `A ⊗ (𝔽₂^{s×t})`; its part in `A ⊗ W` is absorbed
  by re-lifting the `aₙ`, and the rest is `∑_l α_l ⊗ y_l ⊗ z_l`.
-/

namespace CarryCodes.MatrixSpace

open Finset CarryCodes CarryCodes.Fano

/-- A submodule of `(ℤ/4)^ι` is saturated (a free direct summand) if every element all of whose
coordinates are even is twice an element of it. -/
def SaturatedM {ι : Type} (P : Submodule (ZMod 4) (ι → ZMod 4)) : Prop :=
  ∀ x ∈ P, 2 • x = 0 → ∃ y ∈ P, x = 2 • y

lemma two_mul_of_red : ∀ z : ZMod 4, red z = 0 → 2 * z = 0 := by decide

lemma red_val : ∀ x : ZMod 2, red ((x.val : ZMod 4)) = x := by decide

lemma red_two_mul : ∀ x : ZMod 4, red (2 * x) = 0 := by decide

/-- **Flattening lemma.** Let `∑ₙ Aₙ ⊗ Cₙ ⊗ Dₙ = 0` over `𝔽₂`. If a saturated `ℤ/4`-submodule `P`
of `(ℤ/4)^{r×s}` reduces into `W = span{Aₙ ⊗ Cₙ}` and contains rank-one lifts `aₙ ⊗ cₙ` of all
the `Aₙ ⊗ Cₙ`, then the third factor can be re-lifted so that the dependency lifts mod 4. -/
theorem flatten_lift {N r s t : ℕ} (A : Fin N → Fin r → ZMod 2) (C : Fin N → Fin s → ZMod 2)
    (D : Fin N → Fin t → ZMod 2) (hdep : ∀ i j h, ∑ n, A n i * C n j * D n h = 0)
    (P : Submodule (ZMod 4) (Fin r × Fin s → ZMod 4))
    (a : Fin N → Fin r → ZMod 4) (c : Fin N → Fin s → ZMod 4)
    (hsat : SaturatedM P)
    (hred : ∀ x ∈ P, ∃ δ : Fin N → ZMod 2, ∀ p : Fin r × Fin s,
        red (x p) = ∑ n, δ n * A n p.1 * C n p.2)
    (ha : ∀ n i, red (a n i) = A n i) (hc : ∀ n j, red (c n j) = C n j)
    (hmem : ∀ n, (fun p : Fin r × Fin s => a n p.1 * c n p.2) ∈ P) :
    ∃ d : Fin N → Fin t → ZMod 4, (∀ n h, red (d n h) = D n h) ∧
      ∀ i j h, ∑ n, a n i * c n j * d n h = 0 := by
  classical
  have hX : ∀ h, (∑ n, Slice.lift (D n h) • fun p : Fin r × Fin s => a n p.1 * c n p.2) ∈ P :=
    fun h => Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (hmem n)
  have hX2 : ∀ h, 2 • (∑ n, Slice.lift (D n h) • fun p : Fin r × Fin s => a n p.1 * c n p.2) = 0 := by
    intro h; funext p
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
    apply two_mul_of_red
    rw [map_sum]
    rw [← hdep p.1 p.2 h]
    refine sum_congr rfl fun n _ => ?_
    simp only [map_mul, Slice.red_lift, ha, hc]
    ring
  choose Y hYP hY using fun h => hsat _ (hX h) (hX2 h)
  choose δ hδ using fun h => hred (Y h) (hYP h)
  refine ⟨fun n h => Slice.lift (D n h) + 2 * ((δ h n).val : ZMod 4), ?_, ?_⟩
  · intro n h
    simp only [map_add, Slice.red_lift, red_two_mul, add_zero]
  intro i j h
  have hXY := congrFun (hY h) (i, j)
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hXY
  have expand : ∑ n, a n i * c n j * (Slice.lift (D n h) + 2 * ((δ h n).val : ZMod 4))
      = ∑ n, Slice.lift (D n h) * (a n i * c n j)
        + 2 * ∑ n, ((δ h n).val : ZMod 4) * a n i * c n j := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    ring
  rw [expand, hXY, ← mul_add]
  apply two_mul_of_red
  rw [map_add, hδ h (i, j), map_sum]
  simp only [map_mul, red_val, ha, hc]
  rw [← sum_add_distrib]
  refine sum_eq_zero fun n _ => ?_
  have : ∀ u : ZMod 2, u + u = 0 := by decide
  exact this _

/-- **L\* fails for the Fano matrix space.** There is no saturated `ℤ/4`-submodule `P` of
`(ℤ/4)^{3×7}` that reduces into `W = span{Aₙ ⊗ Cₙ}` and contains rank-one lifts `ãₙ ⊗ c̃ₙ` of all
49 rank-one matrices `Aₙ ⊗ Cₙ` of the Fano dependency. -/
theorem not_LStar_fano :
    ¬ ∃ (P : Submodule (ZMod 4) (Fin 3 × Fin 7 → ZMod 4))
        (a : Fin 49 → Fin 3 → ZMod 4) (c : Fin 49 → Fin 7 → ZMod 4),
        SaturatedM P ∧
        (∀ x ∈ P, ∃ δ : Fin 49 → ZMod 2, ∀ p : Fin 3 × Fin 7,
            red (x p) = ∑ n, δ n * A n p.1 * C n p.2) ∧
        (∀ n i, red (a n i) = A n i) ∧ (∀ n j, red (c n j) = C n j) ∧
        ∀ n, (fun p : Fin 3 × Fin 7 => a n p.1 * c n p.2) ∈ P := by
  rintro ⟨P, a, c, hsat, hred, ha, hc, hmem⟩
  obtain ⟨d, hd, hlift⟩ := flatten_lift A C D dependency P a c hsat hred ha hc hmem
  exact no_lift_mod4 a c d ha hc hd hlift

lemma twice_lift_mul : ∀ (x b c : ZMod 2),
    twice x * Slice.lift b * Slice.lift c = twice (x * b * c) := by decide

lemma twice_self : ∀ x : ZMod 2, twice (x + x) = 0 := by decide

lemma twice_add : ∀ u v : ZMod 2, twice (u + v) = twice u + twice v := by decide

/-- **Cost is at most the codimension of a flattening.** If `q` rank-one matrices `y_l ⊗ z_l`
span `𝔽₂^{s×t}` modulo `W = span{bₙ ⊗ cₙ}`, the dependency lifts mod 4 after adding `q` doubled
rank-one terms. -/
theorem cost_le_codim {N r s t q : ℕ} (a : Fin N → Fin r → ZMod 2) (b : Fin N → Fin s → ZMod 2)
    (c : Fin N → Fin t → ZMod 2) (hdep : ∀ i j h, ∑ n, a n i * b n j * c n h = 0)
    (y : Fin q → Fin s → ZMod 2) (z : Fin q → Fin t → ZMod 2)
    (hspan : ∀ X : Fin s → Fin t → ZMod 2, ∃ (δ : Fin N → ZMod 2) (α : Fin q → ZMod 2),
      ∀ j h, X j h = ∑ n, δ n * b n j * c n h + ∑ l, α l * y l j * z l h) :
    Slice.CostLE a b c q := by
  classical
  -- the carry, slice by slice along the first factor
  let E : Fin r → Fin s → Fin t → ZMod 2 := fun i j h =>
    half (∑ n, Slice.lift (a n i) * Slice.lift (b n j) * Slice.lift (c n h))
  have hE : ∀ i j h, twice (E i j h)
      = ∑ n, Slice.lift (a n i) * Slice.lift (b n j) * Slice.lift (c n h) := by
    intro i j h
    apply Slice.half_spec
    rw [map_sum, ← hdep i j h]
    refine sum_congr rfl fun n _ => ?_
    simp only [map_mul, Slice.red_lift]
  choose δ α hδα using fun i => hspan (E i)
  refine ⟨Fin q, inferInstance, by simp, fun l i => α i l, y, z,
    fun n i => Slice.lift (a n i) + twice (δ i n), fun n j => Slice.lift (b n j),
    fun n h => Slice.lift (c n h), ?_, fun n j => Slice.red_lift _, fun n h => Slice.red_lift _, ?_⟩
  · intro n i
    have : ∀ u v : ZMod 2, red (Slice.lift u + twice v) = u := by decide
    exact this _ _
  · intro i j h
    have e1 : ∑ n, (Slice.lift (a n i) + twice (δ i n)) * Slice.lift (b n j) * Slice.lift (c n h)
        = twice (E i j h) + twice (∑ n, δ i n * b n j * c n h) := by
      rw [hE, twice_sum, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [add_mul, add_mul, twice_lift_mul]
    rw [e1, ← twice_sum, ← twice_add, ← twice_add]
    show twice (E i j h + ∑ n, δ i n * b n j * c n h + ∑ l, α i l * y l j * z l h) = 0
    rw [add_assoc, ← hδα i j h]
    exact twice_self _

end CarryCodes.MatrixSpace
