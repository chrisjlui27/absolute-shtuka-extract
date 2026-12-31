import OwnAbc.S09DualRAlg
import OwnAbc.S09DualCone

/-!
# Step 9, duality part 13: tensors with one alphabet, and the cone of monotone subadditive functionals

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §10.

`Ob V`: a tensor on legs `V` with one alphabet for all legs. Product = Kronecker product, unit = the `1`
tensor on a one-letter alphabet. `Pt ψ`: `ψ` is monotone under exact restrictions, subadditive on sums, zero at `0`.
These functionals form an `FCone` with bound `c U = #entries of U`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

/-- A tensor on legs `V`, one alphabet for every leg. -/
structure Ob (V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → ℚ

attribute [instance] Ob.fin

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The object of a tensor. -/
abbrev ob {A : Type} [Fintype A] (f : (V → A) → ℚ) : Ob V := ⟨A, f⟩

instance : Mul (Ob V) := ⟨fun S T => ob (tensorKroneckerProduct (X := fun _ => S.X) (Y := fun _ => T.X) S.f T.f)⟩
instance : One (Ob V) := ⟨ob fun _ : V → Unit => (1 : ℚ)⟩

theorem Ob.mul_f (S T : Ob V) (z : V → S.X × T.X) : (S * T).f z = S.f (fun v => (z v).1) * T.f (fun v => (z v).2) :=
  rfl

theorem Ob.one_f (z : V → Unit) : (1 : Ob V).f z = 1 := rfl

/-- Exact restriction between objects. -/
abbrev Ob.Rs (S T : Ob V) : Prop := IsRationalTensorRestriction (X := fun _ => S.X) (Y := fun _ => T.X) S.f T.f

/-- Monotone under restriction, subadditive, zero at zero. -/
structure Pt (ψ : Ob V → ℝ) : Prop where
  mono : ∀ S T : Ob V, S.Rs T → ψ S ≤ ψ T
  add : ∀ (A : Type) [Fintype A] (F G : (V → A) → ℚ), ψ (ob (F + G)) ≤ ψ (ob F) + ψ (ob G)
  zero : ∀ (A : Type) [Fintype A], ψ (ob (0 : (V → A) → ℚ)) = 0

theorem Ob.rs_reindex {S T : Ob V} (g : S.X → T.X) (h : ∀ x, S.f x = T.f (g ∘ x)) : S.Rs T :=
  Dual.rs_reindex (fun _ => g) h

theorem Pt.eq_of {ψ : Ob V → ℝ} (h : Pt ψ) {S T : Ob V} (g : S.X → T.X) (g' : T.X → S.X)
    (h1 : ∀ x, S.f x = T.f (g ∘ x)) (h2 : ∀ x, T.f x = S.f (g' ∘ x)) : ψ S = ψ T :=
  le_antisymm (h.mono _ _ (Ob.rs_reindex g h1)) (h.mono _ _ (Ob.rs_reindex g' h2))

theorem Pt.sum_le {ψ : Ob V → ℝ} (h : Pt ψ) {A ι : Type} [Fintype A] (s : Finset ι) (F : ι → (V → A) → ℚ) :
    ψ (ob (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (ob (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h.add _ _ _).trans (by linarith)

theorem Pt.nonneg [Nonempty V] {ψ : Ob V → ℝ} (h : Pt ψ) (U : Ob V) : 0 ≤ ψ U := by
  have := h.mono (ob (0 : (V → U.X) → ℚ)) U (rs_zero _)
  rwa [h.zero] at this

open Classical in
/-- A point tensor is a restriction of the unit. -/
theorem rs_point [Nonempty V] {A : Type} [Fintype A] (x : V → A) (c : ℚ) :
    IsRationalTensorRestriction (X := fun _ => A) (fun z : V → A => if z = x then c else 0)
      (fun _ : ∀ _ : V, Unit => (1 : ℚ)) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨fun v a _ => (if v = v₀ then c else 1) * (if a = x v then 1 else 0), fun z => ?_⟩
  unfold applyTensorMaps
  rw [Fintype.sum_unique, prod_mul_distrib, Finset.prod_ite_eq' univ v₀ (fun _ => c)]
  by_cases hz : z = x
  · subst hz; simp
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 hz
    show (if z = x then c else 0) = _
    rw [if_neg hz, prod_eq_zero (mem_univ v) (by simp [hv]), mul_zero, zero_mul]

theorem Pt.le_card [Nonempty V] {ψ : Ob V → ℝ} (h : Pt ψ) (U : Ob V) :
    ψ U ≤ Fintype.card (V → U.X) * ψ 1 := by
  classical
  have e : U.f = ∑ x : V → U.X, fun z => if z = x then U.f x else 0 := by
    funext z
    rw [Finset.sum_apply, Fintype.sum_eq_single z (fun x hx => if_neg (Ne.symm hx)), if_pos rfl]
  have h1 : ψ U = ψ (ob (∑ x : V → U.X, fun z => if z = x then U.f x else 0)) := by
    rw [← e]
  rw [h1]
  refine (h.sum_le _ _).trans ?_
  calc _ ≤ ∑ _x : V → U.X, ψ 1 := sum_le_sum fun x _ => h.mono _ _ (rs_point x (U.f x))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem pt_closed : IsClosed {ψ : Ob V → ℝ | Pt ψ} := by
  have e : {ψ : Ob V → ℝ | Pt ψ} =
      (⋂ S : Ob V, ⋂ T : Ob V, ⋂ (_ : S.Rs T), {ψ : Ob V → ℝ | ψ S ≤ ψ T}) ∩
      ((⋂ U : Ob V, ⋂ F : (V → U.X) → ℚ, ⋂ G : (V → U.X) → ℚ,
        {ψ : Ob V → ℝ | ψ (ob (F + G)) ≤ ψ (ob F) + ψ (ob G)}) ∩
      (⋂ U : Ob V, {ψ : Ob V → ℝ | ψ (ob (0 : (V → U.X) → ℚ)) = 0})) := by
    ext ψ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.mono, fun U F G => h.add _ F G, fun U => h.zero _⟩, fun ⟨h1, h2, h3⟩ =>
      ⟨h1, fun A _ F G => h2 (ob (0 : (V → A) → ℚ)) F G, fun A _ => h3 (ob (0 : (V → A) → ℚ))⟩⟩
  rw [e]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun S => isClosed_iInter fun T => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply S) (continuous_apply T)
  · exact isClosed_iInter fun U => isClosed_iInter fun F => isClosed_iInter fun G =>
      isClosed_le (continuous_apply _) ((continuous_apply (ob F)).add (continuous_apply (ob G)))
  · exact isClosed_iInter fun U => isClosed_eq (continuous_apply _) continuous_const

/-- The cone of monotone subadditive functionals. -/
theorem fcone_pt [Nonempty V] : FCone (fun U : Ob V => (Fintype.card (V → U.X) : ℝ)) {ψ | Pt ψ} where
  closed := pt_closed
  add f hf g hg := ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun A _ F G => by simp only [Pi.add_apply]; linarith [hf.add A F G, hg.add A F G],
    fun A _ => by simp [hf.zero, hg.zero]⟩
  smul f hf a ha := ⟨fun S T h => by simpa using mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun A _ F G => by
      simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hf.add A F G],
    fun A _ => by simp [hf.zero]⟩
  tr f hf S := ⟨fun U U' h => hf.mono _ _ (rs_kron (rs_refl _) h),
    fun A _ F G => by
      have e : (S * ob (F + G)) = ob ((S * ob F).f + (S * ob G).f) := by
        show ob _ = ob _
        congr 1
        funext z
        simp only [Pi.add_apply, tensorKroneckerProduct, mul_add]
        rfl
      show f (S * ob (F + G)) ≤ f (S * ob F) + f (S * ob G)
      rw [e]
      exact hf.add _ _ _,
    fun A _ => by
      have e : (S * ob (0 : (V → A) → ℚ)) = ob (0 : (V → S.X × A) → ℚ) := by
        show ob _ = ob _
        congr 1
        funext z
        simp [tensorKroneckerProduct]
      show f (S * ob (0 : (V → A) → ℚ)) = 0
      rw [e]
      exact hf.zero _⟩
  comm f hf S T U := hf.eq_of (fun p => (p.2.1, (p.1, p.2.2))) (fun p => (p.2.1, (p.1, p.2.2)))
    (fun x => by simp only [Ob.mul_f, Function.comp]; ring)
    (fun x => by simp only [Ob.mul_f, Function.comp]; ring)
  one f hf S := hf.eq_of (fun p => p.1) (fun a => (a, ()))
    (fun x => by show S.f _ * 1 = _; rw [mul_one]; rfl)
    (fun x => by show _ = S.f _ * 1; rw [mul_one]; rfl)
  bdd f hf U := ⟨hf.nonneg U, hf.le_card U⟩

end OwnAbc.Step9.Dual
