import P.Framework.TensorValuations.DyadicCycleApproximation.SubmoduleSpanCondition

/-!
# Step 9, part 3: square networks in the release's format

Status: **ours** (Mathlib + release *definitions*). A square network on `Fin (2^n)⁴` with sides `a` (0–1), `b` (2–3)
of size `2^p` and `c` (3–0), `d` (1–2) of size `2^(n−p)` is a `SignTypeCondition resultantIffRoots ![p,p,n−p,n−p]`
tensor, and its entries are at most `4^n` in size.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound

/-- A sum over a function on `Fin 4` is a fourfold sum. -/
theorem sum_fin4 {F : Fin 4 → Type} [∀ q, Fintype (F q)] {M : Type} [AddCommMonoid M]
    (g : F 0 → F 1 → F 2 → F 3 → M) :
    ∑ y : (∀ q, F q), g (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, g a b c d := by
  rw [← (Fin.consEquiv F).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_unique]
  rfl

variable {n p : ℕ}

/-- The four tables of a square network. -/
structure Square (n p : ℕ) where
  G0 : Fin (2 ^ n) → Fin (2 ^ p) → Fin (2 ^ (n - p)) → SignType
  G1 : Fin (2 ^ n) → Fin (2 ^ p) → Fin (2 ^ (n - p)) → SignType
  G2 : Fin (2 ^ n) → Fin (2 ^ p) → Fin (2 ^ (n - p)) → SignType
  G3 : Fin (2 ^ n) → Fin (2 ^ p) → Fin (2 ^ (n - p)) → SignType

/-- Its value: `Σ_{a,b,c,d} G₀(x₀,a,c) G₁(x₁,a,d) G₂(x₂,b,d) G₃(x₃,b,c)`. -/
def Square.value (Sq : Square n p) (x : Fin 4 → Fin (2 ^ n)) : ℤ :=
  ∑ a : Fin (2 ^ p), ∑ b : Fin (2 ^ p), ∑ c : Fin (2 ^ (n - p)), ∑ d : Fin (2 ^ (n - p)),
    (Sq.G0 (x 0) a c * Sq.G1 (x 1) a d * Sq.G2 (x 2) b d * Sq.G3 (x 3) b c : SignType)

/-- The release's local tables of a square network. -/
def Square.tables (Sq : Square n p) :
    ∀ _v : Fin 4, Fin (2 ^ n) → ((q : Fin 4) → Fin (2 ^ (![p, p, n - p, n - p] q))) → SignType :=
  ![fun x y => Sq.G0 x (y 0) (y 2), fun x y => Sq.G1 x (y 0) (y 3), fun x y => Sq.G2 x (y 1) (y 3),
    fun x y => Sq.G3 x (y 1) (y 2)]

theorem Square.signType (Sq : Square n p) :
    SignTypeCondition (weierstrassCurveSubmodule := fun _ => Fin (2 ^ n)) resultantIffRoots ![p, p, n - p, n - p]
      Sq.value := by
  refine ⟨Sq.tables, fun v x y y' h => ?_, fun x => ?_⟩
  · fin_cases v
    · show Sq.G0 x (y 0) (y 2) = Sq.G0 x (y' 0) (y' 2)
      rw [h 0 ⟨false, rfl⟩, h 2 ⟨false, rfl⟩]
    · show Sq.G1 x (y 0) (y 3) = Sq.G1 x (y' 0) (y' 3)
      rw [h 0 ⟨true, rfl⟩, h 3 ⟨false, rfl⟩]
    · show Sq.G2 x (y 1) (y 3) = Sq.G2 x (y' 1) (y' 3)
      rw [h 1 ⟨false, rfl⟩, h 3 ⟨true, rfl⟩]
    · show Sq.G3 x (y 1) (y 2) = Sq.G3 x (y' 1) (y' 2)
      rw [h 1 ⟨true, rfl⟩, h 2 ⟨true, rfl⟩]
  · simp_rw [Fin.prod_univ_four]
    unfold Square.value
    have := sum_fin4 (F := fun q => Fin (2 ^ (![p, p, n - p, n - p] q))) (M := ℤ)
      (fun a b c d => ((Sq.G0 (x 0) a c * Sq.G1 (x 1) a d * Sq.G2 (x 2) b d * Sq.G3 (x 3) b c : SignType) : ℤ))
    simp only [Square.tables, SignType.coe_mul] at this ⊢
    exact this.symm

theorem Square.abs_value_le (Sq : Square n p) (hp : p ≤ n) (x : Fin 4 → Fin (2 ^ n)) :
    |Sq.value x| ≤ 4 ^ n := by
  unfold Square.value
  have hs : ∀ s : SignType, |(s : ℤ)| ≤ 1 := fun s => by cases s <;> simp
  calc _ ≤ ∑ a : Fin (2 ^ p), ∑ b : Fin (2 ^ p), ∑ c : Fin (2 ^ (n - p)), ∑ d : Fin (2 ^ (n - p)), (1 : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        exact hs _
    _ = 4 ^ n := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        have : (4 : ℤ) ^ n = 2 ^ (p + p + (n - p) + (n - p)) := by
          rw [show p + p + (n - p) + (n - p) = 2 * n by omega, pow_mul]; norm_num
        rw [this, pow_add, pow_add, pow_add]
        ring

end OwnAbc.Step9
