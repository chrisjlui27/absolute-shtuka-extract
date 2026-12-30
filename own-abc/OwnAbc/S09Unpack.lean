import OwnAbc.S09Val

/-!
# Step 9, part 2: a sign restriction of a power of the side-pairing sum is a sum of square networks

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §3.

Write one coordinate of `T = sumT` as a sum of point masses: `T(w) = Σ_{ω, s, t} [w = ψ(ω, s, t)]`, with
`ψ₀ = (ω, s)`, `ψ₁ = (ω, ω ? s : t)`, `ψ₂ = (ω, t)`, `ψ₃ = (ω, ω ? t : s)`. Then `T^{⊗l}` is the sum over
`p : Fin l → Bool × Q × Q` of the point masses at `Ψ p`, and a sign restriction `Σ_y Π_v A_v(x_v, y_v) T^{⊗l}(y)`
is `Σ_p Π_v A_v(x_v, Ψ_v p)`. For fixed `ω`, vertex 0 reads `s`, vertex 2 reads `t`, vertex 1 reads `s` on the
`ω`-coordinates and `t` off them, vertex 3 the other way round: a square with sides `s|ω` (0–1), `t|¬ω` (1–2),
`t|ω` (2–3), `s|¬ω` (3–0).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework

variable (Q : Type) [Fintype Q] [DecidableEq Q]

/-- The point of one coordinate. -/
def psi (p : Bool × Q × Q) : Fin 4 → Bool × Q :=
  ![(p.1, p.2.1), (p.1, if p.1 then p.2.1 else p.2.2), (p.1, p.2.2), (p.1, if p.1 then p.2.2 else p.2.1)]

theorem psi_iff (w : Fin 4 → Bool × Q) :
    w = psi Q ((w 0).1, (w 0).2, (w 2).2) ↔ (∀ v, (w v).1 = (w 0).1) ∧
      (if (w 0).1 then (w 0).2 = (w 1).2 ∧ (w 2).2 = (w 3).2 else (w 0).2 = (w 3).2 ∧ (w 1).2 = (w 2).2) := by
  constructor
  · intro h
    have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
    simp only [psi, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Prod.ext_iff] at h1 h2 h3
    refine ⟨fun v => ?_, ?_⟩
    · fin_cases v
      · rfl
      · exact h1.1
      · exact h2.1
      · exact h3.1
    · cases hb : (w 0).1 <;> simp only [hb, if_true, if_false, Bool.false_eq_true] at h1 h3 ⊢
      · exact ⟨h3.2.symm, h1.2.symm ▸ rfl⟩
      · exact ⟨h1.2.symm, h3.2.symm⟩
  · rintro ⟨hb, hp⟩
    funext v
    fin_cases v
    · rfl
    · cases hw : (w 0).1 <;> simp only [hw, if_true, if_false, Bool.false_eq_true] at hp <;>
        simp [psi, Prod.ext_iff, hb 1, hw, hp.1, hp.2]
    · simp [psi, Prod.ext_iff, hb 2]
    · cases hw : (w 0).1 <;> simp only [hw, if_true, if_false, Bool.false_eq_true] at hp <;>
        simp [psi, Prod.ext_iff, hb 3, hw, hp.1, hp.2]

theorem sumT_eq_sum (w : Fin 4 → Bool × Q) :
    sumT Q w = ∑ p : Bool × Q × Q, if w = psi Q p then 1 else 0 := by
  rw [Finset.sum_eq_single ((w 0).1, (w 0).2, (w 2).2)]
  · simp only [psi_iff]
    unfold sumT sideT pair2 pairT
    by_cases hb : ∀ v, (w v).1 = (w 0).1
    · simp only [hb, implies_true, true_and, if_true]
      cases (w 0).1 <;> simp only [if_true, if_false, Bool.false_eq_true, ite_zero_mul_ite_zero, mul_one]
    · simp [hb]
  · rintro ⟨ω, s, t⟩ _ hne
    rw [if_neg]
    rintro rfl
    exact hne (by simp [psi])
  · intro h; exact absurd (mem_univ _) h

variable {l : ℕ}

/-- The point of `l` coordinates, leg by leg. -/
def Psi (p : Fin l → Bool × Q × Q) (v : Fin 4) : Fin l → Bool × Q := fun i => psi Q (p i) v

theorem tensorPower_sumT_eq (z : Fin 4 → Fin l → Bool × Q) :
    tensorPower l (sumT Q) z = ∑ p : Fin l → Bool × Q × Q, if z = Psi Q p then 1 else 0 := by
  unfold tensorPower
  simp_rw [sumT_eq_sum]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, Finset.prod_const_one]
  congr 1
  apply propext
  constructor
  · intro h; funext v i; exact congrFun (h i) v
  · intro h i; funext v; rw [h]; rfl

/-- **Unpacking.** A sign restriction of `sumT^{⊗l}` is a sum of products of the tables at the points `Ψ p`. -/
theorem cardInProof_sumT {X : Fin 4 → Type} (A : ∀ v, X v → (Fin l → Bool × Q) → SignType) (x : ∀ v, X v) :
    cardInProof_7 A (tensorPower l (sumT Q)) x = ∑ p : Fin l → Bool × Q × Q, ∏ v, (A v (x v) (Psi Q p v) : ℚ) := by
  unfold cardInProof_7 applyTensorMaps
  simp_rw [tensorPower_sumT_eq, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_eq']
  simp

/-- The crossing on `(Q^l)⁴`. -/
theorem tensorPower_crossT (x : Fin 4 → Fin l → Q) :
    tensorPower l (crossT Q) x = if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0 := by
  unfold tensorPower crossT pair2 pairT
  simp only [ite_zero_mul_ite_zero, mul_one]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, Finset.prod_const_one, funext_iff, forall_and]

end OwnAbc.Step9
