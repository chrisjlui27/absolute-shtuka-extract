import OwnAbc.S09RerCell

/-!
# Step 9, rerouting part 6: the fine grid

Status: **ours** (Mathlib + release *definitions*). Memo §11 ("The fine grid").

Fine points `(dir, pos, i) : Bool × Fin (g+1) × Fin g`: point `pos` along fine wire `i` of direction `dir`
(`(false, a, c) = inl(a, c)`, `(true, c, a) = inr(a, c)`). Cell `(a, c)` has legs
`0 = (false, a, c)`, `1 = (true, c, a)`, `2 = (false, a+1, c)`, `3 = (true, c+1, a)`.

`GC φ bd₀ bd₁` contracts one integer tensor per cell over all fine points, with the two ends of every fine wire
held at given values.

* `GC_sum`: multilinear in the cell tensors;
* `GC_smul`: scalars per cell come out as a product;
* `abs_GC_le`: at most the product of the cells' masses;
* `GC_cross`: with the crossing in every cell, the contraction is `1` iff every fine wire has equal end values.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Rer
open Finset

variable {g : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- Fine points. -/
abbrev Pt (g : ℕ) := Bool × Fin (g + 1) × Fin g

/-- The legs of a cell. -/
def legs (c : Fin g × Fin g) : Fin 4 → Pt g :=
  ![(false, c.1.castSucc, c.2), (true, c.2.castSucc, c.1), (false, c.1.succ, c.2), (true, c.2.succ, c.1)]

/-- The end indicator of the fine wires. -/
def ends (bd₀ bd₁ : Bool × Fin g → R) (ψ : Pt g → R) : ℤ :=
  ∏ q : Bool × Fin g, ((if ψ (q.1, 0, q.2) = bd₀ q then 1 else 0) * (if ψ (q.1, Fin.last g, q.2) = bd₁ q then 1 else 0))

/-- The grid contraction. -/
def GC (φ : Fin g × Fin g → (Fin 4 → R) → ℤ) (bd₀ bd₁ : Bool × Fin g → R) : ℤ :=
  ∑ ψ : Pt g → R, ends bd₀ bd₁ ψ * ∏ c, φ c (fun l => ψ (legs c l))

theorem GC_sum {ι : Fin g × Fin g → Type} (s : ∀ c, Finset (ι c)) (φ : ∀ c, ι c → (Fin 4 → R) → ℤ)
    (bd₀ bd₁ : Bool × Fin g → R) :
    GC (fun c w => ∑ K ∈ s c, φ c K w) bd₀ bd₁ = ∑ K ∈ Fintype.piFinset s, GC (fun c => φ c (K c)) bd₀ bd₁ := by
  unfold GC
  rw [Finset.sum_comm]
  refine sum_congr rfl fun ψ _ => ?_
  rw [Finset.prod_univ_sum, Finset.mul_sum]

theorem GC_smul (m : Fin g × Fin g → ℤ) (φ : Fin g × Fin g → (Fin 4 → R) → ℤ) (bd₀ bd₁ : Bool × Fin g → R) :
    GC (fun c w => m c * φ c w) bd₀ bd₁ = (∏ c, m c) * GC φ bd₀ bd₁ := by
  unfold GC
  rw [Finset.mul_sum]
  refine sum_congr rfl fun ψ _ => ?_
  rw [prod_mul_distrib]; ring

/-- Every fine point is a leg of some cell, so the legs determine the point values. -/
theorem legs_inj (hg : 1 ≤ g) : Function.Injective fun (ψ : Pt g → R) (c : Fin g × Fin g) (l : Fin 4) => ψ (legs c l) := by
  intro ψ ψ' h
  funext p
  obtain ⟨dir, pos, i⟩ := p
  have hl : ∀ c l, ψ (legs c l) = ψ' (legs c l) := fun c l => congrFun (congrFun h c) l
  by_cases hp : (pos : ℕ) < g
  · cases dir
    · have := hl (⟨pos, hp⟩, i) 0
      simpa [legs, Fin.castSucc] using this
    · have := hl (i, ⟨pos, hp⟩) 1
      simpa [legs, Fin.castSucc] using this
  · have hpos : pos = Fin.last g := Fin.ext (by have := pos.2; simp; omega)
    subst hpos
    cases dir
    · have := hl (⟨g - 1, by omega⟩, i) 2
      have e : (⟨g - 1, by omega⟩ : Fin g).succ = Fin.last g := Fin.ext (by simp; omega)
      simpa [legs, e] using this
    · have := hl (i, ⟨g - 1, by omega⟩) 3
      have e : (⟨g - 1, by omega⟩ : Fin g).succ = Fin.last g := Fin.ext (by simp; omega)
      simpa [legs, e] using this

/-- The contraction is at most the product of the masses. -/
theorem abs_GC_le (hg : 1 ≤ g) (φ : Fin g × Fin g → (Fin 4 → R) → ℤ) (bd₀ bd₁ : Bool × Fin g → R) :
    |GC φ bd₀ bd₁| ≤ ∏ c, ∑ w, |φ c w| := by
  unfold GC
  have he : ∀ ψ, |ends bd₀ bd₁ ψ| ≤ 1 := by
    intro ψ
    unfold ends
    rw [abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => ?_
    split_ifs <;> simp
  calc |∑ ψ : Pt g → R, ends bd₀ bd₁ ψ * ∏ c, φ c (fun l => ψ (legs c l))|
      ≤ ∑ ψ : Pt g → R, ∏ c, |φ c (fun l => ψ (legs c l))| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ψ _ => ?_)
        rw [abs_mul, abs_prod]
        exact mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (he ψ)
    _ = ∑ Ψ ∈ univ.image (fun (ψ : Pt g → R) (c : Fin g × Fin g) (l : Fin 4) => ψ (legs c l)), ∏ c, |φ c (Ψ c)| := by
        rw [sum_image fun ψ _ ψ' _ h => legs_inj hg h]
    _ ≤ ∑ Ψ : Fin g × Fin g → Fin 4 → R, ∏ c, |φ c (Ψ c)| :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => abs_nonneg _
    _ = ∏ c, ∑ w, |φ c w| := (Fintype.prod_sum fun c w => |φ c w|).symm

/-! ### The crossing in every cell -/

/-- The crossing on a four-leg alphabet. -/
def crossT (w : Fin 4 → R) : ℤ := if w 0 = w 2 ∧ w 1 = w 3 then 1 else 0

theorem chain_const {f : Fin (g + 1) → R} (h : ∀ a : Fin g, f a.castSucc = f a.succ) : ∀ p, f p = f 0 := by
  intro p
  induction p using Fin.induction with
  | zero => rfl
  | succ a ih => rw [← h a, ih]

/-- One fine wire: the chain of equalities with fixed ends sums to the agreement of the ends. -/
theorem chain_sum (A B : R) :
    ∑ f : Fin (g + 1) → R, ((if f 0 = A then 1 else 0) * (if f (Fin.last g) = B then 1 else 0)) *
      ∏ a : Fin g, (if f a.castSucc = f a.succ then (1 : ℤ) else 0) = if A = B then 1 else 0 := by
  rw [Fintype.sum_eq_single (fun _ => A)]
  · simp
  · intro f hf
    by_cases hall : ∀ a : Fin g, f a.castSucc = f a.succ
    · have hc := chain_const hall
      have h0 : f 0 ≠ A := fun h => hf (funext fun p => by rw [hc p, h])
      simp [h0]
    · push Not at hall
      obtain ⟨a, ha⟩ := hall
      rw [prod_eq_zero (mem_univ a) (if_neg ha), mul_zero]

theorem cells_cross (ψ : Pt g → R) :
    ∏ c, crossT (fun l => ψ (legs c l)) =
      ∏ q : Bool × Fin g, ∏ a : Fin g, (if ψ (q.1, a.castSucc, q.2) = ψ (q.1, a.succ, q.2) then (1 : ℤ) else 0) := by
  have h : ∀ c : Fin g × Fin g, crossT (fun l => ψ (legs c l)) =
      (if ψ (false, c.1.castSucc, c.2) = ψ (false, c.1.succ, c.2) then (1 : ℤ) else 0) *
        (if ψ (true, c.2.castSucc, c.1) = ψ (true, c.2.succ, c.1) then (1 : ℤ) else 0) := by
    intro c
    unfold crossT
    rw [ite_zero_mul_ite_zero, one_mul]
    rfl
  simp only [h]
  rw [prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_prod_type (f := fun q : Bool × Fin g => _),
    Fintype.prod_bool, mul_comm]
  congr 1
  exact Finset.prod_comm

/-- **The crossing grid.** With the crossing in every cell, the contraction checks the ends of every fine wire. -/
theorem GC_cross (bd₀ bd₁ : Bool × Fin g → R) :
    GC (fun _ => crossT) bd₀ bd₁ = ∏ q, if bd₀ q = bd₁ q then 1 else 0 := by
  unfold GC ends
  simp only [cells_cross]
  let e : (Pt g → R) ≃ (Bool × Fin g → Fin (g + 1) → R) :=
    { toFun := fun ψ q pos => ψ (q.1, pos, q.2)
      invFun := fun Ψ p => Ψ (p.1, p.2.2) p.2.1
      left_inv := fun ψ => rfl
      right_inv := fun Ψ => rfl }
  rw [← e.symm.sum_comp, ← Finset.prod_congr rfl (fun q _ => chain_sum (g := g) (bd₀ q) (bd₁ q)),
    Fintype.prod_sum]
  refine sum_congr rfl fun Ψ _ => ?_
  rw [← prod_mul_distrib]
  rfl

end OwnAbc.Step9.Rer
