import OwnAbc.S05ATri
import OwnAbc.S05ACount

/-!
# Step 5a: monomials in two Witt variables as (head, tail, head, tail)

Status: **ours** (bookkeeping). A monomial in `x_0, …, x_m, y_0, …, y_m` is the exponent `c₀` of `x_0`, the tail
`α j` = exponent of `x_(j+1)`, the exponent `c₁` of `y_0` and the tail `β` of `y`: `mk c₀ α c₁ β`. Its weights:
`x`-degree `c₀ + ht α`, `y`-degree `c₁ + ht β`, index weight `wt α + wt β` (the count's `ht`, `wt`).
-/

noncomputable section

namespace OwnAbc.Step5A
open MvPolynomial OwnAbc.WittWeight
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {m : ℕ}

local notation "σ2" => elimInr (depInProof 2 (m + 1))

/-- The variable `x_(l, j)`. -/
def vx (l : Fin 2) (j : ℕ) (hj : j < m + 1) : σ2 := ⟨(l, j), hj⟩

/-- A tail in the variable `l`. -/
def tl (l : Fin 2) (α : Fin m → ℕ) : σ2 →₀ ℕ :=
  ∑ j : Fin m, Finsupp.single (vx l ((j : ℕ) + 1) (by omega)) (α j)

/-- The monomial `x_0^c₀ x^α y_0^c₁ y^β`. -/
def mk (c₀ : ℕ) (α : Fin m → ℕ) (c₁ : ℕ) (β : Fin m → ℕ) : σ2 →₀ ℕ :=
  Finsupp.single (vx 0 0 (Nat.succ_pos m)) c₀ + tl 0 α + Finsupp.single (vx 1 0 (Nat.succ_pos m)) c₁ + tl 1 β

/-- The tail of a monomial in the variable `l`. -/
def tailOf (l : Fin 2) (b : σ2 →₀ ℕ) : Fin m → ℕ := fun j => b (vx l ((j : ℕ) + 1) (by omega))

theorem vx_eq_iff (l : Fin 2) (j : ℕ) (hj : j < m + 1) (v : σ2) : vx l j hj = v ↔ v.1.1 = l ∧ v.1.2 = j := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext h1.symm h2.symm)

theorem tl_apply (l : Fin 2) (α : Fin m → ℕ) (v : σ2) :
    tl l α v = if h : v.1.1 = l ∧ 0 < v.1.2 then α ⟨v.1.2 - 1, by have := v.2; simp at this; omega⟩ else 0 := by
  classical
  rw [tl, Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply, vx_eq_iff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨v.1.2 - 1, by have := v.2; simp at this; omega⟩]
    · rw [if_pos ⟨h.1, by simp; omega⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨_, h2⟩
      exact hj (Fin.ext (by simp; omega))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun j _ => if_neg ?_
    rintro ⟨h1, h2⟩
    exact h ⟨h1, by omega⟩

theorem mk_apply (c₀ : ℕ) (α : Fin m → ℕ) (c₁ : ℕ) (β : Fin m → ℕ) (v : σ2) :
    mk c₀ α c₁ β v = (if v.1.1 = 0 ∧ v.1.2 = 0 then c₀ else 0) + tl 0 α v +
      (if v.1.1 = 1 ∧ v.1.2 = 0 then c₁ else 0) + tl 1 β v := by
  classical
  simp only [mk, Finsupp.add_apply, Finsupp.single_apply, vx_eq_iff]

theorem mk_x0 (c₀ : ℕ) (α : Fin m → ℕ) (c₁ : ℕ) (β : Fin m → ℕ) : mk c₀ α c₁ β (x0v m) = c₀ := by
  rw [mk_apply, tl_apply, tl_apply]; simp [x0v]

theorem tailOf_mk (l : Fin 2) (c₀ : ℕ) (α : Fin m → ℕ) (c₁ : ℕ) (β : Fin m → ℕ) :
    tailOf l (mk c₀ α c₁ β) = if l = 0 then α else β := by
  funext j
  rw [tailOf, mk_apply, tl_apply, tl_apply]
  rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [vx]

/-- Every monomial is `mk` of its parts. -/
theorem mk_parts (b : σ2 →₀ ℕ) :
    mk (b (x0v m)) (tailOf 0 b) (b (vx 1 0 (Nat.succ_pos m))) (tailOf 1 b) = b := by
  ext v
  rw [mk_apply, tl_apply, tl_apply]
  obtain ⟨⟨l, j⟩, hj⟩ := v
  rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl
  · rcases j with _ | j
    · simp [x0v]
    · simp [tailOf, vx]
  · rcases j with _ | j
    · simp [vx]
    · simp [tailOf, vx]

/-! ## Weights of `mk` -/

theorem wt_sum {σ : Type*} (w : σ → ℝ) {ι : Type*} (s : Finset ι) (f : ι → σ →₀ ℕ) :
    WittWeight.wt w (∑ i ∈ s, f i) = ∑ i ∈ s, WittWeight.wt w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [WittWeight.wt_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wt_add, ih]

theorem wt_tl (w : σ2 → ℝ) (l : Fin 2) (α : Fin m → ℕ) :
    WittWeight.wt w (tl l α) = ∑ j : Fin m, (α j : ℝ) * w (vx l ((j : ℕ) + 1) (by omega)) := by
  rw [tl, wt_sum]; exact Finset.sum_congr rfl fun j _ => wt_single _ _ _

theorem wt_mk (w : σ2 → ℝ) (c₀ : ℕ) (α : Fin m → ℕ) (c₁ : ℕ) (β : Fin m → ℕ) :
    WittWeight.wt w (mk c₀ α c₁ β) = c₀ * w (vx 0 0 (Nat.succ_pos m)) + WittWeight.wt w (tl 0 α) + c₁ * w (vx 1 0 (Nat.succ_pos m)) +
      WittWeight.wt w (tl 1 β) := by
  rw [mk, wt_add, wt_add, wt_add, wt_single, wt_single]

variable (p : ℕ)

theorem wtIdx_mk (c₀ : ℕ) (α : Fin m → ℕ) (c₁ : ℕ) (β : Fin m → ℕ) :
    WittWeight.wt (wIdx p m) (mk c₀ α c₁ β) = ((wt p α + wt p β : ℕ) : ℝ) := by
  rw [wt_mk, wt_tl, wt_tl]
  simp only [wIdx, vx, Step5A.wt]
  push_cast
  simp only [zero_mul, mul_zero, add_zero, zero_add, pow_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem wtDeg0_mk (c₀ : ℕ) (α : Fin m → ℕ) (c₁ : ℕ) (β : Fin m → ℕ) :
    WittWeight.wt (wDegL p m 0) (mk c₀ α c₁ β) = ((c₀ + ht p α : ℕ) : ℝ) := by
  rw [wt_mk, wt_tl, wt_tl]
  simp [wDegL, vx, ht]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem wtDeg1_mk (c₀ : ℕ) (α : Fin m → ℕ) (c₁ : ℕ) (β : Fin m → ℕ) :
    WittWeight.wt (wDegL p m 1) (mk c₀ α c₁ β) = ((c₁ + ht p β : ℕ) : ℝ) := by
  rw [wt_mk, wt_tl, wt_tl]
  simp [wDegL, vx, ht]
  refine Finset.sum_congr rfl fun j _ => by ring

end OwnAbc.Step5A
