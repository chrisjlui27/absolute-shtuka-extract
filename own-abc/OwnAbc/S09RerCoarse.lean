import OwnAbc.S09RerGrid
import OwnAbc.S09RouteVal

/-!
# Step 9, rerouting part 7: the coarse wires and the regrouping

Status: **ours** (Mathlib + release *definitions*). Memo §11 ("Regrouping").

Coarse points `Λ = [0, 2κ]²` (the memo's `[−κ, κ] × [0, 2κ]`, shifted by `κ` in the first coordinate).
`W` = the `2κ` coarse wires `(false, j) : (κ−j, j) → (2κ−j, κ+j)` and `(true, j) : (κ+j, j) → (j, κ+j)`, each of
alphabet `Fin u → Bool`.

With `g = κh` and `n ≤ hk`, fine wire `i = hj + r` of direction `dir` carries the copies `rk + t < n` of coarse wire
`(dir, j)`; the copies `rk + t ≥ n` are held at `0`. `bdE x b q` reads these values off `x` at the coarse end `b`.

* `W_grid`: `W^{⊗n}(x)` is the product over fine wires of the agreement of the two ends;
* `cell_cross`: the crossing on `k` copies, times `D^k`, is the sum over all words of the letters;
* `regroup`: hence `D^{k g²} W^{⊗n}(x)` is the grid contraction of the letter sums.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Rer
open Finset ArithmeticProofFramework

/-- Coarse points. -/
abbrev Lam (κ : ℕ) := Fin (2 * κ + 1) × Fin (2 * κ + 1)

/-- Coarse wires. -/
abbrev CW (κ : ℕ) := Bool × Fin κ

/-- The ends of the coarse wires. -/
def cen (κ : ℕ) : CW κ → Bool → Lam κ
  | (false, j), false => (⟨κ - j, by omega⟩, ⟨j, by omega⟩)
  | (false, j), true => (⟨2 * κ - j, by omega⟩, ⟨κ + j, by omega⟩)
  | (true, j), false => (⟨κ + j, by omega⟩, ⟨j, by omega⟩)
  | (true, j), true => (⟨j, by omega⟩, ⟨κ + j, by omega⟩)

/-- The coarse wires as one tensor. -/
def Wt (κ u : ℕ) : (Lam κ → CW κ → (Fin u → Bool)) → ℚ := Step9.edgesT (cen κ) (Fin u → Bool)

variable {κ h k n u : ℕ}

/-- The coarse wire of a fine wire. -/
def cwOf (hh : 0 < h) (q : Bool × Fin (κ * h)) : CW κ :=
  (q.1, ⟨q.2 / h, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq q.2.2 (mul_comm _ _))⟩)

/-- The end values of the fine wires. -/
def bdE (hh : 0 < h) (x : Lam κ → Fin n → CW κ → (Fin u → Bool)) (b : Bool) (q : Bool × Fin (κ * h)) :
    Fin k → Fin (2 ^ u) := fun t =>
  if hm : (q.2 : ℕ) % h * k + t < n then bitsE u (x (cen κ (cwOf hh q) b) ⟨_, hm⟩ (cwOf hh q)) else ⟨0, by positivity⟩

theorem W_grid (hh : 0 < h) (hn : n ≤ h * k) (x : Lam κ → Fin n → CW κ → (Fin u → Bool)) :
    tensorPower n (Wt κ u) x = ((∏ q, if bdE (k := k) hh x false q = bdE hh x true q then 1 else 0 : ℤ) : ℚ) := by
  unfold tensorPower Wt Step9.edgesT
  rw [Finset.prod_boole, Finset.prod_boole]
  push_cast
  congr 1
  apply propext
  simp only [mem_univ, true_implies]
  constructor
  · intro H q
    funext t
    unfold bdE
    split_ifs with hm
    · rw [H ⟨_, hm⟩ (cwOf hh q)]
    · rfl
  · intro H m e
    obtain ⟨dir, j⟩ := e
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; have := m.2; simp at hn; omega
      · exact hk
    have hr : (m : ℕ) / k < h := Nat.div_lt_of_lt_mul (lt_of_lt_of_le m.2 (hn.trans_eq (mul_comm _ _)))
    let i : Fin (κ * h) := ⟨h * j + m / k, by
      have := j.2
      calc h * j + m / k < h * j + h := by omega
        _ = h * (j + 1) := by ring
        _ ≤ h * κ := Nat.mul_le_mul_left _ this
        _ = κ * h := mul_comm _ _⟩
    have hi1 : (i : ℕ) % h = m / k := by
      show (h * j + m / k) % h = m / k
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
    have hi2 : (i : ℕ) / h = j := by
      show (h * j + m / k) / h = j
      rw [Nat.mul_add_div hh, Nat.div_eq_of_lt hr, add_zero]
    have hcw : cwOf hh (dir, i) = (dir, j) := by
      unfold cwOf; simp only [Prod.mk.injEq, true_and]; exact Fin.ext hi2
    have ht : (m : ℕ) % k < k := Nat.mod_lt _ hk
    have := congrFun (H (dir, i)) ⟨m % k, ht⟩
    unfold bdE at this
    have hm : (i : ℕ) % h * k + (m % k) = m := by rw [hi1]; exact Nat.div_add_mod' m k
    have hm' : ((dir, i) : Bool × Fin (κ * h)).2 % h * k + ((⟨m % k, ht⟩ : Fin k) : ℕ) < n := by
      show (i : ℕ) % h * k + m % k < n; rw [hm]; exact m.2
    rw [dif_pos hm', dif_pos hm'] at this
    have := (bitsE u).injective this
    simp only [hcw] at this
    have e : (⟨(i : ℕ) % h * k + m % k, hm'⟩ : Fin n) = m := Fin.ext hm
    rw [e] at this
    exact this

/-- The crossing on `k` copies. -/
theorem crossT_copies (w : Fin 4 → Fin k → Fin (2 ^ u)) :
    crossT w = ∏ t, crossE (fun l => w l t) := by
  unfold crossT crossE
  rw [Finset.prod_ite_zero]
  simp only [prod_const_one]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩ t _; exact ⟨congrFun h1 t, congrFun h2 t⟩
  · intro H; exact ⟨funext fun t => (H t (mem_univ t)).1, funext fun t => (H t (mem_univ t)).2⟩

theorem cell_cross (d : RData u) (w : Fin 4 → Fin k → Fin (2 ^ u)) :
    ∑ ω : Fin k → Fin (d.J + 2), ∏ t, d.letF (ω t) (fun l => w l t) = (d.D : ℤ) ^ k * crossT w := by
  rw [← Fintype.prod_sum (fun t ℓ => d.letF ℓ (fun l => w l t)), crossT_copies]
  simp only [d.sum_letF]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- **Regrouping.** `D^{k g²} W^{⊗n}` is the grid contraction of the letter sums. -/
theorem regroup (d : RData u) (hh : 0 < h) (hn : n ≤ h * k) (x : Lam κ → Fin n → CW κ → (Fin u → Bool)) :
    ((d.D : ℚ) ^ (k * ((κ * h) * (κ * h)))) * tensorPower n (Wt κ u) x =
      (GC (fun _ (w : Fin 4 → Fin k → Fin (2 ^ u)) => ∑ ω : Fin k → Fin (d.J + 2), ∏ t, d.letF (ω t) (fun l => w l t))
        (bdE hh x false) (bdE hh x true) : ℤ) := by
  simp only [cell_cross]
  rw [GC_smul, GC_cross, W_grid hh hn]
  push_cast
  rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_mul]

end OwnAbc.Step9.Rer
