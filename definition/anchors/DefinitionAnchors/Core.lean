import Mathlib

/-!
# The common core of the two height data

Lean anchor for `research/agg-vs-adelicmodel/agg-vs-adelicmodel-memo.md` §3 (Dec 25 2026).

The release's `GaussianFunctionalAxioms Q J Δ` (archive tree) and Sernau's `LocalLogVolumeFamily K`
(his refactored tree) are both a function `J` and functions `Δ` at the primes of a finite integer
matrix whose columns carry a profile and a real shift. `HeightCore` holds rules that both have, in
the weaker of the two forms. This file uses Mathlib only and is the same text in both trees:
`src/AbsoluteShtuka/DefinitionCore.lean` and `definition/anchors/DefinitionAnchors/Core.lean`. The
maps are `AbsoluteShtuka.DefinitionCoreOfRelease` (archive tree) and
`DefinitionAnchors.CoreOfSernau` (Sernau's tree).

In the core: block sums add, the identity matrix gives the sum of the shifts, monotonicity under
`p v q` with `p` invertible and `q` respecting labels, block triangular ≥ block diagonal, raising
all shifts by `c` adds `c` per row, `Δ ≤ J`, and convexity of `J` in the shifts.

Not in the core, because the two sides differ (memo §3): invariance under renamings and rotations
and homogeneity (they need a group acting on the profiles, which is a different type on the two
sides), the way `Δ` sees the prime (`prime`, an equality, against `hasOrderGE`, an inequality),
Hadamard's bound (`star` against `sum_loss_mem_Icc`), and the information layer (`pair`, the exact
Gaussian value, against a Chernoff bound and a nonzero lower bound).
-/

namespace DefinitionCore

open Matrix

variable {X : Type}

/-- A real function of finite integer matrices with a profile and a real shift on each column. -/
abbrev ColumnFunction (X : Type) : Type 1 :=
  ∀ ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → X) → (κ → ℝ) → ℝ

/-- A labelled matrix is admissible if its profiles are allowed and every unit vector is one of its
columns. Such a matrix is surjective over every ring. -/
def Admissible (Q : X → Prop) {ρ κ : Type} [DecidableEq ρ] (v : Matrix ρ κ ℤ) (x : κ → X) : Prop :=
  (∀ i, Q (x i)) ∧ ∀ j, ∃ i, ∀ j', v j' i = if j' = j then 1 else 0

/-- The rules of a log volume that the release's `ColumnFunctionalAxioms` and Sernau's
`ConvexLogVolume` share, on admissible matrices. -/
structure ColumnRules (Q : X → Prop) (f : ColumnFunction X) : Prop where
  /-- Block sums add. -/
  add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (v : Matrix ρ κ ℤ) (x : κ → X) (β : κ → ℝ) (v' : Matrix ρ' κ' ℤ) (x' : κ' → X)
    (β' : κ' → ℝ), Admissible Q v x → Admissible Q v' x' →
    f (fromBlocks v 0 0 v') (Sum.elim x x') (Sum.elim β β') = f v x β + f v' x' β'
  /-- The identity matrix gives the sum of the shifts. -/
  diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → X) (β : ρ → ℝ), (∀ j, Q (x j)) →
    f (1 : Matrix ρ ρ ℤ) x β = ∑ j, β j
  /-- `f (p v q) ≤ f v` if `p` is invertible and `q` respects the labels: where `q i i' ≠ 0` the
  profiles agree and the new shift is at most the old one. -/
  mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (v : Matrix ρ κ ℤ) (x : κ → X) (β : κ → ℝ) (v' : Matrix ρ' κ' ℤ) (x' : κ' → X)
    (β' : κ' → ℝ) (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ),
    Admissible Q v x → Admissible Q v' x' → p * p' = 1 → p' * p = 1 → v' = p * v * q →
    (∀ i i', q i i' ≠ 0 → x i = x' i' ∧ β' i' ≤ β i) → f v' x' β' ≤ f v x β
  /-- A block triangular matrix has at least the value of its diagonal part. -/
  triangular : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ']
    [DecidableEq ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) (x : κ → X) (β : κ → ℝ) (u : Matrix ρ κ' ℤ)
    (v' : Matrix ρ' κ' ℤ) (x' : κ' → X) (β' : κ' → ℝ), Admissible Q v x → Admissible Q v' x' →
    Admissible Q (fromBlocks v u 0 v') (Sum.elim x x') →
    f (fromBlocks v 0 0 v') (Sum.elim x x') (Sum.elim β β') ≤
      f (fromBlocks v u 0 v') (Sum.elim x x') (Sum.elim β β')
  /-- Raising all shifts by `c` adds `c` for each row. -/
  raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → X)
    (β : κ → ℝ) (c : ℝ), Admissible Q v x →
    f v x (fun i => β i + c) = f v x β + Fintype.card ρ * c

/-- **The common core of the two height data**: a global function `J` and a function `Δ 𝔭` for each
prime `𝔭` in an index type `Pr`, all with the column rules, with `Δ 𝔭 ≤ J`, and `J` convex in the
shifts. -/
structure HeightCore (Q : X → Prop) (Pr : Type) (J : ColumnFunction X)
    (Δ : Pr → ColumnFunction X) : Prop where
  global : ColumnRules Q J
  atPrime : ∀ 𝔭, ColumnRules Q (Δ 𝔭)
  /-- The local value is at most the global one: the loss `J - Δ 𝔭` is not negative. -/
  le : ∀ (𝔭 : Pr) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → X) (β : κ → ℝ), Admissible Q v x → Δ 𝔭 v x β ≤ J v x β
  /-- The global value is convex in the shifts. -/
  convex : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → X),
    Admissible Q v x → ConvexOn ℝ Set.univ fun β : κ → ℝ => J v x β

/-! ### Consequences in the core -/

namespace HeightCore

variable {Q : X → Prop} {Pr : Type} {J : ColumnFunction X} {Δ : Pr → ColumnFunction X}

/-- The loss at a prime. -/
def loss (J : ColumnFunction X) (Δ : Pr → ColumnFunction X) (𝔭 : Pr) {ρ κ : Type} [Fintype ρ]
    [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → X) (β : κ → ℝ) : ℝ :=
  J v x β - Δ 𝔭 v x β

theorem loss_nonneg (h : HeightCore Q Pr J Δ) (𝔭 : Pr) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → X) (β : κ → ℝ) (hv : Admissible Q v x) :
    0 ≤ loss J Δ 𝔭 v x β :=
  sub_nonneg.2 (h.le 𝔭 v x β hv)

/-- The loss does not change when all shifts are raised: it sees shifts only through differences. -/
theorem loss_raise (h : HeightCore Q Pr J Δ) (𝔭 : Pr) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → X) (β : κ → ℝ) (c : ℝ) (hv : Admissible Q v x) :
    loss J Δ 𝔭 v x (fun i => β i + c) = loss J Δ 𝔭 v x β := by
  rw [loss, loss, h.global.raise v x β c hv, (h.atPrime 𝔭).raise v x β c hv]
  ring

/-- The loss of an identity matrix is zero. -/
theorem loss_one (h : HeightCore Q Pr J Δ) (𝔭 : Pr) {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (x : ρ → X) (β : ρ → ℝ) (hx : ∀ j, Q (x j)) : loss J Δ 𝔭 (1 : Matrix ρ ρ ℤ) x β = 0 := by
  rw [loss, h.global.diag x β hx, (h.atPrime 𝔭).diag x β hx, sub_self]

/-- Losses add over blocks. -/
theorem loss_fromBlocks (h : HeightCore Q Pr J Δ) (𝔭 : Pr) {ρ κ ρ' κ' : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (x : κ → X) (β : κ → ℝ) (v' : Matrix ρ' κ' ℤ) (x' : κ' → X) (β' : κ' → ℝ)
    (hv : Admissible Q v x) (hv' : Admissible Q v' x') :
    loss J Δ 𝔭 (fromBlocks v 0 0 v') (Sum.elim x x') (Sum.elim β β') =
      loss J Δ 𝔭 v x β + loss J Δ 𝔭 v' x' β' := by
  rw [loss, loss, loss, h.global.add v x β v' x' β' hv hv', (h.atPrime 𝔭).add v x β v' x' β' hv hv']
  ring

end HeightCore

end DefinitionCore
