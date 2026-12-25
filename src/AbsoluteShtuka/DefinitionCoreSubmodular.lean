import AbsoluteShtuka.DefinitionCore

/-!
# P3 in the common core: both height data are submodular in the shifts

Lean anchor for `research/schmidt-height-datum/schmidt-height-datum-memo.md`, §3, statement P3,
proved from the column rules of `DefinitionCore` alone. This file uses Mathlib only and is the same
text in both trees except the import line (`src/AbsoluteShtuka/DefinitionCoreSubmodular.lean` and
`definition/anchors/DefinitionAnchors/CoreSubmodular.lean`), so P3 holds for the release's
`GaussianFunctionalAxioms` (through `DefinitionCoreOfRelease.heightCore`) and for Sernau's
`LocalLogVolumeFamily` (through `CoreOfSernau.heightCore`), for `J` and for every `Δ 𝔭`.

* `ColumnRules.submodular`: on an admissible matrix with fixed profiles,
  `f (β ⊔ β') + f (β ⊓ β') ≤ f β + f β'`.
* `HeightCore.submodular_global`, `HeightCore.submodular_atPrime`: the two cases.

Proof (the memo's, arranged so that every matrix stays admissible): `v = [-v | v] θ` with `θ`
picking the copy with the larger shift gives `f (β ⊔ β') ≤ f [-v | v] (β, β')`; the substitution
`(x, x', y) ↦ (x + y, x' + y)` and the row operation `r₂ ↦ r₂ - r₁` turn `diag(v, v)` into the
block triangular `[[v, v, 0], [0, -v, v]]`, whose value is at least `f (β ⊓ β') + f [-v | v] (β, β')`.
-/

namespace DefinitionCore

open Matrix

variable {X : Type} {Q : X → Prop} {f : ColumnFunction X}

section Admissible

variable {ρ κ : Type} [DecidableEq ρ]

theorem admissible_fromCols_neg {v : Matrix ρ κ ℤ} {x : κ → X} (hv : Admissible Q v x) :
    Admissible Q (fromCols (-v) v) (Sum.elim x x) := by
  refine ⟨by rintro (i | i) <;> exact hv.1 i, fun j => ?_⟩
  obtain ⟨i, hi⟩ := hv.2 j
  exact ⟨.inr i, fun j' => by simpa using hi j'⟩

theorem admissible_diag {v : Matrix ρ κ ℤ} {x : κ → X} (hv : Admissible Q v x) :
    Admissible Q (fromBlocks v 0 0 v) (Sum.elim x x) := by
  refine ⟨by rintro (i | i) <;> exact hv.1 i, ?_⟩
  rintro (j | j) <;> obtain ⟨i, hi⟩ := hv.2 j
  · exact ⟨.inl i, by rintro (j' | j') <;> simp [hi]⟩
  · exact ⟨.inr i, by rintro (j' | j') <;> simp [hi]⟩

theorem admissible_triangular {v : Matrix ρ κ ℤ} {x : κ → X} (hv : Admissible Q v x) :
    Admissible Q (fromBlocks v (fromCols v 0) 0 (fromCols (-v) v))
      (Sum.elim x (Sum.elim x x)) := by
  refine ⟨by rintro (i | i | i) <;> exact hv.1 i, ?_⟩
  rintro (j | j) <;> obtain ⟨i, hi⟩ := hv.2 j
  · exact ⟨.inl i, by rintro (j' | j') <;> simp [hi]⟩
  · exact ⟨.inr (.inr i), by rintro (j' | j') <;> simp [hi]⟩

end Admissible

/-- **P3 from the column rules.** On an admissible matrix whose columns keep their profiles `x`,
`f (β ⊔ β') + f (β ⊓ β') ≤ f β + f β'`. -/
theorem ColumnRules.submodular (h : ColumnRules Q f) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] [DecidableEq κ] (v : Matrix ρ κ ℤ) (x : κ → X) (β β' : κ → ℝ)
    (hv : Admissible Q v x) :
    f v x (β ⊔ β') + f v x (β ⊓ β') ≤ f v x β + f v x β' := by
  classical
  let W : Matrix ρ (κ ⊕ κ) ℤ := fromCols (-v) v
  have hW := admissible_fromCols_neg hv
  -- Step 1: `v = [-v | v] θ`, `θ` picks the copy with the larger shift.
  have step₁ : f v x (β ⊔ β') ≤ f W (Sum.elim x x) (Sum.elim β β') := by
    let θ : Matrix (κ ⊕ κ) κ ℤ := Matrix.of fun k i => Sum.elim
      (fun j => if j = i ∧ β' i ≤ β i then -1 else 0)
      (fun j => if j = i ∧ β i < β' i then 1 else 0) k
    have eq : v = (1 : Matrix ρ ρ ℤ) * W * θ := by
      ext r i
      rw [Matrix.one_mul, Matrix.mul_apply, Fintype.sum_sum_type]
      by_cases hi : β' i ≤ β i
      · simp [W, θ, hi, not_lt.2 hi]
      · simp [W, θ, hi, not_le.1 hi]
    refine h.mono W (Sum.elim x x) (Sum.elim β β') v x (β ⊔ β') 1 1 θ hW hv (by simp) (by simp)
      eq ?_
    rintro (j | j) i ne
    · by_cases hj : j = i ∧ β' i ≤ β i
      · obtain ⟨rfl, hj⟩ := hj; exact ⟨rfl, by simp [hj]⟩
      · simp [θ, hj] at ne
    · by_cases hj : j = i ∧ β i < β' i
      · obtain ⟨rfl, hj⟩ := hj; exact ⟨rfl, by simp [hj.le]⟩
      · simp [θ, hj] at ne
  -- Step 2: `diag(v, v)` becomes `[[v, v, 0], [0, -v, v]]` after a substitution and a row operation.
  have step₂ : f v x (β ⊓ β') + f W (Sum.elim x x) (Sum.elim β β') ≤ f v x β + f v x β' := by
    let M : Matrix (ρ ⊕ ρ) (κ ⊕ (κ ⊕ κ)) ℤ := fromBlocks v (fromCols v 0) 0 W
    let θ : Matrix (κ ⊕ κ) (κ ⊕ (κ ⊕ κ)) ℤ := fromBlocks 1 (fromCols 1 0) 1 (fromCols 0 1)
    let p : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) ℤ := fromBlocks 1 0 (-1) 1
    let p' : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) ℤ := fromBlocks 1 0 1 1
    have eq : M = p * fromBlocks v 0 0 v * θ := by
      simp only [M, W, p, θ, fromBlocks_multiply]
      congr 1 <;> ext r i <;> (try rcases i with i | i) <;> simp
    have tri := h.triangular v x (β ⊓ β') (fromCols v 0) W (Sum.elim x x) (Sum.elim β β') hv hW
      (admissible_triangular hv)
    rw [h.add v x (β ⊓ β') W (Sum.elim x x) (Sum.elim β β') hv hW] at tri
    have mono := h.mono (fromBlocks v 0 0 v) (Sum.elim x x) (Sum.elim β β') M
      (Sum.elim x (Sum.elim x x)) (Sum.elim (β ⊓ β') (Sum.elim β β')) p p' θ (admissible_diag hv)
      (admissible_triangular hv) (by simp [p, p', fromBlocks_multiply])
      (by simp [p, p', fromBlocks_multiply]) eq (by
        rintro (k | k) (i | i | i) ne <;> simp [θ, Matrix.one_apply] at ne <;> simp_all)
    rw [h.add v x β v x β' hv hv] at mono
    exact tri.trans mono
  linarith

namespace HeightCore

variable {Pr : Type} {J : ColumnFunction X} {Δ : Pr → ColumnFunction X}

/-- P3 for the global height. -/
theorem submodular_global (h : HeightCore Q Pr J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] [DecidableEq κ] (v : Matrix ρ κ ℤ) (x : κ → X) (β β' : κ → ℝ)
    (hv : Admissible Q v x) :
    J v x (β ⊔ β') + J v x (β ⊓ β') ≤ J v x β + J v x β' :=
  h.global.submodular v x β β' hv

/-- P3 at each prime. -/
theorem submodular_atPrime (h : HeightCore Q Pr J Δ) (𝔭 : Pr) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (v : Matrix ρ κ ℤ) (x : κ → X) (β β' : κ → ℝ)
    (hv : Admissible Q v x) :
    Δ 𝔭 v x (β ⊔ β') + Δ 𝔭 v x (β ⊓ β') ≤ Δ 𝔭 v x β + Δ 𝔭 v x β' :=
  (h.atPrime 𝔭).submodular v x β β' hv

end HeightCore

end DefinitionCore
