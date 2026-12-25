import New.Model.Gaussian.LogVolume.Basic

/-!
# Clause 1 of the Definition: the height datum is submodular in the shifts (P3)

Lean anchor for `research/schmidt-height-datum/schmidt-height-datum-memo.md`, §3, statement P3
(Dec 25 2026). It completes `HeightRigidity` (P1, P2).

Let `vol` be any `ValuedModule.LogVolume R T` (Sernau's three laws, over any commutative ring, any
preordered labels; `one` is not used), and `v` a surjective matrix with columns labelled by `a` or
by `b`.

* `vol_add_vol_le` (**P3, general form**): if `m i ≤ a i`, `m i ≤ b i`, and `s i` is below `a i` or
  below `b i`, for every column `i`, then `vol v s + vol v m ≤ vol v a + vol v b`. With comparable
  labels, `s = a ∨ b` and `m = a ∧ b` qualify.
* `Gaussian.ConvexLogVolume.submodular`: for Sernau's convex log volumes, with the profiles `x`
  fixed and the shifts varying, `J (x, β ⊔ β') + J (x, β ⊓ β') ≤ J (x, β) + J (x, β')`. This holds
  for the global `J` and for every local `Δ 𝔭` of a `LocalLogVolumeFamily` (both are
  `ConvexLogVolume`s or `LogVolume`s).

The proof is the memo's: the copy matrix `[v | -v]` has the value `vol v (a ∨ b)` or more
(`vol_le_vol_fromCols_neg`), and the substitution `(x, x', y) ↦ (x + y, x' + y)` with one row
operation turns `diag(v, v)` into the block triangular `[[v, v, 0], [0, v, -v]]`, to which `add_le`
applies.
-/

open Matrix Finset ValuedModule

namespace DefinitionAnchors

variable {R T : Type} [CommRing R] [Preorder T] {κ ι : Type} [Fintype κ] [Fintype ι]
  [DecidableEq κ] [DecidableEq ι]

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
/-- `[v | -v]` is surjective if `v` is. -/
theorem fromCols_neg_surjective {v : Matrix κ ι R} (hv : v.mulVec.Surjective) :
    (v.fromCols (-v)).mulVec.Surjective := fun y => by
  obtain ⟨x, rfl⟩ := hv y
  exact ⟨Sum.elim x 0, by simp [fromCols_mulVec]⟩

omit [DecidableEq κ] in
/-- **Step 1.** If each label `s i` is below `a i` or below `b i`, then
`vol v s ≤ vol [v | -v] (a, b)`: `v` is `[v | -v]` times a matrix that picks, for each column, the
copy whose label lies above `s i`. -/
theorem vol_le_vol_fromCols_neg (vol : LogVolume R T) {v : Matrix κ ι R}
    (hv : v.mulVec.Surjective) (s a b : ι → T) (hs : ∀ i, s i ≤ a i ∨ s i ≤ b i) :
    vol v s ≤ vol (v.fromCols (-v)) (Sum.elim a b) := by
  classical
  let θ : Matrix (ι ⊕ ι) ι R := Matrix.of fun k i => Sum.elim
    (fun j => if j = i ∧ s i ≤ a i then 1 else 0) (fun j => if j = i ∧ ¬ s i ≤ a i then -1 else 0) k
  have eq : (1 : Matrix κ κ R) * v.fromCols (-v) * θ = v := by
    ext r i
    rw [Matrix.one_mul, Matrix.mul_apply, Fintype.sum_sum_type]
    by_cases h : s i ≤ a i <;> simp [θ, h]
  have respects : θ.RespectsLabels s (Sum.elim a b) := by
    rintro (j | j) i ne
    · by_cases h : j = i ∧ s i ≤ a i
      · obtain ⟨rfl, h⟩ := h; exact h
      · simp [θ, h] at ne
    · by_cases h : j = i ∧ ¬ s i ≤ a i
      · obtain ⟨rfl, h⟩ := h; exact (hs j).resolve_left h
      · simp [θ, h] at ne
  have := vol.mul_mul_le 1 θ respects rfl (fromCols_neg_surjective hv) (by rw [eq]; exact hv)
  rwa [eq] at this

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
/-- `diag(v, v')` is surjective if `v` and `v'` are. -/
theorem fromBlocks_diag_surjective {κ' ι' : Type} [Fintype ι'] {v : Matrix κ ι R}
    {v' : Matrix κ' ι' R} (hv : v.mulVec.Surjective) (hv' : v'.mulVec.Surjective) :
    (fromBlocks v 0 0 v').mulVec.Surjective :=
  mulVec_surjective_fromBlocks_zero₂₁ hv hv'

/-- **Step 2.** If `m i ≤ a i` and `m i ≤ b i` for every column, then
`vol v m + vol [v | -v] (a, b) ≤ vol v a + vol v b`. -/
theorem vol_add_vol_fromCols_neg_le (vol : LogVolume R T) {v : Matrix κ ι R}
    (hv : v.mulVec.Surjective) (m a b : ι → T) (ha : ∀ i, m i ≤ a i) (hb : ∀ i, m i ≤ b i) :
    vol v m + vol (v.fromCols (-v)) (Sum.elim a b) ≤ vol v a + vol v b := by
  classical
  let M : Matrix (κ ⊕ κ) (ι ⊕ (ι ⊕ ι)) R := fromBlocks v (v.fromCols 0) 0 (v.fromCols (-v))
  -- The block triangular matrix `[[v, v, 0], [0, v, -v]]` on the columns `(y | x, x')`.
  have tri := vol.add_le (v.fromCols 0) m (Sum.elim a b) hv (fromCols_neg_surjective hv)
  -- It is `l · diag(v, v) · θ` for the substitution `(x, x', y) ↦ (x + y, x' + y)` and the row
  -- operation `(r₁, r₂) ↦ (r₁, r₁ - r₂)`.
  let l : Matrix (κ ⊕ κ) (κ ⊕ κ) R := fromBlocks 1 0 1 (-1)
  let θ : Matrix (ι ⊕ ι) (ι ⊕ (ι ⊕ ι)) R := fromBlocks 1 (fromCols 1 0) 1 (fromCols 0 1)
  have eq : l * fromBlocks v 0 0 v * θ = M := by
    simp only [l, θ, M, fromBlocks_multiply]
    congr 1 <;> ext r i <;> (try rcases i with i | i) <;> simp
  have respects : θ.RespectsLabels (Sum.elim m (Sum.elim a b)) (Sum.elim a b) := by
    rintro (k | k) (i | i | i) ne <;>
      simp [θ, Matrix.one_apply] at ne <;> simp_all
  have mono := vol.mul_mul_le l θ respects rfl (fromBlocks_diag_surjective hv hv)
    (by rw [eq]; exact mulVec_surjective_fromBlocks_zero₂₁ hv (fromCols_neg_surjective hv))
  rw [eq, vol.fromBlocks_eq] at mono
  exact tri.trans mono

/-- **P3.** Let `m i ≤ a i`, `m i ≤ b i`, and let `s i` be below `a i` or below `b i`, for every
column `i` of a surjective matrix `v`. Then `vol v s + vol v m ≤ vol v a + vol v b`. For comparable
labels this is `vol (a ∨ b) + vol (a ∧ b) ≤ vol a + vol b`: every log volume is submodular in the
labels. -/
theorem vol_add_vol_le (vol : LogVolume R T) {v : Matrix κ ι R} (hv : v.mulVec.Surjective)
    (s m a b : ι → T) (hs : ∀ i, s i ≤ a i ∨ s i ≤ b i) (ha : ∀ i, m i ≤ a i)
    (hb : ∀ i, m i ≤ b i) : vol v s + vol v m ≤ vol v a + vol v b := by
  have h₁ := vol_le_vol_fromCols_neg vol hv s a b hs
  have h₂ := vol_add_vol_fromCols_neg_le vol hv m a b ha hb
  linarith

/-- P3 for a linear order of labels: `vol (a ⊔ b) + vol (a ⊓ b) ≤ vol a + vol b`. -/
theorem vol_sup_add_vol_inf_le {T : Type} [LinearOrder T] (vol : LogVolume R T)
    {v : Matrix κ ι R} (hv : v.mulVec.Surjective) (a b : ι → T) :
    vol v (a ⊔ b) + vol v (a ⊓ b) ≤ vol v a + vol v b :=
  vol_add_vol_le vol hv _ _ a b (fun i => (le_total (a i) (b i)).elim
    (fun h => .inr (by simp [h])) (fun h => .inl (by simp [h])))
    (fun i => inf_le_left) (fun i => inf_le_right)

end DefinitionAnchors

/-! ### Sernau's labels: fixed profiles, varying shifts -/

namespace DefinitionAnchors

open Gaussian Discrete

variable {O : Type} [CommRing O] {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ]
  [DecidableEq ι]

/-- **P3 for Sernau's labels.** With the profiles `x` fixed, every log volume on labels is
submodular in the shifts: `vol (x, β ⊔ β') + vol (x, β ⊓ β') ≤ vol (x, β) + vol (x, β')`. It applies
to the global `J` and to each local `Δ 𝔭`. -/
theorem vol_shift_submodular (vol : LogVolume O Label) {v : Matrix κ ι O}
    (hv : v.mulVec.Surjective) (x : ι → PartitionProfile) (β β' : ι → ℝ) :
    vol v (fun i => (x i, (β ⊔ β') i)) + vol v (fun i => (x i, (β ⊓ β') i)) ≤
      vol v (fun i => (x i, β i)) + vol v (fun i => (x i, β' i)) :=
  vol_add_vol_le vol hv _ _ _ _
    (fun i => (le_total (β i) (β' i)).elim
      (fun h => .inr ⟨rfl, by simp [h]⟩) (fun h => .inl ⟨rfl, by simp [h]⟩))
    (fun i => ⟨rfl, inf_le_left⟩) (fun i => ⟨rfl, inf_le_right⟩)

/-- P3 for Sernau's convex log volumes (for instance the global `J` of a `LocalLogVolumeFamily`). -/
theorem _root_.Gaussian.ConvexLogVolume.submodular (J : ConvexLogVolume O) {v : Matrix κ ι O}
    (hv : v.mulVec.Surjective) (x : ι → PartitionProfile) (β β' : ι → ℝ) :
    J.vol v (fun i => (x i, (β ⊔ β') i)) + J.vol v (fun i => (x i, (β ⊓ β') i)) ≤
      J.vol v (fun i => (x i, β i)) + J.vol v (fun i => (x i, β' i)) :=
  vol_shift_submodular J.toLogVolume hv x β β'

end DefinitionAnchors
