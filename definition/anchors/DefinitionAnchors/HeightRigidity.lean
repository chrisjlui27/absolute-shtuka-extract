import New.Model.Gaussian.LogVolume.Basic

/-!
# Clause 1 of the Definition: the height datum is rigid on one profile

Lean anchor for `research/schmidt-height-datum/schmidt-height-datum-memo.md`, §3 (Dec 25 2026),
statements P1 and P2.

`vol` is any `ValuedModule.LogVolume R T` (Sernau's three laws), `wt : T → ℝ` a weight on labels,
and `one` the normalisation `vol 1 p = ∑ wt (p i)` on identity matrices. A *basis* of a matrix `v`
with rows `κ` is a choice `e : κ → ι` of columns whose square matrix `v.submatrix id e` is
invertible.

* `sum_le_vol_of_basis` (**P1**): `∑ k, wt (a (e k)) ≤ vol v a` for every basis `e`, over any
  commutative ring and for any labels.
* `vol_eq_sum_of_respects` : equality, if the matrix `(v_e)⁻¹ v` that expresses the columns in the
  basis respects the labels.
* `vol_eq_sum_of_maximal`, `exists_basis_vol_eq`, `isGreatest_vol` (**P2**): over a field, if labels
  are compared through their weights (as labels with one profile are), then `vol v a` is the
  greatest weight of a basis: `vol v a = max_I ∑_{i ∈ I} wt (a i)`. No other value is possible.
* `ConvexLogVolume.isGreatest_vol_of_profile`: the case of Sernau's `ConvexLogVolume` over a field,
  all columns labelled by one profile `x` with shifts `β`: `J v (x, β) = max_I ∑_{i ∈ I} β i`,
  whatever the profile `x` is.

P3 of the memo (submodularity in the shifts) is in `Submodular.lean` (any log volume) and
`CoreSubmodular.lean` (the common core, so also the release's functional).
-/

open Matrix Finset ValuedModule

namespace DefinitionAnchors

variable {R T : Type} [CommRing R] [Preorder T] {κ ι : Type} [Fintype κ] [Fintype ι]
  [DecidableEq κ] [DecidableEq ι]

omit [Fintype κ] [DecidableEq κ] in
/-- The columns `e k` of `v`, as a product with a selection matrix. -/
theorem mul_selection (v : Matrix κ ι R) (e : κ → ι) :
    v * (1 : Matrix ι ι R).submatrix id e = v.submatrix id e := by
  ext k k'
  simp [Matrix.mul_apply, Matrix.one_apply]

omit [Fintype κ] [Fintype ι] [DecidableEq κ] in
/-- The selection matrix respects the labels `a ∘ e` and `a`. -/
theorem respectsLabels_selection (a : ι → T) (e : κ → ι) :
    ((1 : Matrix ι ι R).submatrix id e).RespectsLabels (a ∘ e) a := fun i k ne => by
  have : i = e k := by
    by_contra h
    exact ne (by simp [h])
  simp [this]

variable (vol : LogVolume R T) (wt : T → ℝ)
  (one : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (p : κ → T),
    vol (1 : Matrix κ κ R) p = ∑ i, wt (p i))
include one

/-- **P1.** A set of columns with an invertible square matrix bounds the log volume from below by
the sum of its weights. -/
theorem sum_le_vol_of_basis {v : Matrix κ ι R} (a : ι → T) (hv : v.mulVec.Surjective)
    {e : κ → ι} {l : Matrix κ κ R} (inv : l * v.submatrix id e = 1) :
    ∑ k, wt (a (e k)) ≤ vol v a := by
  have eq : l * v * (1 : Matrix ι ι R).submatrix id e = 1 := by
    rw [Matrix.mul_assoc, mul_selection, inv]
  have onto : (l * v * (1 : Matrix ι ι R).submatrix id e).mulVec.Surjective := by
    rw [eq]; exact fun y => ⟨y, by simp⟩
  have := vol.mul_mul_le l ((1 : Matrix ι ι R).submatrix id e) (respectsLabels_selection a e)
    rfl hv onto
  rw [eq, one] at this
  exact this

/-- If the matrix `l v` of the columns of `v` in the basis `e` respects the labels, the log volume
is the weight of the basis. -/
theorem vol_eq_sum_of_respects {v : Matrix κ ι R} (a : ι → T) (hv : v.mulVec.Surjective)
    {e : κ → ι} {l : Matrix κ κ R} (inv : l * v.submatrix id e = 1)
    (respects : (l * v).RespectsLabels a (a ∘ e)) : vol v a = ∑ k, wt (a (e k)) := by
  refine le_antisymm ?_ (sum_le_vol_of_basis vol wt one a hv inv)
  have inv' : v.submatrix id e * l = 1 := mul_eq_one_comm.1 inv
  have eq : v.submatrix id e * 1 * (l * v) = v := by
    rw [Matrix.mul_one, ← Matrix.mul_assoc, inv', Matrix.one_mul]
  have := vol.mul_mul_le (v.submatrix id e) (v := (1 : Matrix κ κ R)) (l * v) respects rfl
    (fun y => ⟨y, by simp⟩) (by rw [eq]; exact hv)
  rw [eq, one] at this
  exact this

end DefinitionAnchors

/-! ### Fields -/

namespace DefinitionAnchors

variable {K T : Type} [Field K] [Preorder T] {κ ι : Type} [Fintype κ] [Fintype ι]
  [DecidableEq κ] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A surjective matrix over a field has a basis of columns. -/
theorem exists_basis_of_surjective {v : Matrix κ ι K} (hv : v.mulVec.Surjective) :
    ∃ e : κ → ι, IsUnit (v.submatrix id e) := by
  -- The columns span; choose a basis among them and index it by the rows.
  classical
  have span : Submodule.span K (Set.range v.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.2 hv
  obtain ⟨b, sub, span_b, li⟩ := exists_linearIndependent K (Set.range v.col)
  have top : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : b → κ → K)) := by
    rw [Subtype.range_coe, span_b, span]
  let B := Module.Basis.mk li top
  let σ : κ ≃ b := (Pi.basisFun K κ).indexEquiv B
  choose e he using fun k => sub (σ k).2
  refine ⟨e, ?_⟩
  rw [← Matrix.linearIndependent_col_iff_isUnit]
  have cols : (v.submatrix id e).col = (Subtype.val : b → κ → K) ∘ σ := by
    ext k j
    have := congrFun (he k) j
    simpa [Matrix.col] using this
  rw [cols]
  exact li.comp _ σ.injective

/-- Replacing the column `k` of the identity by `c` gives the determinant `c k`. -/
theorem det_updateCol_one' (k : κ) (c : κ → K) : ((1 : Matrix κ κ K).updateCol k c).det = c k := by
  rw [← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

variable (vol : LogVolume K T) (wt : T → ℝ)
  (one : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (p : κ → T),
    vol (1 : Matrix κ κ K) p = ∑ i, wt (p i))
include one

/-- **P2, the exchange step.** Over a field, let labels be compared through their weights, and let
`e` be a basis of greatest weight. Then the log volume is the weight of `e`. -/
theorem vol_eq_sum_of_maximal {v : Matrix κ ι K} (a : ι → T) (hv : v.mulVec.Surjective)
    (hT : ∀ i j, wt (a i) ≤ wt (a j) → a i ≤ a j) {e : κ → ι} (he : IsUnit (v.submatrix id e))
    (max : ∀ e' : κ → ι, IsUnit (v.submatrix id e') →
      ∑ k, wt (a (e' k)) ≤ ∑ k, wt (a (e k))) :
    vol v a = ∑ k, wt (a (e k)) := by
  obtain ⟨l, inv⟩ := he.exists_left_inv
  refine vol_eq_sum_of_respects vol wt one a hv inv fun k i ne => ?_
  -- Exchange: the columns `e` with `e k` replaced by `i` are a basis, as `(l v) k i ≠ 0`.
  let e' := Function.update e k i
  have swap : l * v.submatrix id e' = (1 : Matrix κ κ K).updateCol k fun j => (l * v) j i := by
    ext j k'
    by_cases h : k' = k
    · subst h
      simp [e', Matrix.mul_apply]
    · have := congrFun (congrFun inv j) k'
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id] at this
      simp [e', h, Matrix.mul_apply, this]
  have unit : IsUnit (v.submatrix id e') := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have det : (l * v.submatrix id e').det = (l * v) k i := by rw [swap, det_updateCol_one']
    rw [Matrix.det_mul] at det
    exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul (det ▸ ne))
  have weights := max e' unit
  have split : ∑ k', wt (a (e' k')) + wt (a (e k)) = ∑ k', wt (a (e k')) + wt (a i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase (f := fun k' => wt (a (e k'))) _ (Finset.mem_univ k)]
    have rest : ∑ k' ∈ univ.erase k, wt (a (e' k')) = ∑ k' ∈ univ.erase k, wt (a (e k')) :=
      Finset.sum_congr rfl fun k' hk' => by simp [e', Finset.ne_of_mem_erase hk']
    simp only [rest, e', Function.update_self]
    ring
  exact hT _ _ (by linarith)

/-- **P2.** Over a field, if labels are compared through their weights, the log volume of a
surjective matrix is the weight of some basis of columns. -/
theorem exists_basis_vol_eq {v : Matrix κ ι K} (a : ι → T) (hv : v.mulVec.Surjective)
    (hT : ∀ i j, wt (a i) ≤ wt (a j) → a i ≤ a j) :
    ∃ e : κ → ι, IsUnit (v.submatrix id e) ∧ vol v a = ∑ k, wt (a (e k)) := by
  classical
  obtain ⟨e₀, h₀⟩ := exists_basis_of_surjective hv
  let bases : Finset (κ → ι) := univ.filter fun e => IsUnit (v.submatrix id e)
  obtain ⟨e, he, max⟩ := bases.exists_max_image (fun e => ∑ k, wt (a (e k))) ⟨e₀, by simp [bases, h₀]⟩
  have he' : IsUnit (v.submatrix id e) := by simpa [bases] using he
  exact ⟨e, he', vol_eq_sum_of_maximal vol wt one a hv hT he' fun e' h' =>
    max e' (by simp [bases, h'])⟩

/-- **P2, as a maximum: the global height datum has no freedom on one profile.** Over a field, if
labels are compared through their weights, `vol v a` is the greatest of the weights
`∑ k, wt (a (e k))` of the bases `e` of columns of `v`. -/
theorem isGreatest_vol {v : Matrix κ ι K} (a : ι → T) (hv : v.mulVec.Surjective)
    (hT : ∀ i j, wt (a i) ≤ wt (a j) → a i ≤ a j) :
    IsGreatest {w | ∃ e : κ → ι, IsUnit (v.submatrix id e) ∧ w = ∑ k, wt (a (e k))} (vol v a) := by
  obtain ⟨e, he, eq⟩ := exists_basis_vol_eq vol wt one a hv hT
  refine ⟨⟨e, he, eq⟩, ?_⟩
  rintro _ ⟨e', he', rfl⟩
  obtain ⟨l, inv⟩ := he'.exists_left_inv
  exact sum_le_vol_of_basis vol wt one a hv inv

end DefinitionAnchors

/-! ### Sernau's convex log volumes -/

namespace DefinitionAnchors

open Gaussian Discrete

variable {K : Type} [Field K] {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **Rigidity of the global log volume on one profile.** Let `J` be a convex log volume over a
field (for instance the global `J` of a `LocalLogVolumeFamily`). On a surjective matrix whose
columns all carry the profile `x`, with shifts `β`, the value of `J` is
`max_I ∑_{i ∈ I} β i` over the bases `I` of columns: Schmidt's tropical value, whatever `x` is. -/
theorem _root_.Gaussian.ConvexLogVolume.isGreatest_vol_of_profile (J : ConvexLogVolume K) {v : Matrix κ ι K}
    (hv : v.mulVec.Surjective) (x : PartitionProfile) (β : ι → ℝ) :
    IsGreatest {w | ∃ e : κ → ι, IsUnit (v.submatrix id e) ∧ w = ∑ k, β (e k)}
      (J.vol v fun i => (x, β i)) :=
  isGreatest_vol J.toLogVolume Prod.snd (fun p => J.one p) (fun i => (x, β i)) hv
    fun _ _ le => ⟨rfl, le⟩

/-- A lower bound for any profiles: `∑_{i ∈ I} β i ≤ J v p` for every basis `I` of columns. -/
theorem _root_.Gaussian.ConvexLogVolume.sum_le_vol (J : ConvexLogVolume K) {v : Matrix κ ι K}
    (hv : v.mulVec.Surjective) (p : ι → Label) {e : κ → ι} (he : IsUnit (v.submatrix id e)) :
    ∑ k, (p (e k)).2 ≤ J.vol v p := by
  obtain ⟨l, inv⟩ := he.exists_left_inv
  exact sum_le_vol_of_basis J.toLogVolume Prod.snd (fun p => J.one p) p hv inv

/-- Two convex log volumes over a field agree on every surjective matrix with one profile. -/
theorem _root_.Gaussian.ConvexLogVolume.vol_eq_of_profile (J J' : ConvexLogVolume K) {v : Matrix κ ι K}
    (hv : v.mulVec.Surjective) (x : PartitionProfile) (β : ι → ℝ) :
    J.vol v (fun i => (x, β i)) = J'.vol v fun i => (x, β i) :=
  (J.isGreatest_vol_of_profile hv x β).unique (J'.isGreatest_vol_of_profile hv x β)

end DefinitionAnchors
