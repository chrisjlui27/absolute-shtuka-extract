import New.ModP.Family.Entropy

/-!
# Clause 2 of the Definition: the information layer has one constant

Lean anchor for `research/information-layer/information-layer-memo.md`, §2 (Dec 25 2026).

Sernau's `ModP.EntropyCone` has one field that fixes a unit of length, `norm_point_sq`: the point of
a fair bit has squared norm `log 2`. `InformationLayer` below is that class with the field removed.

* `InformationLayer.rescale`: a layer whose bit is not zero becomes an entropy cone, on the same
  cone `X` with the same sum `∔`, after the points of profiles are multiplied by one constant.
* `InformationLayer.norm_info_sq` (**rigidity**): in a layer whose bit is not zero,
  `‖𝓘(Z)‖² · log 2 = ‖F(bit)‖² · H(Z)` for every local variable `Z`. So the layer contributes one
  number, `c = ‖F(bit)‖² / log 2`, and `‖𝓘(Z)‖² = c · H(Z)` (`norm_info_sq_eq`).
* `not_cancellative` (**curved**): in an entropy cone the sum `∔` does not cancel.
* `InformationLayer.point_bit_eq_zero_of_cancellative`: a layer whose sum cancels has `c = 0`.
* `InformationLayer.dist_info_xor_sq`: the size of the failure, `d(𝓘(E + D), 𝓘(E))² = 2 c log 2`
  for independent fair bits, although both points have the same sum with `𝓘(D)`.

The case `c = 0` (bit zero, nothing to rescale) is proved in `LayerRigidityZero.lean`
(`norm_info_sq_all`), through a copy of Sernau's family calculus without the unit field.
-/

open Function Filter Discrete CatZeroCone ModP
open scoped NNReal RealInnerProductSpace

namespace DefinitionAnchors

/-- Sernau's `ModP.EntropyCone` without the unit of length `norm_point_sq`: a CAT(0) cone with an
isometric action of the local permutations, a point for each partition profile, additive in the
coefficients, and a closed invariant subcone of centered points that are orthogonal on independent
variables. The zero map is an example on any cone with a trivial action. -/
class InformationLayer (X : Type*) [CatZeroCone X] extends MulAction LocalPerm X,
    IsIsometricSMul LocalPerm X, SMulCommClass LocalPerm ℝ≥0 X where
  /-- The point of a partition profile. -/
  point (X) : PartitionProfile → X
  smul_point (g : LocalPerm) x : g • point x = point (g • x)
  point_add ξ η : point (.ofCoeffs (ξ + η)) = point (.ofCoeffs ξ) ∔ point (.ofCoeffs η)
  /-- The centered points. -/
  centered (X) : Set X
  isSubcone_centered : IsSubcone centered
  smul_mem_centered (g : LocalPerm) : ∀ x ∈ centered, g • x ∈ centered
  point_mem_centered x : point x ∈ centered
  centered_subset_closure :
    centered ⊆ closure {t | ∀ᶠ I in atTop, Splits (point (.block 1 I)) (point (.block (-1) I)) t}
  inner_eq_zero {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β} : Independent Z Z' →
    ∀ x ∈ centered, ∀ y ∈ centered, DependsOnVar x Z → DependsOnVar y Z' → ⟪x, y⟫ = 0

namespace InformationLayer

variable {X : Type*} [CatZeroCone X]

/-- An entropy cone is an information layer: forget the unit. -/
@[reducible] def ofEntropyCone [EntropyCone X] : InformationLayer X where
  point := EntropyCone.point X
  smul_point := EntropyCone.smul_point
  point_add := EntropyCone.point_add
  centered := EntropyCone.centered X
  isSubcone_centered := EntropyCone.isSubcone_centered
  smul_mem_centered := EntropyCone.smul_mem_centered
  point_mem_centered := EntropyCone.point_mem_centered
  centered_subset_closure := EntropyCone.centered_subset_closure
  inner_eq_zero := EntropyCone.inner_eq_zero

variable [InformationLayer X]

variable (X) in
/-- The point `F(bit)` of the fair bit at the site `(2, 0)`. -/
noncomputable abbrev bit : X := point X (.block 1 {(2, 0)})

variable (X) in
/-- The one constant of the layer: `c = ‖F(bit)‖² / log 2`. -/
noncomputable def constant : ℝ := ‖bit X‖ ^ 2 / Real.log 2

theorem constant_nonneg : 0 ≤ constant X :=
  div_nonneg (sq_nonneg _) (Real.log_nonneg one_le_two)

theorem constant_eq_zero_iff : constant X = 0 ↔ bit X = 0 := by
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp [constant, this]

variable (X) in
/-- The information point of a local variable, as in `ModP.info`: the projection of `F(I)` to the
points that depend only on `Z`. -/
noncomputable def info {α : Type} (Z : SampleSpace → α) : X :=
  condProj Z (point X (.block 1 (Classical.epsilon fun I => Z.FactorsThrough (pattern I))))

/-- The points of profiles multiplied by `s` form an entropy cone, if `s² ‖F(bit)‖² = log 2`. The
cone, its sum, the action and the centered points are unchanged. -/
@[reducible] def rescale (s : ℝ≥0) (hs : (s : ℝ) ^ 2 * ‖bit X‖ ^ 2 = Real.log 2) :
    EntropyCone X where
  point x := s • point X x
  smul_point g x := by rw [smul_comm, smul_point]
  point_add ξ η := by rw [point_add, smul_coneAdd]
  norm_point_sq := by rw [CatZeroCone.norm_smul, mul_pow, hs]
  centered := centered X
  isSubcone_centered := isSubcone_centered
  smul_mem_centered := smul_mem_centered
  point_mem_centered x := isSubcone_centered.smul_mem s _ (point_mem_centered x)
  centered_subset_closure := centered_subset_closure.trans <| closure_mono fun t ht => by
    filter_upwards [ht] with I hI
    simp only [Splits, ← smul_coneAdd, CatZeroCone.inner_smul_right] at hI ⊢
    rw [hI, mul_add]
  inner_eq_zero := inner_eq_zero

/-- The projection commutes with scaling. -/
theorem condProj_nnreal_smul {α : Type} (Z : SampleSpace → α) (s : ℝ≥0) (u : X) :
    condProj Z (s • u) = s • condProj Z u :=
  condProj_eq_of_isGradientOn
    ⟨(dependsOnVar_condProj Z u).nnreal_smul s,
      fun w hw => by
        rw [CatZeroCone.inner_smul_left, CatZeroCone.inner_smul_left]
        exact mul_le_mul_of_nonneg_left (DependsOnVar.inner_le_inner_condProj hw u) s.2,
      by rw [CatZeroCone.norm_smul, inner_smul_smul, inner_condProj_self]; exact le_of_eq (by ring)⟩

/-- The information point of the rescaled cone is the rescaled information point. -/
theorem info_rescale (s : ℝ≥0) (hs : (s : ℝ) ^ 2 * ‖bit X‖ ^ 2 = Real.log 2) {α : Type}
    (Z : SampleSpace → α) : @ModP.info X _ (rescale s hs) α Z = s • info X Z := by
  rw [info, ← condProj_nnreal_smul]
  rfl

/-- The scale that makes a nonzero bit have squared norm `log 2`. -/
theorem exists_scale (h : bit X ≠ 0) :
    ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ) ^ 2 * ‖bit X‖ ^ 2 = Real.log 2 := by
  have pos : 0 < ‖bit X‖ ^ 2 :=
    pow_pos ((CatZeroCone.norm_nonneg _).lt_of_ne' (by simpa using h)) 2
  have ratio : 0 < Real.log 2 / ‖bit X‖ ^ 2 := div_pos (Real.log_pos one_lt_two) pos
  lift √(Real.log 2 / ‖bit X‖ ^ 2) to ℝ≥0 using Real.sqrt_nonneg _ with s hs
  refine ⟨s, ?_, ?_⟩
  · exact_mod_cast hs ▸ Real.sqrt_pos.2 ratio
  · rw [hs, Real.sq_sqrt ratio.le, div_mul_cancel₀ _ pos.ne']

/-- **Rigidity of the information layer.** In a layer whose bit is not zero, the squared norm of
every information point is the entropy up to the one constant of the layer:
`‖𝓘(Z)‖² · log 2 = ‖F(bit)‖² · H(Z)`. -/
theorem norm_info_sq {α : Type} {Z : SampleSpace → α} (h : bit X ≠ 0) (hZ : DependsOnFinite Z) :
    ‖info X Z‖ ^ 2 * Real.log 2 = ‖bit X‖ ^ 2 * entropy Z := by
  obtain ⟨s, -, hs⟩ := exists_scale h
  have key := @ModP.norm_info_sq X _ (rescale s hs) α Z hZ
  rw [info_rescale, CatZeroCone.norm_smul, mul_pow] at key
  rw [← hs, ← key]
  ring

/-- Rigidity, with the constant: `‖𝓘(Z)‖² = c · H(Z)`. -/
theorem norm_info_sq_eq {α : Type} {Z : SampleSpace → α} (h : bit X ≠ 0)
    (hZ : DependsOnFinite Z) : ‖info X Z‖ ^ 2 = constant X * entropy Z := by
  have := norm_info_sq h hZ
  have log2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [constant]
  field_simp
  linarith

end InformationLayer

/-! ### The sum of an entropy cone does not cancel -/

section Curved

variable {X : Type*} [CatZeroCone X]

/-- Independent fair bits `E`, `D` in an entropy cone: `𝓘(E + D)` and `𝓘(E)` have the same sum with
`𝓘(D)`, are orthogonal, and both have squared norm `log 2`. -/
theorem exists_xor_triple [EntropyCone X] :
    ∃ x y z : X, x ∔ z = y ∔ z ∧ ⟪x, y⟫ = 0 ∧ ‖x‖ ^ 2 = Real.log 2 ∧ ‖y‖ ^ 2 = Real.log 2 := by
  obtain ⟨E, D, joint⟩ := ModP.exists_uniform_pair (Γ := ZMod 2) (ZMod 2)
  have hE := joint.fst
  have hD := joint.snd
  have ind : Independent E D := joint.independent
  have sum := hD.add_comp_and_independent ind.symm (id : ZMod 2 → ZMod 2)
  have same : ModP.info X (E + D) ∔ ModP.info X D = ModP.info X E ∔ ModP.info X D :=
    ModP.info_add_comp_coneAdd_info hE ind id
  have comm : D + id ∘ E = E + D := by ext ω; simp [add_comm]
  rw [comm] at sum
  refine ⟨_, _, _, same, sum.2.inner_eq_zero dependsOnVar_info dependsOnVar_info, ?_, ?_⟩
  · rw [sum.1.norm_info_sq]; simp
  · rw [hE.norm_info_sq]; simp

/-- **An entropy cone is curved:** its sum `∔` does not cancel. -/
theorem not_cancellative [EntropyCone X] : ¬ ∀ x y z : X, x ∔ z = y ∔ z → x = y := by
  intro cancel
  obtain ⟨x, y, z, same, orth, hx, -⟩ := exists_xor_triple (X := X)
  obtain rfl := cancel x y z same
  rw [inner_self, hx] at orth
  exact (Real.log_pos one_lt_two).ne' orth

/-- The size of the failure: the two points with equal sums are at squared distance `2 log 2`. -/
theorem exists_dist_sq_eq [EntropyCone X] :
    ∃ x y z : X, x ∔ z = y ∔ z ∧ dist x y ^ 2 = 2 * Real.log 2 := by
  obtain ⟨x, y, z, same, orth, hx, hy⟩ := exists_xor_triple (X := X)
  exact ⟨x, y, z, same, by rw [dist_sq_eq, orth, hx, hy]; ring⟩

namespace InformationLayer

variable [InformationLayer X]

/-- **A cancellative layer is degenerate.** If the sum `∔` of the cone cancels (as in a Hilbert
space), the bit of every information layer on it is zero, so its constant is `0`. -/
theorem bit_eq_zero_of_cancellative (cancel : ∀ x y z : X, x ∔ z = y ∔ z → x = y) :
    bit X = 0 := by
  by_contra h
  obtain ⟨s, -, hs⟩ := exists_scale h
  exact @not_cancellative X _ (rescale s hs) cancel

theorem constant_eq_zero_of_cancellative (cancel : ∀ x y z : X, x ∔ z = y ∔ z → x = y) :
    constant X = 0 :=
  constant_eq_zero_iff.2 (bit_eq_zero_of_cancellative cancel)

/-- The size of the failure of cancellation is the constant: a layer with constant `c ≠ 0` has
points `x`, `y`, `z` with `x ∔ z = y ∔ z` and `d(x, y)² = 2 c log 2`. -/
theorem exists_dist_sq_eq (h : bit X ≠ 0) :
    ∃ x y z : X, x ∔ z = y ∔ z ∧ dist x y ^ 2 = 2 * constant X * Real.log 2 := by
  obtain ⟨s, pos, hs⟩ := exists_scale h
  obtain ⟨x, y, z, same, d⟩ := @DefinitionAnchors.exists_dist_sq_eq X _ (rescale s hs)
  have s0 : (s : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have log2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine ⟨s⁻¹ • x, s⁻¹ • y, s⁻¹ • z, by rw [← smul_coneAdd, same, smul_coneAdd], ?_⟩
  rw [dist_smul_smul, mul_pow, d, constant, ← hs]
  push_cast
  field_simp

end InformationLayer

end Curved

end DefinitionAnchors
