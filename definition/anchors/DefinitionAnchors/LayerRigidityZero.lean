import DefinitionAnchors.LayerRigidity
import DefinitionAnchors.LayerFamily.Entropy

/-!
# Clause 2 of the Definition: rigidity of the information layer for every constant, `c = 0` included

`LayerRigidity` proves `‖𝓘(Z)‖² = c · H(Z)` when the bit is not zero, by rescaling to Sernau's unit.
This file closes the case `c = 0`.

`DefinitionAnchors/LayerFamily/` is a copy of the part of Sernau's family calculus that his proof of
`‖𝓘(E)‖² = log N` uses (`New/ModP/Family/{EntropyCone, Info, OppositeInfo, Basic, Order,
SubtractInfo, Lattice}` and the first section of `Entropy`), with the one field `norm_point_sq`
deleted from the class and the namespace renamed `ModPLayer` (a few lemmas in Sernau's `Discrete`
namespaces carry a suffix `L` to avoid name clashes). Only that field was removed; every other
proof is Sernau's, unchanged, which checks that it was used nowhere else on the way. The one new
statement there is `ModPLayer.norm_one_sq_mul_log_two`, `‖𝓘(E)‖² · log 2 = ‖F(bit)‖² · log N` for
uniform `E`, from which `ModPLayer.info_eq_zero_of_bit` follows.

* `InformationLayer.toLayer`: an `InformationLayer` is the forked class (same fields).
* `InformationLayer.info_eq_zero_of_bit`: if the bit is zero, every information point is zero.
* `InformationLayer.norm_info_sq_all`, `norm_info_sq_eq_all` (**rigidity, every `c`**):
  `‖𝓘(Z)‖² · log 2 = ‖F(bit)‖² · H(Z)`, that is `‖𝓘(Z)‖² = c · H(Z)`, with no hypothesis on the bit.
-/

open Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace DefinitionAnchors.InformationLayer

variable {X : Type*} [CatZeroCone X] [InformationLayer X]

/-- An information layer is an instance of the forked class `ModPLayer.EntropyCone` (Sernau's
entropy cone without the unit of length): the fields are the same. -/
@[reducible] def toLayer : ModPLayer.EntropyCone X where
  point := point X
  smul_point := smul_point
  point_add := point_add
  centered := centered X
  isSubcone_centered := isSubcone_centered
  smul_mem_centered := smul_mem_centered
  point_mem_centered := point_mem_centered
  centered_subset_closure := centered_subset_closure
  inner_eq_zero := inner_eq_zero

/-- The information point of the layer is that of the forked class. -/
theorem info_eq_layer {α : Type} (Z : SampleSpace → α) :
    info X Z = @ModPLayer.info X _ toLayer α Z := rfl

/-- **A layer with zero bit is zero on information points.** -/
theorem info_eq_zero_of_bit {α : Type} {Z : SampleSpace → α} (h : bit X = 0)
    (hZ : DependsOnFinite Z) : info X Z = 0 :=
  @ModPLayer.info_eq_zero_of_bit X _ toLayer α Z h hZ

/-- **Rigidity of the information layer, every constant.** For every local variable `Z`,
`‖𝓘(Z)‖² · log 2 = ‖F(bit)‖² · H(Z)`. -/
theorem norm_info_sq_all {α : Type} {Z : SampleSpace → α} (hZ : DependsOnFinite Z) :
    ‖info X Z‖ ^ 2 * Real.log 2 = ‖bit X‖ ^ 2 * entropy Z := by
  by_cases h : bit X = 0
  · rw [info_eq_zero_of_bit h hZ, h]
    simp
  · exact norm_info_sq h hZ

/-- Rigidity with the constant, every `c ≥ 0`: `‖𝓘(Z)‖² = c · H(Z)`. -/
theorem norm_info_sq_eq_all {α : Type} {Z : SampleSpace → α} (hZ : DependsOnFinite Z) :
    ‖info X Z‖ ^ 2 = constant X * entropy Z := by
  have := norm_info_sq_all (X := X) hZ
  have log2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [constant]
  field_simp
  linarith

end DefinitionAnchors.InformationLayer
