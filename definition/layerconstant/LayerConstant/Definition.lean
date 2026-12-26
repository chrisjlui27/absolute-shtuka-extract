import LayerConstant.Datum
import New.WittVanishing.DigitHeight.Scales

/-!
# The candidate Definition over one number field, with its layer exponent

Copy of `ShtukaThreadedQ.Definition` for the layer-constant patch. The hypothesis
`HasDefinitionAt K` is a Schmidt datum over `K` with a Gaussian layer at some exponent `layerExp`,
i.e. with layer constant `exp (-5) / 2 ^ layerExp`; the exponent is data of the class, so that the
copied proof can make its scales large against it.

`exists_heightScales_of_definition` is Sernau's `DigitHeight.exists_heightScales` (patched), except
that the adelic model comes from `HasDefinitionAt F`, with tail exponent `layerExp F`. It asks
`2 ^ layerExp F ≤ z` of the lower bound `z` for the scale `L`.
-/

set_option linter.concreteInstances false

namespace LayerConstant

/-- The candidate Definition over the one number field `K`, with a Gaussian layer of constant
`exp (-5) / 2 ^ layerExp`. -/
class HasDefinitionAt (K : Type) [Field K] [NumberField K] where
  /-- The exponent of the layer constant. -/
  layerExp : ℕ
  exists_gaussianLayer : ∃ D : SchmidtDatum K, D.GaussianLayerAt layerExp

theorem HasDefinitionAt.exists_adelicModel (K : Type) [Field K] [NumberField K]
    [HasDefinitionAt K] : ∃ A : AdelicModel K, A.tailExp = HasDefinitionAt.layerExp K :=
  let ⟨D, layer⟩ := HasDefinitionAt.exists_gaussianLayer (K := K)
  nonempty_adelicModelAt D _ layer

end LayerConstant

open NumberField Module ModP Finset ParabolicBundle CatZeroCone Discrete
open Real (exp log)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [hDef : LayerConstant.HasDefinitionAt F]
include hDef

theorem exists_heightScales_of_definition {z : ℕ} {J : ℝ} (hn : 0 < n) (hz : 2 ^ 21 * n ≤ z)
    (hτ : 2 ^ LayerConstant.HasDefinitionAt.layerExp F ≤ z)
    (hJ : (z * (1 + log (finrank ℚ F))) ^ (2 ^ 21 * n) ≤ J) :
    ∃ S : HeightScales F n, z ≤ S.L ∧ S.J = J ∧
      S.tailExp = LayerConstant.HasDefinitionAt.layerExp F := by
  -- Take for `L` the natural number with `L ^ N ≤ J < (L + 1) ^ N`, where `N = 2 ^ 21 n`.
  set N := 2 ^ 21 * n
  let L := N.nthRoot ⌊J⌋₊
  have le : L ^ N ≤ J := mod_cast
    (Nat.le_floor_iff (hJ.trans' (by positivity))).1 (Nat.pow_nthRoot_le (by omega))
  have lt : J < (L + 1) ^ N := mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_nthRoot_add_one (by omega) _)
  have mul_lt : z * (1 + log (finrank ℚ F)) < L + 1 :=
    lt_of_pow_lt_pow_left₀ N (by positivity) (hJ.trans_lt lt)
  have z_le : z ≤ L := by
    grw [← one_le_one_add_log_finrank, mul_one] at mul_lt
    exact Nat.le_of_lt_succ (mod_cast mul_lt)
  have log_le : log (finrank ℚ F) ≤ L := by
    grw [← show 1 ≤ z by omega, Nat.cast_one] at mul_lt
    linarith
  have J_le := calc J
    _ ≤ exp L ^ N := by grw [lt, Real.add_one_le_exp]
    _ ≤ exp (L ^ 2) := by grw [← Real.exp_nat_mul, show N ≤ L from hz.trans z_le, sq]
  have ⟨A, hA⟩ := LayerConstant.HasDefinitionAt.exists_adelicModel F
  exact ⟨⟨⟨A⟩, L, J, hn, by omega, log_le, J_le, le, by
    change 2 ^ A.tailExp ≤ L
    rw [hA]; exact hτ.trans z_le⟩, z_le, rfl, hA⟩

end DigitHeight
