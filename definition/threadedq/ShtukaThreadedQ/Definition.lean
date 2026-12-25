import ShtukaDefinition.Basic
import New.WittVanishing.DigitHeight.Scales

/-!
# The candidate Definition over one number field, as a hypothesis

Copy of `ShtukaThreaded.Definition` in which the hypothesis is `HasDefinitionAt K`, the candidate
Definition (a Schmidt datum with a Gaussian layer) over the one field `K`, instead of over every
number field. Each copied declaration of this library carries it for its own field `F`, and the top
theorem asks for it at `ℚ` only (`ShtukaThreadedQ.abcInequality_of_definition_rat`).

`exists_heightScales_of_definition` is Sernau's `DigitHeight.exists_heightScales`, word for word,
except that the adelic model comes from `HasDefinitionAt F`.
-/

set_option linter.concreteInstances false

namespace ShtukaThreadedQ

/-- The candidate Definition over the one number field `K`. -/
class HasDefinitionAt (K : Type) [Field K] [NumberField K] : Prop where
  exists_gaussianLayer : ∃ D : ShtukaDefinition.SchmidtDatum K, D.GaussianLayer

theorem HasDefinitionAt.nonempty_adelicModel (K : Type) [Field K] [NumberField K]
    [HasDefinitionAt K] : Nonempty (AdelicModel K) :=
  let ⟨D, layer⟩ := HasDefinitionAt.exists_gaussianLayer (K := K)
  ShtukaDefinition.nonempty_adelicModel K D layer

end ShtukaThreadedQ

open NumberField Module ModP Finset ParabolicBundle CatZeroCone Discrete
open Real (exp log)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [hDef : ShtukaThreadedQ.HasDefinitionAt F]
include hDef

theorem exists_heightScales_of_definition {z : ℕ} {J : ℝ} (hn : 0 < n) (hz : 2 ^ 21 * n ≤ z)
    (hJ : (z * (1 + log (finrank ℚ F))) ^ (2 ^ 21 * n) ≤ J) :
    ∃ S : HeightScales F n, z ≤ S.L ∧ S.J = J := by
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
  have ⟨A⟩ := ShtukaThreadedQ.HasDefinitionAt.nonempty_adelicModel F
  exact ⟨⟨⟨A⟩, L, J, hn, by omega, log_le, J_le, le⟩, z_le, rfl⟩

end DigitHeight
