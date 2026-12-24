import ShtukaDefinition.Basic
import New.WittVanishing.DigitHeight.Scales

/-!
# The candidate Definition as a hypothesis

`HasDefinition` says that every number field carries the candidate Definition of this package: a
Schmidt datum with a Gaussian layer (`ShtukaDefinition.SchmidtDatum`, `GaussianLayer`). It is the
only input from the existence argument of steps 1–3 that the abc proof of Sernau's tree uses.

`exists_heightScales_of_definition` is Sernau's `DigitHeight.exists_heightScales`, word for word,
except that the adelic model comes from `HasDefinition` (through
`ShtukaDefinition.nonempty_adelicModel`, Sernau's step 4 with the datum as hypothesis) instead of
`AdelicModel.nonempty`. It is the one place where the abc branch of the tree calls the existence
theorem. The modules of this library from `Range` to `Theorems.Abc` are Sernau's, with this lemma
in place of that call and `[HasDefinition]` as an instance argument.
-/

set_option linter.concreteInstances false

namespace ShtukaThreaded

/-- The candidate Definition over every number field. -/
class HasDefinition : Prop where
  exists_gaussianLayer : ∀ (K : Type) [Field K] [NumberField K],
    ∃ D : ShtukaDefinition.SchmidtDatum K, D.GaussianLayer

theorem HasDefinition.nonempty_adelicModel [HasDefinition] (K : Type) [Field K] [NumberField K] :
    Nonempty (AdelicModel K) :=
  let ⟨D, layer⟩ := HasDefinition.exists_gaussianLayer K
  ShtukaDefinition.nonempty_adelicModel K D layer

/-- The Definition holds: this is Sernau's existence theorem (`exists_gaussianLayer`). Used only
to show that the hypothesis is satisfiable, never by the threaded proof. -/
theorem hasDefinition : HasDefinition := ⟨fun K _ _ => ShtukaDefinition.exists_gaussianLayer K⟩

end ShtukaThreaded

open NumberField Module ModP Finset ParabolicBundle CatZeroCone Discrete
open Real (exp log)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [hDef : ShtukaThreaded.HasDefinition]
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
  have ⟨A⟩ := ShtukaThreaded.HasDefinition.nonempty_adelicModel F
  exact ⟨⟨⟨A⟩, L, J, hn, by omega, log_le, J_le, le⟩, z_le, rfl⟩

end DigitHeight
