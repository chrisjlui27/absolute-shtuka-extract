import OwnAbc.S07G1.Orth

/-!
# Gaussian groundwork G1e: distinct digits are orthogonal (ours, through `Orth.indep_orth`)

Release `digitOrth` route: `matrixEqZero_3` (independent ⇒ orthogonal) applied to two distinct base-`p` digits of a
uniform `E`. Ours: `digitOrth_of`, which applies our `Orth.indep_orth`. The digit facts stay leaves:
(PairIndep) two distinct digits of a uniform variable are independent (release `indepZMod_2`, classical);
(WeightPolar) the model's weighted digit filtrations are polar to the renaming invariants (release
`PrimeDigitModel.eqvRefl`, a field-level consequence of the digit model); (WeightFixed) they are fixed by the
stabiliser of their digit (release `Eqv.aevalEqU`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.S07G1.Digit
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Orth
open scoped NNReal

/-- (PairIndep) -/
def PairIndep : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E → ∀ {i k : ℕ}, i < j →
    k < j → i ≠ k → Indep (digitAt p i ∘ E) (digitAt p k ∘ E)

/-- (WeightPolar) -/
def WeightPolar : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0},
    IsBoundedWeight p γ → ∀ {e : MixedSampleSpace → ZMod p}, IsUniformLocal e →
      IsPolarToInvariants (D.weightedFiltration γ e)

/-- (WeightFixed) -/
def WeightFixed : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0},
    IsBoundedWeight p γ → ∀ {e : MixedSampleSpace → ZMod p}, IsUniformLocal e →
      IsFixedByStabilizer e (D.weightedFiltration γ e)

/-- **Weighted filtrations of distinct digits are orthogonal** (ours; release `digitOrth` via `matrixEqZero_3`). -/
theorem digitOrth_of (L : Leaves) (PI : PairIndep) (WP : WeightPolar) (WF : WeightFixed) (DU : DigitUniform) :
    DigitOrth := by
  intro p _ W _ D j E hE γ γ' hγ hγ' i k hi hk hik
  exact indep_orth L (PI hE hi hk hik) (WP D hγ (DU hE hi)) (WF D hγ (DU hE hi)) (WF D hγ' (DU hE hk))

/-! ## Leaves discharged by the release (measurement only) -/
theorem pairIndep_imp : PairIndep := fun hE _ _ hi hk hik => IndepIsDenseTheory.indepZMod_2 hE hi hk hik
theorem weightPolar_imp : WeightPolar := fun D _ hγ _ he => (D.eqvRefl hγ).isCentered _ he
theorem weightFixed_imp : WeightFixed := fun D _ hγ _ he => (D.eqv _ hγ).aevalEqU he

theorem leaves_imp : Leaves where
  je := OwnAbc.S07G1.Gauss.jointExt_imp
  pi := OwnAbc.S07G1.Gauss.pairInt_imp
  mg := OwnAbc.S07G1.Gauss.marg_imp
  ri := OwnAbc.S07G1.Gauss.radInt_imp
  bn := boxNorm_imp
  ao := OwnAbc.S07G1.Gauss.addOn_imp
  pa := OwnAbc.S07G1.Gauss.profAdd_imp
  sp := spread_imp
  rt := root_imp
  mv := OwnAbc.S07G1.Pair.moveF_imp
  ort := ort_imp
  md := moveDisj_imp
  mf := mulFM_imp
  f0 := fm0_imp
  cl := clos_imp
  ex := ext_imp
  na := natAbs_imp
  sl := stepLin_imp
  fa := fmAdd_imp
  av := avg_imp
  lt := lat_imp
  ac := act_imp
  ir := OwnAbc.S07G1.Pair.indepRenaming_imp
  fo := fixOn_imp
  fe := fixExt_imp
  ur := OwnAbc.S07G1.Orth.uniRange_imp
  pt := OwnAbc.S07G1.Orth.partner_imp
  pg := OwnAbc.S07G1.Orth.pairDisj_imp

end OwnAbc.S07G1.Digit

section Audit
open OwnAbc.S07G1.Digit
#g1_direct digitOrth_of
#g1_proof digitOrth_of
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; pairIndep_imp weightPolar_imp weightFixed_imp
  leaves_imp OwnAbc.S07R5Pyth.Pyth.digitOrth_imp
end Audit
