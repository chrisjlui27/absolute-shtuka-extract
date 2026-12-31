import OwnAbc.S07G1.CopyOwn

/-!
# Gaussian groundwork G11: the `stepSub` rank calculus (copied from release `SubPower`, owned as a unit)

`stepSub x S = ∫ (rank (S ⊓ (x.step a)^ι) − [a ≤ 0] rank S) da` is the pairing of a cone point with a subspace
(for `ι = Unit` it is `⟨1_S, x⟩`). This file re-proves its calculus: rescaling to one copy (`subInProof_49C`),
superadditivity under `⊞` (`addBound_190C`), the modular inequality (`addBound_281C`), map/comap inequalities, and
the lattice induction `valueEqZero_301C` (`stepSub ≤ 0` on a generated family, `= 0` on generators ⇒ `= 0`).
The definitions `stepSub`, `stepSub_3` stay the release's (statement vocabulary); `ssD`, `ss3D` are our unfoldings.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace OwnAbc.S07G1.SubCopy
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction FiniteMassSubmoduleSystem SubmoduleSystem SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem ssD (x : M.F) (S : M.Sub ι) : stepSub x S = ∫ a, stepSub_3 x S a := rfl
theorem ss3D (x : M.F) (S : M.Sub ι) (a : ℝ) :
    stepSub_3 x S a = rank (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then rank S else 0 := rfl

variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subEqCard_2C (X : M.Sub Unit) : rank (M := M) (X.pow ι) = Fintype.card ι * rank X := by
  rw [rank, ← subEqBot_8 (ι := ι), M.relEqCard, ENNReal.toReal_mul, ENNReal.toReal_natCast, rank]

theorem comapSubmoduleInfLeInfLeftC (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    rank (M := M) (A ⊓ X.pow ι) ≤ rank (M := M) (A ⊓ comap t ⊥ ⊓ X.pow ι) + rank (M := M) (A.map t ⊓ X.pow κ) := by
  have h : rank (M := M) ((A ⊓ X.pow ι).map t) ≤ rank (M := M) (A.map t ⊓ X.pow κ) :=
    powLePowLeftSuccLeSuccLe ((leInfInfLeLeftLe t _ _).trans (inf_le_inf_left _ (arithmeticActionSumMemLe t X)))
  rw [rank_eq_rank_map_add_rank_inf_ker t, inf_right_comm]
  linarith

theorem comapSubmoduleEqSub_2C (t : Matrix κ ι R) (B : M.Sub κ) :
    rank (M := M) (⊤ : M.Sub ι) + rank (M := M) (B ⊓ map t ⊤) = rank (M := M) (B.comap t) + rank (M := M) (map t ⊤) := by
  rw [rank_eq_rank_map_add_rank_inf_ker t (B.comap t), rank_eq_rank_map_add_rank_inf_ker t ⊤, comapSubmoduleEqSub, ← comapSubmoduleIdentity_3, inf_bot_eq, top_inf_eq, inf_comm B]
  ring

theorem comapSubmoduleLeInfC (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    rank (M := M) (⊤ ⊓ X.pow ι) + rank (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      rank (M := M) (B.comap t ⊓ X.pow ι) + rank (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have le : (X.pow ι).map t ≤ map t ⊤ ⊓ X.pow κ := le_inf (monoIdentity t le_top) (arithmeticActionSumMemLe t X)
  have h₁ := RealValuedLattice.subLeAdd (L := M.Sub κ) B le
  have h₂ := rank_eq_rank_map_add_rank_inf_ker (M := M) t (X.pow ι)
  have h₃ := rank_eq_rank_map_add_rank_inf_ker (M := M) t (X.pow ι ⊓ B.comap t)
  rw [comapSubmoduleIdentity_2, inf_assoc, ← comapSubmoduleIdentity_3, inf_bot_eq, inf_comm _ B] at h₃
  simp only [subCardEq] at h₁
  rw [top_inf_eq, inf_assoc, inf_comm (B.comap t)]
  linarith

theorem stepSubEqZeroC [IsEmpty ι] (x : M.F) (S : M.Sub ι) : stepSub_3 x S = 0 := by
  funext a
  simp [ss3D, sIdentity_2 S ⊥, FiniteMassSubmoduleSystem.rank_bot]

section Power
variable (M ι) [Nonempty ι]
theorem cardNeZero_9C : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp
abbrev TendstoDistinctSubCarrierC : Type := (M.tendstoDistinct _ (cardNeZero_9C ι)).Sub ι
variable {M ι}
def subCard_2C (S : M.Sub ι) : TendstoDistinctSubCarrierC M ι := S
theorem subCardEqCardC (S : M.Sub ι) : val (subCard_2C S) = rank S / Fintype.card ι := by
  change ((((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) * M.rel S ⊥).toReal = _
  rw [ENNReal.toReal_mul, rank, div_eq_inv_mul]
  simp
variable (ι)
def subInProof_147C : M.Sub Unit →o TendstoDistinctSubCarrierC M ι := ⟨fun U => U.pow ι, fun _ _ h => spanBound_2 h⟩
theorem cardMulDivCancelLeftEqC (U : M.Sub Unit) : val (subInProof_147C ι U) = val U := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  rw [subCardEq U, ← mul_div_cancel_left₀ (rank U) this, ← subEqCard_2C, ← subCardEqCardC]
  rfl
theorem subEqTop_18C : subInProof_147C ι (⊤ : M.Sub Unit) = ⊤ := subEqTop_3
def subInProof_49C (x : M.F) : L2Filtration (TendstoDistinctSubCarrierC M ι) := L2Filtration.mapRankPreserving (subInProof_147C ι) (cardMulDivCancelLeftEqC ι) (subEqTop_18C ι) x
theorem distIdentity_133C (x y : M.F) : dist (subInProof_49C ι x) (subInProof_49C ι y) = dist x y :=
  L2Filtration.distIdentity_30 _ _ _ (fun U V => subSubmoduleEq U V) x y
theorem matrixIdentityMatrixEq_5C (x : M.F) : radius (subInProof_49C ι x) = radius x := (L2Filtration.matrixIdentity_18 _ _ _ x x).2
theorem lawCardIdentityEqC (x y : M.F) : subInProof_49C ι (x ⊞₂ y) = subInProof_49C ι x ⊞₂ subInProof_49C ι y :=
  L2Filtration.distIdentityEq _ _ _ x y (by
    rw [conePairing, conePairing, ← matrixIdentityMatrixEq_5C ι x, ← matrixIdentityMatrixEq_5C ι y, ← distIdentity_133C ι x y]; rfl)
variable {ι}
theorem stepSubEqCardC (x : M.F) (S : M.Sub ι) (a : ℝ) : stepSub_3 x S a = Fintype.card ι *
    (val (subCard_2C S ⊓ (subInProof_49C ι x).step a) - if a ≤ 0 then val (subCard_2C S) else 0) := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have e : val (subCard_2C S ⊓ (subInProof_49C ι x).step a) = rank (M := M) (S ⊓ (x.step a).pow ι) / Fintype.card ι :=
    subCardEqCardC (M := M) (S ⊓ (x.step a).pow ι)
  rw [e, subCardEqCardC, ss3D, mul_sub, mul_ite, mul_div_cancel₀ _ this, mul_div_cancel₀ _ this, mul_zero]
theorem cardIdentity_72C (x : M.F) (S : M.Sub ι) : stepSub x S = Fintype.card ι * conePairing (L2Filtration.ofLatticeElement (subCard_2C S)) (subInProof_49C ι x) := by
  simp only [ssD, stepSubEqCardC, integral_const_mul, L2Filtration.stepIdentity_3]
end Power

theorem integrableStepSubC (x : M.F) (S : M.Sub ι) : Integrable (stepSub_3 x S) := by
  cases isEmpty_or_nonempty ι
  · rw [stepSubEqZeroC]; exact integrable_zero _ _ _
  · exact funext (stepSubEqCardC x S) ▸ (L2Filtration.integrableGtStep _ _).const_mul _

theorem addBound_190C (x y : M.F) (S : M.Sub ι) : stepSub x S + stepSub y S ≤ stepSub (x ⊞₂ y) S := by
  cases isEmpty_or_nonempty ι
  · simp [ssD, stepSubEqZeroC]
  · rw [cardIdentity_72C, cardIdentity_72C, cardIdentity_72C, lawCardIdentityEqC, ← mul_add]
    exact mul_le_mul_of_nonneg_left (matrixBound _ _ _) (Nat.cast_nonneg _)

theorem mulNonnegC (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, stepSub x S ≤ C * radius x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x => by simp [ssD, stepSubEqZeroC]⟩
  · refine ⟨Fintype.card ι * radius (L2Filtration.ofLatticeElement (subCard_2C S)), mul_nonneg (Nat.cast_nonneg _) (valueNonneg _),
      fun x => ?_⟩
    rw [cardIdentity_72C, mul_assoc, ← matrixIdentityMatrixEq_5C ι x]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (matrixLeMul _ _)) (Nat.cast_nonneg _)

theorem subEqCard_5C (x : M.F) : stepSub x (⊤ : M.Sub ι) = Fintype.card ι * x.firstMoment := by
  have e : ∀ a, stepSub_3 x (⊤ : M.Sub ι) a = Fintype.card ι * stepSub_3 x (⊤ : M.Sub Unit) a := fun a => by
    simp only [ss3D, top_inf_eq, subEqCard_2C, rank_top_eq_card_mul_mass, Fintype.card_unit]
    split_ifs <;> ring
  rw [ssD, funext e, integral_const_mul, ← ssD, matrixIdentity_250, L2Filtration.topEqConst, L2Filtration.matrixEqMul, one_mul]

theorem subEqZero_17C (x : M.F) : stepSub x (⊥ : M.Sub ι) = 0 := by simp [ssD, ss3D, FiniteMassSubmoduleSystem.rank_bot]

theorem integralAddC {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] {x : M.F}
    {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, rank (M := M) (A ⊓ X.pow _) + rank (M := M) (B ⊓ X.pow _) ≤
      rank (M := M) (C ⊓ X.pow _) + rank (M := M) (D ⊓ X.pow _)) (e : rank A + rank B = rank C + rank D) :
    stepSub x A + stepSub x B ≤ stepSub x C + stepSub x D := by
  rw [ssD, ssD, ssD, ssD, ← integral_add (integrableStepSubC _ _) (integrableStepSubC _ _),
    ← integral_add (integrableStepSubC _ _) (integrableStepSubC _ _)]
  refine integral_mono ((integrableStepSubC _ _).add (integrableStepSubC _ _))
    ((integrableStepSubC _ _).add (integrableStepSubC _ _)) fun a => ?_
  have := h (x.step a)
  simp only [ss3D]
  split_ifs <;> linarith

theorem addBound_281C (x : M.F) (A B : M.Sub ι) : stepSub x A + stepSub x B ≤ stepSub x (A ⊔ B) + stepSub x (A ⊓ B) :=
  integralAddC (fun X => by
    simpa only [inf_comm (X.pow ι), subCardEq] using RealValuedLattice.addBound_41 (L := M.Sub ι) (X.pow ι) A B)
    (rank_sup_add_rank_inf A B).symm

theorem comapSubmoduleBound_8C (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    stepSub x A ≤ stepSub x (A ⊓ comap t ⊥ : M.Sub ι) + stepSub x (A.map t : M.Sub κ) := by
  have := integralAddC (x := x) (A := A) (B := (⊥ : M.Sub ι)) (C := A ⊓ comap t ⊥) (D := A.map t)
    (fun X => by simpa [FiniteMassSubmoduleSystem.rank_bot] using comapSubmoduleInfLeInfLeftC X t A) (by rw [FiniteMassSubmoduleSystem.rank_bot, rank_eq_rank_map_add_rank_inf_ker t A]; ring)
  rwa [subEqZero_17C, add_zero] at this

theorem subLeComapSubmoduleC (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) : stepSub x (⊤ : M.Sub ι) + stepSub x (B ⊓ map t ⊤ : M.Sub κ) ≤
    stepSub x (B.comap t : M.Sub ι) + stepSub x (map t ⊤ : M.Sub κ) :=
  integralAddC (fun X => comapSubmoduleLeInfC X t B) (comapSubmoduleEqSub_2C t B)

theorem valueEqZero_301C {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.firstMoment = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), GeneratedBy 𝒰 ι S → stepSub x S ≤ 0) (gen : ∀ U ∈ 𝒰, stepSub x U = 0)
    {S : M.Sub ι} (hS : GeneratedBy 𝒰 ι S) : stepSub x S = 0 := by
  have top : ∀ (ι : Type) [Fintype ι], stepSub x (⊤ : M.Sub ι) = 0 := fun ι _ => by rw [subEqCard_5C, hm, mul_zero]
  have weierstrassPIdentity : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), GeneratedBy 𝒰 ι A → GeneratedBy 𝒰 ι B → stepSub x A = 0 → stepSub x B = 0 →
      stepSub x (A ⊔ B) = 0 ∧ stepSub x (A ⊓ B) = 0 := fun ι _ A B a b ha hb => by
    have h₁ := addBound_281C x A B
    have h₂ := le _ _ (a.sup b)
    have h₃ := le _ _ (a.inf b)
    constructor <;> linarith
  have evalDistinct : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), GeneratedBy 𝒰 ι A → stepSub x A = 0 →
      stepSub x (A.map t : M.Sub κ) = 0 := fun ι κ _ _ t A a ha => by
    have h₁ := comapSubmoduleBound_8C x t A
    have h₂ := le _ _ (a.inf ((GeneratedBy.bot κ).comap t))
    have h₃ := le _ _ (a.map t)
    linarith
  induction hS with
  | gen h => exact gen _ h
  | bot => exact subEqZero_17C x
  | inf a b ha hb => exact (weierstrassPIdentity _ _ _ a b ha hb).2
  | sup a b ha hb => exact (weierstrassPIdentity _ _ _ a b ha hb).1
  | map t a ha => exact evalDistinct _ _ t _ a ha
  | @comap ι κ _ _ t B b hb =>
    have h₀ := evalDistinct _ _ t ⊤ (.top ι) (top ι)
    have h₁ := subLeComapSubmoduleC x t B
    have h₂ := (weierstrassPIdentity _ _ _ b ((GeneratedBy.top ι).map t) hb h₀).2
    have h₃ := le _ _ (b.comap t)
    have h₄ := top ι
    linarith


end OwnAbc.S07G1.SubCopy

namespace OwnAbc.S07G1.SubCopy
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry OwnAbc.S07G1.AvgOwn RadialMetricAction

theorem sumBound_own : SumBound := by
  intro p _ W ι _ z S N
  induction N with
  | zero =>
    have e : stepSub_3 (0 : W.M.F) S = 0 := funext fun a => by
      rw [ss3D, L2Filtration.stepEqBot]; split_ifs <;> simp [FiniteMassSubmoduleSystem.rank_bot]
    show ∑ i ∈ Finset.range 0, stepSub (z i) S ≤ stepSub (0 : W.M.F) S
    rw [ssD, e]; simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    show _ ≤ stepSub (ResidueGeometry.succBoxMem z N ⊞₂ z N) S
    linarith [addBound_190C (ResidueGeometry.succBoxMem z N) (z N) S]
theorem stepBound_own : StepBound := fun S => mulNonnegC S
theorem genZero_own : GenZero := fun hm le gen _ _ _ hS => valueEqZero_301C hm le gen hS

end OwnAbc.S07G1.SubCopy

section Audit
open OwnAbc.S07G1.SubCopy
#g1_direct sumBound_own stepBound_own genZero_own
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; sumBound_own stepBound_own genZero_own OwnAbc.S07G1.AvgOwn.sumBound_imp OwnAbc.S07G1.AvgOwn.stepBound_imp OwnAbc.S07G1.AvgOwn.genZero_imp
end Audit
