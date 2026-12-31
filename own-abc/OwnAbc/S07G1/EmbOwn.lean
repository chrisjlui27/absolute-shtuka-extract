import OwnAbc.S07G1.OppOwn
import OwnAbc.S07G1.MeasOwn

/-!
# Gaussian groundwork G6c: the two-embedding existence, rebuilt

Release `existsSubalgebraAlgebraicIndependent` (through `existsSub_3`, `existsSub_7`, `existsEtaleChart`), the
input of the `Embed` leaf (one coordinate against the normalised sum of two), re-derived from:
* `SubL`: the leaves of `SubOwn` (abstract embedding theorem, power-law bookkeeping, renaming bookkeeping);
* `EL`: the release lemmas the argument still cites, types verbatim (`type_of%`): realisability of digit
  functionals (`allGt`, `allGt2`), weight extension (`subgroupEq`, `span40`, `xMem7`), charts (`coordGt`, `conj`),
  and the radius/box bookkeeping.
Steps: (1) `existsSub7_of` gives one system with two embeddings matching a block against its copies on realisable
families; (2) `sub3` extends from realisable families to all bounded weights; (3) `etale` moves the coordinate
blocks onto any independent uniform variables; (4) `embed_of` reads off the radius identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace OwnAbc.S07G1.EmbOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
open ArithmeticProofFramework.ResidueGeometry.G1Copy ArithmeticProofFramework.ResidueGeometry.G3Copy
open ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.G3Meas
open OwnAbc.S07G1.SubOwn

/-- (EL) release lemmas the construction cites, types verbatim. -/
class EL : Prop where
  ucomp : type_of% @ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp
  uniq : type_of% @ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply
  cone4 : type_of% @ArithmeticProofFramework.ResidueGeometry.coneIdentity_4
  span6 : type_of% @ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2.spanIdentity_6
  coordGt : type_of% @ArithmeticProofFramework.ResidueGeometry.coordGt
  cardIndep : type_of% @ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep
  injPair : type_of% @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.existsExistsInjectiveNatPair
  odInj : type_of% @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.OrderDualCondition.injectiveAlgebraMap
  span2 : type_of% @ArithmeticProofFramework.ResidueGeometry.spanIdentity_2
  aeval72 : type_of% @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.aevalIdentity_72
  conj : type_of% @ArithmeticProofFramework.ResidueGeometry.conj'
  valueNe3 : type_of% @ArithmeticProofFramework.ResidueGeometry.valueNeZero_3
  finsuppEqCoord : type_of% @ArithmeticProofFramework.ResidueGeometry.finsuppEqCoord
  subgroupEq : type_of% @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.subgroupEquivEqApp
  span40 : type_of% @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.spanIdentity_40
  bwConst : type_of% @ArithmeticProofFramework.ResidueGeometry.IsBoundedWeight.const
  xMem7 : type_of% @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.xMembership_7
  rangeGt3 : type_of% @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.rangeGt_3
  allGt2 : type_of% @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.allGt_2
  zModId10 : type_of% @ArithmeticProofFramework.ResidueGeometry.zModIdentity_10
  finsuppLapply : type_of% @ArithmeticProofFramework.ResidueGeometry.finsuppLapplyIdentity
  memComap : type_of% @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.memComapBoundGe
  cone5 : type_of% @ArithmeticProofFramework.ResidueGeometry.coneInProof_5
  cone4b : type_of% @ArithmeticProofFramework.ResidueGeometry.coneInProof_4
  tcTop : type_of% @ArithmeticProofFramework.L2Filtration.TopComapBoundConstData.topInProof.{0}
  tcComap : type_of% @ArithmeticProofFramework.L2Filtration.TopComapBoundConstData.comapBound.{0}
  allGt : type_of% @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.G3Meas.allGtC
  isoI : type_of% @ArithmeticProofFramework.GaussianGeometry.instIsIsometricSMulSubtypePermSampleSpaceMixedAlphabetIndexMemSubgroupRenamingGroupFM
  smulC : type_of% @ArithmeticProofFramework.ResidueGeometry.instSMulCommClassSubtypePermSampleSpaceMixedAlphabetIndexMemSubgroupMixedRenamingGroupNNRealFM

instance (priority := high) isoInstE [EL] {K : Type} [Field K] (A : GaussianGeometry K) :
    IsIsometricSMul (renamingGroup MixedAlphabetIndex) A.M.F := EL.isoI A
instance (priority := high) smulInstE [EL] {K : Type} [Field K] (A : GaussianGeometry K) :
    SMulCommClass mixedRenamingGroup NNReal A.M.F := EL.smulC A

/-- (SubL) the leaves of `SubOwn`. -/
class SubL : Prop where
  ae : AbsEmbed
  pn : PushNonempty
  sm : SupportMove
  dc : DisjCoord
  ri : RangeImage
  zp : ZeroPow
  zo : ZeroOn
  up : UpdatePow
  su : SumUpdate

section Main
variable {p : ℕ} [Fact p.Prime] [EL] [SubL]

section Sub
variable {W : ResidueGaussianGeometry p} [MeasFacts W] [OppFacts W] {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : OrderDualCondition s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : OrderDualCondition t)
include hq hs ht

/-- **Two embeddings matching a weighted block against its normalised copies, for every bounded weight**
(release `existsSub_3`). -/
theorem sub3 [DecidableEq σ] (D : PrimeDigitModel W) : ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
    (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ} → M₀.F), L2Filtration.TopComapBoundConstData x x' ∧ ∀ α γ,
      FiniteMassSubmoduleSystem.mapFiltration φ hφ (x (α, γ)) = D.weightedFiltration γ.1 (coordVar p (s α 0)) ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => D.weightedFiltration (γ.1 ∘ aevalIdentity_12 p √(q α)) (coordVar p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := existsSub7_of SubL.ae (powerPairs_of SubL.zp SubL.zo SubL.up SubL.su) SubL.pn SubL.sm
    SubL.dc SubL.ri (W := W) inferInstance hq hs ht
  have link : ∀ γ, IsBoundedWeight p γ → ∀ n, (D.B all).F γ (e p n) = D.weightedFiltration γ (coordVar p n) := fun γ hγ n => by
    rw [D.link all γ _ hγ (EL.valueNe3 n)]
    show D.weightedFiltration γ (linearForm p all (Finsupp.single n 1)) = _
    rw [EL.finsuppEqCoord]
    rfl
  have key : ∀ j : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ}, ∃ x x', FiniteMassSubmoduleSystem.mapFiltration φ hφ x = (D.B all).F j.2.1 (e p (s j.1 0)) ∧
      FiniteMassSubmoduleSystem.mapFiltration φ hφ x' = (D.B all).H j.2.1 (coordFunctional p (s j.1 0)) ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ x = (NNReal.sqrt (q j.1))⁻¹ •
        boxSum Finset.univ fun l => D.weightedFiltration (j.2.1 ∘ aevalIdentity_12 p √(q j.1)) (coordVar p (t ⟨j.1, l⟩ 0)) := by
    rintro ⟨α, γ, hγ⟩
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    have pos : 0 < NNReal.sqrt (q α) := by simpa using hq α
    obtain ⟨B, hB⟩ := EL.subgroupEq (D.B all) (s α)
    obtain ⟨B', hB'⟩ := EL.span40 (D.B all) (t := fun l => t ⟨α, l⟩) (fun _ _ ne => ht (by simpa using ne)) pos
    have one : IsBoundedWeight p 1 := show IsBoundedWeight p 1 from EL.bwConst 1
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := EL.xMem7 B B' (EL.rangeGt3 φ ψ hφ hψ)
      (fun d hd => (h α _ (EL.allGt2 D hd)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).1 d).symm) (hx.2.trans ((hB' 1 one).1 d hd).symm))
      (fun χ hχ => (h α _ (EL.allGt D hχ)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).2 χ).symm) (hx.2.trans ((hB' 1 one).2 χ hχ).symm)) hγ
    rw [(hB γ hγ).1, (hB' γ hγ).1 _ (EL.valueNe3 0), EL.zModId10, Prod.mk.injEq] at hx
    rw [(hB γ hγ).2, EL.finsuppLapply, Prod.mk.injEq] at hx'
    refine ⟨x, x', hx.1, hx'.1, hx.2.trans ?_⟩
    refine congrArg _ (congrArg _ (funext fun l => ?_))
    rw [EL.zModId10, link _ (EL.aeval72 hγ (NNReal.coe_pos.2 pos))]
    show D.weightedFiltration (γ ∘ aevalIdentity_12 p ↑(NNReal.sqrt ↑(q α))) _ = D.weightedFiltration (γ ∘ aevalIdentity_12 p √↑(q α)) _
    rw [Real.coe_sqrt, NNReal.coe_natCast]
  choose x x' hx hx' hψx using key
  have comm := EL.memComap (D.B all) (EL.odInj hs)
  refine ⟨M₀, φ, ψ, hφ, hψ, x, x', ⟨fun j => (EL.cone5 φ hφ).1 ?_, fun i j => ?_⟩,
    fun α γ => ⟨(hx _).trans (link _ γ.2 _), hψx _⟩⟩
  · rw [hx, hx']; exact EL.tcTop comm j
  · rw [← EL.cone4b φ hφ, ← EL.cone4b φ hφ, hx, hx', hx, hx']; exact EL.tcComap comm i j
end Sub

section Meas
variable {W : ResidueGaussianGeometry p} [MeasFacts W] [OppFacts W]

/-- **Coordinates can be moved onto any independent uniform family** (release `existsEtaleChart`). -/
theorem etale (D : PrimeDigitModel W) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod p}
    (hE : IsUniformLocal fun ω α => E α ω) {n : σ → ℕ} (hn : Function.Injective n) :
    ∃ g : mixedRenamingGroup, ∀ γ, IsBoundedWeight p γ → ∀ α, g • D.weightedFiltration γ (coordVar p (n α)) = D.weightedFiltration γ (E α) := by
  have names := EL.coordGt (Fact.out : p.Prime).two_le ⟨n, hn⟩
  obtain ⟨g, hg⟩ := EL.conj names.1 hE.1 fun c => (names.2 c).trans (hE.2 c).symm
  exact ⟨g, fun γ hγ α => (D.eqv γ hγ g _ ((EL.cardIndep.1 names).1 α)).trans
    (congrArg _ (funext fun ω => congrFun (congrFun hg ω) α))⟩

/-- **Two embeddings for independent uniform families** (release `existsSubalgebraAlgebraicIndependent`). -/
theorem subAI (D : PrimeDigitModel W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → MixedSampleSpace → ZMod p} {E' : (Σ α, Fin (q α)) → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω)
    (hE' : IsUniformLocal fun ω a => E' a ω) : ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
      (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ} → M₀.F), L2Filtration.TopComapBoundConstData x x' ∧ ∀ α γ,
        FiniteMassSubmoduleSystem.mapFiltration φ hφ (x (α, γ)) = D.weightedFiltration γ.1 (E α) ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => D.weightedFiltration (γ.1 ∘ aevalIdentity_12 p √(q α)) (E' ⟨α, l⟩) := by
  obtain ⟨s, hs⟩ := EL.injPair σ
  obtain ⟨t, ht⟩ := EL.injPair (Σ α, Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, h⟩ := sub3 hq hs ht D
  obtain ⟨g, hg⟩ := etale D hE (EL.odInj hs)
  obtain ⟨g', hg'⟩ := etale D hE' (EL.odInj ht)
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.rank_act g Unit _).trans (hφ S),
    fun S => (W.rank_act g' Unit _).trans (hψ S), x, x', comm, fun α γ => ⟨?_, ?_⟩⟩
  · exact (congrArg (g • ·) (h α γ).1).trans (hg _ γ.2 α)
  · refine (congrArg (g' • ·) (h α γ).2).trans ?_
    have pos : 0 < √(q α) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α))
    rw [smul_comm g', EL.span2]
    exact congrArg _ (congrArg _ (funext fun l => hg' _ (EL.aeval72 γ.2 pos) _))
end Meas

end Main

/-- **(Embed), ours down to the `EL`/`SubL` leaves.** -/
theorem embed_of (el : EL) (sl : SubL) : OwnAbc.S07G1.MeasOwn.Embed := by
  intro p _ W _ o d f m D γ hγ
  haveI := el
  haveI := sl
  have c17 : IsUniformLocal (coordVar p 0) :=
    (EL.cardIndep.1 (EL.coordGt (Fact.out : p.Prime).two_le ⟨fun _ : Unit => 0, fun _ _ _ => rfl⟩)).1 ()
  have c2 : IsUniformLocal fun ω (l : Fin 2) => coordVar p l ω := EL.coordGt (Fact.out : p.Prime).two_le Fin.valEmbedding
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := subAI D (fun _ : Unit => 2) (fun _ => two_pos) (E := fun _ => coordVar p 0)
    (E' := fun a => coordVar p a.2) (EL.ucomp c17 (EL.uniq (Equiv.funUnique Unit _).symm))
    (EL.ucomp c2 (EL.uniq ((Equiv.uniqueSigma fun _ : Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := (EL.cone4 φ hφ (x ((), ⟨γ, hγ⟩))).trans (EL.cone4 ψ hψ _).symm
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [e, EL.span6]
  rfl

/-! ## Leaves discharged by the release (measurement only) -/
theorem el_imp : EL where
  ucomp := @ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp
  uniq := @ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply
  cone4 := @ArithmeticProofFramework.ResidueGeometry.coneIdentity_4
  span6 := @ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2.spanIdentity_6
  coordGt := @ArithmeticProofFramework.ResidueGeometry.coordGt
  cardIndep := @ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep
  injPair := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.existsExistsInjectiveNatPair
  odInj := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.OrderDualCondition.injectiveAlgebraMap
  span2 := @ArithmeticProofFramework.ResidueGeometry.spanIdentity_2
  aeval72 := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.aevalIdentity_72
  conj := @ArithmeticProofFramework.ResidueGeometry.conj'
  valueNe3 := @ArithmeticProofFramework.ResidueGeometry.valueNeZero_3
  finsuppEqCoord := @ArithmeticProofFramework.ResidueGeometry.finsuppEqCoord
  subgroupEq := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.subgroupEquivEqApp
  span40 := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.spanIdentity_40
  bwConst := @ArithmeticProofFramework.ResidueGeometry.IsBoundedWeight.const
  xMem7 := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.xMembership_7
  rangeGt3 := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.rangeGt_3
  allGt2 := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.allGt_2
  zModId10 := @ArithmeticProofFramework.ResidueGeometry.zModIdentity_10
  finsuppLapply := @ArithmeticProofFramework.ResidueGeometry.finsuppLapplyIdentity
  memComap := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.memComapBoundGe
  cone5 := @ArithmeticProofFramework.ResidueGeometry.coneInProof_5
  cone4b := @ArithmeticProofFramework.ResidueGeometry.coneInProof_4
  tcTop := @ArithmeticProofFramework.L2Filtration.TopComapBoundConstData.topInProof
  tcComap := @ArithmeticProofFramework.L2Filtration.TopComapBoundConstData.comapBound
  allGt := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.G3Meas.allGtC
  isoI := @ArithmeticProofFramework.GaussianGeometry.instIsIsometricSMulSubtypePermSampleSpaceMixedAlphabetIndexMemSubgroupRenamingGroupFM
  smulC := @ArithmeticProofFramework.ResidueGeometry.instSMulCommClassSubtypePermSampleSpaceMixedAlphabetIndexMemSubgroupMixedRenamingGroupNNRealFM
theorem subl_imp : SubL where
  ae := absEmbed_imp
  pn := pushNonempty_imp
  sm := supportMove_imp
  dc := disjCoord_imp
  ri := rangeImage_imp
  zp := zeroPow_imp
  zo := zeroOn_imp
  up := updatePow_imp
  su := sumUpdate_imp
theorem embed_g6 : OwnAbc.S07G1.MeasOwn.Embed := embed_of el_imp subl_imp

end OwnAbc.S07G1.EmbOwn

section Audit
open OwnAbc.S07G1.EmbOwn
#g1_direct embed_of
#g1_proof embed_of
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; el_imp subl_imp embed_g6 OwnAbc.S07G1.MeasOwn.embed_imp
end Audit
