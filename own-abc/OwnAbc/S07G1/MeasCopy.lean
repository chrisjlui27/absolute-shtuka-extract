import OwnAbc.S07G1.OppCopy
import OwnAbc.S07G1.FiltOwn

/-!
# Copy of the release digit-measure identity (`PrimeDigitModel.measureIdentity_2`: the digit measure is the log
measure) with its Gaussian inputs taken from instances (measurement only: the copy is release text). Inputs: the zero
path has filtration 0 (`valueEqZero_25`), radius of an entropy filtration (`radius_sq_entropyFiltration_eq_entropy`),
cancellation at lifts and the coordinate opposite pair (`OppFacts.vb`, `.op`), and the flat construction through
`OrthFacts`/`DigitFacts` (`flatG1`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.G3Meas
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry G1Copy G3Copy
open RadialMetricAction IsCompleteCAT0

/-- The Gaussian facts the digit-measure identity reads (besides `OppFacts`, `OrthFacts`, `DigitFacts`). -/
class MeasFacts {p : ℕ} [Fact p.Prime] (W : ResidueGaussianGeometry p) : Prop where
  f0 : W.F PartitionPath.zero = 0
  rad : ∀ {Γ : Type} {Z : MixedSampleSpace → Γ}, Loc Z → radius (entropyFiltration W Z) ^ 2 = H Z

variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ}

section Power
variable {W : ResidueGaussianGeometry p} [MeasFacts W]
theorem spanIdentity86C {J : Type} (s : Finset J) (x : J → PartitionPath MixedAlphabetIndex) (A : J → Finset MixedAlphabetIndex) (h : ∀ j, (x j).IsFiltrationOn (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) : W.F (PartitionPath.mprInProof s x) = boxSum s fun j => W.F (x j) := by
  classical
  have list : ∀ l : List J, l.Nodup →
      W.F (PartitionPath.mprInProof l.toFinset x) = (l.map fun j => W.F (x j)).foldr (· ⊞₂ ·) 0 := fun l hl => by
    induction l with
    | nil => rw [List.toFinset_nil, PartitionPath.emptyEqAevalIff, (MeasFacts.f0 (W := W))]; rfl
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
      rw [List.toFinset_cons, PartitionPath.insertIdentity, List.map_cons, List.foldr_cons, ← ih hl]
      refine W.add _ _ _ _ (h j) (OwnAbc.S07G1.FiltOwn.biUnion_on _ x A (fun i _ => h i) fun _ _ _ _ ne => hd ne) ?_
      exact (Finset.disjoint_biUnion_right ..).2 fun i hi => hd fun e => hj (e ▸ List.mem_toFinset.1 hi)
  simpa only [Finset.toList_toFinset, boxSum] using list _ s.nodup_toList

theorem finsuppIdentity_7 {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → PartitionPath MixedAlphabetIndex}
    (h : ∀ i ≠ j, x i = PartitionPath.zero) : PartitionPath.mprInProof Finset.univ x = x j := by
  have zero : ∀ s : Finset J, j ∉ s → PartitionPath.mprInProof s x = PartitionPath.zero := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact PartitionPath.emptyEqAevalIff x
    | insert i s _ ih =>
      rw [PartitionPath.insertIdentity, ih fun h' => hs (Finset.mem_insert_of_mem h'), PartitionPath.aevalIffEqX]
      exact h i fun e => hs (e ▸ Finset.mem_insert_self i s)
  rw [← Finset.insert_erase (Finset.mem_univ j), PartitionPath.insertIdentity, zero _ (Finset.notMem_erase _ _), PartitionPath.aevalIffEqX]

theorem updateEqNNRealC {m : ℕ} (c : BlockCopies m) (j : Fin m) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .zero) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • boxSum Finset.univ fun k => c.g j k • W.F x := by
  have pos : ∀ i, 0 < 1 / √(c.q i) := fun i => by have := c.pos i; positivity
  have on : ∀ k, (x.move (c.g j k).1).IsFiltrationOn (c.I' j k) := fun k => OwnAbc.S07G1.FiltOwn.move_gen hx (c.move_coordinatePartition j k) (c.move_outsidePartition j k)
  have disjointSpan : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j, k'⟩) (by simpa using ne)
  have scale : 1 / √(c.q j) = ((NNReal.sqrt (c.q j))⁻¹ : ℝ≥0) := by simp
  rw [BlockCopies.pow, PartitionPath.ofFnEqUniv, finsuppIdentity_7 j fun i hi => ?_, Function.update_self, PartitionPath.ofFnEqUniv, scale,
    W.scale _ _ (by simpa using (c.pos j).ne') ⟨_, OwnAbc.S07G1.FiltOwn.biUnion_on _ _ _ (fun k _ => on k) fun _ _ _ _ ne => disjointSpan ne⟩,
    spanIdentity86C _ _ _ on disjointSpan]
  · exact congrArg _ (spanIdentity fun k _ => (moveIdentity_2 _ ⟨_, hx⟩).symm)
  · simp only [Function.update_of_ne hi, PartitionPath.aevalIffIdentity_2]
    rw [PartitionPath.ofFnEqUniv, finsuppIdentity_7 ⟨0, c.pos i⟩ fun _ _ => rfl, PartitionPath.aevalIffIdentity_6 (pos i)]

theorem equivFinCardGtC {σ : Type} [Fintype σ] {I : σ → Finset MixedAlphabetIndex} (disjointSpan : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → mixedRenamingGroup} {I' : ∀ α, Fin (q α) → Finset MixedAlphabetIndex}
    (atTopAlgebraMap : ∀ α k, (coordinatePartition (I α)).move (g α k).1 = coordinatePartition (I' α k) ∧ (outsidePartition (I α)).move (g α k).1 = outsidePartition (I' α k))
    (hPairwiseGtDisjoint : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ (AlgebraicClosure (ZMod p))) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, PartitionPath.IsFiltrationOn x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun k => g α k • W.F x)) :
    submoduleSystemSub_17 v (fun i => (z i).1) a = submoduleSystemSub_17 v (fun i => (z i).2) a := by
  let e := (Fintype.equivFin σ).symm
  let c : BlockCopies (Fintype.card σ) := ⟨fun j => I (e j), fun _ _ ne => disjointSpan (e.injective.ne ne), fun j => q (e j),
    fun j => pos _, fun j => g (e j), fun j => I' (e j), fun j k => (atTopAlgebraMap _ k).1, fun j k => (atTopAlgebraMap _ k).2,
    fun _ _ ne => hPairwiseGtDisjoint (((Equiv.sigmaCongrLeft (β := fun α => Fin (q α)) e).injective.ne ne))⟩
  have filterLocal : ∀ i, ∃ x : Fin (Fintype.card σ) → PartitionPath MixedAlphabetIndex, (∀ j, (x j).IsFiltrationOn (c.I j)) ∧
      (z i).1 = W.F (PartitionPath.listSum (List.ofFn x)) ∧ (z i).2 = W.F (c.pow x) := fun i => by
    rcases hz i with h | ⟨α, x, hx, h⟩ <;> rw [h]
    · exact ⟨fun _ => .zero, fun _ => OwnAbc.S07G1.FiltOwn.zero_on, by rw [c.aevalIffIdentity_4.2, (MeasFacts.f0 (W := W))], by rw [c.aevalIffIdentity_4.1, (MeasFacts.f0 (W := W))]⟩
    obtain ⟨j, rfl⟩ := e.surjective α
    refine ⟨Function.update (fun _ => .zero) j x, fun j' => ?_, ?_, (updateEqNNRealC c j hx).symm⟩
    · rcases eq_or_ne j' j with rfl | ne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne ne]; exact OwnAbc.S07G1.FiltOwn.zero_on
    · rw [PartitionPath.ofFnEqUniv, finsuppIdentity_7 j fun _ ne => Function.update_of_ne ne _ _, Function.update_self]
  choose x on h₁ h₂ using filterLocal
  simp only [submoduleSystemSub_17, h₁, h₂]
  exact (W.power c v x a on).symm
end Power

section Push
variable {W : ResidueGaussianGeometry p} [OppFacts W]
theorem op30 (W : ResidueGaussianGeometry p) [OppFacts W] (I : Finset MixedAlphabetIndex) :
    L2Filtration.IsOpposite (W.F (PartitionPath.F (coordinatePartition I))) (W.F (PartitionPath.negativeStep ⊤ I)) := OppFacts.op I
theorem submoduleConditionIdentity2C {Y : SamplePartition MixedAlphabetIndex} {I : Finset MixedAlphabetIndex} (h : Y.IsSupportedOn I) :
    W.F (.negativeStep Y I) = W.F (.F Y) ⊞₂ negCoordinateFiltration W I := by
  have on := OwnAbc.S07G1.FiltOwn.neg_on h
  have lift : (PartitionPath.negativeStep Y I).lift ((1 : ℝ≥0) : ℝ) I = .F Y := by
    funext t
    simp only [PartitionPath.lift, PartitionPath.restrict, PartitionPath.negativeStep, PartitionPath.F, NNReal.coe_one, tsub_le_iff_right, neg_add_cancel, zero_add]
    split_ifs
    · rw [bot_sup_eq]
      refine le_bot_iff.1 fun a b e => funext fun n => ?_
      by_cases hn : n ∈ I
      exacts [ElimCondition.valuationBoundIff.1 e.1 n hn, ElimCondition.iffElimCondition.1 e.2 n hn]
    · refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
      have isOpenMemTarget : coordinatePartition I a fun n => if n ∈ I then a n else b n := ElimCondition.valuationBoundIff.2 fun n hn => (ite_eq_left hn).symm
      exact (Y ⊓ outsidePartition I ⊔ coordinatePartition I).trans' (le_sup_right (a := Y ⊓ outsidePartition I) isOpenMemTarget) (le_sup_left (b := coordinatePartition I)
        ⟨Y.trans' (Y.symm' (h isOpenMemTarget)) e, ElimCondition.iffElimCondition.2 fun n hn => ite_eq_right hn⟩)
    · exact top_sup_eq _
  have comapBound := OppFacts.vb (W := W) on (OwnAbc.S07G1.FiltOwn.zero_on (I := ∅)) (Finset.disjoint_empty_right I)
  rw [PartitionPath.aevalIffEqX, (op30 (W := W) I).sEqStep] at comapBound
  rw [← lift, W.lift 1 I _ on, one_smul, boxMidIdentityEq (W.F (.F _))]
  exact (IdealIndRenameBindData.equivEqZero (op30 (W := W) I) comapBound).symm

variable (D : PrimeDigitModel W)
theorem allGtC {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) : ∀ᶠ i in atTop, FilterLocalRangeImageAllEventually i fun u => (D.B all).H 1 (finsuppLcomapDomain u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i hi
  refine ⟨⟨_, OwnAbc.S07G1.FiltOwn.neg_on (dependsOnIffElimInr.1 (dependsOnSubmoduleZMod_2 all φ)), ?_⟩, fun u u' c => ?_⟩
  · have : finsuppLcomapDomain all φ = φ := inlIdentityEqZero fun n => (congrArg _ (zModIdentity_10 all n).symm).trans (zModIdentity_18 all φ _)
    rw [this, D.H_one all φ i hi hφ.1, submoduleConditionIdentity2C (dependsOnIffElimInr.1 (dependsOnSubmoduleZMod_2 all φ)), entropyFiltration]
  · rw [allIdentity_2 D _ (hφ.finsuppLcomapDomain u), c.surjectiveUsiEq hi]

end Push

section Sub
variable {W : ResidueGaussianGeometry p} [MeasFacts W] [OppFacts W] {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : OrderDualCondition s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : OrderDualCondition t)
include hq hs ht

theorem existsSub7C : ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
    (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, FilterLocalRangeImageAllEventually i y) → ∃ x, FiniteMassSubmoduleSystem.mapFiltration φ hφ x = y (s α) ∧
      FiniteMassSubmoduleSystem.mapFiltration ψ hψ x = (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => y (t ⟨α, l⟩) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := existsSub_2 (M := W.M) (N := W.M)
    {z | ∀ᶠ i in atTop, z = (0, 0) ∨ ∃ α y, FilterLocalRangeImageAllEventually i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => y (t ⟨α, l⟩))}
    (.of_forall fun _ => .inl rfl) fun v z a hz => by
      obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
      have c : ∀ α l, SupportMonomialCondition i (s α) (t ⟨α, l⟩) := fun α l => (SupportMonomialCondition.nonempty_of_isPushforward ..).some
      refine equivFinCardGtC (I := fun α => coordIndices p (s α) i) (fun _ _ ne => disjointInProof (hs ne)) hq
        (fun α l => (c α l).move) (fun _ _ ne => disjointInProof (ht ne)) v z a fun k => (hi k).imp_right ?_
      rintro ⟨α, y, hy, e⟩
      obtain ⟨x, on, hx⟩ := hy.rangeImageIdentity_2 (s α)
      exact ⟨α, x, on, by simp only [e, hx, hy.carry]⟩
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => h _ (hy.mono fun i hi => .inr ⟨α, y, hi, rfl⟩)⟩

theorem existsSub3C [DecidableEq σ] (D : PrimeDigitModel W) : ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
    (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ} → M₀.F), L2Filtration.TopComapBoundConstData x x' ∧ ∀ α γ,
      FiniteMassSubmoduleSystem.mapFiltration φ hφ (x (α, γ)) = D.weightedFiltration γ.1 (coordVar p (s α 0)) ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => D.weightedFiltration (γ.1 ∘ aevalIdentity_12 p √(q α)) (coordVar p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := existsSub7C (W := W) hq hs ht
  have link : ∀ γ, IsBoundedWeight p γ → ∀ n, (D.B all).F γ (e p n) = D.weightedFiltration γ (coordVar p n) := fun γ hγ n => by
    rw [D.link all γ _ hγ (valueNeZero_3 n), e, finsuppEqCoord]; rfl
  have key : ∀ j : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ}, ∃ x x', FiniteMassSubmoduleSystem.mapFiltration φ hφ x = (D.B all).F j.2.1 (e p (s j.1 0)) ∧
      FiniteMassSubmoduleSystem.mapFiltration φ hφ x' = (D.B all).H j.2.1 (coordFunctional p (s j.1 0)) ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ x = (NNReal.sqrt (q j.1))⁻¹ •
        boxSum Finset.univ fun l => D.weightedFiltration (j.2.1 ∘ aevalIdentity_12 p √(q j.1)) (coordVar p (t ⟨j.1, l⟩ 0)) := by
    rintro ⟨α, γ, hγ⟩
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    have pos : 0 < NNReal.sqrt (q α) := by simpa using hq α
    obtain ⟨B, hB⟩ := subgroupEquivEqApp (D.B all) (s α)
    obtain ⟨B', hB'⟩ := spanIdentity_40 (D.B all) (t := fun l => t ⟨α, l⟩) (fun _ _ ne => ht (by simpa using ne)) pos
    have one : IsBoundedWeight p 1 := IsBoundedWeight.const 1
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := xMembership_7 B B' (rangeGt_3 φ ψ hφ hψ)
      (fun d hd => (h α _ (allGt_2 D hd)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).1 d).symm) (hx.2.trans ((hB' 1 one).1 d hd).symm))
      (fun χ hχ => (h α _ (allGtC D hχ)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).2 χ).symm) (hx.2.trans ((hB' 1 one).2 χ hχ).symm)) hγ
    rw [(hB γ hγ).1, (hB' γ hγ).1 _ (valueNeZero_3 0), zModIdentity_10, Prod.mk.injEq] at hx
    rw [(hB γ hγ).2, finsuppLapplyIdentity, Prod.mk.injEq] at hx'
    refine ⟨x, x', hx.1, hx'.1, hx.2.trans ?_⟩
    simp only [zModIdentity_10, link _ (aevalIdentity_72 hγ (NNReal.coe_pos.2 pos))]
    rw [Real.coe_sqrt, NNReal.coe_natCast]
  choose x x' hx hx' hIdealIdentity_3 using key
  have comm := memComapBoundGe (D.B all) hs.injectiveAlgebraMap
  refine ⟨M₀, φ, ψ, hφ, hψ, x, x', ⟨fun j => (coneInProof_5 φ hφ).1 ?_, fun i j => ?_⟩,
    fun α γ => ⟨(hx _).trans (link _ γ.2 _), hIdealIdentity_3 _⟩⟩
  · rw [hx, hx']; exact comm.topInProof j
  · rw [← coneInProof_4 φ hφ, ← coneInProof_4 φ hφ, hx, hx', hx, hx']; exact comm.comapBound i j
end Sub

section Meas
variable {W : ResidueGaussianGeometry p} [W.IsDense] [MeasFacts W] [OppFacts W] [OrthFacts W] [DigitFacts W]
theorem aevalMemAdjoin2C (D : PrimeDigitModel W) : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [← D.m_B (.refl ℕ)]
  exact (D.B _).icoEqZero
theorem isFiniteMeasureEqRealC (D : PrimeDigitModel W) : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have he := linearIndependentUniqueIffLinear (ι := .refl ℕ) (algebraMapNeZero_2G1 (p := p) 0)
  have mass := D.eNNRealLeMetric (show IsBoundedWeight p 1 from IsBoundedWeight.const 1) he
  rw [D.one _ he, matrixEqPow, MeasFacts.rad he.1, he.H, ZMod.card] at mass
  exact ⟨D.m_B (.refl ℕ) ▸ inferInstance, aevalMemAdjoin2C D, by simpa using mass.symm⟩


theorem existsEtaleChartC (D : PrimeDigitModel W) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod p}
    (hE : IsUniformLocal fun ω α => E α ω) {n : σ → ℕ} (hn : Function.Injective n) :
    ∃ g : mixedRenamingGroup, ∀ γ, IsBoundedWeight p γ → ∀ α, g • D.weightedFiltration γ (coordVar p (n α)) = D.weightedFiltration γ (E α) := by
  have names := coordGt (Fact.out : p.Prime).two_le ⟨n, hn⟩
  obtain ⟨g, hg⟩ := conj' names.1 hE.1 fun c => (names.2 c).trans (hE.2 c).symm
  exact ⟨g, fun γ hγ α => (D.eqv γ hγ g _ ((iffCardSubmoduleIndep.1 names).1 α)).trans
    (congrArg _ (funext fun ω => congrFun (congrFun hg ω) α))⟩

theorem existsSubalgebraAlgebraicIndependentC (D : PrimeDigitModel W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → MixedSampleSpace → ZMod p} {E' : (Σ α, Fin (q α)) → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω)
    (hEImpl : IsUniformLocal fun ω a => E' a ω) : ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
      (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ} → M₀.F), L2Filtration.TopComapBoundConstData x x' ∧ ∀ α γ,
        FiniteMassSubmoduleSystem.mapFiltration φ hφ (x (α, γ)) = D.weightedFiltration γ.1 (E α) ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => D.weightedFiltration (γ.1 ∘ aevalIdentity_12 p √(q α)) (E' ⟨α, l⟩) := by
  obtain ⟨s, hs⟩ := DisjointLeftFactTheory.existsExistsInjectiveNatPair σ
  obtain ⟨t, ht⟩ := DisjointLeftFactTheory.existsExistsInjectiveNatPair (Σ α, Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, h⟩ := existsSub3C hq hs ht D
  obtain ⟨g, hg⟩ := existsEtaleChartC D hE hs.injectiveAlgebraMap
  obtain ⟨g', hg'⟩ := existsEtaleChartC D hEImpl ht.injectiveAlgebraMap
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.rank_act g Unit _).trans (hφ S),
    fun S => (W.rank_act g' Unit _).trans (hψ S), x, x', comm, fun α γ => ⟨?_, ?_⟩⟩
  · exact (congrArg (g • ·) (h α γ).1).trans (hg _ γ.2 α)
  · refine (congrArg (g' • ·) (h α γ).2).trans ?_
    have pos : 0 < √(q α) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α))
    simp only [smul_comm g', spanIdentity_2, hg' _ (DisjointLeftFactTheory.aevalIdentity_72 γ.2 pos)]

theorem coordInProof17C (n : ℕ) : IsUniformLocal (coordVar p n) :=
  (iffCardSubmoduleIndep.1 (coordGt (Fact.out : p.Prime).two_le ⟨fun _ : Unit => n, fun _ _ _ => rfl⟩)).1 ()
theorem coordGt2C : IsUniformLocal fun ω (l : Fin 2) => coordVar p l ω :=
  coordGt (Fact.out : p.Prime).two_le Fin.valEmbedding

theorem spanEqIntegralC (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) :
    radius (boxSum Finset.univ fun l : Fin 2 => D.weightedFiltration γ (coordVar p l)) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flatG1 coordGt2C
  have supportIdentity : conePairing (D.weightedFiltration γ (coordVar p 0)) (D.weightedFiltration γ (coordVar p 1)) = 0 := by
    have := (D.B DisjointLeftFactTheory.all).matrixEqZero_7 hγ hγ (DisjointLeftFactTheory.linearIndependentZMod_3 zero_ne_one)
    rwa [D.link _ _ _ hγ (valueNeZero_3 _), D.link _ _ _ hγ (valueNeZero_3 _), e, e, finsuppEqCoord, finsuppEqCoord] at this
  have sumMemSubmodule_2 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [flat.spanIdentity_6 zero_ne_one fun l => mem γ l hγ, sumMemSubmodule_2, spanEqZero, boxEqTop, powEqMatrix, ← matrixEqPow, ← matrixEqPow,
    D.lowIdentity hγ hγ (coordInProof17C _), D.lowIdentity hγ hγ (coordInProof17C _)]
  exact (congrArg (_ + 2 * ·) supportIdentity).trans (by ring)

theorem integralEqAevalIdentity2C (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) :
    ∫ μ, (γ μ * γ μ : ℝ) ∂D.m = ∫ μ, (γ (aevalIdentity_12 p √2 μ) * γ (aevalIdentity_12 p √2 μ) : ℝ) ∂D.m := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := existsSubalgebraAlgebraicIndependentC D (fun _ : Unit => 2) (fun _ => two_pos) (E := fun _ => coordVar p 0)
    (E' := fun a => coordVar p a.2) ((coordInProof17C 0).comp (uniqueApplySymmApply (Equiv.funUnique Unit _).symm))
    (coordGt2C.comp (uniqueApplySymmApply ((Equiv.uniqueSigma fun _ : Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := congrArg (· ^ 2) ((coneIdentity_4 φ hφ (x ((), ⟨γ, hγ⟩))).trans (coneIdentity_4 ψ hψ _).symm)
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [← matrixEqPow, D.lowIdentity hγ hγ (coordInProof17C 0), valuationIdentity_3, mul_pow, spanEqIntegralC D (DisjointLeftFactTheory.aevalIdentity_72 hγ (by positivity))] at e
  simpa using e

theorem measureIdentity2C (D : PrimeDigitModel W) (hp : 3 ≤ p) : D.m = logMeasure p := by
  obtain ⟨fin, supp, mass⟩ := isFiniteMeasureEqRealC D
  refine ArithmeticProofFramework.ResidueGeometry.mEqMeasure hp D.m supp mass (Measure.ext fun A hA => ?_)
  have sq : ∀ μ, ((A.indicator fun _ => (1 : ℝ≥0)) μ * (A.indicator fun _ => (1 : ℝ≥0)) μ : ℝ) =
      A.indicator 1 μ := fun μ => by by_cases h : μ ∈ A <;> simp [h]
  have := integralEqAevalIdentity2C D ((IsBoundedWeight.const 1).indicatorInProof hA)
  simp only [sq] at this
  rw [integral_indicator_one hA] at this
  rw [Measure.map_apply (DisjointLeftFactTheory.measurableAevalIdentity _) hA, ← measureReal_eq_measureReal_iff, this,
    ← integral_indicator_one (DisjointLeftFactTheory.measurableAevalIdentity _ hA)]
  rfl
end Meas
end ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.G3Meas
