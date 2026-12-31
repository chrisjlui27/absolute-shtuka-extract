import OwnAbc.S07G1.Assemble7
import OwnAbc.S07G1.FiltOwn

/-!
# Gaussian groundwork G5a: the two-embedding existence, its closure step ours

Release `DisjointLeftFactTheory.existsSub_7` (inside the `Embed` leaf of round G4). It produces one finite system `M₀`
with two rank-preserving maps `φ, ψ` into the geometry such that, for every eventually realisable family `y`,
some `x` has `φ x = y(s α)` and `ψ x = q^{-1/2} · (y(t⟨α,0⟩) ⊞ … ⊞ y(t⟨α,q-1⟩))`: one block against the normalised sum
of `q` disjoint copies. The argument:
* an **abstract embedding theorem** (`AbsEmbed`, release `existsSub_2`): a set of pairs closed enough that every
  rank statistic `rank (⨆ᵢ vᵢ · step(zᵢ, aᵢ))` agrees on the two coordinates is realised by two rank-preserving maps of
  one system;
* the **power law** (`PowerPairs`, release `equivFinCardGt`, through the geometry's `power` field): the rank
  statistics of paths on disjoint blocks agree with those of their normalised `q`-fold disjoint copies;
* bookkeeping: copies of a block are disjoint (`DisjCoord`), a support-matching permutation exists (`PushNonempty`)
  and moves block to block (`SupportMove`), realisable families come from paths (`RangeImage`).
The closure step (`existsSub7_of`) is ours.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.S07G1.SubOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction Filter
open ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
open ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.G3Meas
open scoped NNReal

/-- (AbsEmbed) **abstract embedding theorem** (release `existsSub_2`). -/
def AbsEmbed : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (R : Set (W.M.F × W.M.F)), (0, 0) ∈ R →
    (∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ (AlgebraicClosure (ZMod p))) (z : κ → W.M.F × W.M.F)
      (a : κ → ℝ), (∀ i, z i ∈ R) →
      submoduleSystemSub_17 v (fun i => (z i).1) a = submoduleSystemSub_17 v (fun i => (z i).2) a) →
    ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
      (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S),
      ∀ z ∈ R, ∃ x, FiniteMassSubmoduleSystem.mapFiltration φ hφ x = z.1 ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ x = z.2

/-- (PowerPairs) **power law**: rank statistics of block paths equal those of their normalised disjoint copies
(release `equivFinCardGt`, from the geometry's `power` field; zero path as hypothesis). -/
def PowerPairs : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}, MeasFacts W →
    ∀ {σ : Type} [Fintype σ] {I : σ → Finset MixedAlphabetIndex}, (Pairwise fun α β => Disjoint (I α) (I β)) →
    ∀ {q : σ → ℕ}, (∀ α, 0 < q α) → ∀ {g : ∀ α, Fin (q α) → mixedRenamingGroup}
    {I' : ∀ α, Fin (q α) → Finset MixedAlphabetIndex},
    (∀ α k, (coordinatePartition (I α)).move (g α k).1 = coordinatePartition (I' α k) ∧
      (outsidePartition (I α)).move (g α k).1 = outsidePartition (I' α k)) →
    (Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2)) →
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ (AlgebraicClosure (ZMod p))) (z : κ → W.M.F × W.M.F)
      (a : κ → ℝ), (∀ i, z i = (0, 0) ∨ ∃ α x, PartitionPath.IsFiltrationOn x (I α) ∧
        z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun k => g α k • W.F x)) →
      submoduleSystemSub_17 v (fun i => (z i).1) a = submoduleSystemSub_17 v (fun i => (z i).2) a

/-- (PushNonempty) a permutation matching the first `i` values of two embeddings exists (release
`SupportMonomialCondition.nonempty_of_isPushforward`). -/
def PushNonempty : Prop := ∀ (i : ℕ) (u u' : ℕ ↪ ℕ), Nonempty (SupportMonomialCondition i u u')
/-- (SupportMove) it moves the coordinate block of `u` onto that of `u'` (release `SupportMonomialCondition.move`). -/
def SupportMove : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ} (c : SupportMonomialCondition i u u'),
    (coordinatePartition (coordIndices p u i)).move (supportEqAlgebraMap (c.existsCastSubmatrix p)).1 =
        coordinatePartition (coordIndices p u' i) ∧
      (outsidePartition (coordIndices p u i)).move (supportEqAlgebraMap (c.existsCastSubmatrix p)).1 =
        outsidePartition (coordIndices p u' i)
/-- (DisjCoord) embeddings with disjoint ranges give disjoint coordinate blocks (release `disjointInProof`). -/
def DisjCoord : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}, Disjoint (Set.range u) (Set.range u') →
    Disjoint (coordIndices p u i) (coordIndices p u' i)
/-- (RangeImage) a realisable family is a path filtration at every embedding (release `rangeImageIdentity_2`). -/
def RangeImage : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {i : ℕ} {y : (ℕ ↪ ℕ) → W.M.F},
    FilterLocalRangeImageAllEventually i y → ∀ u, ∃ x : PartitionPath MixedAlphabetIndex,
      x.IsFiltrationOn (coordIndices p u i) ∧ W.F x = y u

/-- (ZeroPow) the copy construction sends the zero family to the zero path (release `BlockCopies.aevalIffIdentity_4`). -/
def ZeroPow : Prop :=
  ∀ {m : ℕ} (c : BlockCopies m), c.pow (fun _ => PartitionPath.zero) = PartitionPath.zero ∧
    PartitionPath.listSum (List.ofFn fun _ : Fin m => PartitionPath.zero) = PartitionPath.zero
/-- (ZeroOn) the zero path lives on any block (release `OwnAbc.S07G1.FiltOwn.zero_on`). -/
def ZeroOn : Prop := ∀ I : Finset MixedAlphabetIndex, (PartitionPath.zero : PartitionPath MixedAlphabetIndex).IsFiltrationOn I
/-- (UpdatePow) one block's normalised copies (release `updateEqNNReal`; zero path as hypothesis). -/
def UpdatePow : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}, MeasFacts W → ∀ {m : ℕ} (c : BlockCopies m) (j : Fin m)
    {x : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn (c.I j) →
    W.F (c.pow (Function.update (fun _ => .zero) j x)) = (NNReal.sqrt (c.q j))⁻¹ • boxSum Finset.univ fun k => c.g j k • W.F x
/-- (SumUpdate) the sum of a family that is zero off `j` is its `j`-th entry (release `ofFnEqUniv`, `finsuppIdentity_7`). -/
def SumUpdate : Prop :=
  ∀ {m : ℕ} (j : Fin m) (x : PartitionPath MixedAlphabetIndex),
    PartitionPath.listSum (List.ofFn (Function.update (fun _ : Fin m => PartitionPath.zero) j x)) = x

/-! ## Ours -/

/-- **Power law for block pairs** (ours; release `equivFinCardGt`): rewrite each pair as one family of block paths
and its copy construction, then apply the geometry's `power` field. -/
theorem powerPairs_of (ZP : ZeroPow) (ZO : ZeroOn) (UP : UpdatePow) (SU : SumUpdate) : PowerPairs := by
  intro p _ W m σ _ I disjointSpan q pos g I' atTopAlgebraMap hPairwiseGtDisjoint ρ κ _ _ v z a hz
  let e := (Fintype.equivFin σ).symm
  let c : BlockCopies (Fintype.card σ) := ⟨fun j => I (e j), fun _ _ ne => disjointSpan (e.injective.ne ne), fun j => q (e j),
    fun j => pos _, fun j => g (e j), fun j => I' (e j), fun j k => (atTopAlgebraMap _ k).1, fun j k => (atTopAlgebraMap _ k).2,
    fun _ _ ne => hPairwiseGtDisjoint (((Equiv.sigmaCongrLeft (β := fun α => Fin (q α)) e).injective.ne ne))⟩
  have filterLocal : ∀ i, ∃ x : Fin (Fintype.card σ) → PartitionPath MixedAlphabetIndex, (∀ j, (x j).IsFiltrationOn (c.I j)) ∧
      (z i).1 = W.F (PartitionPath.listSum (List.ofFn x)) ∧ (z i).2 = W.F (c.pow x) := fun i => by
    rcases hz i with h | ⟨α, x, hx, h⟩ <;> rw [h]
    · exact ⟨fun _ => .zero, fun _ => ZO _, by rw [(ZP c).2, MeasFacts.f0 (W := W)], by rw [(ZP c).1, MeasFacts.f0 (W := W)]⟩
    obtain ⟨j, rfl⟩ := e.surjective α
    refine ⟨Function.update (fun _ => .zero) j x, fun j' => ?_, ?_, (UP m c j hx).symm⟩
    · rcases eq_or_ne j' j with rfl | ne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne ne]; exact ZO _
    · rw [SU]
  choose x on h₁ h₂ using filterLocal
  simp only [submoduleSystemSub_17, h₁, h₂]
  exact (W.power c v x a on).symm

/-- **One block against `q` normalised disjoint copies, realised by two embeddings** (ours; release `existsSub_7`). -/
theorem existsSub7_of (AE : AbsEmbed) (PP : PowerPairs) (PN : PushNonempty) (SM : SupportMove) (DC : DisjCoord)
    (RI : RangeImage) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (m : MeasFacts W) {σ : Type} [Fintype σ]
    {q : σ → ℕ} (hq : ∀ α, 0 < q α) {s : σ → ℕ ↪ ℕ} (hs : OrderDualCondition s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ}
    (ht : OrderDualCondition t) :
    ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
      (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S),
      ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, FilterLocalRangeImageAllEventually i y) → ∃ x,
        FiniteMassSubmoduleSystem.mapFiltration φ hφ x = y (s α) ∧
        FiniteMassSubmoduleSystem.mapFiltration ψ hψ x = (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => y (t ⟨α, l⟩) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := AE (W := W)
    {z | ∀ᶠ i in atTop, z = (0, 0) ∨ ∃ α y, FilterLocalRangeImageAllEventually i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => y (t ⟨α, l⟩))}
    (.of_forall fun _ => .inl rfl) fun v z a hz => by
      obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
      have c : ∀ α l, SupportMonomialCondition i (s α) (t ⟨α, l⟩) := fun α l => (PN ..).some
      refine PP m (I := fun α => coordIndices p (s α) i) (fun _ _ ne => DC (hs ne)) hq
        (fun α l => SM (c α l)) (fun _ _ ne => DC (ht ne)) v z a fun k => (hi k).imp_right ?_
      rintro ⟨α, y, hy, e⟩
      obtain ⟨x, on, hx⟩ := RI hy (s α)
      refine ⟨α, x, on, ?_⟩
      rw [e, hx]
      congr 2
      exact congrArg _ (funext fun l => (hy.carry _ _ (c α l)).symm)
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => h _ (hy.mono fun i hi => .inr ⟨α, y, hi, rfl⟩)⟩

/-! ## Leaves discharged by the release (measurement only) -/
theorem zeroPow_imp : ZeroPow := fun c => c.aevalIffIdentity_4
theorem zeroOn_imp : ZeroOn := fun _ => OwnAbc.S07G1.FiltOwn.zero_on
theorem updatePow_imp : UpdatePow := by
  intro p _ W _ m c j x hx
  exact updateEqNNRealC c j hx
theorem sumUpdate_imp : SumUpdate := fun j x => by
  rw [PartitionPath.ofFnEqUniv, DisjointLeftFactTheory.finsuppIdentity_7 j fun _ ne => Function.update_of_ne ne _ _, Function.update_self]
theorem absEmbed_imp : AbsEmbed := fun R h0 h => existsSub_2 R h0 h
theorem powerPairs_imp : PowerPairs := by
  intro p _ W m σ _ I d q pos g I' mv pd ρ κ _ _ v z a hz
  exact equivFinCardGtC d pos mv pd v z a hz
theorem pushNonempty_imp : PushNonempty := fun i u u' => SupportMonomialCondition.nonempty_of_isPushforward i u u'
theorem supportMove_imp : SupportMove := fun c => c.move
theorem disjCoord_imp : DisjCoord := fun h => disjointInProof h
theorem rangeImage_imp : RangeImage := fun h u => h.rangeImageIdentity_2 u

end OwnAbc.S07G1.SubOwn

section Audit
open OwnAbc.S07G1.SubOwn
#g1_direct existsSub7_of powerPairs_of
#g1_proof existsSub7_of powerPairs_of
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; absEmbed_imp powerPairs_imp pushNonempty_imp
  supportMove_imp disjCoord_imp rangeImage_imp zeroPow_imp zeroOn_imp updatePow_imp sumUpdate_imp
  ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.G3Meas.existsSub7C
end Audit
