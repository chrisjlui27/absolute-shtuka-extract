import OwnAbc.S07G1.Gauss
import OwnAbc.S07G1.Pair

/-!
# Gaussian groundwork G1d: disjoint coordinate blocks ⇒ orthogonal (ours down to the averaging lemma)

Release chain replaced (each is ours here, citing only the Gaussian kernel of `Gauss.lean` and the leaves below):
* `matrixCondition_32`: every `F x` is polar to the renaming invariants — `polar_F`;
* `matrixEqZero_87`: `F x` (on `I`) is orthogonal to anything integrable off `I` — `pairing_F_off`;
* `matrixIdentity_660`: the centred step indicators of `F x` pair additively — `natAbs_pairing_add`;
* `matrixConditionNatAbs`: they are polar — `polar_natAbs`;
* `stepWord`: steps of `F x` are rank-independent of anything integrable off `I` — `ranks_mul_off`;
* `matrixEqZero_36`, `matrixEqZero_8`: polar + fixed off `I` ⊥ integrable off `I` — `orth_off`, `orth_block`.

Plain math. `F x` on `I`: put countably many renamed copies of `x` on pairwise disjoint blocks; their box sums are
`F` of the added paths (axiom `add`), and each new copy is orthogonal to the sum so far (`pairing_disjoint`);
a vector whose copies are mutually orthogonal and have one pairing `c` with an invariant `p` has `N·c ≤ |p|·|x|·√N`,
so `c ≤ 0` (leaf (Root)). The same for the centred step indicators `1_{F x ≥ a} − rank`, whose pairings factor by
`ranks_mul_disjoint`. Then the averaging lemma (leaf (Avg) = release `valueEqZero_304`: a polar vector fixed off `I`
that is orthogonal to the generators off `I` is orthogonal to their whole generated algebra) gives
`rank(T ⊓ U) = rank T · rank U` for generated `T`, and density closes it for integrable `S`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.S07G1.Orth
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction FiniteMassSubmoduleSystem
open OwnAbc.S07G1.Gauss OwnAbc.S07G1.Const
open scoped NNReal

variable {p : ℕ} [Fact p.Prime]

/-! ## Leaves -/

/-- (Spread) **A path on `I` has renamed copies on pairwise disjoint blocks** (release `pairwiseGtDisjoint_3`). -/
def Spread : Prop :=
  ∀ {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn I →
    ∃ (g : ℕ → mixedRenamingGroup) (J : ℕ → Finset MixedAlphabetIndex), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).IsFiltrationOn (J i)

/-- (Root) **Mutually orthogonal copies force polarity** (release `rNonposRoot`, a √N law of large numbers). -/
def Root : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {x : W.M.F} (g : ℕ → mixedRenamingGroup),
    (∀ N, conePairing (ResidueGeometry.succBoxMem (fun i => g i • x) N) (g N • x) = 0) → IsPolarToInvariants x

/-- (Avg) **Averaging lemma** (release `valueEqZero_304`). -/
def Avg : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {ι : Type} [Fintype ι] {I : Finset MixedAlphabetIndex}
    {x : W.M.F}, IsPolarToInvariants x → RenamingDisjointCondition I x →
    (∀ U ∈ subInProof_66 W I, conePairing (L2Filtration.ofLatticeElement U) x = 0) →
    ∀ {S : W.M.Sub ι}, SubmoduleSystem.GeneratedBy (subInProof_66 W I) ι S → stepSub x S = 0

/-- (Ort) **Averaging lemma, integrated form** (release `matrixEqZero_31`). -/
def Ort : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {I : Finset MixedAlphabetIndex} {x y : W.M.F},
    IsPolarToInvariants x → RenamingDisjointCondition I x →
    (∀ U ∈ subInProof_66 W I, conePairing (L2Filtration.ofLatticeElement U) x = 0) →
    StepIntegrableCondition W I y → conePairing x y = 0

/-- (MoveDisj) **`F x` on `I` is fixed by renamings off `I`** (release `moveIdentity_13`). -/
def MoveDisj : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {I : Finset MixedAlphabetIndex}
    {x : PartitionPath MixedAlphabetIndex}, x.IsFiltrationOn I → RenamingDisjointCondition I (W.F x)

/-- (MulFM) **Independent indicator: pairing = rank × first moment** (release `matrixEqMul_18`). -/
def MulFM : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {U : W.M.Sub Unit} {x : W.M.F},
    (∀ a, rank (U ⊓ x.step a) = rank U * rank (x.step a)) →
    conePairing (L2Filtration.ofLatticeElement U) x = rank U * x.firstMoment

/-- (FM0) **Polar vectors are centred** (release `valueEqZero_92`). -/
def FM0 : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {x : W.M.F}, IsPolarToInvariants x → x.firstMoment = 0

/-- (Clos) **Integrable-off-`I` vectors form a cone closed under `⊞`** (release `isClosedInProof_5`, part 1). -/
def Clos : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (I : Finset MixedAlphabetIndex),
    SmulBoxSpanDisjointUnionRightData {y : W.M.F | StepIntegrableCondition W I y}

/-- (Ext) **Fixed off `I` ⇒ integrable off any `I'` disjoint from `I`** (release
`RenamingDisjointCondition.existsMvPolynomialAeval`). -/
def Ext : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {I I' : Finset MixedAlphabetIndex} {y : W.M.F},
    RenamingDisjointCondition I y → Disjoint I' I → StepIntegrableCondition W I' y

/-- (NatAbs) **Calculus of centred step indicators** `ν(U) = 1_U − rank U` (release `natAbsIdentity_24`,
`natAbsStep`, `matrixEqZero_119`, `natAbsIdentity_29`, `matrixIdentity_691`, `matrixIdentity_250`). -/
def NatAbs : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p},
    (∀ (g : mixedRenamingGroup) (U : W.M.Sub Unit), g • natAbsInProof_14 U = natAbsInProof_14 ((W.act.hom g).app Unit U)) ∧
    (∀ {I : Finset MixedAlphabetIndex} {y : W.M.F}, RenamingDisjointCondition I y → ∀ a,
      RenamingDisjointCondition I (natAbsInProof_14 (y.step a))) ∧
    (∀ {U V : W.M.Sub Unit}, rank (U ⊓ V) = rank U * rank V → conePairing (natAbsInProof_14 U) (natAbsInProof_14 V) = 0) ∧
    (∀ {ι : Type} [Fintype ι] (U : W.M.Sub Unit) (S : W.M.Sub ι),
      stepSub (natAbsInProof_14 U) S = rank (M := W.M) (S ⊓ U.pow ι) - rank S * rank U) ∧
    (∀ (U : W.M.Sub Unit) (y : W.M.F), conePairing (natAbsInProof_14 U) y =
      conePairing (L2Filtration.ofLatticeElement U) y - rank U * y.firstMoment) ∧
    (∀ (x : W.M.F) (S : W.M.Sub Unit), stepSub x S = conePairing (L2Filtration.ofLatticeElement S) x) ∧
    (∀ U : W.M.Sub Unit, U.pow Unit = U)

/-- (StepLin) **Pairing against a step indicator inherits additivity, and first moments add** (release
`L2Filtration.matrixIdentity_373`, `L2Filtration.addIdentity`). -/
def StepLin : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {V y z : W.M.F},
    (conePairing V (y ⊞₂ z) = conePairing V y + conePairing V z) → ∀ a : ℝ,
      conePairing (L2Filtration.ofLatticeElement (V.step a)) (y ⊞₂ z) =
        conePairing (L2Filtration.ofLatticeElement (V.step a)) y + conePairing (L2Filtration.ofLatticeElement (V.step a)) z

def FMAdd : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (y z : W.M.F),
    (y ⊞₂ z).firstMoment = y.firstMoment + z.firstMoment

/-- (Lat) **Rank-lattice estimates** (release `RealValuedLattice.subBound_30`, `subBound_33`, rank monotone and nonnegative). -/
def Lat : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {ι : Type} [Fintype ι],
    (∀ u a b : W.M.Sub ι, |rank (u ⊓ a) - rank (u ⊓ b)| ≤ RealValuedLattice.rankDistance a b) ∧
    (∀ a b : W.M.Sub ι, |rank a - rank b| ≤ RealValuedLattice.rankDistance a b) ∧
    (∀ {A B : W.M.Sub Unit}, A ≤ B → rank A ≤ rank B) ∧ (∀ A : W.M.Sub Unit, 0 ≤ rank A)

/-- (Act) **The renaming action is isometric and preserves polarity** (release `matrixIdentity_11`,
`IsPolarToInvariants.g`). -/
def Act : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p},
    (∀ (g : mixedRenamingGroup) (x y : W.M.F), conePairing (g • x) (g • y) = conePairing x y) ∧
    (∀ {x : W.M.F}, IsPolarToInvariants x → ∀ g : mixedRenamingGroup, IsPolarToInvariants (g • x))

/-- (FixOn), (FixExt) **Fixed by the stabiliser of a variable on a block** (release `IsFixedByStabilizer.on`,
`IsFixedByStabilizer.existsMvPolynomialAeval`). -/
def FixOn : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} {Z : MixedSampleSpace → Γ} {y : W.M.F},
    IsFixedByStabilizer Z y → ∀ {B : FamElimInrDepNilData}, B.SetoidKerCondition Z → B.subringInProof_3 y

def FixExt : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {Γ : Type} {Z : MixedSampleSpace → Γ}
    {y : W.M.F}, IsFixedByStabilizer Z y → ∀ {B : FamElimInrDepNilData}, B.LocSetoidCondition Z →
    B.subalgebraMvPolynomial W y

/-- (UniRange) **a uniform variable independent of `Z` is a renamed block with `Z` off it** (release
`IsUniformLocal.rangeIdentity`). -/
def UniRange : Prop :=
  ∀ {Γ Δ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}, IsUniformLocal E → Indep E Z →
    ∃ B : FamElimInrDepNilData, B.Is E ∧ B.LocSetoidCondition Z
/-- (Partner) **a local variable has a uniform independent partner** (release `isRatLeSqrt`). -/
def Partner : Prop :=
  ∀ (Γ : Type) [Fintype Γ] [Nonempty Γ] {Δ : Type} {Z : MixedSampleSpace → Δ}, Loc Z →
    ∃ E : MixedSampleSpace → Γ, IsUniformLocal E ∧ Indep E Z
/-- (PairDisj) **mutually independent variables sit on pairwise disjoint blocks after one renaming** (release
`MutuallyIndependent.pairwiseGtDisjoint`). -/
def PairDisj : Prop :=
  ∀ {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α}, MutuallyIndependent Z →
    ∃ (g : mixedRenamingGroup) (I : σ → Finset MixedAlphabetIndex), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (moveVar g (Z α)) (I α : Set MixedAlphabetIndex)

/-- All leaves of this file and of `Gauss.lean`, bundled. -/
structure Leaves : Prop where
  je : JointExt
  pi : PairInt
  mg : Marg
  ri : RadInt
  bn : OwnAbc.S07R5Pyth.Pyth.BoxNorm
  ao : AddOn
  pa : ProfAdd
  sp : Spread
  rt : Root
  mv : OwnAbc.S07G1.Pair.MoveF
  ort : Ort
  md : MoveDisj
  mf : MulFM
  f0 : FM0
  cl : Clos
  ex : Ext
  na : NatAbs
  sl : StepLin
  fa : FMAdd
  av : Avg
  lt : Lat
  ac : Act
  ir : OwnAbc.S07G1.Pair.IndepRenaming
  fo : FixOn
  fe : FixExt
  ur : UniRange
  pt : Partner
  pg : PairDisj

/-! ## Ours -/

theorem disjoint_range {J : ℕ → Finset MixedAlphabetIndex} (h : Pairwise fun i j => Disjoint (J i) (J j)) (N : ℕ) :
    Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.1 hi).ne

theorem succBoxMem_succ {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u : ℕ → X) (N : ℕ) :
    ResidueGeometry.succBoxMem u (N + 1) = ResidueGeometry.succBoxMem u N ⊞₂ u N := rfl

theorem succBoxMem_mem {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X}
    (h : SmulBoxSpanDisjointUnionRightData 𝒦) {z : ℕ → X} {N : ℕ} (hz : ∀ i < N, z i ∈ 𝒦) :
    ResidueGeometry.succBoxMem z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ N ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz N (by omega))

variable (L : Leaves)
include L

/-- **`F x` is polar to the renaming invariants** (ours; release `matrixCondition_32`). -/
theorem polar_F {W : ResidueGaussianGeometry p} {x : PartitionPath MixedAlphabetIndex}
    (h : x.IsFinitelySupportedFiltration) : IsPolarToInvariants (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, hJ, on⟩ := L.sp hI
  have e : ∀ i, g i • W.F x = W.F (x.move (g i).1) := fun i => L.mv (g i) ⟨I, hI⟩
  have sum : ∀ N, ∃ y : PartitionPath MixedAlphabetIndex, y.IsFiltrationOn ((Finset.range N).biUnion J) ∧
      ResidueGeometry.succBoxMem (fun i => g i • W.F x) N = W.F y := fun N => by
    induction N with
    | zero =>
      refine ⟨PartitionPath.zero, ?_, (F_zero W).symm⟩
      rw [Finset.range_zero, Finset.biUnion_empty]
      exact zero_filtrationOn
    | succ N ih =>
      obtain ⟨y, hy, ey⟩ := ih
      refine ⟨y.add (x.move (g N).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact L.ao hy (on N) (disjoint_range hJ N)
      · rw [succBoxMem_succ, ey, e, W.add _ _ _ _ hy (on N) (disjoint_range hJ N)]
  refine L.rt g fun N => ?_
  obtain ⟨y, hy, ey⟩ := sum N
  rw [ey, e, pairing_disjoint L.je L.ri L.bn L.ao L.pa W hy (on N) (disjoint_range hJ N)]

/-- **`F x` on `I` is orthogonal to whatever is integrable off `I`** (ours; release `matrixEqZero_87`). -/
theorem pairing_F_off {W : ResidueGaussianGeometry p} {I : Finset MixedAlphabetIndex}
    {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) {y : W.M.F} (hy : StepIntegrableCondition W I y) :
    conePairing (W.F x) y = 0 := by
  refine L.ort (polar_F L ⟨I, h⟩) (L.md h) ?_ hy
  rintro _ ⟨I', hd, x', b, -, h', rfl⟩
  rw [L.mf (ranks_mul_disjoint L.je L.pi L.mg L.ri L.bn L.ao L.pa W h' h hd.symm b), (centred_radius L.je L.ri W h).1,
    mul_zero]

/-- **Centred step indicators of `F x` pair additively against integrable vectors** (ours; release
`matrixIdentity_660`). -/
theorem natAbs_pairing_add {W : ResidueGaussianGeometry p} {I : Finset MixedAlphabetIndex}
    {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (a : ℝ) {y z : W.M.F}
    (hy : StepIntegrableCondition W I y) (hz : StepIntegrableCondition W I z) :
    conePairing (natAbsInProof_14 ((W.F x).step a)) (y ⊞₂ z) =
      conePairing (natAbsInProof_14 ((W.F x).step a)) y + conePairing (natAbsInProof_14 ((W.F x).step a)) z := by
  have add : conePairing (W.F x) (y ⊞₂ z) = conePairing (W.F x) y + conePairing (W.F x) z := by
    rw [pairing_F_off L h hy, pairing_F_off L h hz, pairing_F_off L h ((L.cl I).box y hy z hz), add_zero]
  rw [(L.na (W := W)).2.2.2.2.1, (L.na (W := W)).2.2.2.2.1, (L.na (W := W)).2.2.2.2.1, L.sl add a, L.fa]
  ring

/-- **Centred step indicators of `F x` are polar** (ours; release `matrixConditionNatAbs`). -/
theorem polar_natAbs {W : ResidueGaussianGeometry p} [W.IsDense] {I : Finset MixedAlphabetIndex}
    {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (a : ℝ) :
    IsPolarToInvariants (natAbsInProof_14 ((W.F x).step a)) := by
  obtain ⟨g, J, hJ, on⟩ := L.sp h
  have e : ∀ i, g i • natAbsInProof_14 ((W.F x).step a) = natAbsInProof_14 ((W.F (x.move (g i).1)).step a) := fun i => by
    rw [(L.na (W := W)).1, W.act_step_eq_step_move _ _ _ ⟨I, h⟩]
  have ef : (fun i => g i • natAbsInProof_14 ((W.F x).step a)) =
      fun i => natAbsInProof_14 ((W.F (x.move (g i).1)).step a) := funext e
  refine L.rt g fun N => ?_
  rw [ef, e N]
  have off : ∀ i < N, StepIntegrableCondition W (J N) (natAbsInProof_14 ((W.F (x.move (g i).1)).step a)) :=
    fun i hi => L.ex ((L.na (W := W)).2.1 (L.md (on i)) a) (hJ hi.ne')
  have part : ∀ n ≤ N, conePairing (natAbsInProof_14 ((W.F (x.move (g N).1)).step a))
      (ResidueGeometry.succBoxMem (fun i => natAbsInProof_14 ((W.F (x.move (g i).1)).step a)) n) = 0 := fun n hn => by
    induction n with
    | zero => exact OwnAbc.S07R5Pyth.Pyth.pairing_zero _
    | succ n ih =>
      rw [succBoxMem_succ, natAbs_pairing_add L (on N) a (succBoxMem_mem (L.cl _) fun i hi => off i (by omega)) (off n hn),
        ih (by omega), (L.na (W := W)).2.2.1 (ranks_mul_disjoint L.je L.pi L.mg L.ri L.bn L.ao L.pa W (on N) (on n)
          (hJ (by omega)) a a), add_zero]
  rw [OwnAbc.S07R5Pyth.Pyth.pairing_symm, part N le_rfl]

/-- **Steps of `F x` (on `I`) are rank-independent of anything integrable off `I`** (ours; release `stepWord`). -/
theorem ranks_mul_off {W : ResidueGaussianGeometry p} [W.IsDense] {ι : Type} [Fintype ι]
    {I : Finset MixedAlphabetIndex} {U : W.M.Sub Unit}
    (hU : U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) {S : W.M.Sub ι}
    (hS : StepIntegrableCondition_2 W I S) : rank (S ⊓ U.pow ι) = rank S * rank U := by
  obtain ⟨x, a, -, h, rfl⟩ := hU
  have word : ∀ T : W.M.Sub ι, SubmoduleSystem.GeneratedBy (subInProof_66 W I) ι T →
      rank (T ⊓ ((W.F x).step a).pow ι) = rank T * rank ((W.F x).step a) := by
    intro T hT
    rw [← sub_eq_zero, ← (L.na (W := W)).2.2.2.1]
    refine L.av (polar_natAbs L h a) ((L.na (W := W)).2.1 (L.md h) a) ?_ hT
    rintro _ ⟨I', hd, x', b, -, h', rfl⟩
    rw [← (L.na (W := W)).2.2.2.2.2.1, (L.na (W := W)).2.2.2.1, (L.na (W := W)).2.2.2.2.2.2,
      ranks_mul_disjoint L.je L.pi L.mg L.ri L.bn L.ao L.pa W h' h hd.symm b, sub_self]
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨T, hT, hTS⟩ := hS (ε / 2) (half_pos hε)
  have h₁ := (L.lt (W := W) (ι := ι)).1 (((W.F x).step a).pow ι) S T
  have h₂ := (L.lt (W := W) (ι := ι)).2.1 S T
  rw [inf_comm _ S, inf_comm _ T, word T hT] at h₁
  have hU0 := (L.lt (W := W) (ι := ι)).2.2.2 ((W.F x).step a)
  have hU1 : rank ((W.F x).step a) ≤ 1 := ((L.lt (W := W) (ι := ι)).2.2.1 le_top).trans_eq W.mass
  have h₃ : |rank T * rank ((W.F x).step a) - rank S * rank ((W.F x).step a)| ≤ ε / 2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg hU0]
    nlinarith [abs_nonneg (rank S - rank T)]
  linarith [abs_sub_le (rank (S ⊓ ((W.F x).step a).pow ι)) (rank T * rank ((W.F x).step a))
    (rank S * rank ((W.F x).step a))]

/-- **Polar + fixed off `I` ⊥ integrable off `I`** (ours; release `matrixEqZero_36`). -/
theorem orth_off {W : ResidueGaussianGeometry p} [W.IsDense] {I : Finset MixedAlphabetIndex} {x y : W.M.F}
    (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x) (hy : StepIntegrableCondition W I y) :
    conePairing x y = 0 := by
  refine L.ort hN hx ?_ hy
  rintro U ⟨I', hd, hU⟩
  rw [L.mf fun a => ?_, L.f0 hN, mul_zero]
  have := ranks_mul_off L hU (L.ex hx hd.symm a)
  rwa [(L.na (W := W)).2.2.2.2.2.2, inf_comm, mul_comm] at this

/-- **Block form** (ours; release `matrixEqZero_8`). -/
theorem orth_block {W : ResidueGaussianGeometry p} [W.IsDense] {B : FamElimInrDepNilData} {x y : W.M.F}
    (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) :
    conePairing x y = 0 := by
  rw [← (L.ac (W := W)).1 B.g⁻¹, orth_off L ((L.ac (W := W)).2 hN _) hx hy]

/-- **Independence ⇒ orthogonality** (ours; release `matrixEqZero_3`). -/
theorem indep_orth {W : ResidueGaussianGeometry p} [W.IsDense] {Γ Δ : Type} {Z : MixedSampleSpace → Γ}
    {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : IsPolarToInvariants x)
    (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y) : conePairing x y = 0 := by
  obtain ⟨B, hB, hB'⟩ := L.ir h
  exact orth_block L hN (L.fo hx hB) (L.fe hy hB')

end OwnAbc.S07G1.Orth

namespace OwnAbc.S07G1.Orth
/-! ## Leaves discharged by the release (measurement only) -/
section Imp
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry FiniteMassSubmoduleSystem
theorem uniRange_imp : UniRange := fun hE h => hE.rangeIdentity h
theorem partner_imp : Partner := fun Γ _ _ _ _ h => isRatLeSqrt Γ h
theorem pairDisj_imp : PairDisj := fun h => h.pairwiseGtDisjoint
theorem spread_imp : Spread := fun h => pairwiseGtDisjoint_3 h
theorem root_imp : Root := fun g h => rNonposRoot g h
theorem avg_imp : Avg := by
  intro _ _ _ _ _ _ _ hN hx h _ hS
  exact valueEqZero_304 hN hx h hS
theorem ort_imp : Ort := fun hN hx h hy => matrixEqZero_31 hN hx h hy
theorem moveDisj_imp : MoveDisj := fun h => moveIdentity_13 h
theorem mulFM_imp : MulFM := fun h => matrixEqMul_18 h
theorem fm0_imp : FM0 := fun h => valueEqZero_92 h
theorem clos_imp : Clos := fun I => (isClosedInProof_5 I).1
theorem ext_imp : Ext := fun h hd => h.existsMvPolynomialAeval hd
theorem natAbs_imp : NatAbs := fun {_ _ _} =>
  ⟨natAbsIdentity_24, fun h a => natAbsStep h a, fun h => matrixEqZero_119 h, fun U S => natAbsIdentity_29 U S,
    matrixIdentity_691, fun x S => matrixIdentity_250 x S, fun U => SubmoduleSystem.Sub.nIdentity U⟩
theorem stepLin_imp : StepLin := fun h a => L2Filtration.matrixIdentity_373 h a
theorem fmAdd_imp : FMAdd := fun y z => L2Filtration.addIdentity y z
theorem lat_imp : Lat := fun {_ _ _ _ _} =>
  ⟨fun u a b => RealValuedLattice.subBound_30 u a b, fun a b => RealValuedLattice.subBound_33 a b,
    fun h => FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe h, fun A => FiniteMassSubmoduleSystem.valueNonneg_5 A⟩
theorem act_imp : Act := fun {_ _ _} => ⟨matrixIdentity_11, fun h g => h.g g⟩
theorem fixOn_imp : FixOn := fun h _ hB => h.on hB
theorem fixExt_imp : FixExt := fun h _ hB => h.existsMvPolynomialAeval hB
end Imp

end OwnAbc.S07G1.Orth

section Audit
open OwnAbc.S07G1.Orth
#g1_direct polar_F pairing_F_off natAbs_pairing_add polar_natAbs ranks_mul_off orth_off orth_block indep_orth
#g1_proof polar_F pairing_F_off natAbs_pairing_add polar_natAbs ranks_mul_off orth_off orth_block indep_orth
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; spread_imp root_imp avg_imp ort_imp moveDisj_imp
  mulFM_imp fm0_imp clos_imp ext_imp natAbs_imp stepLin_imp fmAdd_imp lat_imp act_imp fixOn_imp fixExt_imp
end Audit
