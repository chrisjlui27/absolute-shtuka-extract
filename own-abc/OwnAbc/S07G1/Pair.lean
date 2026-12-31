import OwnAbc.S07G1.Const

/-!
# Gaussian groundwork G1b: independent pair ⇒ box sum (ours, no Gaussian law)

Release: part 1 of `ResidueGeometry.entropyFiltration_pair_and_orthogonal_of_indep` (round-5 leaf (EntIndep)).
The release proof computes radii and pairings through the Gaussian chain law (`normIdentity`,
`matrixIdentity_249`, `distEqMul_5`) and recovers the box sum from the CAT(0) midpoint characterisation.

Ours: rename the independent pair onto disjoint coordinate blocks and apply the geometry's axiom `add`.
1. (Renaming, leaf (IndepRen) = release `Indep.rangeIdentity`.) For independent `Z, Z'` there is a renaming `g` and a
   finite block `I` with `Y = Z ∘ g` determined by the coordinates in `I` and `Y' = Z' ∘ g` by those outside `I`.
2. `Y'` is local (leaf (MoveLoc) = release `Loc.locInProof`), say on `J`; then it depends on `J \ I` only.
3. `F(ker Y)` lives on `I`, `F(ker Y')` on `J \ I`, and `F(ker Y).add F(ker Y') = F(ker Y ⊓ ker Y') = F(ker (Y, Y'))`;
   axiom `add`: `Ent(Y, Y') = Ent Y ⊞ Ent Y'`.
4. Move back by `g` (leaf (MoveF) = release `GaussianGeometry.moveIdentity`; leaf (SmulBox) of round 5).
-/

set_option autoImplicit false

noncomputable section

namespace OwnAbc.S07G1.Pair
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open scoped NNReal

/-! ## Leaves -/

/-- (IndepRen) **Independent variables sit on disjoint coordinate blocks after one renaming** (release
`Indep.rangeIdentity`). -/
def IndepRenaming : Prop :=
  ∀ {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}, Indep Z Z' →
    ∃ B : FamElimInrDepNilData, B.SetoidKerCondition Z ∧ B.LocSetoidCondition Z'

/-- (MoveLoc) **Renaming keeps a variable local** (release `Loc.locInProof`). -/
def MoveLoc : Prop :=
  ∀ {Γ : Type} {Z : MixedSampleSpace → Γ}, Loc Z → ∀ g : mixedRenamingGroup, Loc (moveVar g Z)

/-- (MoveF) **The renaming action on the geometry moves paths** (release `GaussianGeometry.moveIdentity`). -/
def MoveF : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (g : mixedRenamingGroup)
    {x : PartitionPath MixedAlphabetIndex}, x.IsFinitelySupportedFiltration → g • W.F x = W.F (x.move g.1)

/-! ## Partition algebra (ours) -/

theorem coord_inf_outside_le_bot (I : Finset MixedAlphabetIndex) :
    coordinatePartition I ⊓ outsidePartition I ≤ ⊥ := by
  intro ω ω' h
  have h1 : (fun n : I => ω n) = fun n : I => ω' n := h.1
  have h2 : (fun n : {n // n ∉ I} => ω n.1) = fun n : {n // n ∉ I} => ω' n.1 := h.2
  funext n
  by_cases hn : n ∈ I
  · exact congrFun h1 (⟨n, hn⟩ : I)
  · exact congrFun h2 (⟨n, hn⟩ : {n // n ∉ I})

/-- The one-step path of a partition supported on `I` is a filtration on `I`. -/
theorem F_filtrationOn {Y : SamplePartition MixedAlphabetIndex} {I : Finset MixedAlphabetIndex}
    (hY : coordinatePartition I ≤ Y) : (PartitionPath.F Y).IsFiltrationOn I where
  mono := by
    intro s t hst
    show (if s ≤ 0 then ⊥ else if s ≤ 1 then Y else ⊤) ≤ (if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤)
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; linarith)
  finite := by
    refine (Set.toFinite ({⊥, Y, ⊤} : Set (SamplePartition MixedAlphabetIndex))).subset ?_
    rintro _ ⟨t, rfl⟩
    show (if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤) ∈ _
    split_ifs <;> simp
  left := by
    intro t
    by_cases ht : t ≤ 0
    · refine ⟨1, one_pos, fun s hs => ?_⟩
      show (if s ≤ 0 then ⊥ else if s ≤ 1 then Y else ⊤) = (if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤)
      rw [if_pos (hs.2.trans ht), if_pos ht]
    · by_cases ht1 : t ≤ 1
      · refine ⟨t, lt_of_not_ge ht, fun s hs => ?_⟩
        have hs0 : ¬ s ≤ 0 := by have := hs.1; intro h; linarith
        show (if s ≤ 0 then ⊥ else if s ≤ 1 then Y else ⊤) = (if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤)
        rw [if_neg hs0, if_neg ht, if_pos (hs.2.trans ht1), if_pos ht1]
      · refine ⟨t - 1, by linarith [lt_of_not_ge ht1], fun s hs => ?_⟩
        have hs1 : ¬ s ≤ 1 := by have := hs.1; intro h; linarith
        have hs0 : ¬ s ≤ 0 := fun h => hs1 (h.trans zero_le_one)
        show (if s ≤ 0 then ⊥ else if s ≤ 1 then Y else ⊤) = (if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤)
        rw [if_neg hs0, if_neg ht, if_neg hs1, if_neg ht1]
  low := ⟨0, if_pos le_rfl⟩
  high := ⟨2, by
    show (if (2 : ℝ) ≤ 0 then ⊥ else if (2 : ℝ) ≤ 1 then Y else ⊤) = ⊤
    rw [if_neg (by norm_num), if_neg (by norm_num)]⟩
  pos := by
    intro t ht
    show coordinatePartition I ≤ (if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤)
    rw [if_neg (not_le.2 ht)]
    split_ifs
    · exact hY
    · exact le_top
  neg := by
    intro t ht
    show (if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤) =
      ((if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤) ⊔ coordinatePartition I) ⊓ outsidePartition I
    rw [if_pos ht, bot_sup_eq]
    exact (le_antisymm (coord_inf_outside_le_bot I) bot_le).symm

theorem F_add (Y Y' : SamplePartition MixedAlphabetIndex) :
    (PartitionPath.F Y).add (PartitionPath.F Y') = PartitionPath.F (Y ⊓ Y') := by
  funext t
  show (if t ≤ 0 then (if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤) ⊔ (if t ≤ 0 then ⊥ else if t ≤ 1 then Y' else ⊤)
    else (if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤) ⊓ (if t ≤ 0 then ⊥ else if t ≤ 1 then Y' else ⊤)) =
    (if t ≤ 0 then ⊥ else if t ≤ 1 then Y ⊓ Y' else ⊤)
  by_cases ht : t ≤ 0
  · simp only [if_pos ht, sup_bot_eq]
  · simp only [if_neg ht]
    split_ifs
    · rfl
    · exact inf_top_eq _

theorem ker_pair {Γ Δ : Type} (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) :
    Setoid.ker (pairVariables Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff

theorem move_bot (g : Equiv.Perm MixedSampleSpace) :
    SamplePartition.move g (⊥ : SamplePartition MixedAlphabetIndex) = ⊥ :=
  le_antisymm (fun _ _ h => g.symm.injective h) bot_le

theorem move_top (g : Equiv.Perm MixedSampleSpace) :
    SamplePartition.move g (⊤ : SamplePartition MixedAlphabetIndex) = ⊤ :=
  top_le_iff.1 fun _ _ _ => trivial

theorem F_move (g : Equiv.Perm MixedSampleSpace) (Y : SamplePartition MixedAlphabetIndex) :
    (PartitionPath.F Y).move g = PartitionPath.F (SamplePartition.move g Y) := by
  funext t
  show SamplePartition.move g (if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤) =
    (if t ≤ 0 then ⊥ else if t ≤ 1 then SamplePartition.move g Y else ⊤)
  split_ifs
  · exact move_bot g
  · rfl
  · exact move_top g

theorem move_ker {Γ : Type} (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) :
    SamplePartition.move g.1 (Setoid.ker Z) = Setoid.ker (moveVar g Z) :=
  Setoid.ext fun _ _ => Iff.rfl

theorem coord_le_ker_of_dependsOn {Γ : Type} {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex}
    (h : DependsOn Z (I : Set MixedAlphabetIndex)) : coordinatePartition I ≤ Setoid.ker Z := by
  intro ω ω' e
  have e' : (fun n : I => ω n) = fun n : I => ω' n := e
  exact h fun n hn => congrFun e' (⟨n, hn⟩ : I)

theorem filtration_of_loc {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) :
    (PartitionPath.F (Setoid.ker Z)).IsFinitelySupportedFiltration := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, F_filtrationOn (coord_le_ker_of_dependsOn hI)⟩

theorem ent_move (MV : MoveF) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (g : mixedRenamingGroup)
    {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) :
    g • entropyFiltration W Z = entropyFiltration W (moveVar g Z) := by
  delta entropyFiltration
  rw [MV g (filtration_of_loc h), F_move, move_ker]

theorem moveVar_inv {Γ : Type} (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) :
    moveVar g (moveVar g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)

/-- A variable determined by `J` and by the coordinates outside `I` is determined by `J \ I`. -/
theorem dependsOn_sdiff {Γ : Type} {Y : MixedSampleSpace → Γ} {I J : Finset MixedAlphabetIndex}
    (hout : outsidePartition I ≤ Setoid.ker Y) (hJ : DependsOn Y (J : Set MixedAlphabetIndex)) :
    DependsOn Y ((J \ I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
  classical
  intro ω ω' e
  let ω'' : MixedSampleSpace := fun n => if n ∈ I then ω' n else ω n
  have h1 : Y ω = Y ω'' := by
    refine hout (show (outsidePartition I) ω ω'' from ?_)
    show (fun n : {n // n ∉ I} => ω n.1) = fun n : {n // n ∉ I} => ω'' n.1
    funext n
    show ω n.1 = if n.1 ∈ I then ω' n.1 else ω n.1
    rw [if_neg n.2]
  have h2 : Y ω'' = Y ω' := by
    refine hJ fun n hn => ?_
    show (if n ∈ I then ω' n else ω n) = ω' n
    by_cases hI : n ∈ I
    · rw [if_pos hI]
    · rw [if_neg hI]
      exact e n (Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨Finset.mem_coe.1 hn, hI⟩))
  exact h1.trans h2

theorem dependsOn_pair {Γ Δ : Type} {Y : MixedSampleSpace → Γ} {Y' : MixedSampleSpace → Δ}
    {I J : Finset MixedAlphabetIndex} (h : DependsOn Y (I : Set MixedAlphabetIndex))
    (h' : DependsOn Y' (J : Set MixedAlphabetIndex)) :
    DependsOn (pairVariables Y Y') ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
  intro ω ω' e
  exact Prod.ext (h fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hn))))
    (h' fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hn))))

/-- **(EntIndep), ours.** -/
theorem entropyIndep_of (IR : IndepRenaming) (ML : MoveLoc) (MV : MoveF) (SB : OwnAbc.S07R5Pyth.Pyth.SmulBox) :
    OwnAbc.S07R5Pyth.Pyth.EntropyIndep := by
  intro p _ W Γ Δ Z Z' h
  obtain ⟨B, hSK, hLS⟩ := IR h
  set g := B.g
  set I := B.I
  set Y := moveVar g⁻¹ Z
  set Y' := moveVar g⁻¹ Z'
  -- `Y` lives on `I`
  have hY : DependsOn Y (I : Set MixedAlphabetIndex) := by
    intro ω ω' e
    refine hSK (show (SamplePartition.move g.1 (coordinatePartition I)) (g.1 ω) (g.1 ω') from ?_)
    show (fun n : I => (g.1.symm (g.1 ω)) n) = fun n : I => (g.1.symm (g.1 ω')) n
    simp only [Equiv.symm_apply_apply]
    exact funext fun n => e n.1 n.2
  -- `Y'` is determined outside `I`
  have hout : outsidePartition I ≤ Setoid.ker Y' := by
    intro ω ω' e
    refine hLS.2 (show (SamplePartition.move g.1 (outsidePartition I)) (g.1 ω) (g.1 ω') from ?_)
    show (fun n : {n // n ∉ I} => (g.1.symm (g.1 ω)) n.1) = fun n : {n // n ∉ I} => (g.1.symm (g.1 ω')) n.1
    simp only [Equiv.symm_apply_apply]
    exact e
  obtain ⟨J, hJ⟩ := ML hLS.1 g⁻¹
  have hY' := dependsOn_sdiff hout hJ
  have hd : Disjoint I (J \ I) := Finset.disjoint_sdiff
  -- axiom `add` on the disjoint blocks
  have hadd := W.add I (J \ I) (PartitionPath.F (Setoid.ker Y)) (PartitionPath.F (Setoid.ker Y'))
    (F_filtrationOn (coord_le_ker_of_dependsOn hY)) (F_filtrationOn (coord_le_ker_of_dependsOn hY')) hd
  rw [F_add, ← ker_pair] at hadd
  have hpair : entropyFiltration W (pairVariables Y Y') = entropyFiltration W Y ⊞₂ entropyFiltration W Y' := hadd
  -- move back by `g`
  have hlocP : Loc (pairVariables Y Y') := ⟨_, dependsOn_pair hY hY'⟩
  have key := congrArg (g • ·) hpair
  rw [ent_move MV g hlocP, SB, ent_move MV g ⟨I, hY⟩, ent_move MV g ⟨_, hY'⟩] at key
  have e1 : moveVar g Y = Z := moveVar_inv g Z
  have e2 : moveVar g Y' = Z' := moveVar_inv g Z'
  have e3 : moveVar g (pairVariables Y Y') = pairVariables Z Z' := by
    show (fun ω => (Y (g.1.symm ω), Y' (g.1.symm ω))) = fun ω => (Z ω, Z' ω)
    rw [← e1, ← e2]
    rfl
  rw [e1, e2, e3] at key
  exact key

/-! ## Leaves discharged by the release (measurement only) -/
theorem indepRenaming_imp : IndepRenaming := fun h => h.rangeIdentity
theorem moveLoc_imp : MoveLoc := fun h g => h.locInProof g
theorem moveF_imp : MoveF := by
  intro p _ W g x h
  exact W.moveIdentity g h

end OwnAbc.S07G1.Pair

section Audit
open OwnAbc.S07G1.Pair
#g1_direct entropyIndep_of
#g1_proof entropyIndep_of
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; indepRenaming_imp moveLoc_imp moveF_imp
  OwnAbc.S07R5Pyth.Pyth.smulBox_imp
end Audit
