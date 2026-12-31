import OwnAbc.S07G1.ProbOwn

/-!
# Gaussian groundwork G7g: partition-path leaves from scratch

* `out_sup_coord`: the outside and coordinate partitions of a block generate everything.
* `liftZero_own`: lifting the negative coordinate step by one gives the zero path.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace OwnAbc.S07G1.PathOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry MeasureTheory
open OwnAbc.S07G1.CylOwn OwnAbc.S07G1.SmallOwn OwnAbc.S07G1.HomogOwn OwnAbc.S07G1.LeafOwn

open Classical in
theorem out_sup_coord (I : Finset MixedAlphabetIndex) :
    outsidePartition I ⊔ coordinatePartition I = (⊤ : SamplePartition MixedAlphabetIndex) := by
  refine le_antisymm le_top fun u v _ => ?_
  let w : MixedSampleSpace := fun n => if n ∈ I then u n else v n
  have h1 : coordinatePartition I u w := funext fun n => by
    show u n = if (n : MixedAlphabetIndex) ∈ I then u n else v n
    rw [if_pos n.2]
  have h2 : outsidePartition I w v := funext fun n => by
    show (if (n : MixedAlphabetIndex) ∈ I then u n else v n) = v n
    rw [if_neg n.2]
  exact (outsidePartition I ⊔ coordinatePartition I).iseqv.trans
    ((le_sup_right : coordinatePartition I ≤ _) h1) ((le_sup_left : outsidePartition I ≤ _) h2)

/-- **Lifting the negative step by one gives zero** (ours; release `submoduleConditionEqAevalIff`). -/
theorem liftZero_own : OwnAbc.S07G1.Weight.LiftZero := by
  intro I
  funext t
  show (if t ≤ 0 then (PartitionPath.negativeStep ⊤ I (t - 1) ⊔ coordinatePartition I) ⊓ outsidePartition I
      else PartitionPath.negativeStep ⊤ I (t - 1) ⊔ coordinatePartition I) =
    (if t ≤ 0 then ⊥ else if t ≤ 1 then ⊤ else ⊤)
  have e : PartitionPath.negativeStep ⊤ I =
      fun t : ℝ => if t ≤ -1 then ⊥ else if t ≤ 0 then ⊤ ⊓ outsidePartition I else ⊤ := rfl
  rw [e]
  dsimp only
  by_cases h0 : t ≤ 0
  · rw [if_pos h0, if_pos h0, if_pos (by linarith), coord_inf_out]
  · rw [if_neg h0, if_neg h0, if_neg (by linarith)]
    by_cases h1 : t ≤ 1
    · rw [if_pos (by linarith), if_pos h1, top_inf_eq, out_sup_coord]
    · rw [if_neg (by linarith), if_neg h1, top_sup_eq]

/-! ## A fresh copy of a variable, and independence after renaming -/

/-- Shift the column index of a coordinate. -/
def sh (L : ℕ) (n : MixedAlphabetIndex) : MixedAlphabetIndex := show ℕ × ℕ from ((show ℕ × ℕ from n).1, (show ℕ × ℕ from n).2 + L)
def unsh (L : ℕ) (n : MixedAlphabetIndex) : MixedAlphabetIndex := show ℕ × ℕ from ((show ℕ × ℕ from n).1, (show ℕ × ℕ from n).2 - L)

theorem unsh_sh (L : ℕ) (n : MixedAlphabetIndex) : unsh L (sh L n) = n := by
  show (((show ℕ × ℕ from n).1, (show ℕ × ℕ from n).2 + L - L) : ℕ × ℕ) = n
  rw [Nat.add_sub_cancel]
  rfl

theorem sh_unsh {L : ℕ} {J' : Finset MixedAlphabetIndex} {m : MixedAlphabetIndex} (h : m ∈ J'.image (sh L)) :
    sh L (unsh L m) = m := by
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 h
  rw [unsh_sh]

theorem unsh_mem {L : ℕ} {J' : Finset MixedAlphabetIndex} {m : MixedAlphabetIndex} (h : m ∈ J'.image (sh L)) :
    unsh L m ∈ J' := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 h
  rwa [unsh_sh]

/-- The cubes of a block and of its shift are the same. -/
def shEquiv (L : ℕ) (J' : Finset MixedAlphabetIndex) : Cube (J'.image (sh L)) ≃ Cube J' where
  toFun b n := b ⟨sh L n, Finset.mem_image_of_mem _ n.2⟩
  invFun a m := a ⟨unsh L m, unsh_mem m.2⟩
  left_inv b := funext fun m => Fin.ext (congrArg (fun y : J'.image (sh L) => ((b y : Fin _) : ℕ))
    (Subtype.ext (sh_unsh m.2)))
  right_inv a := funext fun n => Fin.ext (congrArg (fun y : J' => ((a y : Fin _) : ℕ)) (Subtype.ext (unsh_sh L n)))

/-- **A fresh copy of a local variable away from any block** (ours; release `existsDisjointDependsOn`). -/
theorem freshCopy {Θ : Type} {Z : MixedSampleSpace → Θ} {J' : Finset MixedAlphabetIndex}
    (h : DependsOn Z (J' : Set MixedAlphabetIndex)) (I : Finset MixedAlphabetIndex) :
    ∃ (k : MixedSampleSpace → Θ) (J : Finset MixedAlphabetIndex), Disjoint I J ∧
      DependsOn k (J : Set MixedAlphabetIndex) ∧ ∀ d, eventProbability (fun ω => k ω = d) = eventProbability (fun ω => Z ω = d) := by
  classical
  let L := I.sup (fun n => (show ℕ × ℕ from n).2) + 1
  let J := J'.image (sh L)
  let ψ : MixedSampleSpace → Cube J' := fun ω n => ω (sh L n)
  have hψ : ∀ ω, ψ ω = shEquiv L J' (res J ω) := fun ω => rfl
  let z : Cube J' → Θ := fun a => Z (extendByZero J' a)
  refine ⟨fun ω => z (ψ ω), J, ?_, fun x y hxy => ?_, fun d => ?_⟩
  · refine Finset.disjoint_right.2 fun m hm hI => ?_
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hm
    have : (show ℕ × ℕ from sh L n).2 ≤ I.sup (fun n => (show ℕ × ℕ from n).2) := Finset.le_sup (f := fun n => (show ℕ × ℕ from n).2) hI
    have e : (show ℕ × ℕ from sh L n).2 = (show ℕ × ℕ from n).2 + L := rfl
    omega
  · show z (ψ x) = z (ψ y)
    exact congrArg z (funext fun n => hxy _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ n.2)))
  · have setk : {ω | z (ψ ω) = d} = {ω | res J ω ∈ (Finset.univ.filter fun a => z a = d).map (shEquiv L J').symm.toEmbedding} :=
      Set.ext fun ω => by
        show z (ψ ω) = d ↔ res J ω ∈ (Finset.univ.filter fun a => z a = d).map (shEquiv L J').symm.toEmbedding
        rw [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter, hψ]
        exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
    have setZ : {ω | Z ω = d} = {ω | res J' ω ∈ Finset.univ.filter fun a => z a = d} :=
      Set.ext fun ω => by
        show Z ω = d ↔ res J' ω ∈ Finset.univ.filter fun a => z a = d
        rw [Finset.mem_filter, ← factor h ω]
        exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
    show productUniformMeasure.real {ω | z (ψ ω) = d} = productUniformMeasure.real {ω | Z ω = d}
    rw [setk, setZ, cyl, cyl, Finset.card_map, Fintype.card_congr (shEquiv L J')]

/-- **Independent variables are a block and its complement up to renaming** (ours; release `Indep.rangeIdentity`). -/
theorem indepRenaming_own : OwnAbc.S07G1.Pair.IndepRenaming := by
  intro Γ Δ Z Z' h
  obtain ⟨⟨I, hI⟩, ⟨J', hJ'⟩, hind⟩ := h
  obtain ⟨k, J, hd, hk, law⟩ := freshCopy hJ' I
  let K := I ∪ J' ∪ J
  have s1 : (I : Set MixedAlphabetIndex) ⊆ (K : Set MixedAlphabetIndex) := fun n hn =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.1 hn)))
  have s2 : (J' : Set MixedAlphabetIndex) ⊆ (K : Set MixedAlphabetIndex) := fun n hn =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_coe.1 hn)))
  have s3 : (J : Set MixedAlphabetIndex) ⊆ (K : Set MixedAlphabetIndex) := fun n hn =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hn))
  have dW : DependsOn (pairVariables Z k) (K : Set MixedAlphabetIndex) := fun x y hxy =>
    Prod.ext (hI.mono s1 hxy) (hk.mono s3 hxy)
  have dV : DependsOn (pairVariables Z Z') (K : Set MixedAlphabetIndex) := fun x y hxy =>
    Prod.ext (hI.mono s1 hxy) (hJ'.mono s2 hxy)
  have ik := OwnAbc.S07G1.LeafOwn.disjIndep_own hI hk hd
  obtain ⟨σ, hσ⟩ := transport dW dV fun cd => by
    have e1 : ∀ (X : MixedSampleSpace → Δ), eventProbability (fun ω => pairVariables Z X ω = cd) =
        eventProbability (fun ω => Z ω = cd.1 ∧ X ω = cd.2) := fun X => by
      show productUniformMeasure.real {ω | (Z ω, X ω) = cd} = productUniformMeasure.real {ω | Z ω = cd.1 ∧ X ω = cd.2}
      simp only [Prod.ext_iff]
    rw [e1, e1, ik.2.2, hind, law]
  have inv : ∀ ω, upd K σ (upd K σ.symm ω) = ω := fun ω => upd_inv K σ.symm ω
  have hZ : ∀ ω, Z (upd K σ ω) = Z ω := fun ω => congrArg Prod.fst (hσ ω)
  have hZ' : ∀ ω, Z' (upd K σ ω) = k ω := fun ω => congrArg Prod.snd (hσ ω)
  refine ⟨⟨ren K σ, I⟩, fun u v huv => ?_, ⟨⟨J', hJ'⟩, fun u v huv => ?_⟩⟩
  · have hu : Z u = Z (upd K σ.symm u) := by rw [← hZ (upd K σ.symm u), inv]
    have hv : Z v = Z (upd K σ.symm v) := by rw [← hZ (upd K σ.symm v), inv]
    show Z u = Z v
    rw [hu, hv]
    exact hI fun n hn => congrFun (huv : (fun n : I => upd K σ.symm u n) = fun n : I => upd K σ.symm v n)
      ⟨n, Finset.mem_coe.1 hn⟩
  · have hu : Z' u = k (upd K σ.symm u) := by rw [← hZ' (upd K σ.symm u), inv]
    have hv : Z' v = k (upd K σ.symm v) := by rw [← hZ' (upd K σ.symm v), inv]
    show Z' u = Z' v
    rw [hu, hv]
    exact hk fun n hn => congrFun (huv : (fun n : {n // n ∉ I} => upd K σ.symm u n) = fun n : {n // n ∉ I} => upd K σ.symm v n)
      ⟨n, fun hnI => Finset.disjoint_left.1 hd hnI (Finset.mem_coe.1 hn)⟩

end OwnAbc.S07G1.PathOwn

section Audit
open OwnAbc.S07G1.PathOwn
#g1_direct liftZero_own freshCopy indepRenaming_own
#g1_proof liftZero_own freshCopy indepRenaming_own
end Audit
