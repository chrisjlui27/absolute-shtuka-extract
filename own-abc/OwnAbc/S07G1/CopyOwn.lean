import OwnAbc.S07G1.RootOwn

/-!
# Gaussian groundwork G10: disjoint renamed copies of a block (ours)

Leaf `AvgCopies` of the averaging lemma (release `actEqS` + `integralEqSum`): a subspace generated off a block `I`
is fixed by a sequence of renamings `σ i` that move `I` onto pairwise disjoint blocks `J i`.

* `rowτ`/`ep4`/`ep7`: the swap of `I` with its shift by `L` written in the release's row-permutation normal form
  `equivPerm_7 τ` (so it satisfies `EquivPermCondition`);
* `exDisj`: one disjoint copy (release `existsDisjoint`), by shifting past every index in sight;
* `disjCopies`/`copies`: infinitely many pairwise disjoint copies (release `disjointGt`/`integralEqSum`);
* `fixGen`: generated subspaces off `I` are fixed by renamings off a finite set (release `actEqS`), from `MoveDisj`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace OwnAbc.S07G1.CopyOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction FiniteMassSubmoduleSystem
open OwnAbc.S07G1.PathOwn OwnAbc.S07G1.PPathOwn OwnAbc.S07G1.AvgOwn OwnAbc.S07G1.Orth
set_option linter.unusedSectionVars false

/-- an index from its row and column -/
def mk (c m : ℕ) : MixedAlphabetIndex := ((c, m) : ℕ × ℕ)

theorem pe {c : ℕ} {n : MixedAlphabetIndex} (h : c1 n = c) : mk c (c2 n) = n := by
  rw [← h]; rfl

section Row
variable {I : Finset MixedAlphabetIndex} {L : ℕ} (hL : Disjoint I (I.image (sh L)))
include hL

/-- The swap of `I` with its shift, row by row. -/
def rowτ (c : ℕ) : Equiv.Perm ℕ :=
  Function.Involutive.toPerm (fun m => c2 (swp I L (mk c m))) fun m => by
    show c2 (swp I L (mk c (c2 (swp I L (mk c m))))) = m
    rw [pe (c := c) (n := swp I L (mk c m)) (swp_c1 hL (mk c m)), swp_swp hL]; rfl

theorem ep4 (n : MixedAlphabetIndex) : equivPerm_4 (rowτ hL) n = swp I L n :=
  pe (c := c1 n) (n := swp I L n) (swp_c1 hL n)

theorem ep7 : equivPerm_7 (rowτ hL) = gs hL := by
  refine Equiv.ext fun ω => funext fun n => Fin.ext ?_
  show ((ω (mk (c1 n) (c2 (swp I L n))) : Fin _) : ℕ) = ω (swp I L n)
  exact congrArg (fun m => ((ω m : Fin _) : ℕ)) (pe (c := c1 n) (n := swp I L n) (swp_c1 hL n))

/-- The swap as an element of the renaming group. -/
def rg : mixedRenamingGroup := ⟨equivPerm_7 (rowτ hL), ⟨_, (ep7 hL) ▸ gs_ren hL⟩⟩

theorem rg_ep : EquivPermCondition (rg hL) I (I.image (sh L)) := by
  refine ⟨rowτ hL, rfl, fun n => by rw [ep4, ep4, swp_swp hL], ?_, fun n h1 h2 => ?_⟩
  · refine (Finset.image_congr fun n hn => ?_)
    rw [ep4]; exact ite_eq_left_iff.2 fun h => absurd hn h
  · rw [ep4]; exact (if_neg h1).trans (if_neg h2)

end Row

/-- **One disjoint copy of a block** (ours; release `existsDisjoint`). -/
theorem exDisj (I J : Finset MixedAlphabetIndex) :
    ∃ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), Disjoint I' (I ∪ J) ∧ EquivPermCondition g I I' := by
  let M := (I ∪ J).sup c2 + 1
  have big : ∀ n ∈ I ∪ J, c2 n < M := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := c2) hn)
  have hL : Disjoint I (I.image (sh M)) := shift_disj I (fun n hn => big n (Finset.mem_union_left _ hn)) le_rfl
  refine ⟨rg hL, I.image (sh M), Finset.disjoint_left.2 fun n hn hIJ => ?_, rg_ep hL⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  have e : c2 (sh M m) = c2 m + M := rfl
  have := big _ hIJ
  omega

/-- **Infinitely many pairwise disjoint copies** (ours; release `disjointGt`, same proof). -/
theorem disjCopies (I₁ A : Finset MixedAlphabetIndex) : ∃ (σ : ℕ → mixedRenamingGroup) (J : ℕ → Finset MixedAlphabetIndex),
    (∀ i, EquivPermCondition (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose σ J indepFunGt elimNeZero using exDisj I₁
  let used : ℕ → Finset MixedAlphabetIndex := fun n => Nat.rec A (fun _ B => B ∪ J B) n
  have step : ∀ n, used (n + 1) = used n ∪ J (used n) := fun _ => rfl
  have mono : Monotone used := monotone_nat_of_le_succ fun n => step n ▸ Finset.subset_union_left
  have lt : ∀ i i', i < i' → Disjoint (J (used i)) (J (used i')) := fun i i' h =>
    ((indepFunGt (used i')).mono_right (le_trans (le_trans Finset.subset_union_right (mono h))
      Finset.subset_union_right)).symm
  refine ⟨fun i => σ (used i), fun i => J (used i), fun i => elimNeZero _, fun i => ?_, fun i i' h => ?_⟩
  · exact (indepFunGt (used i)).mono_right (Finset.union_subset_union le_rfl (mono i.zero_le))
  · exact (lt_or_gt_of_ne h).elim (lt i i') fun h' => (lt i' i h').symm

/-- **Disjoint copies avoiding a given finite set** (ours; release `integralEqSum`). -/
theorem copies {I I₁ : Finset MixedAlphabetIndex} (h : Disjoint I I₁) (I₀ : Finset MixedAlphabetIndex) :
    ∃ σ J, DepConditionCondition I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, elimNeZero, indepFunGt, disjointSpan⟩ := disjCopies I₁ (I ∪ I₀)
  have d := fun i => Finset.disjoint_union_right.1 (indepFunGt i)
  have d' := fun i => Finset.disjoint_union_right.1 (d i).2
  exact ⟨σ, J, ⟨h, elimNeZero, fun i => Finset.disjoint_union_right.2 ⟨(d' i).1, (d i).1⟩, disjointSpan⟩,
    fun i => (d' i).2⟩

/-- **Generated subspaces off `I` are fixed by renamings off a finite set** (ours modulo leaf `MoveDisj`; release
`actEqS`, same induction). -/
theorem fixGen (MD : MoveDisj) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {ι : Type} [Fintype ι]
    {I : Finset MixedAlphabetIndex} {S : W.M.Sub ι} (hS : SubmoduleSystem.GeneratedBy (subInProof_66 W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : mixedRenamingGroup) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι S = S := by
  have two : ∀ {ι : Type} [Fintype ι] {A B : W.M.Sub ι},
      (∃ I', Disjoint I I' ∧ ∀ (g : mixedRenamingGroup) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι A = A) →
      (∃ I', Disjoint I I' ∧ ∀ (g : mixedRenamingGroup) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι B = B) →
      ∃ I', Disjoint I I' ∧ ∀ (g : mixedRenamingGroup) J, Renaming g.1 J → Disjoint I' J →
        (W.act.hom g).app ι A = A ∧ (W.act.hom g).app ι B = B := fun ⟨I₁, d₁, h₁⟩ ⟨I₂, d₂, h₂⟩ =>
    ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, fun g J hg hd =>
      ⟨h₁ g J hg (Finset.disjoint_union_left.1 hd).1, h₂ g J hg (Finset.disjoint_union_left.1 hd).2⟩⟩
  induction hS with
  | gen h =>
    obtain ⟨I', hd, x, a, -, hx, rfl⟩ := h
    exact ⟨I', hd, fun g J hg hJ => congrArg (L2Filtration.step · a) (MD hx g J hg hJ)⟩
  | bot => exact ⟨∅, Finset.disjoint_empty_right _, fun g _ _ _ => map_bot ((W.act.hom g).app _)⟩
  | inf _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [map_inf, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | sup _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [map_sup, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | map t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [(W.act.hom g).app_map, h.2 g J hg hd]⟩
  | comap t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [(W.act.hom g).app_comap, h.2 g J hg hd]⟩

/-- A row-permutation swap renames the union of the two blocks (ours; release `EquivPermCondition.renaming`). -/
theorem ep_ren {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (h : EquivPermCondition g I I') :
    Renaming g.1 (I ∪ I') := by
  obtain ⟨τ, e, inv, im, fix⟩ := h
  have sy : ∀ c m, (τ c).symm m = τ c m := fun c m => by
    rw [Equiv.symm_apply_eq]
    exact (show τ c (τ c m) = m from congrArg c2 (inv (mk c m))).symm
  have val : ∀ ω n, ((g.1 ω n : Fin _) : ℕ) = ω (equivPerm_4 τ n) := fun ω n => by
    rw [e]
    show ((ω (mk (c1 n) ((τ (c1 n)).symm (c2 n))) : Fin _) : ℕ) = ω (mk (c1 n) (τ (c1 n) (c2 n)))
    rw [sy]
  refine ⟨fun ω => out_iff.2 fun n hn => ?_, fun ω ω' hh => coord_iff.2 fun n hn => ?_⟩
  · rw [val, fix n (fun h => hn (Finset.mem_union_left _ h)) (fun h => hn (Finset.mem_union_right _ h))]
  · rw [val, val]
    refine coord_iff.1 hh _ ?_
    rcases Finset.mem_union.1 hn with h1 | h2
    · exact Finset.mem_union_right _ (im ▸ Finset.mem_image_of_mem _ h1)
    · rw [← im] at h2
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h2
      rw [inv]
      exact Finset.mem_union_left _ hk

/-! ## Renamings off a block fix every filtration on the block (release `IsFiltrationOn.moveEqX`, `moveIdentity_13`) -/

section Move
open OwnAbc.S07G1.FiltOwn
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

/-- The inverse of a renaming of `K` is a renaming of `K`. -/
theorem ren_symm {g : Equiv.Perm (SampleSpace N)} {K : Finset N} (hg : Renaming g K) : Renaming g.symm K := by
  have off : ∀ ω n, n ∉ K → g ω n = ω n := fun ω n hn => out_get (hg.1 ω) hn
  have off' : ∀ ω n, n ∉ K → g.symm ω n = ω n := fun ω n hn => by
    have := off (g.symm ω) n hn
    rw [g.apply_symm_apply] at this
    exact this.symm
  refine ⟨fun ω => out_apply fun n hn => off' ω n hn, fun ω ω' h => ?_⟩
  let c : SampleSpace N := fun n => if n ∈ K then g.symm ω n else g.symm ω' n
  have hc : coordinatePartition K c (g.symm ω) := coord_apply fun n hn => if_pos hn
  have e : g c = ω' := by
    funext n
    by_cases hn : n ∈ K
    · have h1 := hg.2 _ _ hc
      rw [g.apply_symm_apply] at h1
      have := (coordinatePartition K).iseqv.trans h1 h
      exact congrFun (show (fun n : K => g c n) = fun n : K => ω' n from this) ⟨n, hn⟩
    · rw [off c n hn]
      show (if n ∈ K then g.symm ω n else g.symm ω' n) = ω' n
      rw [if_neg hn, off' ω' n hn]
  rw [← e, g.symm_apply_apply]
  exact (coordinatePartition K).iseqv.symm hc

theorem near {h : Equiv.Perm (SampleSpace N)} {K I : Finset N} (hh : Renaming h K) (hd : Disjoint K I) (ω : SampleSpace N) :
    coordinatePartition I (h ω) ω :=
  coord_apply fun n hn => out_get (hh.1 ω) (Finset.disjoint_right.1 hd hn)

theorem out_pres {h : Equiv.Perm (SampleSpace N)} {K I : Finset N} (hh : Renaming h K) (hd : Disjoint K I)
    {ω ω' : SampleSpace N} (hω : outsidePartition I ω ω') : outsidePartition I (h ω) (h ω') := by
  have hK : coordinatePartition K ω ω' := coord_apply fun n hn => out_get hω (Finset.disjoint_left.1 hd hn)
  have hK' := hh.2 _ _ hK
  refine out_apply fun n hn => ?_
  by_cases hk : n ∈ K
  · exact congrFun (show (fun n : K => h ω n) = fun n : K => h ω' n from hK') ⟨n, hk⟩
  · rw [out_get (hh.1 ω) hk, out_get (hh.1 ω') hk]; exact out_get hω hn

/-- **A renaming off the block fixes a filtration on the block** (ours; release `IsFiltrationOn.moveEqX`). -/
theorem mv_fix {x : PartitionPath N} {I K : Finset N} (hx : x.IsFiltrationOn I) {g : Equiv.Perm (SampleSpace N)}
    (hg : Renaming g K) (hd : Disjoint K I) : x.move g = x := by
  funext t
  have inv : ∀ Y : SamplePartition N, (∀ ω ω', Y ω ω' → Y (g.symm ω) (g.symm ω')) →
      (∀ ω ω', Y ω ω' → Y (g ω) (g ω')) → SamplePartition.move g Y = Y := fun Y h1 h2 =>
    Setoid.ext fun ω ω' => ⟨fun h => by
      have := h2 _ _ h
      rwa [g.apply_symm_apply, g.apply_symm_apply] at this, h1 ω ω'⟩
  have big : ∀ Y : SamplePartition N, coordinatePartition I ≤ Y → ∀ h : Equiv.Perm (SampleSpace N), Renaming h K →
      ∀ ω ω', Y ω ω' → Y (h ω) (h ω') := fun Y hY h hh ω ω' hω =>
    Y.iseqv.trans (Y.iseqv.trans (hY (near hh hd ω)) hω) (Y.iseqv.symm (hY (near hh hd ω')))
  show SamplePartition.move g (x t) = x t
  by_cases ht : 0 < t
  · exact inv _ (big _ (hx.pos t ht) _ (ren_symm hg)) (big _ (hx.pos t ht) _ hg)
  · have hneg := hx.neg t (not_lt.1 ht)
    have both : ∀ h : Equiv.Perm (SampleSpace N), Renaming h K → ∀ ω ω', x t ω ω' → x t (h ω) (h ω') :=
      fun h hh ω ω' hω => by
        rw [hneg] at hω ⊢
        obtain ⟨h1, h2⟩ := hω
        exact ⟨big _ le_sup_right h hh _ _ h1, out_pres hh hd h2⟩
    exact inv _ (both _ (ren_symm hg)) (both _ hg)

end Move

/-- **(MoveDisj)** `F x` on `I` is fixed by renamings off `I` (ours; release `moveIdentity_13`). -/
theorem moveDisj_own : MoveDisj := fun {p} _ {W} {I} {x} h g _ hg hd => by
  rw [W.arithmeticActionLeftMulMatrix, W.moveIdentity g ⟨I, h⟩, mv_fix h hg hd.symm]


/-- **(AvgCopies)** (ours modulo `MoveDisj`). -/
theorem avgCopies_of (MD : MoveDisj) : AvgCopies := by
  intro p _ W ι _ I S hS
  obtain ⟨I', hd, fix⟩ := fixGen MD hS
  obtain ⟨σ, J, hσ, hJ⟩ := copies (Finset.disjoint_empty_left I) I'
  exact ⟨σ, J, hσ, fun i => fix (σ i) _ (ep_ren (hσ.elimNeZero i)) (Finset.disjoint_union_right.2 ⟨hd.symm, (hJ i).symm⟩)⟩

theorem avgCopies_own : AvgCopies := avgCopies_of moveDisj_own

end OwnAbc.S07G1.CopyOwn

section Audit
open OwnAbc.S07G1.CopyOwn
#g1_direct mv_fix ren_symm moveDisj_own ep_ren avgCopies_of fixGen copies disjCopies exDisj rg_ep ep7 ep4
#g1_proof avgCopies_of moveDisj_own
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; avgCopies_own moveDisj_own OwnAbc.S07G1.AvgOwn.avgCopies_imp OwnAbc.S07G1.Orth.moveDisj_imp
end Audit
