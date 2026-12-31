import OwnAbc.S07G1.HomogOwn

/-!
# Gaussian groundwork G7d: small leaves from scratch

* `disjLocSet_own`, `moveLocSet_own`: complement conditions (a renaming of a block is injective on the block's cube).
* `digitExt_own`: a residue mod `p^j` is determined by its `j` base-`p` digits.
* `onCoord_own`, `onNeg_own`: the two step paths are filtrations on their block.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace OwnAbc.S07G1.SmallOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry MeasureTheory
open OwnAbc.S07G1.CylOwn OwnAbc.S07G1.LeafOwn OwnAbc.S07G1.HomogOwn

/-- **Variables off a block are fixed by its complement condition** (ours; release `elimConditionDisjointRight`). -/
theorem disjLocSet_own : OwnAbc.S07G1.SplitOwn.DisjLocSet := by
  intro Γ I J hd Z h
  refine ⟨⟨J, h⟩, fun u v huv => h fun n hn => ?_⟩
  exact congrFun (huv : (fun n : {n // n ∉ I} => u n) = fun n : {n // n ∉ I} => v n)
    ⟨n, fun hI => Finset.disjoint_left.1 hd hI (Finset.mem_coe.1 hn)⟩

open Classical in
/-- A renaming of `K` is injective on the cube of `K`. -/
theorem ren_inj {g : Equiv.Perm MixedSampleSpace} {K : Finset MixedAlphabetIndex} (hg : Renaming g K)
    {x y : MixedSampleSpace} (h : res K (g x) = res K (g y)) : res K x = res K y := by
  let c : MixedSampleSpace := fun n => if n ∈ K then x n else y n
  have hc : res K c = res K x := funext fun n => by
    show (if (n : MixedAlphabetIndex) ∈ K then x n else y n) = x n
    rw [if_pos n.2]
  have off : ∀ ω n, n ∉ K → g ω n = ω n := fun ω n hn =>
    congrFun (hg.1 ω : (fun n : {n // n ∉ K} => g ω n) = fun n : {n // n ∉ K} => ω n) ⟨n, hn⟩
  have e : g c = g y := funext fun n => by
    by_cases hn : n ∈ K
    · have := hg.2 c x hc
      exact (congrFun (this.trans h) ⟨n, hn⟩ : _)
    · rw [off c n hn, off y n hn]
      show (if n ∈ K then x n else y n) = y n
      rw [if_neg hn]
  rw [← hc, g.injective e]

/-- **Renaming transports the complement condition** (ours; release `moveLoc_3`). -/
theorem moveLocSet_own : OwnAbc.S07G1.SplitOwn.MoveLocSet := by
  intro Γ B Z h g
  obtain ⟨K, hK⟩ := (g.2 : IsRenaming g.1)
  obtain ⟨I, hI⟩ := h.1
  refine ⟨⟨I ∪ K, fun a b hab => hI fun n hn => ?_⟩, fun u v huv => h.2 huv⟩
  have off : ∀ ω n, n ∉ K → g.1 ω n = ω n := fun ω n hn =>
    congrFun (hK.1 ω : (fun n : {n // n ∉ K} => g.1 ω n) = fun n : {n // n ∉ K} => ω n) ⟨n, hn⟩
  have onI : ∀ m ∈ (I ∪ K : Finset MixedAlphabetIndex), a m = b m := fun m hm => hab m (Finset.mem_coe.2 hm)
  by_cases hnK : n ∈ K
  · have hres : res K (g.1 (g.1.symm a)) = res K (g.1 (g.1.symm b)) := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact funext fun m => onI m (Finset.mem_union_right _ m.2)
    exact congrFun (ren_inj hK hres) ⟨n, hnK⟩
  · have e1 := off (g.1.symm a) n hnK
    have e2 := off (g.1.symm b) n hnK
    rw [Equiv.apply_symm_apply] at e1 e2
    show g.1.symm a n = g.1.symm b n
    rw [← e1, ← e2]
    exact onI n (Finset.mem_union_left _ (Finset.mem_coe.1 hn))

/-- Two numbers below `p^j` with the same `j` base-`p` digits are equal. -/
theorem nat_digits_ext {p : ℕ} (hp : 0 < p) : ∀ (j a b : ℕ), a < p ^ j → b < p ^ j →
    (∀ i < j, a / p ^ i % p = b / p ^ i % p) → a = b
  | 0, a, b, ha, hb, _ => by rw [pow_zero] at ha hb; omega
  | j + 1, a, b, ha, hb, h => by
    have h0 : a % p = b % p := by simpa using h 0 (Nat.succ_pos j)
    have hq : a / p = b / p := nat_digits_ext hp j (a / p) (b / p)
      (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact ha))
      (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hb))
      fun i hi => by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
        exact h (i + 1) (Nat.succ_lt_succ hi)
    rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, hq, h0]

/-- **A residue mod `p^j` is determined by its digits** (ours; release `xEqY_10`). -/
theorem digitExt_own : OwnAbc.S07G1.SplitOwn.DigitExt := by
  intro p hp j x y h
  have pp : 0 < p := hp.out.pos
  have : NeZero (p ^ j) := ⟨(pow_pos pp j).ne'⟩
  refine ZMod.val_injective _ (nat_digits_ext pp j _ _ (ZMod.val_lt x) (ZMod.val_lt y) fun i hi => ?_)
  have := h i hi
  exact (ZMod.natCast_eq_natCast_iff' _ _ p).1 this

/-! ## Step paths -/

section Step
variable {α : Type} [Preorder α]

theorem step_mono {a b : ℝ} (hab : a < b) {A B C : α} (h1 : A ≤ B) (h2 : B ≤ C) :
    Monotone (fun t : ℝ => if t ≤ a then A else if t ≤ b then B else C) := by
  intro s t hst
  dsimp only
  split_ifs <;> first | exact le_rfl | exact h1 | exact h2 | exact h1.trans h2 | (exfalso; linarith)

theorem step_finite (a b : ℝ) (A B C : α) :
    (Set.range (fun t : ℝ => if t ≤ a then A else if t ≤ b then B else C)).Finite := by
  refine (Set.toFinite ({A, B, C} : Set α)).subset ?_
  rintro _ ⟨t, rfl⟩
  dsimp only
  split_ifs
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)

theorem step_left {a b : ℝ} (hab : a < b) (A B C : α) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t,
    (fun t : ℝ => if t ≤ a then A else if t ≤ b then B else C) s =
      (fun t : ℝ => if t ≤ a then A else if t ≤ b then B else C) t := by
  by_cases ha : t ≤ a
  · refine ⟨1, one_pos, fun s hs => ?_⟩
    dsimp only
    rw [if_pos (hs.2.trans ha), if_pos ha]
  by_cases hb : t ≤ b
  · refine ⟨t - a, by linarith, fun s hs => ?_⟩
    have h1 : ¬ s ≤ a := fun h => by linarith [hs.1]
    dsimp only
    rw [if_neg h1, if_pos (hs.2.trans hb), if_neg ha, if_pos hb]
  · refine ⟨t - b, by linarith, fun s hs => ?_⟩
    have h1 : ¬ s ≤ a := fun h => by linarith [hs.1, hab]
    have h2 : ¬ s ≤ b := fun h => by linarith [hs.1]
    dsimp only
    rw [if_neg h1, if_neg h2, if_neg ha, if_neg hb]

end Step

theorem coord_inf_out (I : Finset MixedAlphabetIndex) :
    (⊥ ⊔ coordinatePartition I) ⊓ outsidePartition I = (⊥ : SamplePartition MixedAlphabetIndex) := by
  rw [bot_sup_eq]
  refine le_antisymm (fun u v huv => funext fun n => ?_) bot_le
  by_cases hn : n ∈ I
  · exact congrFun (huv.1 : (fun n : I => u n) = fun n : I => v n) ⟨n, hn⟩
  · exact congrFun (huv.2 : (fun n : {n // n ∉ I} => u n) = fun n : {n // n ∉ I} => v n) ⟨n, hn⟩

/-- **The coordinate path of `I` lives on `I`** (ours; release `zeroLeOneMove`). -/
theorem onCoord_own : OwnAbc.S07G1.SplitOwn.OnCoord := by
  intro I
  have e : PartitionPath.F (coordinatePartition I) =
      fun t : ℝ => if t ≤ 0 then ⊥ else if t ≤ 1 then coordinatePartition I else ⊤ := rfl
  refine ⟨?_, ?_, ?_, ⟨0, ?_⟩, ⟨2, ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · rw [e]; exact step_mono one_pos bot_le le_top
  · rw [e]; exact step_finite _ _ _ _ _
  · rw [e]; exact step_left one_pos _ _ _
  · rw [e]; dsimp only; rw [if_pos le_rfl]
  · rw [e]; dsimp only; rw [if_neg (by norm_num), if_neg (by norm_num)]
  · show coordinatePartition I ≤ PartitionPath.F (coordinatePartition I) t
    rw [e]; dsimp only; rw [if_neg (not_le.2 ht)]
    split_ifs
    · exact le_rfl
    · exact le_top
  · show PartitionPath.F (coordinatePartition I) t =
      (PartitionPath.F (coordinatePartition I) t ⊔ coordinatePartition I) ⊓ outsidePartition I
    rw [e]; dsimp only; rw [if_pos ht, coord_inf_out]

/-- **The negative coordinate path of `I` lives on `I`** (ours; release `submoduleCondition_2`). -/
theorem onNeg_own : OwnAbc.S07G1.SplitOwn.OnNeg := by
  intro I
  have e : PartitionPath.negativeStep ⊤ I =
      fun t : ℝ => if t ≤ -1 then ⊥ else if t ≤ 0 then ⊤ ⊓ outsidePartition I else ⊤ := rfl
  refine ⟨?_, ?_, ?_, ⟨-1, ?_⟩, ⟨1, ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · rw [e]; exact step_mono (by norm_num) bot_le le_top
  · rw [e]; exact step_finite _ _ _ _ _
  · rw [e]; exact step_left (by norm_num) _ _ _
  · rw [e]; dsimp only; rw [if_pos le_rfl]
  · rw [e]; dsimp only; rw [if_neg (by norm_num), if_neg (by norm_num)]
  · show coordinatePartition I ≤ PartitionPath.negativeStep ⊤ I t
    exact (le_top : _ ≤ ⊤).trans (by rw [e]; dsimp only; rw [if_neg (by linarith), if_neg (not_le.2 ht)])
  · show PartitionPath.negativeStep ⊤ I t =
      (PartitionPath.negativeStep ⊤ I t ⊔ coordinatePartition I) ⊓ outsidePartition I
    rw [e]; dsimp only
    split_ifs with h1
    · rw [coord_inf_out]
    · rw [top_inf_eq, inf_comm, inf_sup_self]

end OwnAbc.S07G1.SmallOwn

section Audit
open OwnAbc.S07G1.SmallOwn
#g1_direct disjLocSet_own moveLocSet_own digitExt_own onCoord_own onNeg_own
#g1_proof disjLocSet_own moveLocSet_own digitExt_own onCoord_own onNeg_own
end Audit
