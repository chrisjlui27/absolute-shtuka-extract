import OwnAbc.S07G1.FlatOwn
import OwnAbc.S07G1.FiltOwn

/-!
# Gaussian groundwork G7k: partition-path calculus from scratch

`AddOn`: the sum of two filtrations on disjoint blocks is a filtration on the union. The one non-formal step is
the negative part: on the product `X_I × X_I' × X_rest`, a relation that only moves the `I`-block (resp. the
`I'`-block) generates, together with the other, exactly "related on each block, equal on the rest"; the witness
is the splice `ω''` that agrees with `ω'` on `I` and with `ω` elsewhere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace OwnAbc.S07G1.PPathOwn
open ArithmeticProofFramework ArithmeticProofFramework.PartitionPath OwnAbc.S07G1.FiltOwn

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

theorem addOn_own : OwnAbc.S07G1.Gauss.AddOn := fun h h' hd => addOn_gen h h' hd


/-! ## Spreading a filtration over disjoint blocks: swap a block with a shifted copy -/

section Spread
open OwnAbc.S07G1.PathOwn OwnAbc.S07G1.CylOwn ArithmeticProofFramework.ResidueGeometry

/-- first index (determines the alphabet size) -/
def c1 (n : MixedAlphabetIndex) : ℕ := (show ℕ × ℕ from n).1
def c2 (n : MixedAlphabetIndex) : ℕ := (show ℕ × ℕ from n).2

/-- A permutation of indices that keeps the alphabet acts on samples. -/
def cperm (τ : Equiv.Perm MixedAlphabetIndex) (hτ : ∀ n, c1 (τ n) = c1 n) (hτ' : ∀ n, c1 (τ.symm n) = c1 n) :
    Equiv.Perm MixedSampleSpace where
  toFun ω n := ⟨(ω (τ n)).1, lt_of_lt_of_eq (ω (τ n)).2 (congrArg (· + 2) (hτ n))⟩
  invFun ω n := ⟨(ω (τ.symm n)).1, lt_of_lt_of_eq (ω (τ.symm n)).2 (congrArg (· + 2) (hτ' n))⟩
  left_inv ω := funext fun n => Fin.ext (congrArg (fun m => ((ω m : Fin _) : ℕ)) (τ.apply_symm_apply n))
  right_inv ω := funext fun n => Fin.ext (congrArg (fun m => ((ω m : Fin _) : ℕ)) (τ.symm_apply_apply n))

theorem coord_iff {I : Finset MixedAlphabetIndex} {ω ω' : MixedSampleSpace} :
    coordinatePartition I ω ω' ↔ ∀ n ∈ I, ((ω n : Fin _) : ℕ) = ω' n := by
  refine ⟨fun h n hn => congrArg Fin.val (congrFun (show (fun n : I => ω n) = fun n : I => ω' n from h) ⟨n, hn⟩),
    fun h => coord_apply fun n hn => Fin.ext (h n hn)⟩

theorem out_iff {I : Finset MixedAlphabetIndex} {ω ω' : MixedSampleSpace} :
    outsidePartition I ω ω' ↔ ∀ n ∉ I, ((ω n : Fin _) : ℕ) = ω' n :=
  ⟨fun h n hn => congrArg Fin.val (out_get h hn), fun h => out_apply fun n hn => Fin.ext (h n hn)⟩

variable (I : Finset MixedAlphabetIndex) (L : ℕ)

/-- swap `I` with its shift by `L` -/
def swp (n : MixedAlphabetIndex) : MixedAlphabetIndex :=
  if n ∈ I then sh L n else if n ∈ I.image (sh L) then unsh L n else n

variable {I L}
variable (hL : Disjoint I (I.image (sh L)))
include hL

theorem swp_mem (n : MixedAlphabetIndex) : swp I L n ∈ I.image (sh L) ↔ n ∈ I := by
  unfold swp
  by_cases h1 : n ∈ I
  · rw [if_pos h1]; exact ⟨fun _ => h1, fun _ => Finset.mem_image_of_mem _ h1⟩
  · rw [if_neg h1]
    by_cases h2 : n ∈ I.image (sh L)
    · rw [if_pos h2]
      exact ⟨fun h => absurd h (Finset.disjoint_left.1 hL (unsh_mem h2)), fun h => absurd h h1⟩
    · rw [if_neg h2]; exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩

theorem swp_swp (n : MixedAlphabetIndex) : swp I L (swp I L n) = n := by
  by_cases h1 : n ∈ I
  · have e : swp I L n = sh L n := if_pos h1
    have m : sh L n ∈ I.image (sh L) := Finset.mem_image_of_mem _ h1
    rw [e]
    show (if sh L n ∈ I then _ else if sh L n ∈ I.image (sh L) then unsh L (sh L n) else _) = n
    rw [if_neg (Finset.disjoint_right.1 hL m), if_pos m, unsh_sh]
  · by_cases h2 : n ∈ I.image (sh L)
    · have e : swp I L n = unsh L n := (if_neg h1).trans (if_pos h2)
      rw [e]
      show (if unsh L n ∈ I then sh L (unsh L n) else _) = n
      rw [if_pos (unsh_mem h2), sh_unsh h2]
    · have e : swp I L n = n := (if_neg h1).trans (if_neg h2)
      rw [e, e]

theorem swp_c1 (n : MixedAlphabetIndex) : c1 (swp I L n) = c1 n := by
  unfold swp
  split_ifs <;> rfl

def τ : Equiv.Perm MixedAlphabetIndex := Function.Involutive.toPerm (swp I L) (swp_swp hL)

def gs : Equiv.Perm MixedSampleSpace := cperm (τ hL) (swp_c1 hL) (swp_c1 hL)

theorem gs_symm_val (ω : MixedSampleSpace) (n : MixedAlphabetIndex) :
    (((gs hL).symm ω n : Fin _) : ℕ) = ω (swp I L n) := rfl

theorem gs_val (ω : MixedSampleSpace) (n : MixedAlphabetIndex) :
    (((gs hL) ω n : Fin _) : ℕ) = ω (swp I L n) := rfl

theorem gs_coord : SamplePartition.move (gs hL) (coordinatePartition I) = coordinatePartition (I.image (sh L)) := by
  refine Setoid.ext fun ω ω' => ?_
  show coordinatePartition I ((gs hL).symm ω) ((gs hL).symm ω') ↔ _
  rw [coord_iff, coord_iff]
  refine ⟨fun h m hm => ?_, fun h n hn => h _ ((swp_mem hL n).2 hn)⟩
  have := h (swp I L m) (by rw [← swp_mem hL, swp_swp hL]; exact hm)
  rwa [gs_symm_val, gs_symm_val, swp_swp hL] at this

theorem gs_out : SamplePartition.move (gs hL) (outsidePartition I) = outsidePartition (I.image (sh L)) := by
  refine Setoid.ext fun ω ω' => ?_
  show outsidePartition I ((gs hL).symm ω) ((gs hL).symm ω') ↔ _
  rw [out_iff, out_iff]
  refine ⟨fun h m hm => ?_, fun h n hn => h _ (fun hh => hn ((swp_mem hL n).1 hh))⟩
  have := h (swp I L m) (fun hh => hm (by rw [← swp_mem hL, swp_swp hL] at hh; exact hh))
  rwa [gs_symm_val, gs_symm_val, swp_swp hL] at this

theorem gs_ren : Renaming (gs hL) (I ∪ I.image (sh L)) := by
  refine ⟨fun ω => out_iff.2 fun n hn => ?_, fun ω ω' h => coord_iff.2 fun n hn => ?_⟩
  · rw [gs_val]
    have h1 : n ∉ I := fun h => hn (Finset.mem_union_left _ h)
    have h2 : n ∉ I.image (sh L) := fun h => hn (Finset.mem_union_right _ h)
    rw [show swp I L n = n from (if_neg h1).trans (if_neg h2)]
  · rw [gs_val, gs_val]
    refine coord_iff.1 h _ ?_
    rcases Finset.mem_union.1 hn with h1 | h2
    · exact Finset.mem_union_right _ ((swp_mem hL n).2 h1)
    · refine Finset.mem_union_left _ ?_
      rw [← swp_mem hL, swp_swp hL]
      exact h2

omit hL

theorem shift_disj (I : Finset MixedAlphabetIndex) {M L : ℕ} (hM : ∀ n ∈ I, c2 n < M) (hL : M ≤ L) :
    Disjoint I (I.image (sh L)) := by
  refine Finset.disjoint_right.2 fun m hm hI => ?_
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
  have a := hM _ hI
  have e : c2 (sh L n) = c2 n + L := rfl
  omega

theorem spread_own : OwnAbc.S07G1.Orth.Spread := by
  intro I x h
  let M := I.sup c2 + 1
  have hM : ∀ n ∈ I, c2 n < M := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := c2) hn)
  have hd : ∀ i : ℕ, Disjoint I (I.image (sh ((i + 1) * M))) := fun i =>
    shift_disj I hM (Nat.le_mul_of_pos_left M (Nat.succ_pos i))
  refine ⟨fun i => ⟨gs (hd i), I ∪ I.image (sh ((i + 1) * M)), gs_ren (hd i)⟩,
    fun i => I.image (sh ((i + 1) * M)), fun i j hij => ?_, fun i => move_gen h (gs_coord (hd i)) (gs_out (hd i))⟩
  refine Finset.disjoint_left.2 fun m hi hj => hij ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hj
  have e2 : c2 b + (j + 1) * M = c2 a + (i + 1) * M := congrArg c2 e
  have da : (c2 a + (i + 1) * M) / M = i + 1 := by
    rw [Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (hM a ha), zero_add]
  have db : (c2 b + (j + 1) * M) / M = j + 1 := by
    rw [Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (hM b hb), zero_add]
  rw [e2, da] at db
  omega

end Spread

end OwnAbc.S07G1.PPathOwn

section Audit
open OwnAbc.S07G1.PPathOwn
#g1_direct addOn_own spread_own
#g1_proof addOn_own
#g1_proof spread_own
end Audit
