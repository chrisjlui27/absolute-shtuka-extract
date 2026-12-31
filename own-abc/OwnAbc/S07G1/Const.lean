import OwnAbc.S07R5Pyth.Pyth
import OwnAbc.S07G1.Cmds

/-!
# Gaussian groundwork G1a: a constant variable has entropy filtration 0 (ours)

Release `ResidueGeometry.valueEqZero_20` (round-5 leaf (EntConst), 211 theorems outside the spectral theorem).
The release proof goes through `GaussianGeometry.valueEqZero_25`, i.e. the first conjunct of the Gaussian chain-law
theorem `HasGaussianChainLaw.algebraMapMapRingHom`, whose proof term carries the whole chain-law calculus (radius,
pairing, step ranks, integrated column ranks); that is where the 211 come from.

Ours: no Gaussian law at all. The path `zero = F ⊤` (⊥ for `t ≤ 0`, ⊤ for `t > 0`) is unchanged by the dilation
`t ↦ t/2`, so the geometry's axiom `scale` gives `F zero = 2 • F zero`; in a radial metric cone
`dist (2•x) (1•x) = |2 − 1|·|x|`, so `|x| = 0` and `x = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace OwnAbc.S07G1.Const
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open scoped NNReal

/-- Outside the empty set the coordinates are all coordinates: `outsidePartition ∅ = ⊥`. -/
theorem outside_empty_le_bot : outsidePartition (∅ : Finset MixedAlphabetIndex) ≤ ⊥ := by
  intro ω ω' h
  have h' : (fun n : {n // n ∉ (∅ : Finset MixedAlphabetIndex)} => ω n.1) =
      fun n : {n // n ∉ (∅ : Finset MixedAlphabetIndex)} => ω' n.1 := h
  exact funext fun n => congrFun h' (⟨n, Finset.notMem_empty n⟩ : {n // n ∉ (∅ : Finset MixedAlphabetIndex)})

/-- The zero path is a filtration on `∅`. -/
theorem zero_filtrationOn : PartitionPath.IsFiltrationOn (PartitionPath.zero : PartitionPath MixedAlphabetIndex) ∅ where
  mono := by
    intro s t hst
    show (if s ≤ 0 then ⊥ else if s ≤ 1 then ⊤ else ⊤) ≤ (if t ≤ 0 then ⊥ else if t ≤ 1 then ⊤ else ⊤)
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; linarith)
  finite := by
    refine (Set.toFinite ({⊥, ⊤} : Set (SamplePartition MixedAlphabetIndex))).subset ?_
    rintro _ ⟨t, rfl⟩
    show (if t ≤ 0 then ⊥ else if t ≤ 1 then ⊤ else ⊤) ∈ _
    split_ifs <;> simp
  left := by
    intro t
    by_cases ht : t ≤ 0
    · refine ⟨1, one_pos, fun s hs => ?_⟩
      show (if s ≤ 0 then ⊥ else if s ≤ 1 then ⊤ else ⊤) = (if t ≤ 0 then ⊥ else if t ≤ 1 then ⊤ else ⊤)
      rw [if_pos (hs.2.trans ht), if_pos ht]
    · refine ⟨t, lt_of_not_ge ht, fun s hs => ?_⟩
      have hs0 : ¬ s ≤ 0 := by have := hs.1; intro h; linarith
      show (if s ≤ 0 then ⊥ else if s ≤ 1 then ⊤ else ⊤) = (if t ≤ 0 then ⊥ else if t ≤ 1 then ⊤ else ⊤)
      rw [if_neg hs0, if_neg ht]
      split_ifs <;> rfl
  low := ⟨0, if_pos le_rfl⟩
  high := ⟨2, by
    show (if (2 : ℝ) ≤ 0 then ⊥ else if (2 : ℝ) ≤ 1 then ⊤ else ⊤) = ⊤
    split_ifs <;> first | rfl | (exfalso; norm_num at *)⟩
  pos := by
    intro t ht
    show coordinatePartition ∅ ≤ (if t ≤ 0 then ⊥ else if t ≤ 1 then ⊤ else ⊤)
    rw [if_neg (not_le.2 ht)]
    split_ifs <;> exact le_top
  neg := by
    intro t ht
    show (if t ≤ 0 then ⊥ else if t ≤ 1 then ⊤ else ⊤) = _
    rw [if_pos ht]
    exact (le_antisymm (inf_le_right.trans outside_empty_le_bot) bot_le).symm

/-- Dilating the zero path by 2 does nothing. -/
theorem zero_dilate_two :
    (PartitionPath.zero : PartitionPath MixedAlphabetIndex).dilate ((2 : ℝ≥0) : ℝ) = PartitionPath.zero := by
  funext t
  show (if t / ((2 : ℝ≥0) : ℝ) ≤ 0 then ⊥ else if t / ((2 : ℝ≥0) : ℝ) ≤ 1 then ⊤ else ⊤) =
    (if t ≤ 0 then ⊥ else if t ≤ 1 then ⊤ else ⊤)
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  rw [h2]
  by_cases ht : t ≤ 0
  · rw [if_pos (by linarith), if_pos ht]
  · rw [if_neg (by intro h; linarith), if_neg ht]
    split_ifs <;> rfl

/-- In a radial metric cone, `x = 2 • x` forces `x = 0`. -/
theorem eq_zero_of_eq_two_smul {X : Type*} [MetricSpace X] [RadialMetricAction X] {x : X}
    (h : x = (2 : ℝ≥0) • x) : x = 0 := by
  have e := RadialMetricAction.dist_smul_smul_eq_abs_sub (2 : ℝ≥0) 1 x
  rw [← h, one_smul, dist_self] at e
  have c : |((2 : ℝ≥0) : ℝ) - ((1 : ℝ≥0) : ℝ)| = 1 := by norm_num
  rw [c, one_mul] at e
  exact dist_eq_zero.1 e.symm

/-- `F zero = 0` in any Gaussian geometry (ours: from the axiom `scale` only). -/
theorem F_zero {K : Type} [Field K] (W : GaussianGeometry K) : W.F PartitionPath.zero = 0 := by
  have h := W.scale 2 PartitionPath.zero two_ne_zero ⟨∅, zero_filtrationOn⟩
  rw [zero_dilate_two] at h
  exact eq_zero_of_eq_two_smul h

/-- **(EntConst), ours.** A constant variable has entropy filtration 0. -/
theorem entropyConst_of : OwnAbc.S07R5Pyth.Pyth.EntropyConst := by
  intro p _ W
  have e : Setoid.ker (fun _ : MixedSampleSpace => ()) = ⊤ := top_le_iff.1 fun _ _ _ => rfl
  delta entropyFiltration
  rw [e]
  exact F_zero W

end OwnAbc.S07G1.Const

section Audit
open OwnAbc.S07G1.Const
#g1_direct entropyConst_of F_zero
#g1_proof entropyConst_of
end Audit
