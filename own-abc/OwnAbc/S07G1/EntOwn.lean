import OwnAbc.S07G1.ProfOwn
import OwnAbc.S07G1.HomogOwn

/-!
# Gaussian groundwork G8c: the profile of a one-step path, and partition entropy of a kernel

`F Y` has quantile `1` up to `H_I(Y)` and `0` after, so its self-pairing is `H_I(Y)`. For `Z` depending on a block
`K`, the partition entropy of `ker Z` on `K` is the average of `-log P(Z = Z(a))` over the cube, which regroups by
fibres into Shannon's `Σ -P log P` (the block law `cyl` turns fibre counts into probabilities).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped BigOperators
noncomputable section
namespace OwnAbc.S07G1.EntOwn
open ArithmeticProofFramework ArithmeticProofFramework.PartitionPath ArithmeticProofFramework.ResidueGeometry
open OwnAbc.S07G1.FiltOwn OwnAbc.S07G1.ProfOwn OwnAbc.S07G1.CylOwn OwnAbc.S07G1.HomogOwn MeasureTheory Set

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

theorem restrict_FY {I : Finset N} {Y : SamplePartition N} (hY : Y.IsSupportedOn I) (t : ℝ) :
    (F Y).restrict I t = if t ≤ 0 then coordinatePartition I else if t ≤ 1 then Y else ⊤ := by
  show (if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤) ⊔ coordinatePartition I = _
  split_ifs
  · exact bot_sup_eq _
  · exact sup_eq_left.2 hY
  · exact top_sup_eq _

/-- **The self-pairing of a one-step path is the partition entropy of its step** (ours; release
`valuationBoundIdentity_5`). -/
theorem pair_F {I : Finset N} {Y : SamplePartition N} (hY : Y.IsSupportedOn I) :
    entropyProfilePairing I (F Y) (F Y) = partitionEntropy I Y := by
  have hHE : (partitionEntropy I Y) ≤ (partitionEntropy I (coordinatePartition I)) := ent_anti I hY
  have hH0 : 0 ≤ (partitionEntropy I Y) := by
    have := ent_anti I (le_top : Y ≤ ⊤)
    rwa [ent_top] at this
  have epv : ∀ t, ep I (F Y) t = if t ≤ 0 then (partitionEntropy I (coordinatePartition I)) else if t ≤ 1 then (partitionEntropy I Y) else 0 := fun t =>
    (congrArg (partitionEntropy I) (restrict_FY hY t)).trans (by rw [apply_ite (partitionEntropy I), apply_ite (partitionEntropy I), ent_top])
  have qv : ∀ h ∈ Ioc 0 (partitionEntropy I (coordinatePartition I)), q (ep I (F Y)) h = (Iic (partitionEntropy I Y)).indicator (fun _ => (1 : ℝ)) h := by
    intro h hh
    by_cases hle : h ≤ (partitionEntropy I Y)
    · rw [indicator_of_mem (show h ∈ Iic (partitionEntropy I Y) from hle)]
      have e : {t | h ≤ ep I (F Y) t} = Iic 1 := Set.ext fun t => by
        show h ≤ ep I (F Y) t ↔ t ≤ 1
        rw [epv t]
        split_ifs with h0 h1
        · exact ⟨fun _ => h0.trans zero_le_one, fun _ => hh.2⟩
        · exact ⟨fun _ => h1, fun _ => hle⟩
        · exact ⟨fun x => absurd x (not_le.2 hh.1), fun x => absurd x h1⟩
      show sSup {t | h ≤ ep I (F Y) t} = 1
      rw [e, csSup_Iic]
    · rw [indicator_of_notMem (show h ∉ Iic (partitionEntropy I Y) from hle)]
      have e : {t | h ≤ ep I (F Y) t} = Iic 0 := Set.ext fun t => by
        show h ≤ ep I (F Y) t ↔ t ≤ 0
        rw [epv t]
        split_ifs with h0 h1
        · exact ⟨fun _ => h0, fun _ => hh.2⟩
        · exact ⟨fun x => absurd x hle, fun x => absurd x h0⟩
        · exact ⟨fun x => absurd x (not_le.2 hh.1), fun x => absurd x h0⟩
      show sSup {t | h ≤ ep I (F Y) t} = 0
      rw [e, csSup_Iic]
  show ∫ h in (0 : ℝ)..(partitionEntropy I (coordinatePartition I)), q (ep I (F Y)) h * q (ep I (F Y)) h = (partitionEntropy I Y)
  have E0 : 0 ≤ (partitionEntropy I (coordinatePartition I)) := hH0.trans hHE
  rw [intervalIntegral.integral_of_le E0,
    setIntegral_congr_fun measurableSet_Ioc (g := (Iic (partitionEntropy I Y)).indicator (fun _ => (1 : ℝ))) fun h hh => by
      show q (ep I (F Y)) h * q (ep I (F Y)) h = _
      rw [qv h hh, ← indicator_mul_left, indicator_apply, indicator_apply]
      split_ifs <;> norm_num,
    integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    show Iic (partitionEntropy I Y) ∩ Ioc 0 (partitionEntropy I (coordinatePartition I)) = Ioc 0 (partitionEntropy I Y) from Set.ext fun h =>
      ⟨fun ⟨a, b, _⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b, a.trans hHE⟩⟩,
    Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_zero]

/-! ## Partition entropy of a kernel -/

open Classical in
/-- **Partition entropy of `ker Z` on a support of `Z` is Shannon entropy** (ours; release
`partitionEntropy_ker_eq_entropy`). -/
theorem ent_ker {Γ : Type} {Z : MixedSampleSpace → Γ} {K : Finset MixedAlphabetIndex}
    (hZ : DependsOn Z (K : Set MixedAlphabetIndex)) : partitionEntropy K (Setoid.ker Z) = H Z := by
  let z : Cube K → Γ := fun a => Z (extendByZero K a)
  let C : ℝ := Fintype.card (Cube K)
  have Cpos : 0 < C := by
    show (0 : ℝ) < (Fintype.card (Cube K) : ℕ)
    exact_mod_cast Fintype.card_pos
  let n : Γ → ℕ := fun c => (Finset.univ.filter fun b => z b = c).card
  have hZz : ∀ ω, Z ω = z (res K ω) := fun ω => (OwnAbc.S07G1.LeafOwn.factor hZ ω).symm
  have prob : ∀ c, eventProbability (fun ω => Z ω = c) = n c / C := fun c => by
    have e : {ω | Z ω = c} = {ω | res K ω ∈ Finset.univ.filter fun b => z b = c} := Set.ext fun ω => by
      show Z ω = c ↔ res K ω ∈ Finset.univ.filter fun b => z b = c
      rw [Finset.mem_filter, hZz ω]
      exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
    show productUniformMeasure.real {ω | Z ω = c} = _
    rw [e, cyl]
  -- left side
  have lhs : partitionEntropy K (Setoid.ker Z) = (∑ a : Cube K, -Real.log (n (z a) / C)) / C := by
    show (𝔼 a : Cb K, -Real.log (Finset.dens (Finset.univ.filter fun b : Cb K =>
      (Setoid.ker Z) (extendByZero K a) (extendByZero K b)) : ℝ)) = _
    rw [Fintype.expect_eq_sum_div_card]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 2
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
    congr 2
    exact Finset.card_bij (fun b _ => b) (fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ((Finset.mem_filter.1 hb).2 : z a = z b).symm⟩) (fun _ _ _ _ h => h)
      fun b hb => ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, ((Finset.mem_filter.1 hb).2).symm⟩, rfl⟩
  -- right side
  have rhs : H Z = ∑ c ∈ Finset.univ.image z, Real.negMulLog (n c / C) := by
    show ∑ᶠ c, Real.negMulLog (eventProbability fun ω => Z ω = c) = _
    simp_rw [prob]
    refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
    by_contra hnot
    refine hc ?_
    have : n c = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun b _ hb =>
      hnot (Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb⟩))
    show Real.negMulLog (n c / C) = 0
    rw [this, Nat.cast_zero, zero_div, Real.negMulLog_zero]
  rw [lhs, rhs, Finset.sum_comp (fun c => -Real.log (n c / C)) z, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [nsmul_eq_mul, Real.negMulLog_def]
  show (n c : ℝ) * -Real.log (n c / C) / C = -(n c / C) * Real.log (n c / C)
  field_simp

/-- (ProfEnt) ours -/
theorem profEnt_own : OwnAbc.S07G1.Meas.ProfEnt := by
  intro Γ Z h
  obtain ⟨K, hK⟩ := h
  have hY : SamplePartition.IsSupportedOn (Setoid.ker Z) K := fun (ω ω' : MixedSampleSpace) hc => hK fun n hn =>
    congrFun (show (fun n : K => ω n) = fun n : K => ω' n from hc) ⟨n, hn⟩
  exact ⟨K, F_on hY, (pair_F hY).trans (ent_ker hK)⟩

end OwnAbc.S07G1.EntOwn

section Audit
open OwnAbc.S07G1.EntOwn
#g1_direct pair_F ent_ker profEnt_own
#g1_proof profEnt_own
end Audit
