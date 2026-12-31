import OwnAbc.S07G1.Lift
import OwnAbc.S07G1.FiltOwn

/-!
# Gaussian groundwork G8b: entropy profiles of filtrations, ours

The entropy profile `t ↦ H_I(x.restrict I t)` of a filtration is antitone, left-constant, equal to `E = H_I(coord I)`
far left and to `0` far right (`prof`). Its quantile `h ↦ sup {t | h ≤ e t}` is then bounded and antitone on
`(0, E]`, so profile pairings are honest integrals, and Cauchy–Schwarz is the discriminant of `∫ (c q - q')²`.
The coordinate and negative step paths have quantiles `1` and `-1`, which gives the lift-path leaf.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped BigOperators
noncomputable section
namespace OwnAbc.S07G1.ProfOwn
open ArithmeticProofFramework ArithmeticProofFramework.PartitionPath OwnAbc.S07G1.FiltOwn MeasureTheory Set

/-! ## Quantiles of an antitone profile -/

structure Prof (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def q (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

namespace Prof
variable {E : ℝ} {e e' : ℝ → ℝ}

theorem le (p : Prof E e) (t : ℝ) : e t ≤ E :=
  let ⟨a, ha⟩ := p.low
  (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem nonneg (p : Prof E e) (t : ℝ) : 0 ≤ e t :=
  let ⟨b, hb⟩ := p.high
  (hb _ (le_max_right t b)).ge.trans (p.anti (le_max_left t b))

theorem E_nonneg (p : Prof E e) : 0 ≤ E := (p.nonneg 0).trans (p.le 0)

theorem q_iff (p : Prof E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ q e h ↔ h ≤ e t := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  have bdd : BddAbove {t | h ≤ e t} := ⟨b, fun s hs => le_of_not_gt fun hbs =>
    hh.1.not_ge (le_of_le_of_eq hs (hb s hbs.le))⟩
  have ne : {t | h ≤ e t}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  refine ⟨fun ht => ?_, fun ht => le_csSup bdd ht⟩
  obtain ⟨ε, hε, hl⟩ := p.left (q e h)
  obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (q e h) hε)
  exact (le_of_le_of_eq hs (hl s ⟨lt, le_csSup bdd hs⟩)).trans (p.anti ht)

theorem q_anti (p : Prof E e) : AntitoneOn (q e) (Ioc 0 E) := fun _ h₁ _ h₂ le =>
  (p.q_iff h₁ _).2 (le.trans ((p.q_iff h₂ _).1 le_rfl))

theorem q_bdd (p : Prof E e) : ∃ C, ∀ h ∈ Ioc 0 E, |q e h| ≤ C := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  refine ⟨max |a| |b|, fun h hh => abs_le_max_abs_abs ?_ ?_⟩
  · exact (p.q_iff hh a).2 (hh.2.trans_eq (ha a le_rfl).symm)
  · exact le_of_not_ge fun le => hh.1.not_ge (((p.q_iff hh b).1 le).trans_eq (hb b le_rfl))

theorem int_mul (p : Prof E e) (p' : Prof E e') :
    IntervalIntegrable (fun h => q e h * q e' h) volume 0 E := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.E_nonneg]
  obtain ⟨C, hC⟩ := p.q_bdd
  obtain ⟨C', hC'⟩ := p'.q_bdd
  refine ⟨((aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.q_anti).mul
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p'.q_anti)).aestronglyMeasurable,
    HasFiniteIntegral.restrict_of_bounded (C := C * C') (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) ?_⟩
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun h hh => ?_)
  show ‖q e h * q e' h‖ ≤ C * C'
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem expand (p : Prof E e) (p' : Prof E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * q e h - q e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, q e h * q e h) +
      (∫ h in (0 : ℝ)..E, q e' h * q e' h) - 2 * c * ∫ h in (0 : ℝ)..E, q e h * q e' h := by
  have i₁ := (p.int_mul p).const_mul (c ^ 2)
  have i₂ := p'.int_mul p'
  have i₃ := (p.int_mul p').const_mul (2 * c)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i₁ i₂, ← intervalIntegral.integral_sub (i₁.add i₂) i₃]
  exact intervalIntegral.integral_congr fun h _ => by ring

theorem cs (p : Prof E e) (p' : Prof E e') :
    (∫ h in (0 : ℝ)..E, q e h * q e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, q e h * q e h) * ∫ h in (0 : ℝ)..E, q e' h * q e' h := by
  have := discrim_le_zero (a := ∫ h in (0 : ℝ)..E, q e h * q e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, q e h * q e' h) (c := ∫ h in (0 : ℝ)..E, q e' h * q e' h)
    fun c => by
      have nonneg : 0 ≤ ∫ h in (0 : ℝ)..E, (c * q e h - q e' h) ^ 2 :=
        intervalIntegral.integral_nonneg p.E_nonneg fun _ _ => sq_nonneg _
      rw [p.expand p'] at nonneg
      linarith
  rw [discrim] at this
  linarith

end Prof

/-! ## Partition entropy: antitone, zero at the top -/

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

abbrev Cb (I : Finset N) : Type := (n : I) → Fin (CoordinateAlphabet.size (n : N))

open Classical in
theorem ent_anti (I : Finset N) {Y Y' : SamplePartition N} (h : Y ≤ Y') :
    partitionEntropy I Y' ≤ partitionEntropy I Y := by
  show (𝔼 a : Cb I, -Real.log (Finset.dens (Finset.univ.filter
      fun b : Cb I => Y' (extendByZero I a) (extendByZero I b)) : ℝ)) ≤
    𝔼 a : Cb I, -Real.log (Finset.dens (Finset.univ.filter
      fun b : Cb I => Y (extendByZero I a) (extendByZero I b)) : ℝ)
  refine Finset.expect_le_expect fun a _ => neg_le_neg (Real.log_le_log ?_ ?_)
  · exact_mod_cast Finset.dens_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, Y.iseqv.refl _⟩⟩
  · exact_mod_cast Finset.dens_le_dens fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ _, h (Finset.mem_filter.1 hb).2⟩

open Classical in
theorem ent_top (I : Finset N) : partitionEntropy I (⊤ : SamplePartition N) = 0 := by
  show (𝔼 a : Cb I, -Real.log (Finset.dens (Finset.univ.filter
      fun b : Cb I =>
        (⊤ : SamplePartition N) (extendByZero I a) (extendByZero I b)) : ℝ)) = 0
  have e : ∀ a : Cb I, (Finset.univ.filter
      fun b : Cb I =>
        (⊤ : SamplePartition N) (extendByZero I a) (extendByZero I b)) = Finset.univ := fun a =>
    Finset.filter_true_of_mem fun b _ => trivial
  simp only [e, Finset.dens_univ, NNRat.cast_one, Real.log_one, neg_zero]
  exact Finset.expect_const_zero _

/-- the profile of a filtration -/
def ep (I : Finset N) (x : PartitionPath N) (t : ℝ) : ℝ := partitionEntropy I (x.restrict I t)

theorem prof {I : Finset N} {x : PartitionPath N} (h : x.IsFiltrationOn I) :
    Prof (partitionEntropy I (coordinatePartition I)) (ep I x) where
  anti _ _ st := ent_anti I (sup_le_sup_right (h.mono st) _)
  left t := (h.left t).imp fun _ hl => ⟨hl.1, fun s hs => by
    show partitionEntropy I (x s ⊔ coordinatePartition I) = partitionEntropy I (x t ⊔ coordinatePartition I)
    rw [hl.2 s hs]⟩
  low := h.low.imp fun a ha t ht => by
    show partitionEntropy I (x t ⊔ coordinatePartition I) = _
    rw [le_bot_iff.1 ((h.mono ht).trans_eq ha), bot_sup_eq]
  high := h.high.imp fun b hb t ht => by
    show partitionEntropy I (x t ⊔ coordinatePartition I) = _
    rw [top_le_iff.1 (hb.ge.trans (h.mono ht)), top_sup_eq, ent_top]

/-- **Cauchy–Schwarz for entropy profiles** (ours; release `valuationBoundBound_3`). -/
theorem profCS_gen {I : Finset N} {x x' : PartitionPath N} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) :
    entropyProfilePairing I x x' ^ 2 ≤ entropyProfilePairing I x x * entropyProfilePairing I x' x' :=
  (prof h).cs (prof h')

/-! ## The coordinate and negative step paths -/

theorem out_sup_coord_gen (I : Finset N) : outsidePartition I ⊔ coordinatePartition I = ⊤ := by
  classical
  refine top_le_iff.1 fun ω ω' _ => ?_
  let c : SampleSpace N := fun n => if n ∈ I then ω n else ω' n
  have h1 : coordinatePartition I ω c := coord_apply fun n hn => (if_pos hn).symm
  have h2 : outsidePartition I c ω' := out_apply fun n hn => if_neg hn
  exact (outsidePartition I ⊔ coordinatePartition I).iseqv.trans
    ((le_sup_right : coordinatePartition I ≤ _) h1) ((le_sup_left : outsidePartition I ≤ _) h2)

theorem restrict_F (I : Finset N) (t : ℝ) :
    (F (coordinatePartition I)).restrict I t = if t ≤ 1 then coordinatePartition I else ⊤ := by
  show (if t ≤ 0 then ⊥ else if t ≤ 1 then coordinatePartition I else ⊤) ⊔ coordinatePartition I = _
  by_cases h0 : t ≤ 0
  · rw [if_pos h0, if_pos (h0.trans zero_le_one), bot_sup_eq]
  · rw [if_neg h0]
    split_ifs
    · exact sup_idem _
    · exact top_sup_eq _

theorem restrict_neg (I : Finset N) (t : ℝ) :
    (negativeStep ⊤ I).restrict I t = if t ≤ -1 then coordinatePartition I else ⊤ := by
  show (if t ≤ -1 then ⊥ else if t ≤ 0 then ⊤ ⊓ outsidePartition I else ⊤) ⊔ coordinatePartition I = _
  by_cases h0 : t ≤ -1
  · rw [if_pos h0, if_pos h0, bot_sup_eq]
  · rw [if_neg h0, if_neg h0]
    split_ifs
    · rw [top_inf_eq, out_sup_coord_gen]
    · exact top_sup_eq _

theorem chain_step {I : Finset N} {x y : PartitionPath N} (h : x.IsFiltrationOn I) (hy : y.IsFiltrationOn I)
    (hv : ∀ t, y.restrict I t = coordinatePartition I ∨ y.restrict I t = ⊤) : OnCommonChain I x y := by
  refine ⟨h, hy, fun s t => ?_⟩
  rcases hv t with e | e
  · exact Or.inr (by rw [e]; exact le_sup_right)
  · exact Or.inl (by rw [e]; exact le_top)

theorem q_step {I : Finset N} {y : PartitionPath N} {c : ℝ}
    (hv : ∀ t, y.restrict I t = if t ≤ c then coordinatePartition I else ⊤) {h : ℝ}
    (hh : h ∈ Ioc 0 (partitionEntropy I (coordinatePartition I))) : q (ep I y) h = c := by
  have e : {t | h ≤ ep I y t} = Iic c := Set.ext fun t => by
    show h ≤ partitionEntropy I (y.restrict I t) ↔ t ≤ c
    rw [hv t]
    by_cases ht : t ≤ c
    · rw [if_pos ht]; exact ⟨fun _ => ht, fun _ => hh.2⟩
    · rw [if_neg ht, ent_top]; exact ⟨fun h0 => absurd h0 (not_le.2 hh.1), fun h0 => absurd h0 ht⟩
  show sSup {t | h ≤ ep I y t} = c
  rw [e, csSup_Iic]

/-- **A filtration on `I` sits on common chains with both ends of `I`'s coordinate chain, with opposite profile
pairings** (ours; release `liftValuationBound`, `valuationEqZero`, `valuationBoundIdentity_4`, `_18`). -/
theorem liftPath_gen {I : Finset N} {x : PartitionPath N} (h : x.IsFiltrationOn I) :
    OnCommonChain I x (F (coordinatePartition I)) ∧ OnCommonChain I x (negativeStep ⊤ I) ∧
      entropyProfilePairing I x (F (coordinatePartition I)) + entropyProfilePairing I x (negativeStep ⊤ I) = 0 := by
  refine ⟨chain_step h (F_on le_rfl) fun t => ?_, chain_step h (neg_on le_top) fun t => ?_, ?_⟩
  · rw [restrict_F]; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
  · rw [restrict_neg]; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
  · have E0 := (prof h).E_nonneg
    have e : entropyProfilePairing I x (negativeStep ⊤ I) = -entropyProfilePairing I x (F (coordinatePartition I)) := by
      show ∫ r in (0 : ℝ)..partitionEntropy I (coordinatePartition I), q (ep I x) r * q (ep I (negativeStep ⊤ I)) r =
        -∫ r in (0 : ℝ)..partitionEntropy I (coordinatePartition I), q (ep I x) r * q (ep I (F (coordinatePartition I))) r
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr => ?_)
      rw [uIoc_of_le E0] at hr
      rw [q_step (restrict_neg I) hr, q_step (restrict_F I) hr]
      ring
    rw [e, add_neg_cancel]

theorem profCS_own : OwnAbc.S07G1.Lift.ProfCS := fun h h' => profCS_gen h h'
theorem liftPath_own : OwnAbc.S07G1.Lift.LiftPath := fun h => liftPath_gen h

end OwnAbc.S07G1.ProfOwn

section Audit
open OwnAbc.S07G1.ProfOwn
#g1_direct profCS_own liftPath_own
#g1_proof profCS_own
#g1_proof liftPath_own
end Audit
