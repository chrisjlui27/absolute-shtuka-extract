import OwnAbc.S07G1.EntOwn

/-!
# Gaussian groundwork G8d: additivity of entropy profiles over disjoint blocks

Two steps.
* **Entropy is additive** on disjoint blocks for relations supported on each block: the cube of `I ∪ I'` is the
  product of the two cubes, the class of `b` splits into the two classes, densities multiply and `-log` adds.
  The restriction of `x.add x'` to `I ∪ I'` is the meet of the two restrictions (a splice argument at `t ≤ 0`).
* **Self-pairings are additive** when profiles add: the law of the quantile `q_e` under Lebesgue measure on
  `(0, E]` gives `[a, b)` the mass `e a - e b`, so the laws add, and `∫ q² ` is the second moment of the law.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped BigOperators
noncomputable section
namespace OwnAbc.S07G1.AddOwn
open ArithmeticProofFramework ArithmeticProofFramework.PartitionPath ArithmeticProofFramework.ResidueGeometry
open OwnAbc.S07G1.FiltOwn OwnAbc.S07G1.ProfOwn OwnAbc.S07G1.CylOwn MeasureTheory Set

/-! ## Laws of quantiles -/

section Law
variable {E F G : ℝ} {e f g : ℝ → ℝ}

def law (E : ℝ) (e : ℝ → ℝ) : Measure ℝ := Measure.map (q e) (volume.restrict (Ioc 0 E))

theorem q_aem (p : Prof E e) : AEMeasurable (q e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.q_anti

instance fin_restrict (E : ℝ) : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) E)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

theorem law_Ico (p : Prof E e) {a b : ℝ} (hab : a < b) : law E e (Ico a b) = ENNReal.ofReal (e a - e b) := by
  rw [law, Measure.map_apply_of_aemeasurable (q_aem p) measurableSet_Ico,
    Measure.restrict_apply' measurableSet_Ioc]
  have s : q e ⁻¹' Ico a b ∩ Ioc 0 E = Ioc (e b) (e a) := Set.ext fun h => by
    constructor
    · rintro ⟨⟨h1, h2⟩, hh⟩
      exact ⟨lt_of_not_ge fun hb => (not_le.2 h2) ((p.q_iff hh b).2 hb), (p.q_iff hh a).1 h1⟩
    · rintro ⟨h1, h2⟩
      have hh : h ∈ Ioc 0 E := ⟨(p.nonneg b).trans_lt h1, h2.trans (p.le a)⟩
      exact ⟨⟨(p.q_iff hh a).2 h2, lt_of_not_ge fun hb => (not_le.2 h1) ((p.q_iff hh b).1 hb)⟩, hh⟩
  rw [s, Real.volume_Ioc]

theorem law_add (pe : Prof E e) (pf : Prof F f) (pg : Prof G g) (hg : ∀ t, g t = e t + f t) :
    law G g = law E e + law F f := by
  have : IsFiniteMeasure (law G g) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Ico _ _ fun a b hab => ?_
  rw [Measure.add_apply, law_Ico pg hab, law_Ico pe hab, law_Ico pf hab, hg a, hg b,
    ← ENNReal.ofReal_add (by linarith [pe.anti hab.le]) (by linarith [pf.anti hab.le])]
  congr 1
  ring

theorem sq_eq (p : Prof E e) :
    ∫ h in (0 : ℝ)..E, q e h * q e h = ∫ y, y * y ∂(law E e) := by
  rw [intervalIntegral.integral_of_le p.E_nonneg, law,
    integral_map (q_aem p) (f := fun y : ℝ => y * y)
      ((continuous_id.mul continuous_id : Continuous fun y : ℝ => y * y).aestronglyMeasurable)]

theorem sq_int (p : Prof E e) : Integrable (fun y : ℝ => y * y) (law E e) := by
  refine (integrable_map_measure
    ((continuous_id.mul continuous_id : Continuous fun y : ℝ => y * y).aestronglyMeasurable) (q_aem p)).2 ?_
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le p.E_nonneg).1 (p.int_mul p)

/-- **Self-pairings add when profiles add** (ours; release `sSupIdentity_6`). -/
theorem pair_add (pe : Prof E e) (pf : Prof F f) (pg : Prof G g) (hg : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, q g h * q g h = (∫ h in (0 : ℝ)..E, q e h * q e h) + ∫ h in (0 : ℝ)..F, q f h * q f h := by
  rw [sq_eq pg, sq_eq pe, sq_eq pf, law_add pe pf pg hg, integral_add_measure (sq_int pe) (sq_int pf)]

end Law

/-! ## Entropy of a meet over disjoint blocks -/

section Ent
open Classical
variable {I I' : Finset MixedAlphabetIndex}

/-- the cube of a disjoint union -/
def cubeSplit (hd : Disjoint I I') : Cube (I ∪ I') ≃ Cube I × Cube I' where
  toFun a := (fun n => a ⟨n.1, Finset.mem_union_left _ n.2⟩, fun n => a ⟨n.1, Finset.mem_union_right _ n.2⟩)
  invFun bc n := if h : (n : MixedAlphabetIndex) ∈ I then bc.1 ⟨n, h⟩
    else bc.2 ⟨n, (Finset.mem_union.1 n.2).resolve_left h⟩
  left_inv a := funext fun n => by
    show (if h : (n : MixedAlphabetIndex) ∈ I then _ else _) = a n
    split_ifs <;> rfl
  right_inv bc := by
    refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
    · show (if h : (n : MixedAlphabetIndex) ∈ I then _ else _) = bc.1 n
      rw [dif_pos n.2]
    · show (if h : (n : MixedAlphabetIndex) ∈ I then _ else _) = bc.2 n
      rw [dif_neg (Finset.disjoint_right.1 hd n.2)]

theorem ext_agree {J K : Finset MixedAlphabetIndex} (hJK : J ⊆ K) (a : Cube K) :
    coordinatePartition J (extendByZero K a) (extendByZero J fun n => a ⟨n.1, hJK n.2⟩) :=
  coord_apply fun n hn => (dif_pos (hJK hn)).trans
    (dif_pos hn : extendByZero J (fun m : J => a ⟨m.1, hJK m.2⟩) n = a ⟨n, hJK hn⟩).symm

theorem transfer {J : Finset MixedAlphabetIndex} {R : SamplePartition MixedAlphabetIndex} (hR : R.IsSupportedOn J)
    {ω ω' ν ν' : MixedSampleSpace} (h1 : coordinatePartition J ω ν) (h2 : coordinatePartition J ω' ν') :
    R ω ω' ↔ R ν ν' :=
  ⟨fun h => R.iseqv.trans (R.iseqv.trans (R.iseqv.symm (hR h1)) h) (hR h2),
   fun h => R.iseqv.trans (R.iseqv.trans (hR h1) h) (R.iseqv.symm (hR h2))⟩

open Classical in
def cls (K : Finset MixedAlphabetIndex) (R : SamplePartition MixedAlphabetIndex) (a : Cube K) : Finset (Cube K) :=
  Finset.univ.filter fun b => R (extendByZero K a) (extendByZero K b)

theorem cls_pos {K : Finset MixedAlphabetIndex} (R : SamplePartition MixedAlphabetIndex) (a : Cube K) :
    0 < ((cls K R a).card : ℝ) := by
  exact_mod_cast Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, R.iseqv.refl _⟩⟩

open Classical in
theorem ent_eq (K : Finset MixedAlphabetIndex) (R : SamplePartition MixedAlphabetIndex) :
    partitionEntropy K R = (∑ a : Cube K, -Real.log ((cls K R a).card / Fintype.card (Cube K))) / Fintype.card (Cube K) := by
  show (𝔼 a : Cb K, -Real.log (Finset.dens (Finset.univ.filter fun b : Cb K =>
    R (extendByZero K a) (extendByZero K b)) : ℝ)) = _
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
  rfl

theorem cls_card (hd : Disjoint I I') {R R' : SamplePartition MixedAlphabetIndex} (hR : R.IsSupportedOn I)
    (hR' : R'.IsSupportedOn I') (a : Cube (I ∪ I')) :
    (cls (I ∪ I') (R ⊓ R') a).card = (cls I R (cubeSplit hd a).1).card * (cls I' R' (cubeSplit hd a).2).card := by
  rw [← Finset.card_product]
  refine Finset.card_equiv (cubeSplit hd) fun b => ?_
  have tI := transfer hR (ext_agree Finset.subset_union_left a) (ext_agree Finset.subset_union_left b)
  have tI' := transfer hR' (ext_agree Finset.subset_union_right a) (ext_agree Finset.subset_union_right b)
  simp only [cls, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨tI.1 h.1, tI'.1 h.2⟩, fun h => ⟨tI.2 h.1, tI'.2 h.2⟩⟩

/-- **Entropy is additive over disjoint blocks** (ours; release `unionEqAdd_2`). -/
theorem ent_add (hd : Disjoint I I') {R R' : SamplePartition MixedAlphabetIndex} (hR : R.IsSupportedOn I)
    (hR' : R'.IsSupportedOn I') :
    partitionEntropy (I ∪ I') (R ⊓ R') = partitionEntropy I R + partitionEntropy I' R' := by
  rw [ent_eq, ent_eq, ent_eq]
  have hc : (Fintype.card (Cube (I ∪ I')) : ℝ) = (Fintype.card (Cube I) : ℝ) * (Fintype.card (Cube I') : ℝ) := by
    rw [Fintype.card_congr (cubeSplit hd), Fintype.card_prod, Nat.cast_mul]
  have c1p : (0 : ℝ) < Fintype.card (Cube I) := by exact_mod_cast Fintype.card_pos
  have c2p : (0 : ℝ) < Fintype.card (Cube I') := by exact_mod_cast Fintype.card_pos
  rw [hc, Fintype.sum_equiv (cubeSplit hd) _ (fun bc => -Real.log ((cls I R bc.1).card / (Fintype.card (Cube I) : ℝ)) +
      -Real.log ((cls I' R' bc.2).card / (Fintype.card (Cube I') : ℝ))) fun a => by
    rw [cls_card hd hR hR', Nat.cast_mul, mul_div_mul_comm,
      Real.log_mul (div_pos (cls_pos R _) c1p).ne' (div_pos (cls_pos R' _) c2p).ne', _root_.neg_add],
    Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp

end Ent

/-! ## The restriction of a sum -/

theorem core {A A' : SamplePartition MixedAlphabetIndex} {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I')
    (hA : A = (A ⊔ coordinatePartition I) ⊓ outsidePartition I)
    (hA' : A' = (A' ⊔ coordinatePartition I') ⊓ outsidePartition I') :
    (A ⊔ coordinatePartition I) ⊓ (A' ⊔ coordinatePartition I') ⊓ outsidePartition (I ∪ I') ≤ A ⊔ A' := by
  intro ω ω' hω
  obtain ⟨⟨r, r'⟩, h2⟩ := hω
  classical
  set R := A ⊔ coordinatePartition I
  set R' := A' ⊔ coordinatePartition I'
  let ω'' : MixedSampleSpace := fun n => if n ∈ I then ω' n else ω n
  have c1 : coordinatePartition I ω'' ω' := coord_apply fun n hn => if_pos hn
  have c2 : coordinatePartition I' ω'' ω := coord_apply fun n hn => if_neg (Finset.disjoint_right.1 hd hn)
  have a1 : A ω ω'' := by
    rw [hA]
    exact ⟨R.iseqv.trans r (R.iseqv.symm ((le_sup_right : coordinatePartition I ≤ R) c1)),
      out_apply fun n hn => (if_neg hn).symm⟩
  have a2 : A' ω'' ω' := by
    rw [hA']
    refine ⟨R'.iseqv.trans ((le_sup_right : coordinatePartition I' ≤ R') c2) r', out_apply fun n hn => ?_⟩
    by_cases hI : n ∈ I
    · exact if_pos hI
    · exact (if_neg hI).trans (out_get h2 (by simp [hI, hn]))
  exact (A ⊔ A').iseqv.trans ((le_sup_left : A ≤ A ⊔ A') a1) ((le_sup_right : A' ≤ A ⊔ A') a2)

theorem restrict_add {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}
    (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').restrict (I ∪ I') t = x.restrict I t ⊓ x'.restrict I' t := by
  show (if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t) ⊔ coordinatePartition (I ∪ I') =
    (x t ⊔ coordinatePartition I) ⊓ (x' t ⊔ coordinatePartition I')
  by_cases ht : t ≤ 0
  · rw [if_pos ht]
    have oA := neg_le_out h ht
    have oA' := neg_le_out h' ht
    refine le_antisymm (sup_le (sup_le (le_inf le_sup_left ((oA.trans (out_le_coord hd.symm)).trans le_sup_right))
      (le_inf ((oA'.trans (out_le_coord hd)).trans le_sup_right) le_sup_left))
      (le_inf ((coord_mono Finset.subset_union_left).trans le_sup_right)
        ((coord_mono Finset.subset_union_right).trans le_sup_right))) ?_
    intro ω ω' hh
    classical
    let ω₁ : MixedSampleSpace := fun n => if n ∈ I ∪ I' then ω n else ω' n
    have c0 : coordinatePartition (I ∪ I') ω ω₁ := coord_apply fun n hn => (if_pos hn).symm
    have r1 : (x t ⊔ coordinatePartition I) ω₁ ω' :=
      (x t ⊔ coordinatePartition I).iseqv.trans ((le_sup_right : coordinatePartition I ≤ _)
        (coord_mono Finset.subset_union_left ((coordinatePartition (I ∪ I')).iseqv.symm c0))) hh.1
    have r2 : (x' t ⊔ coordinatePartition I') ω₁ ω' :=
      (x' t ⊔ coordinatePartition I').iseqv.trans ((le_sup_right : coordinatePartition I' ≤ _)
        (coord_mono Finset.subset_union_right ((coordinatePartition (I ∪ I')).iseqv.symm c0))) hh.2
    have o1 : outsidePartition (I ∪ I') ω₁ ω' := out_apply fun n hn => if_neg hn
    have m := core hd (h.neg t ht) (h'.neg t ht) ⟨⟨r1, r2⟩, o1⟩
    exact (x t ⊔ x' t ⊔ coordinatePartition (I ∪ I')).iseqv.trans ((le_sup_right : coordinatePartition (I ∪ I') ≤ _) c0)
      ((le_sup_left : x t ⊔ x' t ≤ _) m)
  · rw [if_neg ht]
    have p1 := h.pos t (lt_of_not_ge ht)
    have p2 := h'.pos t (lt_of_not_ge ht)
    rw [sup_eq_left.2 (le_inf ((coord_mono Finset.subset_union_left).trans p1)
        ((coord_mono Finset.subset_union_right).trans p2)), sup_eq_left.2 p1, sup_eq_left.2 p2]

/-- **The entropy-profile pairing is additive over disjoint blocks** (ours; release `unionEqAdd_3`). -/
theorem profAdd_own : OwnAbc.S07G1.Gauss.ProfAdd := by
  intro I I' x x' h h' hd
  have pe := prof h
  have pf := prof h'
  have pg := prof (addOn_gen h h' hd)
  have hg : ∀ t, ep (I ∪ I') (x.add x') t = ep I x t + ep I' x' t := fun t =>
    (congrArg (partitionEntropy (I ∪ I')) (restrict_add h h' hd t)).trans
      (ent_add hd le_sup_right le_sup_right)
  exact pair_add pe pf pg hg

end OwnAbc.S07G1.AddOwn

section Audit
open OwnAbc.S07G1.AddOwn
#g1_direct pair_add ent_add restrict_add profAdd_own
#g1_proof profAdd_own
end Audit
