import OwnAbc.S07G1.SmallOwn

/-!
# Gaussian groundwork G7e: uniform pairs and digit groups from scratch

* `pairUniform_own`: a pair is uniform iff both coordinates are uniform and independent (marginals by summing).
* `digitsUnif_own`: the two digit groups of a uniform residue form a uniform pair (a bijection of a uniform variable).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace OwnAbc.S07G1.UnifOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry MeasureTheory
open OwnAbc.S07G1.CylOwn OwnAbc.S07G1.LeafOwn OwnAbc.S07G1.HomogOwn OwnAbc.S07G1.SmallOwn

/-- The product measure is a probability measure (stated directly, not through the release instance). -/
instance (priority := high) probOwn : IsProbabilityMeasure productUniformMeasure :=
  show IsProbabilityMeasure (Measure.infinitePi fun m : MixedAlphabetIndex =>
    (PMF.uniformOfFintype (Fin (CoordinateAlphabet.size m))).toMeasure) from inferInstance

theorem measurable_of_dep {Θ : Type} {Z : MixedSampleSpace → Θ} {K : Finset MixedAlphabetIndex}
    (h : DependsOn Z (K : Set MixedAlphabetIndex)) (S : Set Θ) : MeasurableSet {ω | Z ω ∈ S} := by
  have e : {ω | Z ω ∈ S} = res K ⁻¹' {a | Z (extendByZero K a) ∈ S} := Set.ext fun ω => by
    show Z ω ∈ S ↔ Z (extendByZero K (res K ω)) ∈ S
    rw [show Z (extendByZero K (res K ω)) = Z ω from factor h ω]
  rw [e]
  exact res_measurable K MeasurableSet.of_discrete

/-- Marginal of a local pair. -/
theorem marg {Γ Δ : Type} [Fintype Δ] {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ}
    (h : Loc (pairVariables E E')) (c : Γ) :
    eventProbability (fun ω => E ω = c) = ∑ d : Δ, eventProbability (fun ω => pairVariables E E' ω = (c, d)) := by
  obtain ⟨K, hK⟩ := h
  have e : {ω | E ω = c} = ⋃ d ∈ (Finset.univ : Finset Δ), {ω | pairVariables E E' ω = (c, d)} :=
    Set.ext fun ω => by
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Prod.ext_iff]
      exact ⟨fun h => ⟨E' ω, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  show productUniformMeasure.real {ω | E ω = c} = ∑ d : Δ, productUniformMeasure.real {ω | pairVariables E E' ω = (c, d)}
  rw [e, measureReal_biUnion_finset]
  · exact fun d _ d' _ hne => Set.disjoint_left.2 fun ω h1 h2 =>
      hne ((congrArg Prod.snd (show _ = (c, d) from h1)).symm.trans (congrArg Prod.snd (show _ = (c, d') from h2)))
  · exact fun d _ => measurable_of_dep hK {(c, d)}

/-- **A pair is uniform iff its coordinates are uniform and independent** (ours; release `indepIff`). -/
theorem pairUniform_own : OwnAbc.S07G1.SplitOwn.PairUniform := by
  intro Γ Δ _ _ E E'
  have card : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  have joint : ∀ c d, eventProbability (fun ω => E ω = c ∧ E' ω = d) =
      eventProbability (fun ω => pairVariables E E' ω = (c, d)) := fun c d => by
    show productUniformMeasure.real {ω | E ω = c ∧ E' ω = d} = productUniformMeasure.real {ω | (E ω, E' ω) = (c, d)}
    simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨K, hK⟩, hu⟩
    have h1 : IsUniformLocal E := ⟨⟨K, fun x y hxy => congrArg Prod.fst (hK hxy)⟩, fun c => by
      rw [marg ⟨K, hK⟩ c, Finset.sum_congr rfl fun d _ => hu (c, d), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card]
      have : Nonempty Δ := ⟨E' 0⟩
      have : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      field_simp⟩
    have h2 : IsUniformLocal E' := ⟨⟨K, fun x y hxy => congrArg Prod.snd (hK hxy)⟩, fun d => by
      have hm : Loc (pairVariables E' E) := ⟨K, fun x y hxy => Prod.ext (congrArg Prod.snd (hK hxy)) (congrArg Prod.fst (hK hxy))⟩
      rw [marg hm d]
      have : ∀ c, eventProbability (fun ω => pairVariables E' E ω = (d, c)) = 1 / Fintype.card (Γ × Δ) := fun c => by
        rw [← hu (c, d)]
        show productUniformMeasure.real {ω | (E' ω, E ω) = (d, c)} = productUniformMeasure.real {ω | (E ω, E' ω) = (c, d)}
        simp only [Prod.mk.injEq, and_comm]
      rw [Finset.sum_congr rfl fun c _ => this c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card]
      have : Nonempty Γ := ⟨E 0⟩
      have : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      field_simp⟩
    refine ⟨h1, h2, h1.1, h2.1, fun c d => ?_⟩
    rw [joint, hu (c, d), h1.2, h2.2, card]
  · rintro ⟨h1, h2, h⟩
    refine ⟨locPair_own h1.1 h2.1, fun cd => ?_⟩
    rw [← joint, h.2.2, h1.2, h2.2, card]

/-- A bijection of a uniform local variable is uniform local. -/
theorem uniform_equiv {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E)
    (f : Γ ≃ Δ) : IsUniformLocal (fun ω => f (E ω)) := by
  obtain ⟨⟨K, hK⟩, hu⟩ := hE
  refine ⟨⟨K, fun x y hxy => congrArg f (hK hxy)⟩, fun c => ?_⟩
  have e : {ω | f (E ω) = c} = {ω | E ω = f.symm c} := Set.ext fun ω => f.apply_eq_iff_eq_symm_apply
  show productUniformMeasure.real {ω | f (E ω) = c} = _
  rw [e, Fintype.card_congr f.symm]
  exact hu _

/-- **The two digit groups of a uniform residue form a uniform pair** (ours; release `zModRange`). -/
theorem digitsUnif_own : OwnAbc.S07G1.SplitOwn.DigitsUnif := by
  intro p hp j E s hE hs
  have pp : 0 < p := hp.out.pos
  have : NeZero (p ^ j) := ⟨(pow_pos pp j).ne'⟩
  let f : ZMod (p ^ j) → (s → ZMod p) × ((Finset.range j \ s : Finset ℕ) → ZMod p) :=
    fun x => (fun i => digitAt p i x, fun i => digitAt p i x)
  have inj : Function.Injective f := fun x y e => digitExt_own fun i hi => by
    by_cases h : i ∈ s
    · exact congrFun (congrArg Prod.fst e) ⟨i, h⟩
    · exact congrFun (congrArg Prod.snd e) ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hi, h⟩⟩
  have hcard : Fintype.card (ZMod (p ^ j)) = Fintype.card ((s → ZMod p) × ((Finset.range j \ s : Finset ℕ) → ZMod p)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe,
      Fintype.card_coe, ← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hs, Finset.card_range]
  exact uniform_equiv hE (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, hcard⟩))

end OwnAbc.S07G1.UnifOwn

section Audit
open OwnAbc.S07G1.UnifOwn
#g1_direct pairUniform_own digitsUnif_own
#g1_proof pairUniform_own digitsUnif_own
end Audit
