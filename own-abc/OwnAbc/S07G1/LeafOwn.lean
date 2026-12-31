import OwnAbc.S07G1.SplitOwn

/-!
# Gaussian groundwork G7a: leaves proved from scratch (Mathlib only)

* `disjIndep_own`: variables on disjoint coordinate blocks are independent: the coordinates of the product measure
  are independent (Mathlib `iIndepFun_infinitePi`), and a variable on a block factors through that block.
* `locPair_own`, `unionKer_own`, `isDep_own`: partition bookkeeping, by unfolding the definitions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace OwnAbc.S07G1.LeafOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry MeasureTheory
open OwnAbc.S07G1.SplitOwn

/-- A variable on `I` is determined by its restriction to `I`. -/
theorem factor {Γ : Type} {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex}
    (h : DependsOn Z (I : Set MixedAlphabetIndex)) (ω : MixedSampleSpace) :
    Z (extendByZero I fun n : I => ω n) = Z ω :=
  h fun n hn => by
    show (if h : n ∈ I then ω n else 0) = ω n
    rw [dif_pos (Finset.mem_coe.1 hn)]

/-- **Variables on disjoint blocks are independent** (ours; release `indepInProof`). -/
theorem disjIndep_own : DisjIndep := by
  intro Γ Δ Z Z' I I' h h' hd
  refine ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => ?_⟩
  have coords : ProbabilityTheory.iIndepFun (fun n (ω : MixedSampleSpace) => ω n) productUniformMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have ind := (coords.indepFun_finset I I' hd measurable_pi_apply).measure_inter_preimage_eq_mul
    {x | Z (extendByZero I x) = c} {x | Z' (extendByZero I' x) = z} MeasurableSet.of_discrete MeasurableSet.of_discrete
  have e : (fun (ω : MixedSampleSpace) (n : I) => ω n) ⁻¹' {x | Z (extendByZero I x) = c} = {ω | Z ω = c} :=
    Set.ext fun ω => by
      show Z (extendByZero I fun n : I => ω n) = c ↔ Z ω = c
      rw [factor h]
  have e' : (fun (ω : MixedSampleSpace) (n : I') => ω n) ⁻¹' {x | Z' (extendByZero I' x) = z} = {ω | Z' ω = z} :=
    Set.ext fun ω => by
      show Z' (extendByZero I' fun n : I' => ω n) = z ↔ Z' ω = z
      rw [factor h']
  rw [e, e'] at ind
  exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul

/-- **A pair of local variables is local** (ours; release `Loc.evalEqZero`). -/
theorem locPair_own : LocPair := by
  intro Γ Δ Z Z' ⟨I, h⟩ ⟨I', h'⟩
  refine ⟨I ∪ I', fun x y e => Prod.ext (h fun n hn => e n ?_) (h' fun n hn => e n ?_)⟩
  · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hn))
  · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hn))

/-- **The coordinate partition of a union is the meet** (ours; release `valuationBoundIdentity_3`). -/
theorem unionKer_own : UnionKer := by
  intro I J
  refine Setoid.ext fun a b => ?_
  show (fun n : ↥(I ∪ J) => a n) = (fun n : ↥(I ∪ J) => b n) ↔ (fun n : I => a n) = (fun n : I => b n) ∧ (fun n : J => a n) = (fun n : J => b n)
  simp only [funext_iff, Subtype.forall, Finset.mem_union]
  exact ⟨fun h => ⟨fun n hn => h n (.inl hn), fun n hn => h n (.inr hn)⟩, fun h n hn => hn.elim (h.1 n) (h.2 n)⟩

/-- **A coordinate-block variable depends only on its block** (ours; release `dependsOnInProof_2`). -/
theorem isDep_own : IsDep := by
  intro Γ J E h x y hxy
  have c : (FamElimInrDepNilData.cardLeMul J).existsArithmeticAbelianHeights x y :=
    show (fun n : J => x n) = (fun n : J => y n) from funext fun n => hxy n.1 (Finset.mem_coe.2 n.2)
  rw [← (show Setoid.ker E = _ from h)] at c
  exact c

end OwnAbc.S07G1.LeafOwn

section Audit
open OwnAbc.S07G1.LeafOwn
#g1_direct disjIndep_own locPair_own unionKer_own isDep_own
#g1_proof disjIndep_own locPair_own unionKer_own isDep_own
end Audit
