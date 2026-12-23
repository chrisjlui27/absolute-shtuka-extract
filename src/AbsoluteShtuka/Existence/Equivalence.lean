module

public import P.Framework.TensorValuations.LiouvilleFlats.NonemptyLiouvilleFlatCertificate
public import P.Framework.TensorValuations.DyadicCycleApproximation.HspanCond2

/-!
# The dyadic cycle lower bound is equivalent to the existence of a flat

Both directions are already in the release:
* `DyadicCycleLowerBound.maxConditionMemUniv` and `MaxCondition_2.finsuppEqAdd` give a flat from the bound;
* `notPosHdiam` shows that without the bound there is no flat for the polynomial class `memConst`.

The only new ingredient is that monotonicity for the class `memUniv` (every threshold function) implies
monotonicity for the class `memConst` (polynomial thresholds), because `memConst.mem ⊆ memUniv.mem = univ`.
None of the proofs below uses `dyadicCycleLowerBound` itself (checked with `#print axioms` and a closure walk).
-/

@[expose] public section

namespace ArithmeticProofFramework

open ForAllDataTranscendentalCondition

/-- Approximability with an arbitrary threshold class implies approximability with every larger class. -/
theorem MemExpCondition.mono_class {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] {O O' : MemConstMaxMaxData} (hO : O.mem ⊆ O'.mem) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : MemExpCondition O S T) : MemExpCondition O' S T := fun η hη => by
  obtain ⟨n₀, hn₀, H⟩ := h η hη
  exact ⟨n₀, hO hn₀, H⟩

/-- Monotonicity for a larger threshold class implies monotonicity for a smaller one. -/
theorem TensorValuation.distLeAdd_mono_class {P : Type} {F : TensorValuation P} {O O' : MemConstMaxMaxData}
    (hO : O.mem ⊆ O'.mem) (h : F.distLeAdd O') : F.distLeAdd O := by
  intro V X Y _ _ _ _ S T y hS hT hS0 hT0 hST
  exact h S T y hS hT hS0 hT0 (hST.mono_class hO)

theorem memConst_mem_subset_memUniv : memConst.mem ⊆ MemConstMaxMaxData.memUniv.mem := fun _ _ => trivial

theorem FlatCondition_2.memConst_of_memUniv (h : FlatConditionMemUnivCondition) : FlatCondition_2 memConst := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, TensorValuation.distLeAdd_mono_class memConst_mem_subset_memUniv hF⟩

theorem MaxCondition_2.memConst_of_memUniv (h : MaxCondition_2 MemConstMaxMaxData.memUniv) : MaxCondition_2 memConst := by
  obtain ⟨F, hF, hd⟩ := h
  exact ⟨F, TensorValuation.distLeAdd_mono_class memConst_mem_subset_memUniv hF, hd⟩

/-- **Existence equivalence.** The dyadic cycle lower bound holds iff a 4-point non-tree valuation exists,
iff a flat exists, for either threshold class. -/
theorem dyadicCycleLowerBound_tfae :
    List.TFAE [DyadicCycleLowerBound,
      MaxCondition_2 MemConstMaxMaxData.memUniv,
      FlatCondition_2 MemConstMaxMaxData.memUniv,
      MaxCondition_2 memConst,
      FlatCondition_2 memConst] := by
  tfae_have 1 → 2 := DyadicCycleLowerBound.maxConditionMemUniv
  tfae_have 2 → 3 := MaxCondition_2.finsuppEqAdd
  tfae_have 2 → 4 := MaxCondition_2.memConst_of_memUniv
  tfae_have 4 → 5 := MaxCondition_2.finsuppEqAdd
  tfae_have 3 → 5 := FlatCondition_2.memConst_of_memUniv
  tfae_have 5 → 1 := fun h => by
    by_contra hLB
    exact notPosHdiam hLB h
  tfae_finish

/-- The headline form: the dyadic cycle lower bound holds iff a (`memUniv`-monotone) flat exists. -/
theorem dyadicCycleLowerBound_iff_exists_flat : DyadicCycleLowerBound ↔ ∃ F : Flat, F.MemUnivCondition :=
  ⟨fun h => h.maxConditionMemUniv.finsuppEqAdd,
    fun h => by_contra fun hLB => notPosHdiam hLB (FlatCondition_2.memConst_of_memUniv h)⟩

/-- A flat yields a Liouville flat certificate, the input of the rest of the existence chain. -/
theorem nonempty_liouvilleFlatCertificate_of_exists_flat (h : FlatConditionMemUnivCondition) :
    Nonempty LiouvilleFlatCertificate :=
  FlatCondition_2.flatCondition h

end ArithmeticProofFramework
