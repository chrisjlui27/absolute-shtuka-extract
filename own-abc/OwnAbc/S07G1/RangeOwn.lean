import OwnAbc.S07G1.PathOwn

/-!
# Gaussian groundwork G9: the independence and range lemmas (ours)

The three renaming facts the flat and opposite-pair copies read, besides `IndepRenaming` (ours since G7):

* (PairDisj, release `MutuallyIndependent.pairwiseGtDisjoint`) mutually independent variables sit on pairwise
  disjoint blocks after one renaming: shifted copies on disjoint column ranges have the same joint law (product of
  block laws, by induction with `disjIndep_own`), and a renaming of the common block's cube carries the one tuple to the
  other (`transport`);
* (UniRange, release `IsUniformLocal.rangeIdentity`) and (Partner, release `isRatLeSqrt`): the G6 layers
  `rangeRep_of`, `partner_of` with their G7 leaves.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace OwnAbc.S07G1.RangeOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry MeasureTheory
open OwnAbc.S07G1.CylOwn OwnAbc.S07G1.HomogOwn OwnAbc.S07G1.LeafOwn OwnAbc.S07G1.SmallOwn OwnAbc.S07G1.PathOwn

/-- A copy of a variable on `U`, read off the block shifted by `M` columns. -/
def shc {Θ : Type} (Z : MixedSampleSpace → Θ) (U : Finset MixedAlphabetIndex) (M : ℕ) : MixedSampleSpace → Θ :=
  let ψ : MixedSampleSpace → Cube U := fun ω n => ω (sh M n)
  fun ω => Z (extendByZero U (ψ ω))

theorem shc_dep {Θ : Type} (Z : MixedSampleSpace → Θ) (U : Finset MixedAlphabetIndex) (M : ℕ) :
    DependsOn (shc Z U M) ((U.image (sh M) : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun _ _ hxy =>
  congrArg (fun a : Cube U => Z (extendByZero U a))
    (funext fun n => hxy _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ n.2)))

theorem shc_law {Θ : Type} {Z : MixedSampleSpace → Θ} {U : Finset MixedAlphabetIndex}
    (h : DependsOn Z (U : Set MixedAlphabetIndex)) (M : ℕ) (d : Θ) :
    eventProbability (fun ω => shc Z U M ω = d) = eventProbability (fun ω => Z ω = d) := by
  classical
  let J := U.image (sh M)
  let ψ : MixedSampleSpace → Cube U := fun ω n => ω (sh M n)
  have hψ : ∀ ω, ψ ω = shEquiv M U (res J ω) := fun ω => rfl
  let z : Cube U → Θ := fun a => Z (extendByZero U a)
  have setk : {ω | z (ψ ω) = d} = {ω | res J ω ∈ (Finset.univ.filter fun a => z a = d).map (shEquiv M U).symm.toEmbedding} :=
    Set.ext fun ω => by
      show z (ψ ω) = d ↔ res J ω ∈ (Finset.univ.filter fun a => z a = d).map (shEquiv M U).symm.toEmbedding
      rw [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter, hψ]
      exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  have setZ : {ω | Z ω = d} = {ω | res U ω ∈ Finset.univ.filter fun a => z a = d} :=
    Set.ext fun ω => by
      show Z ω = d ↔ res U ω ∈ Finset.univ.filter fun a => z a = d
      rw [Finset.mem_filter, ← factor h ω]
      exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  show productUniformMeasure.real {ω | z (ψ ω) = d} = productUniformMeasure.real {ω | Z ω = d}
  rw [setk, setZ, cyl, cyl, Finset.card_map, Fintype.card_congr (shEquiv M U)]

/-- Shifts by different multiples of a bound on the columns give disjoint blocks. -/
theorem sh_disj {U : Finset MixedAlphabetIndex} {L a b : ℕ} (hU : ∀ n ∈ U, (show ℕ × ℕ from n).2 < L)
    (hab : a ≠ b) : Disjoint (U.image (sh (L * a))) (U.image (sh (L * b))) := by
  refine Finset.disjoint_left.2 fun m hm hm' => hab ?_
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
  obtain ⟨n', hn', e⟩ := Finset.mem_image.1 hm'
  have e2 : (show ℕ × ℕ from n').2 + L * b = (show ℕ × ℕ from n).2 + L * a :=
    congrArg (fun x : MixedAlphabetIndex => (show ℕ × ℕ from x).2) e
  have h1 := hU n hn
  have h2 := hU n' hn'
  have L0 : 0 < L := by omega
  have := congrArg (· / L) e2
  simp only at this
  rw [Nat.add_mul_div_left _ _ L0, Nat.add_mul_div_left _ _ L0, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
    zero_add, zero_add] at this
  exact this.symm

theorem ep_iff {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : eventProbability A = eventProbability B := by
  have e : A = B := funext fun ω => propext (h ω)
  rw [e]

/-- **Variables on pairwise disjoint blocks are mutually independent** (ours). -/
theorem prod_law {σ : Type} [DecidableEq σ] {Γ : σ → Type} {k : ∀ α, MixedSampleSpace → Γ α}
    {J : σ → Finset MixedAlphabetIndex} (hd : Pairwise fun α β => Disjoint (J α) (J β))
    (hk : ∀ α, DependsOn (k α) (J α : Set MixedAlphabetIndex)) (c : ∀ α, Γ α) (s : Finset σ) :
    eventProbability (fun ω => ∀ α ∈ s, k α ω = c α) = ∏ α ∈ s, eventProbability (fun ω => k α ω = c α) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have e : {ω : MixedSampleSpace | ∀ α ∈ (∅ : Finset σ), k α ω = c α} = Set.univ :=
      Set.eq_univ_of_forall fun ω α h => absurd h (Finset.notMem_empty α)
    show productUniformMeasure.real {ω | ∀ α ∈ (∅ : Finset σ), k α ω = c α} = 1
    rw [e, probReal_univ]
  | insert a s ha ih =>
    let Z' : MixedSampleSpace → ((α : s) → Γ α) := fun ω α => k α ω
    have dep : DependsOn Z' ((s.biUnion J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun x y hxy =>
      funext fun α => hk α fun n hn => hxy n (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨α, α.2, Finset.mem_coe.1 hn⟩))
    have disj : Disjoint (J a) (s.biUnion J) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun β hβ => hd fun e => ha (e ▸ hβ)
    have ind := disjIndep_own (hk a) dep disj
    have e1 : eventProbability (fun ω => ∀ α ∈ insert a s, k α ω = c α) =
        eventProbability (fun ω => k a ω = c a ∧ Z' ω = fun α : s => c α) := ep_iff fun ω => by
      refine ⟨fun h => ⟨h a (Finset.mem_insert_self a s), funext fun α => h α (Finset.mem_insert_of_mem α.2)⟩,
        fun h α hα => ?_⟩
      rcases Finset.mem_insert.1 hα with rfl | hα
      · exact h.1
      · exact congrFun h.2 ⟨α, hα⟩
    have e2 : eventProbability (fun ω => Z' ω = fun α : s => c α) = eventProbability (fun ω => ∀ α ∈ s, k α ω = c α) :=
      ep_iff fun ω => ⟨fun h α hα => congrFun h ⟨α, hα⟩, fun h => funext fun α => h α α.2⟩
    rw [e1, ind.2.2, e2, ih, Finset.prod_insert ha]

/-- **Mutually independent variables sit on pairwise disjoint blocks after one renaming** (ours; release
`MutuallyIndependent.pairwiseGtDisjoint`). -/
theorem pairDisj_own : OwnAbc.S07G1.Orth.PairDisj := by
  intro σ _ Γ Z h
  classical
  choose I hI using h.1
  let U : Finset MixedAlphabetIndex := Finset.univ.biUnion I
  have hU : ∀ α, DependsOn (Z α) (U : Set MixedAlphabetIndex) := fun α =>
    (hI α).mono fun n hn => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨α, Finset.mem_univ _, Finset.mem_coe.1 hn⟩)
  let L := U.sup (fun n => (show ℕ × ℕ from n).2) + 1
  have hL : ∀ n ∈ U, (show ℕ × ℕ from n).2 < L := fun n hn =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun n => (show ℕ × ℕ from n).2) hn)
  let e : σ → ℕ := fun α => (Fintype.equivFin σ α : ℕ)
  have inj : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin σ).injective
  let J : σ → Finset MixedAlphabetIndex := fun α => U.image (sh (L * e α))
  let k : ∀ α, MixedSampleSpace → Γ α := fun α => shc (Z α) U (L * e α)
  have hd : Pairwise fun α β => Disjoint (J α) (J β) := fun α β ne => sh_disj hL fun h => ne (inj h)
  have hk : ∀ α, DependsOn (k α) (J α : Set MixedAlphabetIndex) := fun α => shc_dep (Z α) U (L * e α)
  let K : Finset MixedAlphabetIndex := U ∪ Finset.univ.biUnion J
  have dV : DependsOn (fun ω α => Z α ω) (K : Set MixedAlphabetIndex) := fun x y hxy =>
    funext fun α => hU α fun n hn => hxy n (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hn)))
  have dW : DependsOn (fun ω α => k α ω) (K : Set MixedAlphabetIndex) := fun x y hxy =>
    funext fun α => hk α fun n hn => hxy n (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨α, Finset.mem_univ _, Finset.mem_coe.1 hn⟩)))
  obtain ⟨τ, hτ⟩ := transport dW dV fun c => by
    have a1 : eventProbability (fun ω => (fun α => k α ω) = c) = eventProbability (fun ω => ∀ α ∈ Finset.univ, k α ω = c α) :=
      ep_iff fun ω => ⟨fun h α _ => congrFun h α, fun h => funext fun α => h α (Finset.mem_univ α)⟩
    have a2 : eventProbability (fun ω => (fun α => Z α ω) = c) = eventProbability (fun ω => ∀ α, Z α ω = c α) :=
      ep_iff fun ω => ⟨fun h α => congrFun h α, fun h => funext h⟩
    rw [a1, a2, prod_law hd hk c Finset.univ, h.2 c]
    exact Finset.prod_congr rfl fun α _ => shc_law (hU α) (L * e α) (c α)
  refine ⟨ren K τ.symm, J, hd, fun α => ?_⟩
  have : moveVar (ren K τ.symm) (Z α) = k α := funext fun ω => congrFun (hτ ω) α
  rw [this]
  exact hk α

/-- **A uniform variable independent of `Z` is a renamed block with `Z` off it** (ours; release
`IsUniformLocal.rangeIdentity`). -/
theorem uniRange_own : OwnAbc.S07G1.Orth.UniRange := fun hE h =>
  OwnAbc.S07G1.SplitOwn.rangeRep_of OwnAbc.S07G1.CylOwn.freshUniform_own homog_own disjIndep_own isDep_own locPair_own
    disjLocSet_own moveLocSet_own hE h

/-- **A uniform independent partner** (ours; release `isRatLeSqrt`). -/
theorem partner_own : OwnAbc.S07G1.Orth.Partner := fun Γ _ _ _ _ h =>
  OwnAbc.S07G1.SplitOwn.partner_of OwnAbc.S07G1.CylOwn.freshUniform_own disjIndep_own isDep_own Γ h

/-- The additivity leaf through the release copy, with our range lemmas. -/
theorem additiveFrom_g9 : OwnAbc.S07G1.Opp.AdditiveFrom := by
  intro p _ W _ f Γ _ E hE x y hx hy
  exact ArithmeticProofFramework.ResidueGeometry.G3Copy.matrixIdentity74C partner_own uniRange_own hE hx hy

end OwnAbc.S07G1.RangeOwn

section Audit
open OwnAbc.S07G1.RangeOwn
#g1_direct pairDisj_own uniRange_own partner_own additiveFrom_g9
#g1_proof pairDisj_own uniRange_own partner_own additiveFrom_g9
end Audit
