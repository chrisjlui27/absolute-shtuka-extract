import OwnAbc.S07G1.Assemble9

/-!
# Gaussian groundwork G7f: probability leaves of the digit model from scratch

Everything here is the block law `cyl` plus counting: a bijection of a uniform variable is uniform, the first
coordinate of a uniform pair is uniform, and a uniform pair is independent (`pairUniform_own`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace OwnAbc.S07G1.ProbOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry MeasureTheory
open OwnAbc.S07G1.CylOwn OwnAbc.S07G1.LeafOwn OwnAbc.S07G1.HomogOwn OwnAbc.S07G1.SmallOwn OwnAbc.S07G1.UnifOwn

/-- A bijective function of a block is uniform. -/
theorem uniform_of_cube {Γ : Type} [Fintype Γ] {J : Finset MixedAlphabetIndex} {E : MixedSampleSpace → Γ}
    (f : Cube J ≃ Γ) (hE : ∀ ω, E ω = f (res J ω)) : IsUniformLocal E := by
  refine ⟨⟨J, fun x y h => by rw [hE x, hE y]; exact congrArg f (funext fun n => h n.1 (Finset.mem_coe.2 n.2))⟩,
    fun c => ?_⟩
  have e : {ω | E ω = c} = {ω | res J ω ∈ ({f.symm c} : Finset (Cube J))} :=
    Set.ext fun ω => by
      show E ω = c ↔ res J ω ∈ ({f.symm c} : Finset (Cube J))
      rw [hE, Finset.mem_singleton, f.apply_eq_iff_eq_symm_apply]
  show productUniformMeasure.real {ω | E ω = c} = _
  rw [e, cyl, Finset.card_singleton, Fintype.card_congr f, Nat.cast_one]

/-- An injective function between equal-size types keeps a variable uniform. -/
theorem uniform_inj {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E)
    (f : Γ → Δ) (inj : Function.Injective f) (card : Fintype.card Γ = Fintype.card Δ) :
    IsUniformLocal (fun ω => f (E ω)) :=
  uniform_equiv hE (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, card⟩))

theorem card_digits (p : ℕ) [Fact p.Prime] (T : Finset ℕ) : Fintype.card (T → ZMod p) = p ^ T.card := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]

theorem zcard (p : ℕ) [Fact p.Prime] (j : ℕ) : Fintype.card (ZMod (p ^ j)) = p ^ j := ZMod.card _

/-- **The digit vector of a uniform residue is uniform** (ours; release `zModGt`). -/
theorem digitsUniform_own : OwnAbc.S07G1.Flats.DigitsUniform := by
  intro p _ j E hE
  exact uniform_inj hE (fun x (i : Fin j) => digitAt p i x)
    (fun x y e => digitExt_own fun i hi => congrFun e ⟨i, hi⟩)
    (by rw [zcard, Fintype.card_fun, ZMod.card, Fintype.card_fin])

/-- **A digit of a uniform residue is uniform** (ours; release `zMod_17`). -/
theorem digitUniform_own : OwnAbc.S07R5Pyth.Pyth.DigitUniform := by
  intro p _ j E hE i hi
  have hs : ({i} : Finset ℕ) ⊆ Finset.range j := Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi)
  have u := uniform_inj hE (fun x => (digitAt p i x, fun l : (Finset.range j \ {i} : Finset ℕ) => digitAt p l x))
    (fun x y e => digitExt_own fun l hl => by
      by_cases h : l = i
      · subst h; exact congrArg Prod.fst e
      · exact congrFun (congrArg Prod.snd e) ⟨l, Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hl, Finset.notMem_singleton.2 h⟩⟩)
    (by
      have h := Finset.card_sdiff_add_card_eq_card hs
      rw [Finset.card_range, Finset.card_singleton] at h
      rw [zcard, Fintype.card_prod, card_digits, ZMod.card]
      nth_rewrite 1 [← h]
      rw [pow_succ, mul_comm])
  exact (pairUniform_own.1 u).1

/-- **Two digits of a uniform residue are independent** (ours; release `indepZMod_2`). -/
theorem pairIndep_own : OwnAbc.S07G1.Digit.PairIndep := by
  intro p _ j E hE i k hi hk hik
  have hs : ({i, k} : Finset ℕ) ⊆ Finset.range j := by
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact Finset.mem_range.2 hi
    · rw [Finset.mem_singleton.1 hl]; exact Finset.mem_range.2 hk
  have u := uniform_inj hE
    (fun x => ((digitAt p i x, digitAt p k x), fun l : (Finset.range j \ {i, k} : Finset ℕ) => digitAt p l x))
    (fun x y e => digitExt_own fun l hl => by
      by_cases h1 : l = i
      · subst h1; exact congrArg (fun z => z.1.1) e
      by_cases h2 : l = k
      · subst h2; exact congrArg (fun z => z.1.2) e
      exact congrFun (congrArg Prod.snd e) ⟨l, Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hl, by
        rw [Finset.mem_insert, Finset.mem_singleton]; exact fun h => h.elim h1 h2⟩⟩)
    (by
      have h := Finset.card_sdiff_add_card_eq_card hs
      rw [Finset.card_range, Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; exact hik),
        Finset.card_singleton] at h
      rw [zcard, Fintype.card_prod, Fintype.card_prod, card_digits, ZMod.card]
      nth_rewrite 1 [← h]
      rw [pow_add, pow_succ, pow_one, mul_comm])
  exact ((pairUniform_own.1 ((pairUniform_own.1 u).1)).2.2 : _)

/-- **A digit is independent of a disjoint digit group** (ours; release `digitBlockIndep`). -/
theorem digitBlockIndep_own : OwnAbc.S07R5Pyth.Pyth.DigitBlockIndep := by
  intro p _ j E hE a s has hs
  have u := uniform_inj hE
    (fun x => ((digitAt p a x, fun l : s => digitAt p l x),
      fun l : (Finset.range j \ insert a s : Finset ℕ) => digitAt p l x))
    (fun x y e => digitExt_own fun l hl => by
      by_cases h1 : l = a
      · subst h1; exact congrArg (fun z => z.1.1) e
      by_cases h2 : l ∈ s
      · exact congrFun (congrArg (fun z => z.1.2) e) ⟨l, h2⟩
      exact congrFun (congrArg Prod.snd e) ⟨l, Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hl, by
        rw [Finset.mem_insert]; exact fun h => h.elim h1 h2⟩⟩)
    (by
      have h := Finset.card_sdiff_add_card_eq_card hs
      rw [Finset.card_range, Finset.card_insert_of_notMem has] at h
      rw [zcard, Fintype.card_prod, Fintype.card_prod, card_digits, card_digits, ZMod.card]
      nth_rewrite 1 [← h]
      rw [pow_add, pow_succ, mul_comm (p ^ s.card) p, mul_comm])
  exact ((pairUniform_own.1 ((pairUniform_own.1 u).1)).2.2 : _)

/-- **Jointly uniform ⇒ mutually independent** (ours; release `iffCardSubmoduleIndep`). -/
theorem uniformIndep_own : OwnAbc.S07G1.Flats.UniformIndep := by
  intro σ _ _ Γ _ E h
  have marg1 : ∀ α, IsUniformLocal (E α) := fun α =>
    (pairUniform_own.1 (uniform_equiv h (Equiv.piSplitAt α Γ))).1
  refine ⟨fun α => (marg1 α).1, fun c => ?_⟩
  have e : {ω | ∀ α, E α ω = c α} = {ω | (fun α => E α ω) = c} := Set.ext fun ω => funext_iff.symm
  have hm : ∀ α, productUniformMeasure.real {ω | E α ω = c α} = 1 / Fintype.card (Γ α) := fun α => (marg1 α).2 (c α)
  show productUniformMeasure.real {ω | ∀ α, E α ω = c α} = ∏ α, productUniformMeasure.real {ω | E α ω = c α}
  rw [e, show productUniformMeasure.real {ω | (fun α => E α ω) = c} = 1 / Fintype.card (∀ α, Γ α) from h.2 c,
    Finset.prod_congr rfl fun α _ => hm α,
    Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib,
    Finset.prod_const_one]

/-- **A coordinate digit is uniform** (ours; release `coordInProof17C`). -/
theorem coordUniform_own : OwnAbc.S07G1.MeasOwn.CoordUniform := by
  intro p hp n
  have p2 : 2 ≤ p := hp.out.two_le
  let J : Finset MixedAlphabetIndex := {coordIndex p n}
  have mem : coordIndex p n ∈ J := Finset.mem_singleton_self _
  let f : Cube J → ZMod p := fun a => ((a ⟨coordIndex p n, mem⟩ : ℕ) : ZMod p)
  have size : CoordinateAlphabet.size (coordIndex p n) = p := by
    show p - 2 + 2 = p
    omega
  have inj : Function.Injective f := fun a b e => funext fun m => by
    have hm : (m : MixedAlphabetIndex) = coordIndex p n := Finset.mem_singleton.1 m.2
    have hm' : m = ⟨coordIndex p n, mem⟩ := Subtype.ext hm
    subst hm'
    have := (ZMod.natCast_eq_natCast_iff' _ _ p).1 e
    rw [Nat.mod_eq_of_lt ((a ⟨coordIndex p n, mem⟩).isLt.trans_eq size), Nat.mod_eq_of_lt ((b ⟨coordIndex p n, mem⟩).isLt.trans_eq size)] at this
    exact Fin.ext this
  have card : Fintype.card (Cube J) = Fintype.card (ZMod p) := by
    rw [ZMod.card, Fintype.card_pi, Finset.prod_coe_sort J fun n => Fintype.card (Fin (CoordinateAlphabet.size n)),
      Finset.prod_singleton, Fintype.card_fin, size]
  exact uniform_of_cube (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, card⟩))
    fun ω => rfl

/-- **A uniform digit has entropy `log p`** (ours; release `IsUniformLocal.H`). -/
theorem uniformEnt_own : OwnAbc.S07G1.MeasOwn.UniformEnt := by
  intro p hp
  have u := coordUniform_own (p := p) 0
  show ∑ᶠ c : ZMod p, Real.negMulLog (eventProbability fun ω => coordVar p 0 ω = c) = Real.log p
  rw [finsum_congr fun c => congrArg Real.negMulLog (u.2 c), finsum_eq_sum_of_fintype, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, Real.negMulLog, one_div, Real.log_inv]
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  field_simp

/-- **Renaming keeps a variable local** (ours; release `Loc.locInProof`). -/
theorem moveLoc_own : OwnAbc.S07G1.Pair.MoveLoc := by
  intro Γ Z ⟨I, hI⟩ g
  obtain ⟨K, hK⟩ := (g.2 : IsRenaming g.1)
  refine ⟨I ∪ K, fun a b hab => hI fun n hn => ?_⟩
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

end OwnAbc.S07G1.ProbOwn

section Audit
open OwnAbc.S07G1.ProbOwn
#g1_direct digitsUniform_own digitUniform_own pairIndep_own digitBlockIndep_own uniformIndep_own coordUniform_own uniformEnt_own moveLoc_own
#g1_proof digitsUniform_own digitUniform_own pairIndep_own digitBlockIndep_own uniformIndep_own coordUniform_own uniformEnt_own moveLoc_own
end Audit
