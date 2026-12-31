import OwnAbc.S07G1.FlatOwn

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
open ArithmeticProofFramework ArithmeticProofFramework.PartitionPath

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

theorem coord_mono {I J : Finset N} (h : I ⊆ J) : coordinatePartition J ≤ coordinatePartition I :=
  fun ω ω' (e : (fun n : J => ω n) = fun n : J => ω' n) =>
    show (fun n : I => ω n) = fun n : I => ω' n from funext fun n => congrFun e ⟨n.1, h n.2⟩

theorem out_mono {I J : Finset N} (h : I ⊆ J) : outsidePartition I ≤ outsidePartition J :=
  fun ω ω' (e : (fun n : {n // n ∉ I} => ω n) = fun n : {n // n ∉ I} => ω' n) =>
    show (fun n : {n // n ∉ J} => ω n) = fun n : {n // n ∉ J} => ω' n from
      funext fun n => congrFun e ⟨n.1, fun hn => n.2 (h hn)⟩

theorem out_le_coord {I I' : Finset N} (hd : Disjoint I I') : outsidePartition I' ≤ coordinatePartition I :=
  fun ω ω' (e : (fun n : {n // n ∉ I'} => ω n) = fun n : {n // n ∉ I'} => ω' n) =>
    show (fun n : I => ω n) = fun n : I => ω' n from
      funext fun n => congrFun e ⟨n.1, Finset.disjoint_left.1 hd n.2⟩

theorem coord_apply {I : Finset N} {ω ω' : SampleSpace N} (h : ∀ n ∈ I, ω n = ω' n) : coordinatePartition I ω ω' :=
  show (fun n : I => ω n) = fun n : I => ω' n from funext fun n => h n.1 n.2

theorem out_apply {I : Finset N} {ω ω' : SampleSpace N} (h : ∀ n ∉ I, ω n = ω' n) : outsidePartition I ω ω' :=
  show (fun n : {n // n ∉ I} => ω n) = fun n : {n // n ∉ I} => ω' n from funext fun n => h n.1 n.2

theorem out_get {I : Finset N} {ω ω' : SampleSpace N} (h : outsidePartition I ω ω') {n : N} (hn : n ∉ I) :
    ω n = ω' n :=
  congrFun (show (fun n : {n // n ∉ I} => ω n) = fun n : {n // n ∉ I} => ω' n from h) ⟨n, hn⟩

/-- the splice: `ω'` on `I`, `ω` elsewhere -/
def splice (I : Finset N) (ω ω' : SampleSpace N) : SampleSpace N := fun n => if n ∈ I then ω' n else ω n

theorem neg_le_out {x : PartitionPath N} {I : Finset N} (h : x.IsFiltrationOn I) {t : ℝ} (ht : t ≤ 0) :
    x t ≤ outsidePartition I := by
  rw [h.neg t ht]
  exact inf_le_right

/-- the negative part of a sum on disjoint blocks -/
theorem neg_add {A A' : SamplePartition N} {I I' : Finset N} (hd : Disjoint I I')
    (hA : A = (A ⊔ coordinatePartition I) ⊓ outsidePartition I)
    (hA' : A' = (A' ⊔ coordinatePartition I') ⊓ outsidePartition I') :
    A ⊔ A' = (A ⊔ A' ⊔ coordinatePartition (I ∪ I')) ⊓ outsidePartition (I ∪ I') := by
  have oA : A ≤ outsidePartition I := by rw [hA]; exact inf_le_right
  have oA' : A' ≤ outsidePartition I' := by rw [hA']; exact inf_le_right
  refine le_antisymm (le_inf le_sup_left (sup_le (oA.trans (out_mono Finset.subset_union_left))
    (oA'.trans (out_mono Finset.subset_union_right)))) ?_
  set R := A ⊔ coordinatePartition I
  set R' := A' ⊔ coordinatePartition I'
  have hR : A ⊔ A' ⊔ coordinatePartition (I ∪ I') ≤ R := sup_le (sup_le le_sup_left
    ((oA'.trans (out_le_coord hd)).trans le_sup_right)) ((coord_mono Finset.subset_union_left).trans le_sup_right)
  have hR' : A ⊔ A' ⊔ coordinatePartition (I ∪ I') ≤ R' := sup_le (sup_le
    ((oA.trans (out_le_coord hd.symm)).trans le_sup_right) le_sup_left)
    ((coord_mono Finset.subset_union_right).trans le_sup_right)
  intro ω ω' hω
  obtain ⟨h1, h2⟩ := hω
  have r : R ω ω' := hR h1
  have r' : R' ω ω' := hR' h1
  let ω'' := splice I ω ω'
  have c1 : coordinatePartition I ω'' ω' := coord_apply fun n hn => if_pos hn
  have c2 : coordinatePartition I' ω'' ω := coord_apply fun n hn => if_neg (Finset.disjoint_right.1 hd hn)
  have a1 : A ω ω'' := by
    rw [hA]
    refine ⟨R.iseqv.trans r (R.iseqv.symm ((le_sup_right : coordinatePartition I ≤ R) c1)), ?_⟩
    exact out_apply fun n hn => (if_neg hn).symm
  have a2 : A' ω'' ω' := by
    rw [hA']
    refine ⟨R'.iseqv.trans ((le_sup_right : coordinatePartition I' ≤ R') c2) r', ?_⟩
    refine out_apply fun n hn => ?_
    by_cases hI : n ∈ I
    · exact if_pos hI
    · exact (if_neg hI).trans (out_get h2 (by simp [hI, hn]))
  exact (A ⊔ A').iseqv.trans ((le_sup_left : A ≤ A ⊔ A') a1) ((le_sup_right : A' ≤ A ⊔ A') a2)

theorem addOn_gen {I I' : Finset N} {x x' : PartitionPath N} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : (x.add x').IsFiltrationOn (I ∪ I') := by
  have ev : ∀ t, (x.add x') t = if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [ev, ev]
    by_cases ha : a ≤ 0
    · rw [if_pos ha]
      by_cases hb : b ≤ 0
      · rw [if_pos hb]
        exact sup_le_sup (h.mono hab) (h'.mono hab)
      · rw [if_neg hb]
        have hb' : 0 < b := lt_of_not_ge hb
        exact le_inf (sup_le (h.mono hab) (((neg_le_out h' ha).trans (out_le_coord hd)).trans (h.pos b hb')))
          (sup_le (((neg_le_out h ha).trans (out_le_coord hd.symm)).trans (h'.pos b hb')) (h'.mono hab))
    · have hb : ¬ b ≤ 0 := fun hb => ha (hab.trans hb)
      rw [if_neg ha, if_neg hb]
      exact inf_le_inf (h.mono hab) (h'.mono hab)
  · refine ((((h.finite.prod h'.finite).image fun q : SamplePartition N × SamplePartition N => q.1 ⊔ q.2).union
      ((h.finite.prod h'.finite).image fun q : SamplePartition N × SamplePartition N => q.1 ⊓ q.2))).subset ?_
    rintro _ ⟨t, rfl⟩
    rw [ev]
    by_cases ht : t ≤ 0
    · rw [if_pos ht]
      exact Or.inl ⟨(x t, x' t), ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩, rfl⟩
    · rw [if_neg ht]
      exact Or.inr ⟨(x t, x' t), ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩, rfl⟩
  · intro t
    obtain ⟨ε, hε, he⟩ := h.left t
    obtain ⟨ε', hε', he'⟩ := h'.left t
    by_cases ht : t ≤ 0
    · refine ⟨min ε ε', lt_min hε hε', fun s hs => ?_⟩
      have hs1 : s ∈ Set.Ioc (t - ε) t := ⟨by linarith [hs.1, min_le_left ε ε'], hs.2⟩
      have hs2 : s ∈ Set.Ioc (t - ε') t := ⟨by linarith [hs.1, min_le_right ε ε'], hs.2⟩
      rw [ev, ev, if_pos (hs.2.trans ht), if_pos ht, he s hs1, he' s hs2]
    · have ht' : 0 < t := lt_of_not_ge ht
      refine ⟨min (min ε ε') t, lt_min (lt_min hε hε') ht', fun s hs => ?_⟩
      have m1 := min_le_left (min ε ε') t
      have m2 := min_le_right (min ε ε') t
      have m3 := min_le_left ε ε'
      have m4 := min_le_right ε ε'
      have hs1 : s ∈ Set.Ioc (t - ε) t := ⟨by linarith [hs.1], hs.2⟩
      have hs2 : s ∈ Set.Ioc (t - ε') t := ⟨by linarith [hs.1], hs.2⟩
      have hs0 : ¬ s ≤ 0 := fun h0 => by linarith [hs.1]
      rw [ev, ev, if_neg hs0, if_neg ht, he s hs1, he' s hs2]
  · obtain ⟨t₀, h₀⟩ := h.low
    obtain ⟨t₁, h₁⟩ := h'.low
    refine ⟨min (min t₀ t₁) 0, ?_⟩
    have a : x (min (min t₀ t₁) 0) = ⊥ :=
      le_bot_iff.1 (h₀ ▸ h.mono ((min_le_left _ _).trans (min_le_left _ _)))
    have b : x' (min (min t₀ t₁) 0) = ⊥ :=
      le_bot_iff.1 (h₁ ▸ h'.mono ((min_le_left _ _).trans (min_le_right _ _)))
    rw [ev, if_pos (min_le_right _ _), a, b, sup_bot_eq]
  · obtain ⟨t₀, h₀⟩ := h.high
    obtain ⟨t₁, h₁⟩ := h'.high
    refine ⟨max (max t₀ t₁) 1, ?_⟩
    have a : x (max (max t₀ t₁) 1) = ⊤ :=
      top_le_iff.1 (h₀ ▸ h.mono ((le_max_left _ _).trans (le_max_left _ _)))
    have b : x' (max (max t₀ t₁) 1) = ⊤ :=
      top_le_iff.1 (h₁ ▸ h'.mono ((le_max_right _ _).trans (le_max_left _ _)))
    have : ¬ max (max t₀ t₁) 1 ≤ 0 := fun h0 => by linarith [le_max_right (max t₀ t₁) 1]
    rw [ev, if_neg this, a, b, inf_top_eq]
  · intro t ht
    show coordinatePartition (I ∪ I') ≤ (x.add x') t
    rw [ev, if_neg (not_le.2 ht)]
    exact le_inf ((coord_mono Finset.subset_union_left).trans (h.pos t ht))
      ((coord_mono Finset.subset_union_right).trans (h'.pos t ht))
  · intro t ht
    show (x.add x') t = ((x.add x') t ⊔ coordinatePartition (I ∪ I')) ⊓ outsidePartition (I ∪ I')
    rw [ev, if_pos ht]
    exact neg_add hd (h.neg t ht) (h'.neg t ht)

theorem addOn_own : OwnAbc.S07G1.Gauss.AddOn := fun h h' hd => addOn_gen h h' hd

/-! ## Moving a filtration by a sample-space permutation -/

section Move
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

theorem move_mono (g : Equiv.Perm (SampleSpace N)) {Y Z : SamplePartition N} (h : Y ≤ Z) : (SamplePartition.move g Y) ≤ (SamplePartition.move g Z) :=
  fun ω ω' hh => h hh

theorem move_inf (g : Equiv.Perm (SampleSpace N)) (Y Z : SamplePartition N) : (SamplePartition.move g (Y ⊓ Z)) = (SamplePartition.move g Y) ⊓ (SamplePartition.move g Z) :=
  rfl

theorem move_sup (g : Equiv.Perm (SampleSpace N)) (Y Z : SamplePartition N) : (SamplePartition.move g (Y ⊔ Z)) = (SamplePartition.move g Y) ⊔ (SamplePartition.move g Z) := by
  refine le_antisymm ?_ (sup_le (move_mono g le_sup_left) (move_mono g le_sup_right))
  set S := (SamplePartition.move g Y) ⊔ (SamplePartition.move g Z)
  have key : Y ⊔ Z ≤ Setoid.comap g S := by
    refine sup_le (fun a b hab => ?_) (fun a b hab => ?_)
    · refine (le_sup_left : (SamplePartition.move g Y) ≤ S) (show Y (g.symm (g a)) (g.symm (g b)) from ?_)
      rw [g.symm_apply_apply, g.symm_apply_apply]
      exact hab
    · refine (le_sup_right : (SamplePartition.move g Z) ≤ S) (show Z (g.symm (g a)) (g.symm (g b)) from ?_)
      rw [g.symm_apply_apply, g.symm_apply_apply]
      exact hab
  intro ω ω' h
  have := key h
  change S (g (g.symm ω)) (g (g.symm ω')) at this
  rwa [g.apply_symm_apply, g.apply_symm_apply] at this

theorem move_bot (g : Equiv.Perm (SampleSpace N)) : (SamplePartition.move g (⊥ : SamplePartition N)) = ⊥ :=
  le_antisymm (fun ω ω' (h : g.symm ω = g.symm ω') => g.symm.injective h) bot_le

theorem move_top (g : Equiv.Perm (SampleSpace N)) : (SamplePartition.move g (⊤ : SamplePartition N)) = ⊤ :=
  top_le_iff.1 fun ω ω' _ => (show (⊤ : SamplePartition N) (g.symm ω) (g.symm ω') from trivial)

theorem move_gen {x : PartitionPath N} {I J : Finset N} (h : x.IsFiltrationOn I) {g : Equiv.Perm (SampleSpace N)}
    (h₁ : (SamplePartition.move g (coordinatePartition I)) = coordinatePartition J)
    (h₂ : (SamplePartition.move g (outsidePartition I)) = outsidePartition J) : (x.move g).IsFiltrationOn J := by
  have ev : ∀ t, (x.move g) t = (SamplePartition.move g (x t)) := fun _ => rfl
  refine ⟨fun a b hab => move_mono g (h.mono hab), ?_, fun t => ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine (h.finite.image (SamplePartition.move g)).subset ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨x t, ⟨t, rfl⟩, rfl⟩
  · obtain ⟨ε, hε, he⟩ := h.left t
    exact ⟨ε, hε, fun s hs => by rw [ev, ev, he s hs]⟩
  · obtain ⟨t, ht⟩ := h.low
    exact ⟨t, by rw [ev, ht, move_bot]⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t, by rw [ev, ht, move_top]⟩
  · show coordinatePartition J ≤ (x.move g) t
    rw [ev, ← h₁]
    exact move_mono g (h.pos t ht)
  · show (x.move g) t = ((x.move g) t ⊔ coordinatePartition J) ⊓ outsidePartition J
    rw [ev, ← h₁, ← h₂, ← move_sup, ← move_inf]
    exact congrArg (SamplePartition.move g) (h.neg t ht)

end Move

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
