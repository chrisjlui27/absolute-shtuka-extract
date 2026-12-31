import P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies
import OwnAbc.S07G1.Cmds

/-!
# Gaussian groundwork G8: the partition-path filtration toolkit, ours

Everything a leaf needs about `PartitionPath.IsFiltrationOn`, proved from the definitions: the coordinate and
outside partitions, moving along permutations (with sup preserved through an order-iso argument), enlarging the
support, renamings fixing the partitions of any block containing them, the step paths `F Y`, `zero`,
`negativeStep`, sums on disjoint blocks (a splice argument on `X_I × X_I' × X_rest`), and finite disjoint sums.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace OwnAbc.S07G1.FiltOwn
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


/-! ## Enlarging the support, renamings -/

theorem mono_on {x : PartitionPath N} {I I' : Finset N} (h : x.IsFiltrationOn I) (hI : I ⊆ I') :
    x.IsFiltrationOn I' := by
  refine ⟨h.mono, h.finite, h.left, h.low, h.high, fun t ht => (coord_mono hI).trans (h.pos t ht), fun t ht => ?_⟩
  show x t = (x t ⊔ coordinatePartition I') ⊓ outsidePartition I'
  refine le_antisymm (le_inf le_sup_left ((neg_le_out h ht).trans (out_mono hI))) ?_
  have hd : Disjoint (I' \ I) I := Finset.sdiff_disjoint
  have hT : x t ⊔ coordinatePartition I' ≤ (x t ⊔ coordinatePartition I) ⊓ coordinatePartition (I' \ I) :=
    sup_le (le_inf le_sup_left ((neg_le_out h ht).trans (out_le_coord hd)))
      (le_inf ((coord_mono hI).trans le_sup_right) (coord_mono Finset.sdiff_subset))
  intro ω ω' hh
  obtain ⟨h1, h2⟩ := hh
  obtain ⟨r, c⟩ := hT h1
  rw [h.neg t ht]
  refine ⟨r, out_apply fun n hn => ?_⟩
  by_cases hn' : n ∈ I'
  · exact congrFun (show (fun n : (I' \ I : Finset N) => ω n) = fun n : (I' \ I : Finset N) => ω' n from c)
      ⟨n, Finset.mem_sdiff.2 ⟨hn', hn⟩⟩
  · exact out_get h2 hn'

/-- A renaming of `K` fixes the coordinate and outside partitions of any `J ⊇ K`. -/
theorem ren_coord {g : Equiv.Perm (SampleSpace N)} {K J : Finset N} (hg : Renaming g K) (hKJ : K ⊆ J) :
    SamplePartition.move g (coordinatePartition J) = coordinatePartition J ∧
      SamplePartition.move g (outsidePartition J) = outsidePartition J := by
  have off : ∀ ω n, n ∉ K → g ω n = ω n := fun ω n hn => out_get (hg.1 ω) hn
  have off' : ∀ ω n, n ∉ K → g.symm ω n = ω n := fun ω n hn => by
    have := off (g.symm ω) n hn
    rw [g.apply_symm_apply] at this
    exact this.symm
  -- g.symm preserves agreement on K, since g does and g is injective on K-classes
  have onK : ∀ ω ω', coordinatePartition K ω ω' → coordinatePartition K (g.symm ω) (g.symm ω') := by
    intro ω ω' h
    classical
    let c : SampleSpace N := fun n => if n ∈ K then g.symm ω n else g.symm ω' n
    have hc : coordinatePartition K c (g.symm ω) := coord_apply fun n hn => if_pos hn
    have e : g c = ω' := by
      funext n
      by_cases hn : n ∈ K
      · have h1 := hg.2 _ _ hc
        rw [g.apply_symm_apply] at h1
        have := (coordinatePartition K).iseqv.trans h1 h
        exact congrFun (show (fun n : K => g c n) = fun n : K => ω' n from this) ⟨n, hn⟩
      · rw [off c n hn]
        show (if n ∈ K then g.symm ω n else g.symm ω' n) = ω' n
        rw [if_neg hn, off' ω' n hn]
    rw [← e, g.symm_apply_apply]
    exact (coordinatePartition K).iseqv.symm hc
  constructor
  · refine le_antisymm (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · -- h : coord J (g⁻¹ω) (g⁻¹ω')
      refine coord_apply fun n hn => ?_
      by_cases hk : n ∈ K
      · have h2 := hg.2 _ _ (coord_mono hKJ h)
        rw [g.apply_symm_apply, g.apply_symm_apply] at h2
        exact congrFun (show (fun n : K => ω n) = fun n : K => ω' n from h2) ⟨n, hk⟩
      · have := congrFun (show (fun n : J => g.symm ω n) = fun n : J => g.symm ω' n from h) ⟨n, hn⟩
        rwa [off' ω n hk, off' ω' n hk] at this
    · show coordinatePartition J (g.symm ω) (g.symm ω')
      refine coord_apply fun n hn => ?_
      by_cases hk : n ∈ K
      · exact congrFun (show (fun n : K => g.symm ω n) = fun n : K => g.symm ω' n from
          onK _ _ (coord_mono hKJ h)) ⟨n, hk⟩
      · rw [off' ω n hk, off' ω' n hk]
        exact congrFun (show (fun n : J => ω n) = fun n : J => ω' n from h) ⟨n, hn⟩
  · refine le_antisymm (fun ω ω' h => out_apply fun n hn => ?_) (fun ω ω' h => ?_)
    · have := out_get h hn
      rwa [off' ω n (fun h => hn (hKJ h)), off' ω' n (fun h => hn (hKJ h))] at this
    · show outsidePartition J (g.symm ω) (g.symm ω')
      refine out_apply fun n hn => ?_
      rw [off' ω n (fun h => hn (hKJ h)), off' ω' n (fun h => hn (hKJ h))]
      exact out_get h hn

theorem finMove_gen {x : PartitionPath N} (h : x.IsFinitelySupportedFiltration) {g : Equiv.Perm (SampleSpace N)}
    (hg : IsRenaming g) : (x.move g).IsFinitelySupportedFiltration := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨K, hK⟩ := hg
  have := ren_coord hK (Finset.subset_union_right (s₁ := I))
  exact ⟨I ∪ K, move_gen (mono_on hI Finset.subset_union_left) this.1 this.2⟩

/-! ## Step paths -/

section Step
variable {α : Type} [Preorder α]

theorem step_mono {a b : ℝ} (hab : a < b) {A B C : α} (h1 : A ≤ B) (h2 : B ≤ C) :
    Monotone (fun t : ℝ => if t ≤ a then A else if t ≤ b then B else C) := by
  intro s t hst
  dsimp only
  split_ifs <;> first | exact le_rfl | exact h1 | exact h2 | exact h1.trans h2 | (exfalso; linarith)

theorem step_finite (a b : ℝ) (A B C : α) :
    (Set.range (fun t : ℝ => if t ≤ a then A else if t ≤ b then B else C)).Finite := by
  refine (Set.toFinite ({A, B, C} : Set α)).subset ?_
  rintro _ ⟨t, rfl⟩
  dsimp only
  split_ifs
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)

theorem step_left {a b : ℝ} (hab : a < b) (A B C : α) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t,
    (fun t : ℝ => if t ≤ a then A else if t ≤ b then B else C) s =
      (fun t : ℝ => if t ≤ a then A else if t ≤ b then B else C) t := by
  by_cases ha : t ≤ a
  · refine ⟨1, one_pos, fun s hs => ?_⟩
    dsimp only
    rw [if_pos (hs.2.trans ha), if_pos ha]
  by_cases hb : t ≤ b
  · refine ⟨t - a, by linarith, fun s hs => ?_⟩
    have h1 : ¬ s ≤ a := fun h => by linarith [hs.1]
    dsimp only
    rw [if_neg h1, if_pos (hs.2.trans hb), if_neg ha, if_pos hb]
  · refine ⟨t - b, by linarith, fun s hs => ?_⟩
    have h1 : ¬ s ≤ a := fun h => by linarith [hs.1, hab]
    have h2 : ¬ s ≤ b := fun h => by linarith [hs.1]
    dsimp only
    rw [if_neg h1, if_neg h2, if_neg ha, if_neg hb]

end Step

theorem bot_on (I : Finset N) : (⊥ ⊔ coordinatePartition I) ⊓ outsidePartition I = (⊥ : SamplePartition N) := by
  rw [bot_sup_eq]
  refine le_antisymm (fun u v huv => funext fun n => ?_) bot_le
  by_cases hn : n ∈ I
  · exact congrFun (huv.1 : (fun n : I => u n) = fun n : I => v n) ⟨n, hn⟩
  · exact congrFun (huv.2 : (fun n : {n // n ∉ I} => u n) = fun n : {n // n ∉ I} => v n) ⟨n, hn⟩

/-- **`F Y` lives on `I` when `Y` does** (ours; release `zeroLeOneMove`). -/
theorem F_on {I : Finset N} {Y : SamplePartition N} (hY : Y.IsSupportedOn I) : (F Y).IsFiltrationOn I := by
  have e : F Y = fun t : ℝ => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤ := rfl
  refine ⟨?_, ?_, ?_, ⟨0, ?_⟩, ⟨2, ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · rw [e]; exact step_mono one_pos bot_le le_top
  · rw [e]; exact step_finite _ _ _ _ _
  · rw [e]; exact step_left one_pos _ _ _
  · rw [e]; dsimp only; rw [if_pos le_rfl]
  · rw [e]; dsimp only; rw [if_neg (by norm_num), if_neg (by norm_num)]
  · show coordinatePartition I ≤ F Y t
    rw [e]; dsimp only; rw [if_neg (not_le.2 ht)]
    split_ifs
    · exact hY
    · exact le_top
  · show F Y t = (F Y t ⊔ coordinatePartition I) ⊓ outsidePartition I
    rw [e]; dsimp only; rw [if_pos ht, bot_on]

/-- **The zero path lives on every block** (ours; release `aevalIff_6`). -/
theorem zero_on {I : Finset N} : (zero : PartitionPath N).IsFiltrationOn I := F_on le_top

/-- **`negativeStep Y I` lives on `I` when `Y` does** (ours; release `submoduleCondition_2`). -/
theorem neg_on {I : Finset N} {Y : SamplePartition N} (hY : Y.IsSupportedOn I) :
    (negativeStep Y I).IsFiltrationOn I := by
  have e : negativeStep Y I = fun t : ℝ => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ outsidePartition I else ⊤ := rfl
  refine ⟨?_, ?_, ?_, ⟨-1, ?_⟩, ⟨1, ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · rw [e]; exact step_mono (by norm_num) bot_le le_top
  · rw [e]; exact step_finite _ _ _ _ _
  · rw [e]; exact step_left (by norm_num) _ _ _
  · rw [e]; dsimp only; rw [if_pos le_rfl]
  · rw [e]; dsimp only; rw [if_neg (by norm_num), if_neg (by norm_num)]
  · show coordinatePartition I ≤ negativeStep Y I t
    rw [e]; dsimp only; rw [if_neg (by linarith), if_neg (not_le.2 ht)]
    exact le_top
  · show negativeStep Y I t = (negativeStep Y I t ⊔ coordinatePartition I) ⊓ outsidePartition I
    rw [e]; dsimp only
    split_ifs with h1
    · rw [bot_on]
    · exact le_antisymm (le_inf le_sup_left inf_le_right)
        (le_inf (inf_le_left.trans (sup_le inf_le_left hY)) inf_le_right)

/-- (release `moveIdentity_6`) -/
theorem move_F (g : Equiv.Perm (SampleSpace N)) (Y : SamplePartition N) : (F Y).move g = F (SamplePartition.move g Y) := by
  funext t
  show SamplePartition.move g (if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤) = (if t ≤ 0 then ⊥ else if t ≤ 1 then _ else ⊤)
  split_ifs
  · exact move_bot g
  · rfl
  · exact move_top g

/-- (release `aevalIffEqX`) -/
theorem add_zero_gen (x : PartitionPath N) : x.add zero = x := by
  funext t
  show (if t ≤ 0 then x t ⊔ (if t ≤ 0 then ⊥ else if t ≤ 1 then ⊤ else ⊤) else
    x t ⊓ (if t ≤ 0 then ⊥ else if t ≤ 1 then ⊤ else ⊤)) = x t
  by_cases ht : t ≤ 0
  · rw [if_pos ht, if_pos ht, sup_bot_eq]
  · rw [if_neg ht, if_neg ht]
    split_ifs <;> exact inf_top_eq _

/-- (release `add_comm'`) -/
theorem add_comm_gen (x x' : PartitionPath N) : x.add x' = x'.add x := by
  funext t
  show (if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t) = (if t ≤ 0 then x' t ⊔ x t else x' t ⊓ x t)
  rw [sup_comm, inf_comm]

/-- **A finite disjoint sum of filtrations** (ours; release `biUnionInProof`). -/
theorem biUnion_on {J : Type} (s : Finset J) (x : J → PartitionPath N) (A : J → Finset N)
    (h : ∀ j ∈ s, (x j).IsFiltrationOn (A j)) (hd : (s : Set J).PairwiseDisjoint A) :
    (mprInProof s x).IsFiltrationOn (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : mprInProof (∅ : Finset J) x = zero := by
      funext t
      show (if t ≤ 0 then (∅ : Finset J).sup (fun j => x j t) else (∅ : Finset J).inf fun j => x j t) =
        (if t ≤ 0 then ⊥ else if t ≤ 1 then ⊤ else ⊤)
      rw [Finset.sup_empty, Finset.inf_empty]
      split_ifs <;> rfl
    rw [e]
    exact zero_on
  | insert j s hj ih =>
    have e : mprInProof (insert j s) x = (x j).add (mprInProof s x) := by
      funext t
      show (if t ≤ 0 then (insert j s).sup (fun j => x j t) else (insert j s).inf fun j => x j t) =
        (if t ≤ 0 then x j t ⊔ (if t ≤ 0 then s.sup (fun j => x j t) else s.inf fun j => x j t) else
          x j t ⊓ (if t ≤ 0 then s.sup (fun j => x j t) else s.inf fun j => x j t))
      rw [Finset.sup_insert, Finset.inf_insert]
      split_ifs <;> rfl
    rw [e, Finset.biUnion_insert]
    refine addOn_gen (h j (Finset.mem_insert_self j s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (hd.subset (Finset.subset_insert j s))) ?_
    exact (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
      hd (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi)

end OwnAbc.S07G1.FiltOwn

section Audit
open OwnAbc.S07G1.FiltOwn
#g1_direct addOn_gen move_gen mono_on ren_coord finMove_gen F_on zero_on neg_on move_F add_zero_gen add_comm_gen biUnion_on
end Audit
