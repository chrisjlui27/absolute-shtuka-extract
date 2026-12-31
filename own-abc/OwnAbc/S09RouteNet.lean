import OwnAbc.S09RouteVal

/-!
# Step 9, routing part 4: sign networks on a graph

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §6.

A *network* on the edge list `en : E → Bool → V` with alphabet `Y` is a function
`t x = Σ_{y : E → Y} Π_v A_v(x_v, y)` where each `A_v` is a sign and reads `y` only on the edges at `v`.
(With `Y = Fin (2^l)` this is the release's `SignTypeCondition en (fun _ => l)`.)

* Unpacking: a sign restriction of the `n`-th power of the release's edge tensor is a network with alphabet
  `Fin n → Y` (`net_of_power`): the edge tensor forces the two ends of each edge to agree, so the sum over the legs'
  values is a sum over edge labels.
* Sums: on a connected graph a sum of `N` networks with alphabet `Y` is a network with alphabet `Y × N`
  (`net_sum`): add a label in `N` to every edge and ask, at each vertex, that the labels of its edges agree; by
  connectivity the label is then constant. `J ≤ 2^w` networks with `l` bits give one with `l + w` bits.
* Connectivity of an expander (`connected_of_expander`).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound
open ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

variable {V E Y : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {W : V → Type}
  {en : E → Bool → V}

/-- A sign network on the graph `en` with alphabet `Y`. -/
def Net (en : E → Bool → V) (Y : Type) [Fintype Y] (t : (∀ v, W v) → ℤ) : Prop :=
  ∃ A : ∀ v, W v → (E → Y) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y : E → Y, ∏ v, (A v (x v) y : ℤ)

theorem net_iff {l : ℕ} {t : (∀ v, W v) → ℤ} : Net en (Fin (2 ^ l)) t ↔ SignTypeCondition en (fun _ => l) t :=
  Iff.rfl

theorem Net.equiv {Y' : Type} [Fintype Y] [Fintype Y'] {t : (∀ v, W v) → ℤ} (h : Net en Y t) (e : Y' ≃ Y) :
    Net en Y' t := by
  obtain ⟨A, hA, ht⟩ := h
  refine ⟨fun v x y => A v x (e ∘ y), fun v x y y' hy => hA v x _ _ fun p hp => congrArg e (hy p hp), fun x => ?_⟩
  rw [ht]
  exact (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl E) e) _ _ fun y => rfl).symm

theorem net_zero [Fintype Y] [Nonempty V] : Net (W := W) en Y 0 :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩

theorem Net.abs_le [Fintype Y] {t : (∀ v, W v) → ℤ} (h : Net en Y t) (x : ∀ v, W v) :
    |t x| ≤ Fintype.card Y ^ Fintype.card E := by
  obtain ⟨A, -, ht⟩ := h
  rw [ht]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans_eq (by simp))
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by cases A v (x v) y <;> simp

/-- **Unpacking**: a sign restriction of a power of the edge tensor is a network. -/
theorem net_of_power [Fintype Y] [DecidableEq Y] {X : V → Type} {n : ℕ}
    (A : ∀ v, X v → (Fin n → ArithmeticHyperbolicCarrier en v → Y) → SignType) (r : ∀ v, W v → X v) :
    ∃ t : (∀ v, W v) → ℤ, Net en (Fin n → Y) t ∧
      ∀ x, cardInProof_7 A (tensorPower n (edgeInProof en Y)) (fun v => r v (x v)) = t x := by
  refine ⟨_, ⟨fun v x y => A v (r v x) fun i (q : ArithmeticHyperbolicCarrier en v) => y q.1.1 i,
    fun v x y y' hy => ?_, fun _ => rfl⟩, fun x => ?_⟩
  · exact congrArg (A v (r v x)) (funext₂ fun i q => congrFun (hy q.1.1 ⟨q.1.2, q.2⟩) i)
  show ∑ z, (∏ v, ((A v (r v (x v)) (z v) : SignType) : ℚ)) * tensorPower n (edgeInProof en Y) z = _
  push_cast
  -- the edge tensor forces `z` to come from edge labels
  let lift : (E → Fin n → Y) → ∀ v, Fin n → ArithmeticHyperbolicCarrier en v → Y := fun y v i q => y q.1.1 i
  have hinj : Function.Injective lift := fun y y' h =>
    funext₂ fun p i => congrArg (fun z => z (en p false) i ⟨(p, false), rfl⟩) h
  refine (Fintype.sum_of_injective lift hinj _ _ (fun z hz => ?_) fun y => ?_).symm
  · by_contra h0
    have hall : ∀ i p, z (en p false) i ⟨(p, false), rfl⟩ = z (en p true) i ⟨(p, true), rfl⟩ := fun i => by
      by_contra hne
      refine right_ne_zero_of_mul h0 (prod_eq_zero (mem_univ i) ?_)
      simp only [edgeInProof]
      exact if_neg hne
    refine hz ⟨fun p i => z (en p false) i ⟨(p, false), rfl⟩, ?_⟩
    funext v i ⟨⟨p, b⟩, hq⟩
    subst hq
    cases b
    exacts [rfl, hall i p]
  · simp [tensorPower, edgeInProof, lift]

/-- Every vertex of a connected graph lies on an edge. -/
theorem exists_edge [Nonempty E] (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (v : V) : ∃ p b, en p b = v :=
  hc (fun v => ∃ p b, en p b = v) (fun p => iff_of_true ⟨p, false, rfl⟩ ⟨p, true, rfl⟩)
    (en (Classical.arbitrary E) false) v ⟨_, _, rfl⟩

/-- **Sums** of networks on a connected graph. -/
theorem net_sum [Fintype Y] [Nonempty E] {N : Type} [Fintype N]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    {t : N → (∀ v, W v) → ℤ} (ht : ∀ c, Net en Y (t c)) : Net en (Y × N) (∑ c, t c) := by
  classical
  choose A hA ht using ht
  choose edge hedge using exists_edge hc
  let B : ∀ v, W v → (E → Y × N) → SignType := fun v x y =>
    if ∀ p, (∃ b, en p b = v) → (y p).2 = (y (edge v)).2 then A (y (edge v)).2 v x fun p => (y p).1 else 0
  refine ⟨B, fun v x y y' hy => ?_, fun x => ?_⟩
  · have he := hy _ (hedge v)
    refine if_congr (forall₂_congr fun p hp => by rw [hy p hp, he]) ?_ rfl
    rw [he]
    exact hA _ v x _ _ fun p hp => by rw [hy p hp]
  simp only [Finset.sum_apply, ht]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective (fun (q : N × (E → Y)) p => (q.2 p, q.1)) ?_ _ _ (fun y hy => ?_) fun q => ?_
  · rintro ⟨c, y⟩ ⟨c', y'⟩ h
    exact Prod.ext (congrArg (fun z => (z (Classical.arbitrary E)).2) h) (funext fun p => congrArg (fun z => (z p).1) h)
  · by_contra h0
    have hloc : ∀ p b, (y p).2 = (y (edge (en p b))).2 := fun p b => by
      by_contra hne
      refine h0 (prod_eq_zero (mem_univ (en p b)) ?_)
      simp only [B]
      rw [ite_eq_right fun h => hne (h p ⟨b, rfl⟩), SignType.coe_zero]
    let p₀ := Classical.arbitrary E
    have hall : ∀ v, (y (edge v)).2 = (y p₀).2 := fun v =>
      hc (fun v => (y (edge v)).2 = (y p₀).2) (fun p => by rw [← hloc, ← hloc]) _ v (hloc p₀ false).symm
    exact hy ⟨((y p₀).2, fun p => (y p).1), funext fun p => Prod.ext rfl ((hloc p false).trans (hall _)).symm⟩
  · simp [B]

/-- `J ≤ 2^w` networks with `l` bits sum to one with `l + w` bits. -/
theorem net_sum_bits [Nonempty E] (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    {l w J : ℕ} (hJ : J ≤ 2 ^ w) (t : Fin J → (∀ v, W v) → ℤ) (s : Finset (Fin J))
    (ht : ∀ j, Net en (Fin (2 ^ l)) (t j)) : Net en (Fin (2 ^ (l + w))) (∑ j ∈ s, t j) := by
  classical
  have : Nonempty V := ⟨en (Classical.arbitrary E) false⟩
  let t' : Fin (2 ^ w) → (∀ v, W v) → ℤ :=
    Function.extend (Fin.castLE hJ) (fun j => if j ∈ s then t j else 0) 0
  have hinj := Fin.castLE_injective hJ
  have hsum : ∑ j ∈ s, t j = ∑ c, t' c := by
    rw [← Fintype.sum_ite_mem]
    exact Fintype.sum_of_injective _ hinj _ _ (fun c hc => Function.extend_apply' _ _ _ hc)
      fun j => by simp only [t', hinj.extend_apply]
  have ht' : ∀ c, Net en (Fin (2 ^ l)) (t' c) := fun c => by
    by_cases hc : ∃ j, Fin.castLE hJ j = c
    · obtain ⟨j, rfl⟩ := hc
      simp only [t', hinj.extend_apply]
      split_ifs
      exacts [ht j, net_zero]
    · simp only [t', Function.extend_apply' _ _ _ hc]
      exact net_zero
  rw [hsum]
  exact (net_sum hc ht').equiv (Fintype.equivOfCardEq (by simp [pow_add]))

/-- An expander is connected. -/
theorem connected_of_expander {k D : ℕ} (hD : 0 < D) {g : Fin D → Fin k → ZMod 2}
    (hg : ∀ (S : (Fin k → ZMod 2) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → ZMod 2) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → ZMod 2) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → ZMod 2) (hu : S u) : S v := by
  classical
  by_contra hv
  have h := hg S
  simp only [← hS, not_true, filter_false, card_empty] at h
  have h1 : 0 < #{u | S u} := card_pos.2 ⟨u, by simpa⟩
  have h2 : 0 < #{u | ¬ S u} := card_pos.2 ⟨v, by simpa⟩
  exact absurd h (not_le.2 (Nat.mul_pos hD (lt_min h1 h2)))

end OwnAbc.Step9
