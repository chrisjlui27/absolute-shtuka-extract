import OwnAbc.S09Cut
import OwnAbc.S09Expander
import OwnAbc.S09Step
import P.Framework.TensorValuations.DyadicCycleApproximation.Filter

/-!
# Step 9, routing part 3: the permutation tensor is cheaper than the expander's edge tensor

Status: **ours** (Mathlib + release *definitions*), given **duality** as a hypothesis. Memo
`research/own-existence/step9-math.md` §6.

For an edge list `en : E → Bool → V` let `edgesT en Y` be the tensor on legs `V`, alphabet `E → Y` at each leg,
equal to `1` iff for every edge `e` the two ends agree in coordinate `e`.

* `val (edgesT en (Fin L → Bool)) = Σ_e L log 2 · d(e)` (`val_edgesT`: induction on the edges, `mul`).
* The permutation tensor `[∀ v, x_v.2 = x_{π v}.1]` is a restriction of `edgesT` for the edges `v — π v`
  (`filter_le_edges`), and `edgesT en` is a restriction of the release's `edgeInProof en` (`edges_le_edge`).
* If the edge list is an expander (`β · min(|S|, |Sᶜ|) ≤ 2 · #cut(S)`), then every cut of the permutation's edges
  costs `β · #{v | S v ≠ S (π v)} ≤ 2β · min ≤ 4 · #cut(S)`, so by the cut lemma
  `val(filter) ≤ val(edge)` for every valuation without four-point violation; duality turns this into
  `filter ≲ edge` (`route_le`).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework
open ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

variable {P : Type}

section Restrict
variable {V : Type} [Fintype V] [DecidableEq V] {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, DecidableEq (Y v)]

/-- A weighted leg-map restriction: `S x = (Π_v w_v(x_v)) · T(f x)`. -/
theorem val_le_of_wcomp (F : TensorValuation P) (y : V → P) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (hS : S ≠ 0) (w : ∀ v, X v → ℚ) (f : ∀ v, X v → Y v) (h : ∀ x, S x = (∏ v, w v (x v)) * T fun v => f v (x v)) :
    F.val (labelledTensor S y) ≤ F.val (labelledTensor T y) := by
  have hR : IsRationalTensorRestriction S T := by
    refine ⟨fun v a b => if b = f v a then w v a else 0, fun x => ?_⟩
    show S x = ∑ z : ∀ v, Y v, (∏ v, (if z v = f v (x v) then w v (x v) else 0)) * T z
    rw [Finset.sum_eq_single (fun v => f v (x v))]
    · simp [h x]
    · intro z _ hz
      obtain ⟨v, hv⟩ : ∃ v, z v ≠ f v (x v) := by
        by_contra hc
        push Not at hc
        exact hz (funext hc)
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  obtain ⟨val, -, mono, -, -, -, -⟩ := F
  exact mono S T y hR hS

end Restrict

section Edges
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The tensor of an edge list: coordinate `e` must agree at the two ends of `e`. -/
def edgesT {E : Type} [Fintype E] (en : E → Bool → V) (Y : Type) [DecidableEq Y] (z : V → E → Y) : ℚ :=
  if ∀ e, z (en e false) e = z (en e true) e then 1 else 0

theorem edgesT_ne_zero {E : Type} [Fintype E] (en : E → Bool → V) (Y : Type) [DecidableEq Y] [Inhabited Y] :
    (edgesT en Y : (V → E → Y) → ℚ) ≠ 0 := fun h => by
  simpa [edgesT] using congrFun h fun _ _ => default

/-- The all-ones tensor. -/
def oneT (X : Type) (_ : V → X) : ℚ := 1

/-- The all-ones tensor has value 0. -/
theorem val_oneT (F : TensorValuation P) (y : V → P) (X : Type) [Fintype X] [DecidableEq X] [Inhabited X] :
    F.val (labelledTensor (oneT (V := V) X) y) = 0 := by
  have hU : F.val (labelledTensor (oneT (V := V) X) y) = F.val (labelledTensor (oneT (V := V) Unit) y) :=
    val_eq_of_comp F y (fun h => by simpa [oneT] using congrFun h fun _ => default)
      (fun h => by simpa [oneT] using congrFun h fun _ => ()) (fun _ _ => ()) (fun _ _ => default)
      (fun _ => rfl) (fun _ => rfl)
  have h2 : F.val (labelledTensor (oneT (V := V) Unit) y) =
      F.val (labelledTensor (tensorKroneckerProduct (oneT (V := V) Unit) (oneT (V := V) Unit)) y) :=
    val_eq_of_comp F y (fun h => by simpa [oneT] using congrFun h fun _ => ())
      (fun h => by simpa [oneT, tensorKroneckerProduct] using congrFun h fun _ => ((), ()))
      (fun _ _ => ((), ())) (fun _ _ => ()) (fun _ => by simp [oneT, tensorKroneckerProduct])
      (fun _ => by simp [oneT, tensorKroneckerProduct])
  have hne : (oneT (V := V) Unit) ≠ 0 := fun h => by simpa [oneT] using congrFun h fun _ => ()
  rw [val_kron F y hne hne] at h2
  linarith

/-- A pairing, allowing `a = b`. -/
theorem val_pairT (F : TensorValuation P) (y : V → P) (a b : V) (L : ℕ) :
    F.val (labelledTensor (pairT a b : (V → (Fin L → Bool)) → ℚ) y) = L * (Real.log 2 * F.d (y a) (y b)) := by
  by_cases hab : a = b
  · subst hab
    have : (pairT a a : (V → (Fin L → Bool)) → ℚ) = oneT _ := funext fun _ => by simp [pairT, oneT]
    rw [this, val_oneT, d_self]; ring
  · exact val_pair F y hab L

theorem val_edgesT_fin (F : TensorValuation P) (y : V → P) (L : ℕ) :
    ∀ (n : ℕ) (en : Fin n → Bool → V),
      F.val (labelledTensor (edgesT en (Fin L → Bool)) y) = ∑ e, L * (Real.log 2 * F.d (y (en e false)) (y (en e true))) := by
  intro n
  induction n with
  | zero =>
    intro en
    have : (edgesT en (Fin L → Bool) : (V → Fin 0 → (Fin L → Bool)) → ℚ) = oneT _ :=
      funext fun _ => by simp [edgesT, oneT]
    rw [this, val_oneT]
    simp
  | succ n ih =>
    intro en
    let S : (V → (Fin L → Bool)) → ℚ := pairT (en 0 false) (en 0 true)
    let T : (V → Fin n → (Fin L → Bool)) → ℚ := edgesT (fun e => en e.succ) (Fin L → Bool)
    have hS : S ≠ 0 := pairT_ne_zero _ _
    have hT : T ≠ 0 := edgesT_ne_zero _ _
    have hK : F.val (labelledTensor (edgesT en (Fin L → Bool)) y) = F.val (labelledTensor (tensorKroneckerProduct S T) y) := by
      refine val_eq_of_comp F y (edgesT_ne_zero _ _) ?_ (fun _ z => (z 0, Fin.tail z)) (fun _ w => Fin.cons w.1 w.2)
        (fun z => ?_) (fun w => ?_)
      · intro h
        simpa [tensorKroneckerProduct, S, T, edgesT, pairT] using congrFun h fun _ => (default, default)
      · simp only [tensorKroneckerProduct, S, T, edgesT, pairT, Fin.forall_fin_succ, Fin.tail]
        by_cases hA : z (en 0 false) 0 = z (en 0 true) 0 <;> simp [hA] <;> congr
      · simp only [tensorKroneckerProduct, S, T, edgesT, pairT, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
          ite_zero_mul_ite_zero, mul_one]
    rw [hK, val_kron F y hS hT, val_pairT, ih, Fin.sum_univ_succ]

theorem val_edgesT (F : TensorValuation P) (y : V → P) (L : ℕ) {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) :
    F.val (labelledTensor (edgesT en (Fin L → Bool)) y) = ∑ e, L * (Real.log 2 * F.d (y (en e false)) (y (en e true))) := by
  classical
  let q : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  have h : F.val (labelledTensor (edgesT en (Fin L → Bool)) y) =
      F.val (labelledTensor (edgesT (fun i => en (q.symm i)) (Fin L → Bool)) y) := by
    refine val_eq_of_comp F y (edgesT_ne_zero _ _) (edgesT_ne_zero _ _) (fun _ z => z ∘ q.symm) (fun _ z => z ∘ q)
      (fun z => ?_) (fun z => ?_)
    · simp only [edgesT, Function.comp]
      congr 1
      exact propext ⟨fun h i => by simpa using h (q.symm i), fun h e => by simpa using h (q e)⟩
    · simp only [edgesT, Function.comp]
      congr 1
      exact propext ⟨fun h e => by simpa using h (q e), fun h i => by simpa using h (q.symm i)⟩
  rw [h, val_edgesT_fin, ← q.symm.sum_comp]

end Edges

section Route
variable {V Pe : Type} [Fintype V] [DecidableEq V] [Fintype Pe] [DecidableEq Pe]

/-- The permutation tensor is a restriction of the edge tensor of `v — π v`. -/
theorem filter_le_edges (F : TensorValuation P) (y : V → P) (π : Equiv.Perm V) (L : ℕ) :
    F.val (labelledTensor (filterInProof_3 π (Fin L → Bool)) y) ≤
      F.val (labelledTensor (edgesT (fun v b => cond b (π v) v) (Fin L → Bool)) y) := by
  classical
  refine val_le_of_wcomp F y ?_ (fun v x => if π v = v → x.2 = x.1 then 1 else 0)
    (fun v x e => if e = v then x.2 else x.1) fun x => ?_
  · intro h
    simpa [filterInProof_3] using congrFun h fun _ => (default, default)
  · rw [Fintype.prod_boole]
    simp only [filterInProof_3, edgesT, cond_false, cond_true, ite_true, if_true]
    rw [ite_zero_mul_ite_zero, mul_one]
    congr 1
    apply propext
    constructor
    · intro hx
      refine ⟨fun v hv => ?_, fun e => ?_⟩
      · have := hx v; rwa [hv] at this
      · by_cases he : e = π e
        · rw [if_pos he, ← he]
        · rw [if_neg he]; exact hx e
    · rintro ⟨hw, he⟩ v
      by_cases hv : π v = v
      · rw [hv]; exact hw v hv
      · have := he v; rwa [if_neg (Ne.symm hv)] at this

/-- The edge tensor is a restriction of the release's `edgeInProof`. -/
theorem edges_le_edge (F : TensorValuation P) (y : V → P) (en : Pe → Bool → V) (Y : Type) [Fintype Y]
    [DecidableEq Y] [Inhabited Y] :
    F.val (labelledTensor (edgesT en Y) y) ≤ F.val (labelledTensor (edgeInProof en Y) y) := by
  refine val_le_of_comp F y (edgesT_ne_zero _ _) (fun _ z q => z q.1.1) fun z => ?_
  simp only [edgesT, edgeInProof]

/-- `#{v | S v ≠ S (π v)} ≤ 2 min(|S|, |Sᶜ|)`. -/
theorem perm_cut_le (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  have key : ∀ (S : V → Prop) [DecidablePred S], #{v | ¬ (S v ↔ S (π v))} ≤ 2 * #{v | S v} := fun S _ => by
    have h : #{v | S (π v)} = #{v | S v} := card_equiv π fun v => by simp
    rw [two_mul]
    nth_rewrite 2 [← h]
    classical
    refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union] at hv ⊢
    tauto
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem integral_edge (en : Pe → Bool → V) (Y : Type) [DecidableEq Y] : Integral (edgeInProof en Y) := fun z => by
  unfold edgeInProof
  split_ifs
  exacts [⟨1, rfl⟩, ⟨0, rfl⟩]

theorem edge_ne_zero (en : Pe → Bool → V) (Y : Type) [DecidableEq Y] [Inhabited Y] : edgeInProof en Y ≠ 0 :=
  fun h => by simpa [edgeInProof] using congrFun h fun _ _ => default

/-- **Routing, valuation half.** For an expander edge list, the permutation tensor is asymptotically cheaper than
the edge tensor with 4 bits per edge. -/
theorem route_le (hD : Duality memC) (h : ¬ MaxCondition_2 memC) [Nonempty V] (en : Pe → Bool → V) {β : ℕ}
    (hexp : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))}) (π : Equiv.Perm V) :
    MemExpCondition memC (filterInProof_3 π (Fin (2 ^ β))) (edgeInProof en (Fin (2 ^ 4))) := by
  refine hD _ _ (integral_edge en _) (edge_ne_zero en _) fun F hF => ?_
  let eb : ∀ m : ℕ, Fin (2 ^ m) ≃ (Fin m → Bool) := fun m =>
    finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)
  -- relabel the alphabets
  have h1 : F.val (labelledTensor (filterInProof_3 π (Fin (2 ^ β))) id) =
      F.val (labelledTensor (filterInProof_3 π (Fin β → Bool)) id) := by
    refine val_eq_of_comp F id ?_ ?_ (fun _ x => ((eb β) x.1, (eb β) x.2)) (fun _ x => ((eb β).symm x.1, (eb β).symm x.2))
      (fun x => ?_) (fun x => ?_)
    · intro h; simpa [filterInProof_3] using congrFun h fun _ => (default, default)
    · intro h; simpa [filterInProof_3] using congrFun h fun _ => (default, default)
    · simp only [filterInProof_3, (eb β).apply_eq_iff_eq]
    · simp only [filterInProof_3, (eb β).symm.apply_eq_iff_eq]
  have h2 : F.val (labelledTensor (edgeInProof en (Fin 4 → Bool)) id) =
      F.val (labelledTensor (edgeInProof en (Fin (2 ^ 4))) id) := by
    refine val_eq_of_comp F id (edge_ne_zero _ _) (edge_ne_zero _ _) (fun _ z q => (eb 4).symm (z q))
      (fun _ z q => eb 4 (z q)) (fun z => ?_) (fun z => ?_)
    · simp only [edgeInProof, (eb 4).symm.apply_eq_iff_eq]
    · simp only [edgeInProof, (eb 4).apply_eq_iff_eq]
  rw [h1, ← h2]
  refine (filter_le_edges F id π β).trans (le_trans ?_ (edges_le_edge F id en (Fin 4 → Bool)))
  rw [val_edgesT, val_edgesT]
  have key := edgeSum_le h (fun v b => cond b (π v) v) en (fun _ => β * Real.log 2) (fun _ => 4 * Real.log 2)
    (fun S _ => ?_) F hF
  · simp only [id, cond_false, cond_true] at key ⊢
    convert key using 2 <;> ring
  · simp only [sum_const, nsmul_eq_mul, cond_false, cond_true]
    have hπ := perm_cut_le π S
    have he := hexp S
    have : (#{v | ¬ (S v ↔ S (π v))} : ℝ) * β ≤ #{p | ¬ (S (en p false) ↔ S (en p true))} * 4 := by
      have : #{v | ¬ (S v ↔ S (π v))} * β ≤ #{p | ¬ (S (en p false) ↔ S (en p true))} * 4 := by nlinarith
      exact_mod_cast this
    nlinarith [log_two_pos']

end Route

end OwnAbc.Step9
