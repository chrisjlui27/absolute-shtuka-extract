import OwnAbc.S09Val

/-!
# Step 9, routing part 1: the cut lemma for tree-like valuations

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §6.

* `d` is a pseudometric: `d p p = 0` (`const`), symmetric (the pairing tensor does not see the order of its legs),
  triangle inequality (`[x₀ = x₂]` is a restriction of `[x₀ = x₁']·[x₁'' = x₂]` on `Bool × Bool`: the middle leg
  checks `x₁' = x₁''`).
* Pull-back of a valuation along a map of labels (`comap`); so if no valuation on four points breaks the tree
  inequality, none on any label set does (`four_point`).
* **Cut lemma.** If `g ≥ 0` is symmetric with `min (g u v) (g v w) ≤ g u w` (an ultrametric similarity, e.g. the
  Gromov product of a tree-like metric), then `g u u + g v v − 2 g u v` is a nonnegative combination of cut
  metrics `[S u ≠ S v]`. So a linear functional that is `≥ 0` on every cut is `≥ 0` on it (`cut_lemma`): peel off
  the smallest nonzero value `m = g a b` on the cluster `{u | g a u > 0}` and induct on the support.
* **Edge-sum comparison** (`edgeSum_le`): if for every cut the weighted number of cut edges of `E` is at most that of
  `E'`, then `Σ_E a_e d(e) ≤ Σ_{E'} a'_e d(e)` for every valuation without a four-point violation.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework

variable {P : Type}

/-- `d p p = 0`. -/
theorem d_self (F : TensorValuation P) (p : P) : F.d p p = 0 := by
  rw [d_def]
  obtain ⟨val, z0, mono, mul, push', add, const⟩ := F
  show val _ / _ = 0
  rw [const _ _ (fun u v => by fin_cases u <;> fin_cases v <;> rfl), zero_div]

theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- `d` is symmetric. -/
theorem d_symm (F : TensorValuation P) (p q : P) : F.d p q = F.d q p := by
  have h1 := val_pair_bool F ![p, q] (a := 0) (b := 1) (by decide)
  have h2 := val_pair_bool F ![p, q] (a := 1) (b := 0) (by decide)
  have e : (pairT (0 : Fin 2) 1 : (Fin 2 → Bool) → ℚ) = pairT 1 0 := funext fun x => by simp [pairT, eq_comm]
  rw [e, h2] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  exact (mul_left_cancel₀ log_two_pos'.ne' h1).symm

/-- A sum over a function on `Fin 3` is a threefold sum. -/
theorem sum_fin3 {F : Fin 3 → Type} [∀ q, Fintype (F q)] {M : Type} [AddCommMonoid M]
    (g : F 0 → F 1 → F 2 → M) :
    ∑ y : (∀ q, F q), g (y 0) (y 1) (y 2) = ∑ a, ∑ b, ∑ c, g a b c := by
  rw [← (Fin.consEquiv F).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_unique]
  rfl

/-- The triangle inequality. -/
theorem d_triangle (F : TensorValuation P) (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  let y : Fin 3 → P := ![p, q, r]
  let T : (Fin 3 → Bool × Bool) → ℚ :=
    tensorKroneckerProduct (pairT 0 1 : (Fin 3 → Bool) → ℚ) (pairT 1 2 : (Fin 3 → Bool) → ℚ)
  have hT : F.val (labelledTensor T y) = Real.log 2 * F.d p q + Real.log 2 * F.d q r := by
    rw [val_kron F y (pairT_ne_zero 0 1) (pairT_ne_zero 1 2), val_pair_bool F y (by decide),
      val_pair_bool F y (by decide)]
    rfl
  have hS : F.val (labelledTensor (pairT 0 2 : (Fin 3 → Bool) → ℚ) y) = Real.log 2 * F.d p r := by
    rw [val_pair_bool F y (by decide)]
    rfl
  let A : ∀ v : Fin 3, Bool → Bool × Bool → ℚ := fun v a b =>
    if v = 1 then (if b.1 = b.2 then 1 else 0) else (if b = (a, a) then 1 else 0)
  have hR : IsRationalTensorRestriction (pairT 0 2 : (Fin 3 → Bool) → ℚ) T := by
    refine ⟨A, fun x => ?_⟩
    show _ = ∑ z : Fin 3 → Bool × Bool, (∏ v, A v (x v) (z v)) * T z
    let g : Bool × Bool → Bool × Bool → Bool × Bool → ℚ := fun a b c =>
      (A 0 (x 0) a * A 1 (x 1) b * A 2 (x 2) c) * ((if a.1 = b.1 then 1 else 0) * (if b.2 = c.2 then 1 else 0))
    have key : ∀ z : Fin 3 → Bool × Bool, (∏ v, A v (x v) (z v)) * T z = g (z 0) (z 1) (z 2) := fun z => by
      simp only [Fin.prod_univ_three, T, tensorKroneckerProduct, pairT, g]
    rw [Fintype.sum_congr _ _ key, sum_fin3 (F := fun _ => Bool × Bool) g]
    simp only [g, A, Fintype.sum_prod_type, Fintype.sum_bool, pairT]
    cases x 0 <;> cases x 2 <;> norm_num
  have hle : F.val (labelledTensor (pairT 0 2 : (Fin 3 → Bool) → ℚ) y) ≤ F.val (labelledTensor T y) := by
    obtain ⟨val, z0, mono, mul, push', add, const⟩ := F
    exact mono _ T y hR (pairT_ne_zero 0 2)
  rw [hS, hT] at hle
  nlinarith [log_two_pos']

/-- Pull-back of a valuation along a map of labels. -/
def comap {Q : Type} (F : TensorValuation P) (f : Q → P) : TensorValuation Q where
  val x := F.val { x with y := f ∘ x.y }
  zero y := by obtain ⟨val, z0, mono, mul, push', add, const⟩ := F; exact z0 _
  mono S T y := by obtain ⟨val, z0, mono, mul, push', add, const⟩ := F; exact mono S T _
  mul S T y := by obtain ⟨val, z0, mono, mul, push', add, const⟩ := F; exact mul S T _
  push h T y := by obtain ⟨val, z0, mono, mul, push', add, const⟩ := F; exact push' h T _
  add S T y := by obtain ⟨val, z0, mono, mul, push', add, const⟩ := F; exact add S T _
  const T y h := by
    obtain ⟨val, z0, mono, mul, push', add, const⟩ := F
    exact const T _ fun u v => congrArg f (h u v)

theorem comap_d {Q : Type} (F : TensorValuation P) (f : Q → P) (p q : Q) :
    (comap F f).d p q = F.d (f p) (f q) := by
  rw [d_def, d_def]
  have : f ∘ ![p, q] = ![f p, f q] := funext fun i => by fin_cases i <;> rfl
  show F.val (labelledTensor eq2 (f ∘ ![p, q])) / _ = _
  rw [this]

/-- Without a four-point violation, every valuation satisfies the tree inequality on any four labels. -/
theorem four_point {O : MemConstMaxMaxData} (h : ¬ MaxCondition_2 O) {V : Type} (F : TensorValuation V)
    (hF : F.distLeAdd O) (a b c e : V) :
    F.d a c + F.d b e ≤ max (F.d a b + F.d c e) (F.d a e + F.d b c) := by
  by_contra hlt
  refine h ⟨comap F ![a, b, c, e], fun S T y hS hT hS0 hT0 hST => hF S T _ hS hT hS0 hT0 hST, ?_⟩
  simp only [comap_d]
  simpa using lt_of_not_ge hlt

/-- **Cut lemma.** -/
theorem cut_lemma {V : Type} [Fintype V] [DecidableEq V] (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ S : V → Prop, 0 ≤ L fun u v => by classical exact if S u ↔ S v then 0 else 1) :
    ∀ (n : ℕ) (g : V → V → ℝ), #{p : V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) → (∀ u v, g u v = g v u) →
      (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v => g u u + g v v - 2 * g u v := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn g0 gs gm
  rcases ({p : V × V | g p.1 p.2 ≠ 0} : Finset _).eq_empty_or_nonempty with e | e
  · have : ∀ u v, g u v = 0 := fun u v => by simpa using filter_eq_empty_iff.1 e (mem_univ (u, v))
    simp only [this, mul_zero, add_zero, sub_zero]
    exact (map_zero L).ge
  -- the smallest nonzero value `m = g a b`
  obtain ⟨⟨a, b⟩, h1, h2⟩ := exists_min_image _ (fun p : V × V => g p.1 p.2) e
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at h1 h2
  have hm : 0 < g a b := (g0 ..).lt_of_ne' h1
  have tr : ∀ {u v w}, 0 < g u v → 0 < g v w → 0 < g u w := fun p q => (lt_min p q).trans_le (gm ..)
  have ge : ∀ {u v}, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun p q =>
    h2 _ _ (tr (gs .. ▸ p) q).ne'
  -- peel `m` off the cluster `C = {u | g a u > 0}`
  let g' : V → V → ℝ := fun u v => g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0
  have hlt : #{p : V × V | g' p.1 p.2 ≠ 0} < n := by
    rw [← hn]
    refine card_lt_card ⟨fun p => ?_, fun q => ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine fun q e => q ?_
      simp only [g', e]
      rw [if_neg fun q => (hm.trans_le (ge q.1 q.2)).ne' e, sub_zero]
    · have hb : 0 < g a a := tr hm (gs a b ▸ hm)
      simpa [g', hm, hb] using q (x := (a, b)) (by simpa using h1)
  have := ih _ hlt g' rfl
    (fun u v => by
      simp only [g']
      split_ifs with q
      exacts [sub_nonneg.2 (ge q.1 q.2), by simp [g0]])
    (fun u v => by simp only [g', gs u v, and_comm])
    fun u v w => by
      have := gm u v w; have := g0 u v; have := g0 v w; have := g0 u w
      have := @tr a u v; have := @ge u w
      simp only [g']
      by_cases 0 < g a u <;> by_cases 0 < g a v <;> by_cases 0 < g a w <;> simp [*] <;> grind
  refine (add_nonneg this (mul_nonneg hm.le (hL fun u => 0 < g a u))).trans_eq ?_
  rw [← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  ext u v
  simp only [g', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  grind

/-- **Edge-sum comparison** for valuations with no four-point violation. -/
theorem edgeSum_le {O : MemConstMaxMaxData} (h : ¬ MaxCondition_2 O) {V E E' : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ) (a' : E' → ℝ)
    (hc : ∀ (S : V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F : TensorValuation V) (hF : F.distLeAdd O) :
    ∑ e, a e * F.d (en e false) (en e true) ≤ ∑ e, a' e * F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : IsEmpty E := ⟨fun e => hV.elim (en e false)⟩
    have : IsEmpty E' := ⟨fun e => hV.elim (en' e false)⟩
    simp
  -- the linear functional `D ↦ Σ_{E'} a' D − Σ_E a D`
  let L : (V → V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun D => ∑ e, a' e * D (en' e false) (en' e true) - ∑ e, a e * D (en e false) (en e true)
      map_add' := fun D D' => by simp only [Pi.add_apply, mul_add, sum_add_distrib]; ring
      map_smul' := fun c D => by simp [mul_sub, mul_sum, mul_left_comm c] }
  -- the Gromov product at `o`
  let G : V → V → ℝ := fun u v => (F.d u o + F.d v o - F.d u v) / 2
  have hG : (fun u v => G u u + G v v - 2 * G u v) = F.d := by
    funext u v
    simp only [G, d_self]
    ring
  have hcut : ∀ {Z : Type} [Fintype Z] (en : Z → Bool → V) (a : Z → ℝ) (S : V → Prop) [DecidablePred S],
      ∑ e, a e * (if S (en e false) ↔ S (en e true) then 0 else 1) =
        ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e := fun en a S _ => by
    rw [sum_filter]
    exact sum_congr rfl fun e _ => by split_ifs <;> simp_all
  have key := cut_lemma L (fun S => ?_) _ G rfl (fun u v => ?_) (fun u v => ?_) fun u v w => ?_
  · rw [hG] at key
    exact sub_nonneg.1 key
  · have := hc S
    rw [← hcut, ← hcut] at this
    convert sub_nonneg.2 this using 1
  · have := d_triangle F u o v
    rw [d_symm F o v] at this
    simp only [G]
    linarith
  · simp only [G, d_symm F u v]
    ring
  · rcases le_max_iff.1 (four_point h F hF u v w o) with q | q
    · exact (min_le_left ..).trans (by simp only [G]; linarith)
    · exact (min_le_right ..).trans (by simp only [G]; linarith)

end OwnAbc.Step9
