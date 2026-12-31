import OwnAbc.S09DualBinom

/-!
# Step 9, duality part 18: the valuation of a spectral point, and duality

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §10.

* `mem_push`: `≲` survives merging legs along a labelling `y : V' → P` (push the integer matrices leg-wise,
  fixing unread coordinates at a base point).
* `valOf`: from a spectral point `φ` (on tensors with labels `P`), `val(T, y) = log φ(push_y T)` is a
  `TensorValuation` with `distLeAdd memC`; the `add` axiom is the binomial bound.
* `duality_own : Duality memC`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

section lbl
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {P : Type} [Fintype P] [DecidableEq P]

open Classical in
/-- Leg-wise matrices after merging legs. -/
def lblM (y : V → P) (t₀ : ∀ v, Y v) (A : ∀ v, X v → Y v → ℤ) :
    ∀ _ : P, (∀ v, X v) → (∀ v, Y v) → ℤ := fun p s t =>
  ∏ v, if y v = p then A v (s v) (t v) else if t v = t₀ v then 1 else 0

theorem appR_lbl (y : V → P) (t₀ : ∀ v, Y v) (A : ∀ v, X v → Y v → ℤ) (T : (∀ v, Y v) → ℚ)
    (z : P → ∀ v, X v) :
    appR (lblM y t₀ A) (push y T) z = appR A T (fun v => z (y v) v) := by
  classical
  unfold appR lblM push
  symm
  refine Fintype.sum_of_injective (fun t p v => if y v = p then t v else t₀ v) ?_ _ _ ?_ ?_
  · intro a b e
    funext v
    simpa using congrFun (congrFun e (y v)) v
  · intro w hw
    by_contra hc
    apply hw
    refine ⟨fun v => w (y v) v, funext fun p => funext fun v => ?_⟩
    have := prod_ne_zero_iff.1 (Int.cast_ne_zero.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul hc) p (mem_univ _)))
      v (mem_univ _)
    by_cases q : y v = p
    · subst q; simp
    · simp only [q, if_false] at this ⊢
      rcases eq_or_ne (w p v) (t₀ v) with e | e
      · exact e.symm
      · exact absurd (if_neg e) this
  · intro t
    congr 1
    · push_cast
      rw [prod_comm]
      refine prod_congr rfl fun v _ => ?_
      rw [Fintype.prod_eq_single (y v) fun p hp => by simp [Ne.symm hp]]
      simp
    · congr 2
      funext v
      simp

theorem loose_lbl (y : V → P) {θ acc J : ℝ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (t₀ : ∀ v, Y v)
    (h : Loose θ acc J 1 S T) : Loose θ acc J 1 (push y S) (push y T) := by
  obtain ⟨ι, _, A, c, Z, hcard, hc, hA, hZ⟩ := h
  refine ⟨ι, inferInstance, fun i => lblM y t₀ (A i), c, fun z => Z fun v => z (y v) v, hcard, hc,
    fun i p s t => ?_, fun z => ?_⟩
  · unfold lblM
    push_cast
    rw [abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => ?_
    split_ifs
    · exact hA i v _ _
    · simp
    · simp
  · simp only [appR_lbl]
    exact hZ _

/-- **`≲` survives merging legs.** -/
theorem mem_push [Nonempty P] (y : V → P) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (h : MemExpCondition memC S T) : MemExpCondition memC (push y S) (push y T) := by
  have hTp : Integral (push y T) := fun z => hT _
  obtain ⟨t₀, -⟩ := Function.ne_iff.1 h0
  refine mem_of_loose hTp 1 le_rfl fun η hη => ?_
  obtain ⟨n₀, hn₀, H⟩ := h η hη
  obtain ⟨a₀, ha₀⟩ := memC_bound hn₀
  refine ⟨8 * |a₀|, fun C hC n hn θ => ?_⟩
  have hn' : n₀ (C + 1) ≤ n := by
    have h1 := ha₀ (C + 1) (by linarith)
    have h2 : a₀ * (C + 1) ^ 3 ≤ |a₀| * (C + 1) ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h3 : (C + 1) ^ 3 ≤ (2 * C) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h4 : |a₀| * (C + 1) ^ 3 ≤ |a₀| * (2 * C) ^ 3 := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have e : |a₀| * (2 * C) ^ 3 = 8 * |a₀| * C ^ 3 := by ring
    linarith
  obtain ⟨J, hJ, hs⟩ := H (C + 1) (by linarith) n hn' θ
  have L := loose_lbl y (fun v _ => t₀ v) (loose_of_sign hs)
  have L2 : Loose θ (Real.exp (-(C + 1) * n)) J 1 (tensorPower n (push y S)) (tensorPower n (push y T)) :=
    loose_rename (fun _ => Equiv.piComm _) (fun _ => Equiv.piComm _) (fun x => rfl) (fun x => rfl) L
  exact loose_mono L2 le_rfl hJ (by simp)

end lbl

section val
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A spectral point: monotone, subadditive, normalised, multiplicative. -/
structure SPt (φ : Ob V → ℝ) : Prop where
  pt : Pt φ
  one : φ 1 = 1
  mul : ∀ A B, φ (A * B) = φ A * φ B

/-- The point read on tensors with legs `V'` labelled in `V`. -/
def lfunOf (φ : Ob V → ℝ) {V' : Type} [Fintype V'] [DecidableEq V'] (y : V' → V) : LFun V' :=
  fun _ _ T => φ (ob (push y T))

variable {φ : Ob V → ℝ} {V' : Type} [Fintype V'] [DecidableEq V']

theorem lpt_lfunOf [Nonempty V] (h : SPt φ) (y : V' → V) : LPt (lfunOf φ y) where
  mono X Y _ _ S T hST := h.pt.mono _ _ (rs_push y hST)
  add X _ S T := by
    show φ (ob (push y (S + T))) ≤ φ (ob (push y S)) + φ (ob (push y T))
    have e : push y (S + T) = push y S + push y T := funext fun _ => rfl
    rw [e]
    exact h.pt.add _ _ _
  zero X _ := by
    show φ (ob (push y (0 : (∀ v, X v) → ℚ))) = 0
    have e : push y (0 : (∀ v, X v) → ℚ) = 0 := funext fun _ => rfl
    rw [e]
    exact h.pt.zero _
  one := by
    show φ (ob (push y (fun _ : ∀ _ : V', Unit => (1 : ℚ)))) = 1
    rw [← h.one]
    exact h.pt.eq_of (fun _ => ()) (fun _ _ => ()) (fun _ => rfl) (fun _ => rfl)
  mul X Y _ _ S T := by
    show φ (ob (push y (tensorKroneckerProduct S T))) = φ (ob (push y S)) * φ (ob (push y T))
    rw [← h.mul]
    exact h.pt.eq_of (fun s => (fun v => (s v).1, fun v => (s v).2)) (fun p v => (p.1 v, p.2 v))
      (fun _ => rfl) (fun _ => rfl)

theorem one_le_lfun [Nonempty V] (h : SPt φ) (y : V' → V) {X : V' → Type} [∀ v, Fintype (X v)]
    {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ lfunOf φ y X T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  have h0 : (ob (push y T)).f ≠ 0 := fun h0 => ht (congrFun h0 (fun _ => t))
  rw [← h.one]
  exact h.pt.mono _ _ (one_rs h0)

theorem lfun_const [Nonempty V] (h : SPt φ) (y : V' → V) (hy : ∀ u v, y u = y v) {X : V' → Type}
    [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) : lfunOf φ y X T ≤ 1 := by
  obtain ⟨p, hp⟩ : ∃ p : V, ∀ v, y v = p := by
    by_cases hV : Nonempty V'
    · obtain ⟨v₀⟩ := hV
      exact ⟨y v₀, fun v => hy v v₀⟩
    · exact ⟨Classical.arbitrary V, fun v => (hV ⟨v⟩).elim⟩
  have e : push y T = fun z : V → (∀ v, X v) => T (z p) := funext fun z => by
    show T (fun v => z (y v) v) = T (z p)
    congr 1
    funext v
    rw [hp v]
  rw [← h.one]
  show φ (ob (push y T)) ≤ φ 1
  rw [e]
  exact h.pt.mono _ _ (rs_leg p T)

theorem log_lfun_const [Nonempty V] (h : SPt φ) (y : V' → V) (hy : ∀ u v, y u = y v) {X : V' → Type}
    [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) : Real.log (lfunOf φ y X T) = 0 := by
  by_cases hT : T = 0
  · subst hT
    rw [(lpt_lfunOf h y).zero, Real.log_zero]
  · rw [le_antisymm (lfun_const h y hy T) (one_le_lfun h y hT), Real.log_one]

/-- **The valuation of a spectral point.** -/
def valOf [Nonempty V] (h : SPt φ) : TensorValuation V where
  val x := Real.log (lfunOf φ x.y x.X x.T)
  zero y := by
    show Real.log (lfunOf φ y _ 0) = 0
    rw [(lpt_lfunOf h y).zero, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (one_le_lfun h y hS)) ((lpt_lfunOf h y).mono _ _ S T H)
  mul S T y hS hT := by
    show Real.log (lfunOf φ y _ (tensorKroneckerProduct S T)) = Real.log (lfunOf φ y _ S) + Real.log (lfunOf φ y _ T)
    rw [(lpt_lfunOf h y).mul, Real.log_mul (one_pos.trans_le (one_le_lfun h y hS)).ne'
      (one_pos.trans_le (one_le_lfun h y hT)).ne']
  push f T y _ := by
    show Real.log (φ (ob (push y (push f T)))) = Real.log (φ (ob (push (y ∘ f) T)))
    congr 1
    exact h.pt.eq_of (fun w v => w (f v) v) (fun s _ => s) (fun _ => rfl) (fun _ => rfl)
  add := fun {V' X} _ _ _ S T y hS hT hST => by
    show Real.log (lfunOf φ y X (S + T)) ≤ max (Real.log (lfunOf φ y X S)) (Real.log (lfunOf φ y X T)) +
      Real.log (lfunOf φ y _ (equalityTensor (A := Bool) (univ : Finset V')))
    rcases isEmpty_or_nonempty V' with hV | hV
    · have hy : ∀ u v : V', y u = y v := fun u => (IsEmpty.false u).elim
      simp only [log_lfun_const h y hy, max_self, add_zero, le_refl]
    have hL := lpt_lfunOf h y
    have h1 := one_le_lfun h y hS
    have h2 := one_le_lfun h y hT
    have h3 := one_le_lfun h y hST
    have hG : equalityTensor (A := Bool) (univ : Finset V') ≠ 0 := fun h0 => by
      have := congrFun h0 (fun _ => true)
      simp [equalityTensor] at this
    have h4 := one_le_lfun h y hG
    refine (Real.log_le_log (by linarith) (hL.binom S T)).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    gcongr
    rcases max_choice (lfunOf φ y X S) (lfunOf φ y X T) with e | e <;> rw [e]
    exacts [le_max_left _ _, le_max_right _ _]
  const T y hy := log_lfun_const h y hy T

theorem valOf_dist [Nonempty V] (h : SPt φ)
    (hrel : ∀ S' T' : Ob V, Integral (X := fun _ => T'.X) T'.f →
      MemExpCondition memC (X := fun _ => S'.X) (Y := fun _ => T'.X) S'.f T'.f → φ S' ≤ φ T') :
    (valOf h).distLeAdd memC := fun {V' X Y} _ _ _ _ S T y _ hT hS0 hT0 H =>
  Real.log_le_log (one_pos.trans_le (one_le_lfun h y hS0))
    (hrel (ob (push y S)) (ob (push y T)) (fun z => hT _) (mem_push y hT hT0 H))

end val

end OwnAbc.Step9.Dual
