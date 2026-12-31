import OwnAbc.S09RerGrid
import OwnAbc.S09RerWire

/-!
# Step 9, rerouting part 8: placing a grid of cycle networks

Status: **ours** (Mathlib + release *definitions*). Memo §11 ("Wiring").

A grid contraction whose cells are cycle networks is a contraction of local factors (`contr`):
* the binary variables are the bits of the fine point values and the side bits of every cell;
* the factors are the four leg matrices of every cell, put at the rounded position `rnd` of the leg, and one end
  check per end of every fine wire, put at a given coarse point `cpl` (where it reads the outer value);
* a point's bits live at the rounded point, a side's bits at the rounded first leg of the side.

`GC_place` is the identity; `card_bonds_le` bounds the bits read away from home along a coarse edge `e` by the side
bits of the sides whose rounded legs span `e` plus `k·u` per wire end whose rounded point and check point span `e`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace OwnAbc.Step9.Rer
open Finset

variable {g k u : ℕ} {nb : Fin g × Fin g → Fin 4 → ℕ}

/-- Binary variables: point bits and side bits. -/
abbrev PVar (g k u : ℕ) (nb : Fin g × Fin g → Fin 4 → ℕ) :=
  (Pt g × Fin k × Fin u) ⊕ (Σ c : Fin g × Fin g, Σ i : Fin 4, Fin (nb c i))

instance pvDec : DecidableEq (PVar g k u nb) := instDecidableEqSum
instance pvFin : Fintype (PVar g k u nb) := instFintypeSum _ _

/-- Factors: wire-end checks and cell legs. -/
abbrev PFac (g : ℕ) := ((Bool × Fin g) × Bool) ⊕ ((Fin g × Fin g) × Fin 4)

/-- The point values carried by the variables. -/
def ptv (v : PVar g k u nb → Bool) (p : Pt g) : Fin k → Fin (2 ^ u) :=
  fun t => bitsE u fun b => v (Sum.inl (p, t, b))

/-- The side bits carried by the variables. -/
def sdv (v : PVar g k u nb → Bool) (c : Fin g × Fin g) (i : Fin 4) : Fin (nb c i) → Bool :=
  fun m => v (Sum.inr ⟨c, i, m⟩)

/-- The end point of a fine wire. -/
def endPt (q : Bool × Fin g) (b : Bool) : Pt g := (q.1, if b then Fin.last g else 0, q.2)

/-- The four leg matrices of a cycle network, as one function of the leg. -/
def legval {R : Type} {nb' : Fin 4 → ℕ} (cn : CycM R nb') (w : R) (Y : ∀ i, Fin (nb' i) → Bool) : Fin 4 → ℤ :=
  ![cn.a0 w (Y 3) (Y 0), cn.a1 w (Y 0) (Y 1), cn.a2 w (Y 1) (Y 2), cn.a3 w (Y 2) (Y 3)]

variable {Λ Xin : Type} [Fintype Λ] [DecidableEq Λ]

/-- The factors. -/
def pf (net : ∀ c, CycM (Fin k → Fin (2 ^ u)) (nb c)) (bdV : Bool → Bool × Fin g → Xin → (Fin k → Fin (2 ^ u))) :
    PFac g → Xin → (PVar g k u nb → Bool) → ℤ
  | Sum.inl (q, b), a, v => if ptv v (endPt q b) = bdV b q a then 1 else 0
  | Sum.inr (c, l), _, v => legval (net c) (ptv v (legs c l)) (sdv v c) l

/-- The places. -/
def pplace (rnd : Pt g → Λ) (cpl : Bool → Bool × Fin g → Λ) : PFac g → Λ
  | Sum.inl (q, b) => cpl b q
  | Sum.inr (c, l) => rnd (legs c l)

/-- The variables each factor reads. -/
def preads : PFac g → Finset (PVar g k u nb)
  | Sum.inl (q, b) => univ.image fun tb : Fin k × Fin u => Sum.inl (endPt q b, tb)
  | Sum.inr (c, l) => (univ.image fun tb : Fin k × Fin u => Sum.inl (legs c l, tb)) ∪
      (univ.image fun m : Fin (nb c (l + 3)) => Sum.inr ⟨c, l + 3, m⟩) ∪
      (univ.image fun m : Fin (nb c l) => Sum.inr ⟨c, l, m⟩)

/-- The homes. -/
def phome (rnd : Pt g → Λ) : PVar g k u nb → Λ
  | Sum.inl (p, _) => rnd p
  | Sum.inr ⟨c, i, _⟩ => rnd (legs c i)

theorem pf_loc (net : ∀ c, CycM (Fin k → Fin (2 ^ u)) (nb c)) (bdV : Bool → Bool × Fin g → Xin → (Fin k → Fin (2 ^ u)))
    (j : PFac g) (a : Xin) (v v' : PVar g k u nb → Bool) (h : ∀ ξ ∈ preads j, v ξ = v' ξ) :
    pf net bdV j a v = pf net bdV j a v' := by
  rcases j with ⟨q, b⟩ | ⟨c, l⟩
  · have : ptv v (endPt q b) = ptv v' (endPt q b) := by
      funext t; unfold ptv; congr 1; funext bb
      exact h _ (by simp [preads])
    simp only [pf, this]
  · have h1 : ptv v (legs c l) = ptv v' (legs c l) := by
      funext t; unfold ptv; congr 1; funext bb
      exact h _ (by simp [preads])
    have h2 : sdv v c (l + 3) = sdv v' c (l + 3) := by
      funext m; exact h _ (by simp [preads])
    have h3 : sdv v c l = sdv v' c l := by
      funext m; exact h _ (by simp [preads])
    simp only [pf]
    rw [h1]
    fin_cases l
    · simp only [legval]
      have h2' : sdv v c 3 = sdv v' c 3 := h2
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [h2', show sdv v c 0 = sdv v' c 0 from h3]
    · have h2' : sdv v c 0 = sdv v' c 0 := h2
      have h3' : sdv v c 1 = sdv v' c 1 := h3
      simp only [legval]
      show (net c).a1 _ (sdv v c 0) (sdv v c 1) = (net c).a1 _ (sdv v' c 0) (sdv v' c 1)
      rw [h2', h3']
    · have h2' : sdv v c 1 = sdv v' c 1 := h2
      have h3' : sdv v c 2 = sdv v' c 2 := h3
      show (net c).a2 _ (sdv v c 1) (sdv v c 2) = (net c).a2 _ (sdv v' c 1) (sdv v' c 2)
      rw [h2', h3']
    · have h2' : sdv v c 2 = sdv v' c 2 := h2
      have h3' : sdv v c 3 = sdv v' c 3 := h3
      show (net c).a3 _ (sdv v c 2) (sdv v c 3) = (net c).a3 _ (sdv v' c 2) (sdv v' c 3)
      rw [h2', h3']

/-- Variables as point values and side bits. -/
def pvEquiv : (PVar g k u nb → Bool) ≃ (Pt g → Fin k → Fin (2 ^ u)) × (∀ c i, Fin (nb c i) → Bool) where
  toFun v := (ptv v, sdv v)
  invFun z ξ := match ξ with
    | Sum.inl (p, t, b) => (bitsE u).symm (z.1 p t) b
    | Sum.inr ⟨c, i, m⟩ => z.2 c i m
  left_inv v := by
    funext ξ
    rcases ξ with ⟨p, t, b⟩ | ⟨c, i, m⟩
    · simp [ptv]
    · rfl
  right_inv z := by
    obtain ⟨ψ, Y⟩ := z
    simp only [Prod.mk.injEq]
    exact ⟨funext fun p => funext fun t => by simp [ptv], rfl⟩

/-- **Placement identity.** -/
theorem GC_place (net : ∀ c, CycM (Fin k → Fin (2 ^ u)) (nb c))
    (bdV : Bool → Bool × Fin g → Xin → (Fin k → Fin (2 ^ u))) (rnd : Pt g → Λ) (cpl : Bool → Bool × Fin g → Λ)
    (x : Λ → Xin) :
    GC (fun c => (net c).val) (fun q => bdV false q (x (cpl false q))) (fun q => bdV true q (x (cpl true q))) =
      contr (pplace rnd cpl) (pf net bdV) x := by
  unfold GC contr
  rw [← (pvEquiv (g := g) (k := k) (u := u) (nb := nb)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ψ _ => ?_
  simp only [CycM.val]
  rw [Fintype.prod_sum (fun c (y : ∀ i, Fin (nb c i) → Bool) => (net c).a0 (ψ (legs c 0)) (y 3) (y 0) *
    (net c).a1 (ψ (legs c 1)) (y 0) (y 1) * (net c).a2 (ψ (legs c 2)) (y 1) (y 2) *
    (net c).a3 (ψ (legs c 3)) (y 2) (y 3)), Finset.mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  have hv : pvEquiv (pvEquiv.symm (ψ, Y)) = (ψ, Y) := Equiv.apply_symm_apply _ _
  have hp : ptv (pvEquiv (g := g) (k := k) (u := u) (nb := nb) |>.symm (ψ, Y)) = ψ := congrArg Prod.fst hv
  have hs : sdv (pvEquiv (g := g) (k := k) (u := u) (nb := nb) |>.symm (ψ, Y)) = Y := congrArg Prod.snd hv
  rw [Fintype.prod_sum_type]
  congr 1
  · unfold ends
    symm
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun q _ => ?_
    rw [Fintype.prod_bool, mul_comm]
    simp only [pf, pplace, hp, endPt, if_true, Bool.false_eq_true, if_false]
  · symm
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun c _ => ?_
    rw [Fin.prod_univ_four]
    simp only [pf, pplace, hp, hs, legval]
    rfl

/-! ### Counting the bonds -/

/-- Side bits whose rounded legs span `e`. -/
def sideCnt (rnd : Pt g → Λ) (nb : Fin g × Fin g → Fin 4 → ℕ) (e : Ed Λ) : ℕ :=
  ∑ c, ∑ i : Fin 4, if (rnd (legs c i), rnd (legs c (i + 1))) = e.1 then nb c i else 0

/-- Wire-end bits whose rounded point and check point span `e`. -/
def endCnt (rnd : Pt g → Λ) (cpl : Bool → Bool × Fin g → Λ) (k u : ℕ) (e : Ed Λ) : ℕ :=
  ∑ qb : (Bool × Fin g) × Bool, if (rnd (endPt qb.1 qb.2), cpl qb.2 qb.1) = e.1 then k * u else 0

/-- Variables that can be read away from home along `e`. -/
def PGood (rnd : Pt g → Λ) (cpl : Bool → Bool × Fin g → Λ) (e : Ed Λ) : PVar g k u nb → Prop
  | Sum.inl (p, _) => ∃ qb : (Bool × Fin g) × Bool, endPt qb.1 qb.2 = p ∧ (rnd p, cpl qb.2 qb.1) = e.1
  | Sum.inr ⟨c, i, _⟩ => (rnd (legs c i), rnd (legs c (i + 1))) = e.1

instance (rnd : Pt g → Λ) (cpl : Bool → Bool × Fin g → Λ) (e : Ed Λ) :
    DecidablePred (PGood (k := k) (u := u) (nb := nb) rnd cpl e) := fun ξ => by
  rcases ξ with ⟨p, _⟩ | ⟨c, i, _⟩ <;> unfold PGood <;> infer_instance

theorem l3_succ (l : Fin 4) : l + 3 + 1 = l := by fin_cases l <;> rfl

theorem bond_good (rnd : Pt g → Λ) (cpl : Bool → Bool × Fin g → Λ) (e : Ed Λ)
    (b : Step9.Rer.Bd (phome (k := k) (u := u) (nb := nb) rnd) (pplace rnd cpl) preads) (hb : bEdge b = e) :
    PGood rnd cpl e b.1.1 := by
  obtain ⟨⟨ξ, P⟩, hne, j, hj, hr⟩ := b
  have he : e.1 = (phome rnd ξ, P) := by rw [← hb]; rfl
  simp only at hne hj hr
  rcases j with ⟨q, bb⟩ | ⟨c, l⟩
  · simp only [preads, mem_image, mem_univ, true_and] at hr
    obtain ⟨tb, rfl⟩ := hr
    exact ⟨(q, bb), rfl, by rw [he]; simp only [phome, ← hj]; rfl⟩
  · simp only [preads, mem_union, mem_image, mem_univ, true_and] at hr
    rcases hr with (⟨tb, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩
    · exact absurd (by rw [← hj]; rfl) hne
    · show (rnd (legs c (l + 3)), rnd (legs c (l + 3 + 1))) = e.1
      rw [he, l3_succ, ← hj]; rfl
    · exact absurd (by rw [← hj]; rfl) hne

theorem card_good_le (rnd : Pt g → Λ) (cpl : Bool → Bool × Fin g → Λ) (e : Ed Λ) :
    Fintype.card {ξ : PVar g k u nb // PGood rnd cpl e ξ} ≤ sideCnt rnd nb e + endCnt rnd cpl k u e := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_sum_type, add_comm]
  gcongr
  · -- side bits
    unfold sideCnt
    rw [Fintype.sum_sigma]
    refine sum_le_sum fun c _ => ?_
    rw [Fintype.sum_sigma]
    refine sum_le_sum fun i _ => ?_
    simp only [PGood]
    by_cases h : (rnd (legs c i), rnd (legs c (i + 1))) = e.1 <;> simp [h]
  · -- wire-end bits
    unfold endCnt
    calc ∑ ξ : Pt g × Fin k × Fin u, (if PGood (k := k) (u := u) (nb := nb) rnd cpl e (Sum.inl ξ) then 1 else 0)
        ≤ ∑ ξ : Pt g × Fin k × Fin u, ∑ qb : (Bool × Fin g) × Bool,
            (if endPt qb.1 qb.2 = ξ.1 ∧ (rnd (endPt qb.1 qb.2), cpl qb.2 qb.1) = e.1 then 1 else 0) := by
          refine sum_le_sum fun ξ _ => ?_
          split_ifs with h
          · obtain ⟨qb, h1, h2⟩ := h
            refine le_trans ?_ (single_le_sum (f := fun qb : (Bool × Fin g) × Bool =>
              if endPt qb.1 qb.2 = ξ.1 ∧ (rnd (endPt qb.1 qb.2), cpl qb.2 qb.1) = e.1 then 1 else 0)
              (fun _ _ => Nat.zero_le _) (mem_univ qb))
            rw [if_pos ⟨h1, by rw [h1]; exact h2⟩]
          · exact Nat.zero_le _
      _ = ∑ qb : (Bool × Fin g) × Bool, if (rnd (endPt qb.1 qb.2), cpl qb.2 qb.1) = e.1 then k * u else 0 := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun qb _ => ?_
          rw [Fintype.sum_prod_type]
          simp only [ite_and]
          rw [Finset.sum_comm]
          simp only [Finset.sum_ite_eq, mem_univ, if_true]
          by_cases h : (rnd (endPt qb.1 qb.2), cpl qb.2 qb.1) = e.1 <;> simp [h]

/-- **The bond count.** -/
theorem card_bonds_le (rnd : Pt g → Λ) (cpl : Bool → Bool × Fin g → Λ) (e : Ed Λ) :
    Fintype.card {b : Step9.Rer.Bd (phome (k := k) (u := u) (nb := nb) rnd) (pplace rnd cpl) preads // bEdge b = e} ≤
      sideCnt rnd nb e + endCnt rnd cpl k u e := by
  refine le_trans (Fintype.card_le_of_injective (fun b => (⟨b.1.1.1, bond_good rnd cpl e b.1 b.2⟩ :
    {ξ : PVar g k u nb // PGood rnd cpl e ξ})) ?_) (card_good_le rnd cpl e)
  intro b b' h
  have h1 : b.1.1.1 = b'.1.1.1 := congrArg Subtype.val h
  have h2 : b.1.1.2 = b'.1.1.2 := by
    have := congrArg (fun z : Ed Λ => z.1.2) (b.2.trans b'.2.symm)
    exact this
  exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))

end OwnAbc.Step9.Rer
