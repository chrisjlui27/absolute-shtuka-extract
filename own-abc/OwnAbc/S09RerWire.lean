import OwnAbc.S09DualBits

/-!
# Step 9, rerouting part 1: a contraction of local factors is a restriction of copies of one network

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §11 ("Wiring").

Points `Λ`. The *network tensor* `netN L` is the direct sum, over ordered pairs `e = (p, q)` of distinct points, of
the wire on `e` with `L e` bits (`wireE`): at each point the letter is `(e, bits)`; the wire asks that all points
name the same `e`, that the bits at `p` and `q` agree, and that all other bits are `0`.

A *contraction of local factors*: bits `ξ : Var`, each with a home point; factors `j : Fac` at points `place j`,
reading only the bits `reads j` and the input letter at their point. Its value is
`Σ_v Π_j f_j(x_{place j}, v)`. A *bond* is a pair `(ξ, q)` with `q ≠ home ξ` where some factor at `q` reads `ξ`;
it lies on the edge `(home ξ, q)`.

**Theorem** (`wire_restr`). If every edge `e` gets copies `c` (`as c = e`) carrying at least its bonds,
`#bonds(e) ≤ L e · #copies(e)`, then the contraction is an integer restriction of `Π_c netN L`, with matrix
entries at most `2^{|Var|} Π_j M_j`.

The restriction at a point reads the copies' letters: the bits of a bond sit in a fixed slot of a copy of its edge,
the home point checks them against its own bits, the far point reads them; the sum over the copies' letters
collapses to the sum over the bits.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Rer
open Finset ArithmeticProofFramework OwnAbc.Step9.Dual

/-- Ordered pairs of distinct points: the coarse edges. -/
abbrev Ed (Λ : Type) := {e : Λ × Λ // e.1 ≠ e.2}

section Net
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {M : ℕ}

/-- The wire on the edge `e` with `L e` bits, inside the direct-sum alphabet. -/
def wireE (L : Ed Λ → ℕ) (e : Ed Λ) (y : Λ → Ed Λ × (Fin M → Bool)) : ℚ :=
  if (∀ r, (y r).1 = e) ∧ (y e.1.1).2 = (y e.1.2).2 ∧ (∀ r, r ≠ e.1.1 → r ≠ e.1.2 → ∀ i, (y r).2 i = false) ∧
      (∀ r (i : Fin M), L e ≤ (i : ℕ) → (y r).2 i = false) then 1 else 0

/-- The network tensor: the direct sum of all wires. -/
def netN (L : Ed Λ → ℕ) (y : Λ → Ed Λ × (Fin M → Bool)) : ℚ := ∑ e, wireE L e y

/-- Copies of the network tensor, indexed by `Cp`. -/
def powN {Cp : Type} [Fintype Cp] (L : Ed Λ → ℕ) (y : Λ → Cp → Ed Λ × (Fin M → Bool)) : ℚ :=
  ∏ c, netN L fun p => y p c

theorem wireE_ne {L : Ed Λ → ℕ} {e : Ed Λ} {y : Λ → Ed Λ × (Fin M → Bool)} (h : wireE L e y ≠ 0) :
    (∀ r, (y r).1 = e) ∧ (y e.1.1).2 = (y e.1.2).2 ∧ (∀ r, r ≠ e.1.1 → r ≠ e.1.2 → ∀ i, (y r).2 i = false) ∧
      (∀ r (i : Fin M), L e ≤ (i : ℕ) → (y r).2 i = false) := by
  unfold wireE at h
  by_contra hc
  exact h (if_neg hc)

theorem netN_ne {L : Ed Λ → ℕ} {y : Λ → Ed Λ × (Fin M → Bool)} (h : netN L y ≠ 0) :
    ∃ e, wireE L e y ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (sum_eq_zero fun e _ => hc e)

end Net

section Wire
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {M : ℕ}
variable {Xin Var Fac Cp : Type} [Fintype Var] [DecidableEq Var] [Fintype Fac] [Fintype Cp] [DecidableEq Cp]

/-- The contraction of local factors. -/
def contr (place : Fac → Λ) (f : Fac → Xin → (Var → Bool) → ℤ) (x : Λ → Xin) : ℤ :=
  ∑ v : Var → Bool, ∏ j, f j (x (place j)) v

/-- A bond: a bit read at a point other than its home. -/
def IsBond (home : Var → Λ) (place : Fac → Λ) (reads : Fac → Finset Var) (b : Var × Λ) : Prop := b.2 ≠ home b.1 ∧ ∃ j, place j = b.2 ∧ b.1 ∈ reads j

instance (home : Var → Λ) (place : Fac → Λ) (reads : Fac → Finset Var) :
    DecidablePred (IsBond home place reads) := fun _ => by unfold IsBond; infer_instance

abbrev Bd (home : Var → Λ) (place : Fac → Λ) (reads : Fac → Finset Var) := {b : Var × Λ // IsBond home place reads b}

/-- The edge of a bond. -/
def bEdge {home : Var → Λ} {place : Fac → Λ} {reads : Fac → Finset Var} (b : Bd home place reads) : Ed Λ := ⟨(home b.1.1, b.1.2), Ne.symm b.2.1⟩

variable {home : Var → Λ} {place : Fac → Λ} {reads : Fac → Finset Var}

/-- Packing bonds into copies. -/
def g0 (as : Cp → Ed Λ) (L : Ed Λ → ℕ) (hLM : ∀ e, L e ≤ M) :
    (Σ e : Ed Λ, {c // as c = e} × Fin (L e)) → Cp × Fin M :=
  fun q => (q.2.1.1, Fin.castLE (hLM q.1) q.2.2)

theorem g0_inj (as : Cp → Ed Λ) (L : Ed Λ → ℕ) (hLM : ∀ e, L e ≤ M) : Function.Injective (g0 as L hLM) := by
  rintro ⟨e, c, i⟩ ⟨e', c', i'⟩ h
  simp only [g0, Prod.mk.injEq] at h
  obtain ⟨hc, hi⟩ := h
  have he : e = e' := c.2.symm.trans (hc ▸ c'.2)
  subst he
  have hc' : c = c' := Subtype.ext hc
  have hi' : i = i' := Fin.ext (by simpa using congrArg Fin.val hi)
  rw [hc', hi']

section Slot
variable (as : Cp → Ed Λ) (L : Ed Λ → ℕ) (hLM : ∀ e, L e ≤ M)
  (emb : ∀ e, {b : Bd home place reads // bEdge b = e} ↪ {c // as c = e} × Fin (L e))

/-- The slot (copy, bit) of a bond. -/
def slot (b : Bd home place reads) : Cp × Fin M :=
  g0 as L hLM (Sigma.map id (fun e => emb e) ((Equiv.sigmaFiberEquiv bEdge).symm b))

theorem slot_inj : Function.Injective (slot as L hLM emb) := by
  refine (g0_inj as L hLM).comp ((Function.Injective.sigma_map Function.injective_id fun e => (emb e).injective).comp
    (Equiv.injective _))

theorem as_slot (b : Bd home place reads) : as (slot as L hLM emb b).1 = bEdge b :=
  (emb (bEdge b) ⟨b, rfl⟩).1.2

theorem slot_lt (b : Bd home place reads) : ((slot as L hLM emb b).2 : ℕ) < L (bEdge b) :=
  (emb (bEdge b) ⟨b, rfl⟩).2.2

/-- The restriction matrix at a point. -/
def wmat (f : Fac → Xin → (Var → Bool) → ℤ) (p : Λ) (a : Xin) (z : Cp → Ed Λ × (Fin M → Bool)) : ℤ :=
  ∑ w : Var → Bool,
    if (∀ c, (z c).1 = as c) ∧ (∀ c i, (∀ b, slot as L hLM emb b ≠ (c, i)) → (z c).2 i = false) ∧
        (∀ ξ, home ξ ≠ p → w ξ = false) ∧
        (∀ b : Bd home place reads, home b.1.1 = p →
          (z (slot as L hLM emb b).1).2 (slot as L hLM emb b).2 = w b.1.1) then
      ∏ j ∈ univ.filter (fun j => place j = p), f j a (fun ξ => if home ξ = p then w ξ else
        if h : IsBond home place reads (ξ, p) then (z (slot as L hLM emb ⟨(ξ, p), h⟩).1).2
          (slot as L hLM emb ⟨(ξ, p), h⟩).2 else false)
    else 0

end Slot

/-- The copies' letters determined by the bits. -/
def yv (as : Cp → Ed Λ) (sl : Bd home place reads → Cp × Fin M) (v : Var → Bool) :
    Λ → Cp → Ed Λ × (Fin M → Bool) :=
  fun p c => (as c, fun i => if p = (as c).1.1 ∨ p = (as c).1.2 then
    (if h : ∃ b, sl b = (c, i) then v h.choose.1.1 else false) else false)

theorem yv_slot {as : Cp → Ed Λ} {sl : Bd home place reads → Cp × Fin M} (hsl : Function.Injective sl)
    (v : Var → Bool) (b : Bd home place reads) {p : Λ} (hp : p = (as (sl b).1).1.1 ∨ p = (as (sl b).1).1.2) :
    (yv as sl v p (sl b).1).2 (sl b).2 = v b.1.1 := by
  simp only [yv, if_pos hp]
  have h : ∃ b', sl b' = ((sl b).1, (sl b).2) := ⟨b, rfl⟩
  rw [dif_pos h]
  have := hsl (h.choose_spec)
  rw [this]

theorem wire_restr [Nonempty Λ] (f : Fac → Xin → (Var → Bool) → ℤ)
    (hloc : ∀ j a v v', (∀ ξ ∈ reads j, v ξ = v' ξ) → f j a v = f j a v')
    (Mf : Fac → ℝ) (hMf1 : ∀ j, 1 ≤ Mf j) (hMf : ∀ j a v, |(f j a v : ℝ)| ≤ Mf j)
    (L : Ed Λ → ℕ) (hLM : ∀ e, L e ≤ M) (as : Cp → Ed Λ)
    (hcap : ∀ e, Fintype.card {b : Bd home place reads // bEdge b = e} ≤ L e * Fintype.card {c // as c = e}) :
    ∃ A : ∀ _ : Λ, Xin → (Cp → Ed Λ × (Fin M → Bool)) → ℤ,
      (∀ p a z, (|A p a z| : ℝ) ≤ 2 ^ Fintype.card Var * ∏ j, Mf j) ∧
      ∀ x, ((contr place f x : ℤ) : ℝ) = appR A (powN L) x := by
  have hemb : ∀ e, Nonempty ({b : Bd home place reads // bEdge b = e} ↪ {c // as c = e} × Fin (L e)) := fun e =>
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_prod, Fintype.card_fin, mul_comm]; exact hcap e)
  let emb := fun e => (hemb e).some
  set sl := slot as L hLM emb with hsl_def
  have hinj : Function.Injective sl := slot_inj as L hLM emb
  have has : ∀ b, as (sl b).1 = bEdge b := as_slot as L hLM emb
  have hlt : ∀ b, ((sl b).2 : ℕ) < L (bEdge b) := slot_lt as L hLM emb
  have hP1 : (1 : ℝ) ≤ ∏ j, Mf j := one_le_prod₀ fun j _ => hMf1 j
  refine ⟨wmat as L hLM emb f, fun p a z => ?_, fun x => ?_⟩
  · -- the size of the matrix entries
    unfold wmat
    push_cast
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ w : Var → Bool, |(if (∀ c, (z c).1 = as c) ∧ (∀ c i, (∀ b, sl b ≠ (c, i)) → (z c).2 i = false) ∧
        (∀ ξ, home ξ ≠ p → w ξ = false) ∧ (∀ b : Bd home place reads, home b.1.1 = p → (z (sl b).1).2 (sl b).2 = w b.1.1)
        then ∏ j ∈ univ.filter (fun j => place j = p), (f j a (fun ξ => if home ξ = p then w ξ else
          if h : IsBond home place reads (ξ, p) then (z (sl ⟨(ξ, p), h⟩).1).2 (sl ⟨(ξ, p), h⟩).2 else false) : ℝ)
        else 0)| ≤ ∏ j, Mf j := by
      intro w
      split_ifs
      · rw [abs_prod]
        calc _ ≤ ∏ j ∈ univ.filter (fun j => place j = p), Mf j :=
              prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hMf _ _ _
          _ ≤ ∏ j, Mf j := prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun j _ => by linarith [hMf1 j])
              fun j _ _ => hMf1 j
      · rw [abs_zero]; linarith
    calc _ ≤ ∑ _w : Var → Bool, ∏ j, Mf j := sum_le_sum fun w _ => hterm w
      _ = _ := by simp
  -- the identity
  set Wv : (Var → Bool) → Λ → Var → Bool := fun v p ξ => if home ξ = p then v ξ else false with hWv
  have hWinj : Function.Injective Wv := fun v v' h => funext fun ξ => by
    have := congrFun (congrFun h (home ξ)) ξ
    simpa [hWv] using this
  -- the condition and the local product
  set cond : Λ → (Cp → Ed Λ × (Fin M → Bool)) → (Var → Bool) → Prop := fun p z w =>
    (∀ c, (z c).1 = as c) ∧ (∀ c i, (∀ b, sl b ≠ (c, i)) → (z c).2 i = false) ∧
        (∀ ξ, home ξ ≠ p → w ξ = false) ∧ (∀ b : Bd home place reads, home b.1.1 = p → (z (sl b).1).2 (sl b).2 = w b.1.1)
    with hcond
  set mx : Λ → (Var → Bool) → (Cp → Ed Λ × (Fin M → Bool)) → Var → Bool := fun p w z ξ =>
    if home ξ = p then w ξ else
      if h : IsBond home place reads (ξ, p) then (z (sl ⟨(ξ, p), h⟩).1).2 (sl ⟨(ξ, p), h⟩).2 else false with hmxd
  set G : Λ → (Cp → Ed Λ × (Fin M → Bool)) → (Var → Bool) → ℝ := fun p z w =>
    if cond p z w then ∏ j ∈ univ.filter (fun j => place j = p), (f j (x p) (mx p w z) : ℝ) else 0 with hG
  have hA : ∀ p z, ((wmat as L hLM emb f p (x p) z : ℤ) : ℝ) = ∑ w, G p z w := by
    intro p z
    unfold wmat
    push_cast
    rfl
  have happ : appR (wmat as L hLM emb f) (powN L) x =
      ∑ W : Λ → Var → Bool, ∑ y : Λ → Cp → Ed Λ × (Fin M → Bool), (∏ p, G p (y p) (W p)) * (powN L y : ℝ) := by
    unfold appR
    simp only [hA, Fintype.prod_sum, sum_mul]
    exact sum_comm
  rw [happ]
  unfold contr
  push_cast
  refine Fintype.sum_of_injective Wv hWinj _ _ (fun W hW => ?_) (fun v => ?_)
  · -- `W` not of the form `Wv v`: some point holds a bit that is not its own
    obtain ⟨p, ξ, hξ, hW'⟩ : ∃ p ξ, home ξ ≠ p ∧ W p ξ ≠ false := by
      by_contra hc
      push Not at hc
      refine hW ⟨fun ξ => W (home ξ) ξ, funext fun p => funext fun ξ => ?_⟩
      by_cases h : home ξ = p
      · simp [hWv, h]
      · simp [hWv, h, hc p ξ h]
    refine sum_eq_zero fun y _ => ?_
    rw [prod_eq_zero (mem_univ p), zero_mul]
    simp only [hG]
    rw [if_neg]
    exact fun hc => hW' (hc.2.2.1 ξ hξ)
  · -- the sum over the copies' letters collapses
    symm
    rw [sum_eq_single (yv as sl v)]
    · have hc : ∀ p, cond p (yv as sl v p) (Wv v p) := by
        intro p
        refine ⟨fun c => rfl, fun c i hb => ?_, fun ξ hξ => by simp [hWv, hξ], fun b hb => ?_⟩
        · simp only [yv]
          split_ifs with h1 h2
          · exact absurd h2.choose_spec (hb _)
          · rfl
          · rfl
        · rw [yv_slot hinj v b (Or.inl (by rw [has b]; exact hb.symm))]
          simp [hWv, hb]
      have hmx : ∀ p, ∀ j ∈ univ.filter (fun j => place j = p),
          (f j (x p) (mx p (Wv v p) (yv as sl v p)) : ℝ) = f j (x (place j)) v := by
        intro p j hj
        rw [mem_filter] at hj
        rw [hj.2]
        congr 1
        refine hloc j _ _ _ fun ξ hξ => ?_
        simp only [hmxd]
        by_cases hh : home ξ = p
        · simp [hh, hWv]
        · have hB : IsBond home place reads (ξ, p) := ⟨Ne.symm hh, j, hj.2, hξ⟩
          rw [if_neg hh, dif_pos hB]
          exact yv_slot hinj v ⟨(ξ, p), hB⟩ (Or.inr (by rw [has]; rfl))
      have hpow : (powN L (yv as sl v) : ℝ) = 1 := by
        unfold powN
        push_cast
        refine prod_eq_one fun c _ => ?_
        unfold netN
        push_cast
        rw [sum_eq_single (as c)]
        · unfold wireE
          rw [if_pos]
          · norm_num
          refine ⟨fun r => rfl, ?_, fun r h1 h2 i => ?_, fun r i hi => ?_⟩
          · funext i
            simp [yv]
          · simp [yv, h1, h2]
          · simp only [yv]
            split_ifs with h1 h2
            · exfalso
              have hb := h2.choose_spec
              have h3 := hlt h2.choose
              have h4 := has h2.choose
              rw [hb] at h3 h4
              simp only at h3 h4
              rw [← h4] at h3
              omega
            · rfl
            · rfl
        · intro e _ he
          have : wireE L e (fun p => yv as sl v p c) = 0 := by
            unfold wireE
            rw [if_neg]
            rintro ⟨h1, -⟩
            exact he (h1 (Classical.arbitrary Λ)).symm
          rw [this]; simp
        · intro h; exact absurd (mem_univ _) h
      rw [hpow, mul_one]
      calc ∏ p, G p (yv as sl v p) (Wv v p) =
            ∏ p, ∏ j ∈ univ.filter (fun j => place j = p), (f j (x (place j)) v : ℝ) := by
            refine prod_congr rfl fun p _ => ?_
            simp only [hG]
            rw [if_pos (hc p)]
            exact prod_congr rfl (hmx p)
        _ = ∏ j, (f j (x (place j)) v : ℝ) := prod_fiberwise univ place _
    · intro y _ hy
      by_contra hne
      obtain ⟨hG0, hP0⟩ := mul_ne_zero_iff.1 hne
      have hc : ∀ p, cond p (y p) (Wv v p) := fun p => by
        by_contra h
        exact hG0 (prod_eq_zero (mem_univ p) (by simp only [hG]; rw [if_neg h]))
      have hP : ∀ c, netN L (fun p => y p c) ≠ 0 := fun c h =>
        hP0 (by unfold powN; push_cast; exact prod_eq_zero (mem_univ c) (by rw [h]; simp))
      refine hy (funext fun p => funext fun c => ?_)
      obtain ⟨e, he⟩ := netN_ne (hP c)
      obtain ⟨h1, h2, h3, -⟩ := wireE_ne he
      have hec : e = as c := (h1 p).symm.trans ((hc p).1 c)
      subst hec
      refine Prod.ext ((hc p).1 c) (funext fun i => ?_)
      simp only [yv]
      by_cases hb : ∃ b, sl b = (c, i)
      · rw [dif_pos hb]
        have hbe := hb.choose_spec
        set b := hb.choose
        have hab : as c = bEdge b := by have := has b; rwa [hbe] at this
        have hm := (hc (home b.1.1)).2.2.2 b rfl
        rw [hbe] at hm
        simp only [hWv, if_true] at hm
        have h11 : (as c).1.1 = home b.1.1 := by rw [hab]; rfl
        split_ifs with hp
        · rcases hp with hp | hp
          · rw [hp, h11]; exact hm
          · rw [hp, ← h2, h11]; exact hm
        · push Not at hp
          exact h3 p hp.1 hp.2 i
      · have := (hc p).2.1 c i (by push Not at hb; exact hb)
        rw [this, dif_neg hb]
        split_ifs <;> rfl
    · intro h; exact absurd (mem_univ _) h

/-- Copies can be shared out among the edges as soon as there are enough of them. -/
theorem exists_as [Nonempty (Ed Λ)] (k : Ed Λ → ℕ) (hk : ∑ e, k e ≤ Fintype.card Cp) :
    ∃ as : Cp → Ed Λ, ∀ e, k e ≤ Fintype.card {c // as c = e} := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Σ e, Fin (k e)) (β := Cp) (by simpa using hk)
  classical
  set as : Cp → Ed Λ := fun c => if h : ∃ q, ι q = c then h.choose.1 else Classical.arbitrary _ with has_def
  refine ⟨as, fun e => ?_⟩
  have hmem : ∀ t : Fin (k e), as (ι ⟨e, t⟩) = e := by
    intro t
    have h : ∃ q, ι q = ι ⟨e, t⟩ := ⟨_, rfl⟩
    simp only [has_def]
    rw [dif_pos h, ι.injective h.choose_spec]
  have := Fintype.card_le_of_injective (fun t : Fin (k e) => (⟨ι ⟨e, t⟩, hmem t⟩ : {c // as c = e}))
    fun t t' h => by
      have := ι.injective (Subtype.ext_iff.1 h)
      simpa using this
  simpa using this

/-- **Wiring.** With `#bonds(e) / L e + 1` copies per edge available, the contraction is a restriction. -/
theorem wire_restr' [Nonempty Λ] [Nonempty (Ed Λ)] (f : Fac → Xin → (Var → Bool) → ℤ)
    (hloc : ∀ j a v v', (∀ ξ ∈ reads j, v ξ = v' ξ) → f j a v = f j a v')
    (Mf : Fac → ℝ) (hMf1 : ∀ j, 1 ≤ Mf j) (hMf : ∀ j a v, |(f j a v : ℝ)| ≤ Mf j)
    (L : Ed Λ → ℕ) (hL : ∀ e, 0 < L e) (hLM : ∀ e, L e ≤ M)
    (hcp : ∑ e, (Fintype.card {b : Bd home place reads // bEdge b = e} / L e + 1) ≤ Fintype.card Cp) :
    ∃ A : ∀ _ : Λ, Xin → (Cp → Ed Λ × (Fin M → Bool)) → ℤ,
      (∀ p a z, (|A p a z| : ℝ) ≤ 2 ^ Fintype.card Var * ∏ j, Mf j) ∧
      ∀ x, ((contr place f x : ℤ) : ℝ) = appR A (powN L) x := by
  obtain ⟨as, has⟩ := exists_as _ hcp
  refine wire_restr (home := home) f hloc Mf hMf1 hMf L hLM as fun e => ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ (has e))
  exact (Nat.lt_mul_div_succ _ (hL e)).le

end Wire

end OwnAbc.Step9.Rer
