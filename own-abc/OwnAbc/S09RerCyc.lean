import OwnAbc.S09RerData

/-!
# Step 9, rerouting part 4: cycle networks

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §11
("Square networks").

A *cycle network* on the legs `0–1–2–3–0` over the letters `Q`: side `i` joins legs `i` and `i+1` and carries
`nb i` bits; leg `l` has an integer matrix reading its letter and the bits of its two sides (`CycM`). Its value is
the sum over all side bits of the product of the four matrices.

* `CycM.reindex`: the bits of a side may be renamed;
* `CycM.prodK`: `k` cycle networks on the letters of `k`-letter words multiply, and the bits add;
* `CycM.sumLab`: a sum of cycle networks with the same bits, indexed by `I` with `|I| ≤ 2^λ`, is one with `λ`
  more bits on every side (each side carries the summand's name; each leg checks its two sides agree);
* `tabC`: a square table, times an integer, is one with bits `(p, u−p, p, u−p)`;
* `pathC`: any integer tensor on `[2^u]⁴` is one with bits `(u, 2u, u, 0)`.

Entry bounds are carried along (`CycM.Bd`).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Rer
open Finset

/-- Bits encode a dyadic alphabet. -/
def bitsE (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivOfCardEq (by simp)

/-- The four leg matrices of a cycle network. -/
structure CycM (Q : Type) (nb : Fin 4 → ℕ) where
  a0 : Q → (Fin (nb 3) → Bool) → (Fin (nb 0) → Bool) → ℤ
  a1 : Q → (Fin (nb 0) → Bool) → (Fin (nb 1) → Bool) → ℤ
  a2 : Q → (Fin (nb 1) → Bool) → (Fin (nb 2) → Bool) → ℤ
  a3 : Q → (Fin (nb 2) → Bool) → (Fin (nb 3) → Bool) → ℤ

namespace CycM
variable {Q : Type} {nb : Fin 4 → ℕ}

/-- The value of a cycle network. -/
def val (c : CycM Q nb) (w : Fin 4 → Q) : ℤ :=
  ∑ y : (∀ i, Fin (nb i) → Bool),
    c.a0 (w 0) (y 3) (y 0) * c.a1 (w 1) (y 0) (y 1) * c.a2 (w 2) (y 1) (y 2) * c.a3 (w 3) (y 2) (y 3)

/-- Entry bound. -/
def Bd (c : CycM Q nb) (H : ℝ) : Prop :=
  (∀ q y y', |(c.a0 q y y' : ℝ)| ≤ H) ∧ (∀ q y y', |(c.a1 q y y' : ℝ)| ≤ H) ∧
    (∀ q y y', |(c.a2 q y y' : ℝ)| ≤ H) ∧ (∀ q y y', |(c.a3 q y y' : ℝ)| ≤ H)

/-- Renaming bits. -/
def reindex {nb' : Fin 4 → ℕ} (e : ∀ i, Fin (nb' i) ≃ Fin (nb i)) (c : CycM Q nb) : CycM Q nb' where
  a0 q y y' := c.a0 q (y ∘ (e 3).symm) (y' ∘ (e 0).symm)
  a1 q y y' := c.a1 q (y ∘ (e 0).symm) (y' ∘ (e 1).symm)
  a2 q y y' := c.a2 q (y ∘ (e 1).symm) (y' ∘ (e 2).symm)
  a3 q y y' := c.a3 q (y ∘ (e 2).symm) (y' ∘ (e 3).symm)

theorem val_reindex {nb' : Fin 4 → ℕ} (e : ∀ i, Fin (nb' i) ≃ Fin (nb i)) (c : CycM Q nb) (w : Fin 4 → Q) :
    (c.reindex e).val w = c.val w := by
  unfold val reindex
  let E : (∀ i, Fin (nb' i) → Bool) ≃ (∀ i, Fin (nb i) → Bool) :=
    Equiv.piCongrRight fun i => Equiv.arrowCongr (e i) (Equiv.refl Bool)
  refine Fintype.sum_equiv E _ _ fun y => ?_
  rfl

theorem Bd.reindex {nb' : Fin 4 → ℕ} (e : ∀ i, Fin (nb' i) ≃ Fin (nb i)) {c : CycM Q nb} {H : ℝ} (h : c.Bd H) :
    (c.reindex e).Bd H :=
  ⟨fun _ _ _ => h.1 _ _ _, fun _ _ _ => h.2.1 _ _ _, fun _ _ _ => h.2.2.1 _ _ _, fun _ _ _ => h.2.2.2 _ _ _⟩

section Prod
variable {k : ℕ} {nbt : Fin k → Fin 4 → ℕ}

/-- The bits of a product, split by factor. -/
def spl (i : Fin 4) (y : Fin (∑ t, nbt t i) → Bool) (t : Fin k) : Fin (nbt t i) → Bool :=
  fun b => y (finSigmaFinEquiv ⟨t, b⟩)

theorem sig_eval (y : ∀ t, ∀ i, Fin (nbt t i) → Bool) (i : Fin 4) {t : Fin k} {b : Fin (nbt t i)}
    (s : Σ t, Fin (nbt t i)) (h : s = ⟨t, b⟩) : y s.1 i s.2 = y t i b := by
  subst h; rfl

/-- The product of `k` cycle networks, one on each letter of a `k`-letter word. -/
def prodK (c : ∀ t, CycM Q (nbt t)) : CycM (Fin k → Q) (fun i => ∑ t, nbt t i) where
  a0 q y y' := ∏ t, (c t).a0 (q t) (spl 3 y t) (spl 0 y' t)
  a1 q y y' := ∏ t, (c t).a1 (q t) (spl 0 y t) (spl 1 y' t)
  a2 q y y' := ∏ t, (c t).a2 (q t) (spl 1 y t) (spl 2 y' t)
  a3 q y y' := ∏ t, (c t).a3 (q t) (spl 2 y t) (spl 3 y' t)

theorem val_prodK (c : ∀ t, CycM Q (nbt t)) (w : Fin 4 → Fin k → Q) :
    (prodK c).val w = ∏ t, (c t).val fun l => w l t := by
  let E : (∀ t, ∀ i, Fin (nbt t i) → Bool) ≃ (∀ i, Fin (∑ t, nbt t i) → Bool) :=
    { toFun := fun y i m => y (finSigmaFinEquiv.symm m).1 i (finSigmaFinEquiv.symm m).2
      invFun := fun Y t i b => Y i (finSigmaFinEquiv ⟨t, b⟩)
      left_inv := fun y => by
        funext t i b
        exact sig_eval y i _ (finSigmaFinEquiv.symm_apply_apply _)
      right_inv := fun Y => by funext i m; simp }
  have hspl : ∀ y i t, spl (nbt := nbt) i (E y i) t = y t i := by
    intro y i t; funext b
    exact sig_eval y i _ (finSigmaFinEquiv.symm_apply_apply _)
  unfold val prodK
  rw [← E.sum_comp]
  simp only [hspl]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]

theorem Bd.prodK {c : ∀ t, CycM Q (nbt t)} {H : ℝ} (h : ∀ t, (c t).Bd H) : (prodK c).Bd (H ^ k) := by
  have key : ∀ (f : Fin k → ℤ), (∀ t, |(f t : ℝ)| ≤ H) → |((∏ t, f t : ℤ) : ℝ)| ≤ H ^ k := by
    intro f hf
    push_cast
    rw [abs_prod]
    calc ∏ t, |(f t : ℝ)| ≤ ∏ _t : Fin k, H := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ => hf t
      _ = H ^ k := by simp
  exact ⟨fun q y y' => key _ fun t => (h t).1 _ _ _, fun q y y' => key _ fun t => (h t).2.1 _ _ _,
    fun q y y' => key _ fun t => (h t).2.2.1 _ _ _, fun q y y' => key _ fun t => (h t).2.2.2 _ _ _⟩

end Prod

section Sum
variable {I : Type} [Fintype I] {lam : ℕ}

/-- The low bits and the label bits of a labelled side. -/
def lo {n : ℕ} (y : Fin (n + lam) → Bool) : Fin n → Bool := fun b => y (Fin.castAdd lam b)
def lab {n : ℕ} (y : Fin (n + lam) → Bool) : Fin lam → Bool := fun b => y (Fin.natAdd n b)

/-- A sum of cycle networks with the same bits: every side also carries the summand's name. -/
def sumLab (enc : I ↪ (Fin lam → Bool)) (c : I → CycM Q nb) : CycM Q (fun i => nb i + lam) where
  a0 q y y' := if lab y = lab y' then
    (if h : ∃ ι, enc ι = lab y' then (c h.choose).a0 q (lo y) (lo y') else 0) else 0
  a1 q y y' := if lab y = lab y' then
    (if h : ∃ ι, enc ι = lab y' then (c h.choose).a1 q (lo y) (lo y') else 0) else 0
  a2 q y y' := if lab y = lab y' then
    (if h : ∃ ι, enc ι = lab y' then (c h.choose).a2 q (lo y) (lo y') else 0) else 0
  a3 q y y' := if lab y = lab y' then
    (if h : ∃ ι, enc ι = lab y' then (c h.choose).a3 q (lo y) (lo y') else 0) else 0

/-- Splitting a labelled side into its low bits and its label. -/
def splitE (n : ℕ) : (Fin (n + lam) → Bool) ≃ (Fin n → Bool) × (Fin lam → Bool) where
  toFun y := (lo y, lab y)
  invFun z := Fin.append z.1 z.2
  left_inv y := Fin.append_castAdd_natAdd
  right_inv z := by
    obtain ⟨a, b⟩ := z
    exact Prod.ext (funext fun i => Fin.append_left a b i) (funext fun i => Fin.append_right a b i)

theorem lo_symm {n : ℕ} (a : Fin n → Bool) (b : Fin lam → Bool) : lo ((splitE n).symm (a, b)) = a :=
  funext fun i => Fin.append_left a b i

theorem lab_symm {n : ℕ} (a : Fin n → Bool) (b : Fin lam → Bool) : lab ((splitE n).symm (a, b)) = b :=
  funext fun i => Fin.append_right a b i

/-- The summand of one name. -/
def term (c : CycM Q nb) (w : Fin 4 → Q) (z : ∀ i, Fin (nb i) → Bool) : ℤ :=
  c.a0 (w 0) (z 3) (z 0) * c.a1 (w 1) (z 0) (z 1) * c.a2 (w 2) (z 1) (z 2) * c.a3 (w 3) (z 2) (z 3)

theorem sumLab_pt (enc : I ↪ (Fin lam → Bool)) (c : I → CycM Q nb) (w : Fin 4 → Q)
    (y : ∀ i, Fin (nb i + lam) → Bool) :
    (sumLab enc c).a0 (w 0) (y 3) (y 0) * (sumLab enc c).a1 (w 1) (y 0) (y 1) *
        (sumLab enc c).a2 (w 2) (y 1) (y 2) * (sumLab enc c).a3 (w 3) (y 2) (y 3) =
      ∑ ι, if (∀ i, lab (y i) = enc ι) then term (c ι) w (fun i => lo (y i)) else 0 := by
  simp only [sumLab]
  by_cases hl : lab (y 3) = lab (y 0) ∧ lab (y 0) = lab (y 1) ∧ lab (y 1) = lab (y 2) ∧ lab (y 2) = lab (y 3)
  · obtain ⟨h30, h01, h12, h23⟩ := hl
    rw [if_pos h30, if_pos h01, if_pos h12, if_pos h23]
    by_cases hex : ∃ ι, enc ι = lab (y 0)
    · have hex1 : ∃ ι, enc ι = lab (y 1) := h01 ▸ hex
      have hex2 : ∃ ι, enc ι = lab (y 2) := h12 ▸ hex1
      have hex3 : ∃ ι, enc ι = lab (y 3) := h23 ▸ hex2
      rw [dif_pos hex, dif_pos hex1, dif_pos hex2, dif_pos hex3]
      have e1 : hex1.choose = hex.choose := enc.injective (by rw [hex1.choose_spec, hex.choose_spec, h01])
      have e2 : hex2.choose = hex.choose := enc.injective (by rw [hex2.choose_spec, hex.choose_spec, h01, h12])
      have e3 : hex3.choose = hex.choose :=
        enc.injective (by rw [hex3.choose_spec, hex.choose_spec, h01, h12, h23])
      rw [e1, e2, e3, Finset.sum_eq_single hex.choose]
      · have hall : ∀ i, lab (y i) = enc hex.choose := by
          rw [hex.choose_spec]; intro i
          fin_cases i
          · rfl
          · exact h01.symm
          · exact (h01.trans h12).symm
          · exact h30
        rw [if_pos hall]; rfl
      · intro ι _ hι
        rw [if_neg]
        intro hall
        exact hι (enc.injective (by rw [← hall 0, hex.choose_spec]))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hex]
      simp only [zero_mul]
      refine (Finset.sum_eq_zero fun ι _ => ?_).symm
      rw [if_neg]
      intro hall
      exact hex ⟨ι, (hall 0).symm⟩
  · have hz : ∀ ι, ¬ ∀ i, lab (y i) = enc ι := by
      intro ι hall
      exact hl ⟨(hall 3).trans (hall 0).symm, (hall 0).trans (hall 1).symm,
        (hall 1).trans (hall 2).symm, (hall 2).trans (hall 3).symm⟩
    rw [Finset.sum_eq_zero fun ι _ => if_neg (hz ι)]
    simp only [not_and_or] at hl
    rcases hl with h | h | h | h
    · rw [if_neg h]; simp
    · rw [if_neg h]; simp
    · rw [if_neg h]; simp
    · rw [if_neg h]; simp

theorem val_sumLab (enc : I ↪ (Fin lam → Bool)) (c : I → CycM Q nb) (w : Fin 4 → Q) :
    (sumLab enc c).val w = ∑ ι, (c ι).val w := by
  unfold val
  simp only [sumLab_pt]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun ι _ => ?_
  let E : (∀ i, Fin (nb i + lam) → Bool) ≃ (∀ i, Fin (nb i) → Bool) × (Fin 4 → Fin lam → Bool) :=
    (Equiv.piCongrRight fun i => splitE (lam := lam) (nb i)).trans
      (Equiv.arrowProdEquivProdArrow (Fin 4) (fun i => Fin (nb i) → Bool) (fun _ => Fin lam → Bool))
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  have hE : ∀ (L : Fin 4 → Fin lam → Bool) i, E.symm (z, L) i = (splitE (nb i)).symm (z i, L i) :=
    fun _ _ => rfl
  rw [Fintype.sum_eq_single (fun _ => enc ι)]
  · have h2 : ∀ i, lab (E.symm (z, fun _ => enc ι) i) = enc ι := fun i => by rw [hE, lab_symm]
    rw [if_pos h2]
    simp only [hE, lo_symm]; rfl
  · intro L hL
    rw [if_neg]
    intro hall
    apply hL; funext i
    have := hall i
    rwa [hE, lab_symm] at this

theorem Bd.sumLab (enc : I ↪ (Fin lam → Bool)) {c : I → CycM Q nb} {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ ι, (c ι).Bd H) : (sumLab enc c).Bd H := by
  refine ⟨fun q y y' => ?_, fun q y y' => ?_, fun q y y' => ?_, fun q y y' => ?_⟩ <;>
  · simp only [CycM.sumLab]
    split_ifs with h1 h2
    · first | exact (h _).1 _ _ _ | exact (h _).2.1 _ _ _ | exact (h _).2.2.1 _ _ _ | exact (h _).2.2.2 _ _ _
    · simpa using hH
    · simpa using hH

end Sum

/-- The four sides one by one. -/
def pi4 (β : Fin 4 → Type) : (∀ i, β i) ≃ β 0 × β 1 × β 2 × β 3 where
  toFun y := (y 0, y 1, y 2, y 3)
  invFun z := Fin.cases z.1 (Fin.cases z.2.1 (Fin.cases z.2.2.1 (Fin.cases z.2.2.2 finZeroElim)))
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv z := rfl

theorem val_eq4 (c : CycM Q nb) (w : Fin 4 → Q) :
    c.val w = ∑ y0, ∑ y1, ∑ y2, ∑ y3,
      c.a0 (w 0) y3 y0 * c.a1 (w 1) y0 y1 * c.a2 (w 2) y1 y2 * c.a3 (w 3) y2 y3 := by
  unfold val
  rw [← (pi4 fun i => Fin (nb i) → Bool).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

end CycM

section Table
variable {u p : ℕ}

/-- The bits of a square table: sides `a, e, b, c`. -/
abbrev nbT (u p : ℕ) : Fin 4 → ℕ := ![p, u - p, p, u - p]

/-- A square table times `co`, as a cycle network. -/
def tabC (co : ℤ) (tb : Fin 4 → Fin (2 ^ u) → Fin (2 ^ p) → Fin (2 ^ (u - p)) → SignType) :
    CycM (Fin (2 ^ u)) (nbT u p) where
  a0 x y y' := co * (tb 0 x (bitsE p y') (bitsE (u - p) y) : ℤ)
  a1 x y y' := (tb 1 x (bitsE p y) (bitsE (u - p) y') : ℤ)
  a2 x y y' := (tb 2 x (bitsE p y') (bitsE (u - p) y) : ℤ)
  a3 x y y' := (tb 3 x (bitsE p y) (bitsE (u - p) y') : ℤ)

theorem val_tabC (co : ℤ) (tb : Fin 4 → Fin (2 ^ u) → Fin (2 ^ p) → Fin (2 ^ (u - p)) → SignType)
    (x : Fin 4 → Fin (2 ^ u)) : (tabC co tb).val x = co * sqv tb x := by
  rw [CycM.val_eq4]
  show ∑ y0 : Fin p → Bool, ∑ y1 : Fin (u - p) → Bool, ∑ y2 : Fin p → Bool, ∑ y3 : Fin (u - p) → Bool,
    co * (tb 0 (x 0) (bitsE p y0) (bitsE (u - p) y3) : ℤ) * (tb 1 (x 1) (bitsE p y0) (bitsE (u - p) y1) : ℤ) *
      (tb 2 (x 2) (bitsE p y2) (bitsE (u - p) y1) : ℤ) * (tb 3 (x 3) (bitsE p y2) (bitsE (u - p) y3) : ℤ) = _
  rw [← (bitsE p).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  conv_lhs =>
    enter [2, a]
    rw [← (bitsE (u - p)).symm.sum_comp]
    enter [2, e]
    rw [← (bitsE p).symm.sum_comp]
    enter [2, b]
    rw [← (bitsE (u - p)).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  unfold sqv
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  ring

theorem tabC_bd (co : ℤ) (tb : Fin 4 → Fin (2 ^ u) → Fin (2 ^ p) → Fin (2 ^ (u - p)) → SignType) (H : ℝ)
    (h1 : 1 ≤ H) (hco : |(co : ℝ)| ≤ H) : (tabC co tb).Bd H := by
  have hs : ∀ s : SignType, |((s : ℤ) : ℝ)| ≤ 1 := fun s => by cases s <;> simp
  refine ⟨fun x y y' => ?_, fun x y y' => (hs _).trans h1, fun x y y' => (hs _).trans h1,
    fun x y y' => (hs _).trans h1⟩
  simp only [tabC]
  rw [Int.cast_mul, abs_mul]
  calc |(co : ℝ)| * |((tb 0 x (bitsE p y') (bitsE (u - p) y) : ℤ) : ℝ)| ≤ H * 1 :=
        mul_le_mul hco (hs _) (abs_nonneg _) (by linarith)
    _ = H := mul_one H

end Table

section Path
variable {u : ℕ}

/-- The bits of a path network. -/
abbrev nbP (u : ℕ) : Fin 4 → ℕ := ![u, u + u, u, 0]

open Classical in
/-- Any integer tensor on `[2^u]⁴` as a cycle network: legs 0 and 1 pass their letters on along side 0 and 1,
leg 3 passes its letter along side 2, and leg 2 evaluates. -/
def pathC (M : (Fin 4 → Fin (2 ^ u)) → ℤ) : CycM (Fin (2 ^ u)) (nbP u) where
  a0 x _ y' := if bitsE u y' = x then 1 else 0
  a1 x y y' := if CycM.lo (lam := u) y' = y ∧ bitsE u (CycM.lab y') = x then 1 else 0
  a2 x y y' := M ![bitsE u (CycM.lo (lam := u) y), bitsE u (CycM.lab y), x, bitsE u y']
  a3 x y _ := if bitsE u y = x then 1 else 0

theorem val_pathC (M : (Fin 4 → Fin (2 ^ u)) → ℤ) (x : Fin 4 → Fin (2 ^ u)) : (pathC M).val x = M x := by
  rw [CycM.val_eq4]
  show ∑ y0 : Fin u → Bool, ∑ y1 : Fin (u + u) → Bool, ∑ y2 : Fin u → Bool, ∑ y3 : Fin 0 → Bool,
    (pathC M).a0 (x 0) y3 y0 * (pathC M).a1 (x 1) y0 y1 * (pathC M).a2 (x 2) y1 y2 * (pathC M).a3 (x 3) y2 y3 = _
  simp only [pathC]
  rw [Fintype.sum_eq_single ((bitsE u).symm (x 0))]
  · rw [Fintype.sum_eq_single ((CycM.splitE (lam := u) u).symm ((bitsE u).symm (x 0), (bitsE u).symm (x 1)))]
    · rw [Fintype.sum_eq_single ((bitsE u).symm (x 3))]
      · rw [Fintype.sum_eq_single finZeroElim]
        · simp only [CycM.lo_symm, CycM.lab_symm, Equiv.apply_symm_apply, and_self, if_true, one_mul, mul_one]
          congr 1
          funext i; fin_cases i <;> rfl
        · intro b hb; exact absurd (funext fun i : Fin 0 => i.elim0) hb
      · intro b hb
        refine Finset.sum_eq_zero fun _ _ => ?_
        rw [if_neg (show ¬ bitsE u b = x 3 from fun h => hb (by rw [← h, Equiv.symm_apply_apply]))]
        simp
    · intro b hb
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      rw [if_neg (show ¬ (CycM.lo (lam := u) b = (bitsE u).symm (x 0) ∧ bitsE u (CycM.lab b) = x 1) from ?_)]
      · simp
      rintro ⟨h1, h2⟩
      apply hb
      rw [Equiv.eq_symm_apply]
      show (CycM.lo b, CycM.lab b) = _
      rw [h1, ← h2, Equiv.symm_apply_apply]
  · intro b hb
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    rw [if_neg (show ¬ bitsE u b = x 0 from fun h => hb (by rw [← h, Equiv.symm_apply_apply]))]
    simp

theorem pathC_bd (M : (Fin 4 → Fin (2 ^ u)) → ℤ) (H : ℝ) (h1 : 1 ≤ H) (hM : ∀ x, |(M x : ℝ)| ≤ H) :
    (pathC M).Bd H := by
  refine ⟨fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => hM _, fun _ _ _ => ?_⟩ <;>
  · simp only [pathC]; split_ifs <;> simp <;> linarith

end Path

end OwnAbc.Step9.Rer
