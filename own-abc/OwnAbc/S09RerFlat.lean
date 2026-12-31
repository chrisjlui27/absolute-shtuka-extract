import OwnAbc.S09RerWire
import OwnAbc.S09RouteVal
import OwnAbc.S09DualRank

/-!
# Step 9, rerouting part 2: the prices of the wires and of the network tensor

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §11 ("Flat").

For any valuation `F` and placement `y`:

* `F(T^{⊗m}) = m F(T)` (`val_pow`, the `mul` axiom);
* the GHZ value `g₀ = F(GHZ_Bool)` is `≥ 0` (`ghz_nonneg`: the all-ones tensor, of value 0, is a restriction);
* a sum of `s` nonnegative nonzero tensors, each of value `≤ B`, has value `≤ B + |s| g₀` (`val_sum_le`, the
  `add` axiom once per summand);
* the wire `wireE L e` costs at most `L e · log 2 · d(e)` (`val_wireE_le`: it is a weighted leg-map restriction
  of the pairing with `L e` bits);
* so `F(netN L) ≤ B + #edges · g₀` when every `L e log 2 d(e) ≤ B` (`val_netN_le`).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Rer
open Finset ArithmeticProofFramework OwnAbc.Step9 OwnAbc.Step9.Dual

variable {P : Type}

section Pow
variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

theorem tensorPower_ne {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (m : ℕ) : tensorPower m T ≠ 0 := fun h => by
  obtain ⟨y, hy⟩ := tensorPower_ne_zero hT m
  exact hy (congrFun h y)

/-- Powers multiply the value. -/
theorem val_pow (F : TensorValuation P) (y : V → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    ∀ m : ℕ, F.val (labelledTensor (tensorPower m T) y) = m * F.val (labelledTensor T y)
  | 0 => by
    have hU : (oneT (V := V) Unit) ≠ 0 := fun h => by simpa [oneT] using congrFun h fun _ => ()
    have h := val_eq_of_comp F y (tensorPower_ne hT 0) hU (fun _ _ => ()) (fun _ _ => Fin.elim0)
      (fun z => by simp [tensorPower, oneT]) (fun z => by simp [tensorPower, oneT])
    rw [h, val_oneT]
    simp
  | m + 1 => by
    have hK : tensorKroneckerProduct T (tensorPower m T) ≠ 0 := fun h => by
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hT
      obtain ⟨b, hb⟩ := tensorPower_ne_zero hT m
      have := congrFun h (fun v => (a v, b v))
      simp only [tensorKroneckerProduct, Pi.zero_apply] at this
      exact mul_ne_zero ha hb this
    have h := val_eq_of_comp F y (tensorPower_ne hT (m + 1)) hK (fun _ s => (s 0, Fin.tail s))
      (fun _ p => Fin.cons p.1 p.2) (fun s => by rw [tp_succ]; rfl)
      (fun z => by simp only [tensorKroneckerProduct, tp_succ, Fin.cons_zero, Fin.tail_cons])
    rw [h, val_kron F y hT (tensorPower_ne hT m), val_pow F y hT m]
    push_cast
    ring

end Pow

section Sum
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The GHZ value. -/
def ghzV (F : TensorValuation P) (y : V → P) : ℝ :=
  F.val (labelledTensor (equalityTensor (A := Bool) (univ : Finset V)) y)

theorem ghz_nonneg (F : TensorValuation P) (y : V → P) : 0 ≤ ghzV F y := by
  have hU : (oneT (V := V) Unit) ≠ 0 := fun h => by simpa [oneT] using congrFun h fun _ => ()
  have h := val_le_of_comp F y hU (T := equalityTensor (A := Bool) (univ : Finset V)) (fun _ _ => true)
    (fun x => by simp [oneT, equalityTensor])
  rw [val_oneT] at h
  exact h

/-- **A sum of nonnegative tensors** costs at most one GHZ value per summand above the largest. -/
theorem val_sum_le (F : TensorValuation P) (y : V → P) {A ι : Type} [Fintype A] [DecidableEq A]
    (W : ι → (V → A) → ℚ) (hW0 : ∀ i x, 0 ≤ W i x) (hWne : ∀ i, W i ≠ 0) (B : ℝ)
    (hB : ∀ i, F.val (labelledTensor (W i) y) ≤ B) :
    ∀ s : Finset ι, s.Nonempty → F.val (labelledTensor (∑ i ∈ s, W i) y) ≤ B + s.card * ghzV F y := by
  have hg := ghz_nonneg F y
  have hpos : ∀ s : Finset ι, s.Nonempty → ∑ i ∈ s, W i ≠ 0 := by
    intro s ⟨a, ha⟩ h
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (hWne a)
    have h1 := congrFun h x
    rw [Finset.sum_apply, Pi.zero_apply] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => hW0 i x).1 h1 a ha
    exact hx h2
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [sum_singleton, card_singleton]
    have := hB a
    push_cast
    linarith
  | cons a s ha hs ih =>
    rw [sum_cons, card_cons]
    obtain ⟨val, z0, mono, mul, push', add, const⟩ := F
    have hadd := add (W a) (∑ i ∈ s, W i) y (hWne a) (hpos s hs) (by
      have := hpos (cons a s ha) (cons_nonempty ha)
      rwa [sum_cons] at this)
    have h1 := hB a
    have h2 := ih
    simp only [ghzV] at h2 ⊢
    push_cast
    have : max (val (labelledTensor (W a) y)) (val (labelledTensor (∑ i ∈ s, W i) y)) ≤
        B + s.card * val (labelledTensor (equalityTensor (A := Bool) (univ : Finset V)) y) := by
      refine max_le ?_ h2
      have : 0 ≤ (s.card : ℝ) * val (labelledTensor (equalityTensor (A := Bool) (univ : Finset V)) y) :=
        mul_nonneg (Nat.cast_nonneg _) hg
      linarith
    linarith

end Sum

section Wire
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {M : ℕ}

theorem wireE_ne_zero (L : Ed Λ → ℕ) (e : Ed Λ) : (wireE (M := M) L e) ≠ 0 := fun h => by
  have := congrFun h fun _ => (e, fun _ => false)
  simp [wireE] at this

theorem wireE_nonneg (L : Ed Λ → ℕ) (e : Ed Λ) (y : Λ → Ed Λ × (Fin M → Bool)) : 0 ≤ wireE L e y := by
  unfold wireE; split_ifs <;> norm_num

/-- **One wire** costs at most `L e · log 2 · d(e)`. -/
theorem val_wireE_le (F : TensorValuation P) (y : Λ → P) (L : Ed Λ → ℕ) (hLM : ∀ e, L e ≤ M) (e : Ed Λ) :
    F.val (labelledTensor (wireE (M := M) L e) y) ≤ L e * (Real.log 2 * F.d (y e.1.1) (y e.1.2)) := by
  rw [← val_pair F y e.2 (L e)]
  refine val_le_of_wcomp F y (wireE_ne_zero L e)
    (fun r a => if a.1 = e ∧ (r ≠ e.1.1 → r ≠ e.1.2 → ∀ i, a.2 i = false) ∧
      (∀ i : Fin M, L e ≤ (i : ℕ) → a.2 i = false) then 1 else 0)
    (fun _ a i => a.2 (Fin.castLE (hLM e) i)) fun x => ?_
  rw [Fintype.prod_boole]
  simp only [wireE, pairT]
  by_cases hc : ∀ r, (x r).1 = e ∧ (r ≠ e.1.1 → r ≠ e.1.2 → ∀ i, (x r).2 i = false) ∧
      (∀ i : Fin M, L e ≤ (i : ℕ) → (x r).2 i = false)
  · rw [if_pos hc, one_mul]
    have heq : (x e.1.1).2 = (x e.1.2).2 ↔
        (fun i : Fin (L e) => (x e.1.1).2 (Fin.castLE (hLM e) i)) = fun i => (x e.1.2).2 (Fin.castLE (hLM e) i) := by
      constructor
      · intro h; rw [h]
      · intro h
        funext i
        by_cases hi : (i : ℕ) < L e
        · have := congrFun h ⟨i, hi⟩
          simpa using this
        · push Not at hi
          rw [(hc _).2.2 i hi, (hc _).2.2 i hi]
    by_cases h2 : (x e.1.1).2 = (x e.1.2).2
    · rw [if_pos ⟨fun r => (hc r).1, h2, fun r h1 h1' => (hc r).2.1 h1 h1', fun r => (hc r).2.2⟩, if_pos (heq.1 h2)]
    · rw [if_neg (fun h => h2 h.2.1), if_neg (fun h => h2 (heq.2 h))]
  · rw [if_neg hc, zero_mul, if_neg]
    rintro ⟨h1, -, h3, h4⟩
    exact hc fun r => ⟨h1 r, h3 r, h4 r⟩

/-- **The network tensor** costs at most `B + #edges · g₀`. -/
theorem val_netN_le [Nonempty (Ed Λ)] (F : TensorValuation P) (y : Λ → P) (L : Ed Λ → ℕ) (hLM : ∀ e, L e ≤ M)
    (B : ℝ) (hB : ∀ e : Ed Λ, L e * (Real.log 2 * F.d (y e.1.1) (y e.1.2)) ≤ B) :
    F.val (labelledTensor (netN (M := M) L) y) ≤ B + Fintype.card (Ed Λ) * ghzV F y := by
  have h := val_sum_le F y (fun e => wireE (M := M) L e) (wireE_nonneg L) (wireE_ne_zero L) B
    (fun e => (val_wireE_le F y L hLM e).trans (hB e)) univ univ_nonempty
  have he : (∑ e ∈ (univ : Finset (Ed Λ)), fun z => wireE (M := M) L e z) = netN L := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [he, card_univ] at h
  exact h

theorem netN_ne_zero [Nonempty (Ed Λ)] (L : Ed Λ → ℕ) : (netN (M := M) L) ≠ 0 := fun h => by
  obtain ⟨e⟩ := ‹Nonempty (Ed Λ)›
  have := congrFun h fun _ => (e, fun _ => false)
  simp only [netN, Pi.zero_apply] at this
  have h0 := (sum_eq_zero_iff_of_nonneg fun e' _ => wireE_nonneg (M := M) L e' _).1 this e (mem_univ e)
  simp [wireE] at h0

theorem integral_netN (L : Ed Λ → ℕ) : Integral (netN (M := M) L) := fun y => by
  refine ⟨∑ e, if (∀ r, (y r).1 = e) ∧ (y e.1.1).2 = (y e.1.2).2 ∧
      (∀ r, r ≠ e.1.1 → r ≠ e.1.2 → ∀ i, (y r).2 i = false) ∧
      (∀ r (i : Fin M), L e ≤ (i : ℕ) → (y r).2 i = false) then 1 else 0, ?_⟩
  simp only [netN, wireE]
  push_cast
  rfl

end Wire

end OwnAbc.Step9.Rer
