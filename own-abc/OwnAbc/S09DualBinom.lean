import OwnAbc.S09DualPoint

/-!
# Step 9, duality part 17: the binomial bound `ψ(S + T) ≤ max(ψ S, ψ T) · ψ(GHZ₂)`

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §10.

For a functional `ψ` on tensors with legs `V` (any alphabets) that is monotone under restrictions, subadditive,
multiplicative under `⊗`, zero at `0` and one at the unit: `(S+T)^{⊗n} ≼ (S ⊕ T)^{⊗n} = Σ_k D_k`, where `D_k`
keeps the words with `k` left letters, and `D_k ≼ G_k ⊗ S^{⊗k} ⊗ T^{⊗(n-k)}` with `G_k` the GHZ tensor on the
weight-`k` words, a restriction of `GHZ₂^{⊗n}`. So `ψ(S+T)^n ≤ (n+1)(u·m)^n` and `n`-th roots finish.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework Filter Topology

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A functional on all tensors with legs `V`. -/
abbrev LFun (V : Type) [Fintype V] [DecidableEq V] : Type 1 :=
  ∀ (X : V → Type) [∀ v, Fintype (X v)], ((∀ v, X v) → ℚ) → ℝ

/-- Monotone, subadditive, multiplicative, normalised. -/
structure LPt (Ψ : LFun V) : Prop where
  mono : ∀ (X Y : V → Type) [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ), IsRationalTensorRestriction S T → Ψ X S ≤ Ψ Y T
  add : ∀ (X : V → Type) [∀ v, Fintype (X v)] (S T : (∀ v, X v) → ℚ), Ψ X (S + T) ≤ Ψ X S + Ψ X T
  zero : ∀ (X : V → Type) [∀ v, Fintype (X v)], Ψ X 0 = 0
  one : Ψ (fun _ => Unit) (fun _ => 1) = 1
  mul : ∀ (X Y : V → Type) [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ), Ψ _ (tensorKroneckerProduct S T) = Ψ X S * Ψ Y T

variable {Ψ : LFun V}

theorem LPt.eq_of (h : LPt Ψ) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v) (g' : ∀ v, Y v → X v)
    (h1 : ∀ x, S x = T fun v => g v (x v)) (h2 : ∀ y, T y = S fun v => g' v (y v)) : Ψ X S = Ψ Y T :=
  le_antisymm (h.mono _ _ _ _ (rs_reindex g h1)) (h.mono _ _ _ _ (rs_reindex g' h2))

theorem LPt.pow (h : LPt Ψ) {X : V → Type} [∀ v, Fintype (X v)] (U : (∀ v, X v) → ℚ) (n : ℕ) :
    Ψ _ (tensorPower n U) = Ψ X U ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, ← h.one]
    exact h.eq_of (fun _ _ => ()) (fun _ _ => Fin.elim0) (fun x => by simp [tensorPower])
      (fun y => by simp [tensorPower])
  | succ n ih =>
    rw [pow_succ, mul_comm, ← ih, ← h.mul]
    exact h.eq_of (fun _ s => (s 0, Fin.tail s)) (fun _ p => Fin.cons p.1 p.2)
      (fun x => by rw [tp_succ]; rfl)
      (fun y => by rw [tp_succ]; simp [tensorKroneckerProduct])

theorem LPt.sum_le (h : LPt Ψ) {X : V → Type} [∀ v, Fintype (X v)] {ι : Type} (s : Finset ι)
    (F : ι → (∀ v, X v) → ℚ) : Ψ X (∑ i ∈ s, F i) ≤ ∑ i ∈ s, Ψ X (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h.add _ _ _).trans (by linarith)

theorem LPt.nonneg [Nonempty V] (h : LPt Ψ) {X : V → Type} [∀ v, Fintype (X v)] (U : (∀ v, X v) → ℚ) :
    0 ≤ Ψ X U := by
  have := h.mono X X 0 U (rs_zero U)
  rwa [h.zero] at this

theorem LPt.one_le [Nonempty V] (h : LPt Ψ) {X : V → Type} [∀ v, Fintype (X v)] {U : (∀ v, X v) → ℚ}
    (hU : U ≠ 0) : 1 ≤ Ψ X U := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hU
  rw [← h.one]
  exact h.mono _ _ _ _ (rs_unit v₀ ht)

/-- `n`-th roots: `x^n ≤ (n+1) y^n` for all `n` forces `x ≤ y`. -/
theorem le_of_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ∀ n : ℕ, x ^ n ≤ (n + 1) * y ^ n) : x ≤ y := by
  by_contra hc
  push Not at hc
  rcases hy.eq_or_lt with hy0 | hy0
  · have := h 1
    rw [← hy0] at this
    simp at this
    linarith
  set r := x / y
  have hr : 1 < r := (one_lt_div hy0).2 hc
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  set n := max N 1
  have h1 := hN n (le_max_left _ _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_max_right N 1
  have hrn : 0 < r ^ n := pow_pos (by linarith) n
  rw [pow_one, div_lt_iff₀ hrn] at h1
  have h2 := h n
  have h3 : x ^ n = r ^ n * y ^ n := by
    have e : x = r * y := by simp only [r]; field_simp
    rw [← mul_pow, ← e]
  rw [h3] at h2
  have h4 : r ^ n ≤ n + 1 := le_of_mul_le_mul_right (by linarith) (pow_pos hy0 n)
  linarith

section words
variable {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem rs_pow {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsRationalTensorRestriction S T) (n : ℕ) :
    IsRationalTensorRestriction (tensorPower n S) (tensorPower n T) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun v a b => ∏ i, A v (a i) (b i), fun z => ?_⟩
  unfold tensorPower applyTensorMaps
  simp only [hA, applyTensorMaps]
  rw [Finset.prod_univ_sum]
  symm
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun y => ?_
  simp only [Equiv.piComm, Equiv.coe_fn_mk, Function.swap]
  rw [Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_comm

/-- Number of left letters of a pattern. -/
abbrev wt {n : ℕ} (w : Fin n → Bool) : ℕ := Fintype.card {i // w i = true}

theorem wt_le {n : ℕ} (w : Fin n → Bool) : wt w ≤ n := by
  have := Fintype.card_subtype_le (fun i : Fin n => w i = true)
  rwa [Fintype.card_fin] at this

/-- Patterns of weight `k`. -/
abbrev Wk (n k : ℕ) : Type := {w : Fin n → Bool // wt w = k}

/-- Weight-`k` part of a power of a direct sum (read off one leg). -/
def Dk (v₀ : V) (S T : (∀ v, X v) → ℚ) (n k : ℕ) (x : ∀ v, Fin n → X v ⊕ X v) : ℚ :=
  if wt (pat (x v₀)) = k then tensorPower n (dsum S T) x else 0

theorem sum_Dk (v₀ : V) (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    tensorPower n (dsum S T) = ∑ k ∈ range (n + 1), Dk v₀ S T n k := by
  funext x
  rw [Finset.sum_apply]
  unfold Dk
  rw [Finset.sum_ite_eq, if_pos (mem_range.2 (Nat.lt_succ_of_le (wt_le _)))]

/-- Recasting block lengths along `wt w = k`. -/
def castk {n k : ℕ} (w : Wk n k) (A B : Type) :
    (Fin (wt w.1) → A) × (Fin (n - wt w.1) → B) ≃ (Fin k → A) × (Fin (n - k) → B) :=
  Equiv.prodCongr (Equiv.arrowCongr (finCongr w.2) (Equiv.refl A))
    (Equiv.arrowCongr (finCongr (by rw [w.2])) (Equiv.refl B))

/-- The GHZ tensor on weight-`k` patterns. -/
abbrev Gk (V : Type) [Fintype V] (n k : ℕ) : (V → Wk n k) → ℚ := equalityTensor (A := Wk n k) (univ : Finset V)

theorem castk_congr {n k : ℕ} {w₁ w₂ : Wk n k} (e : w₁ = w₂) (A : Type) (a : Fin n → A ⊕ A)
    (h₁ : pat a = w₁.1) (h₂ : pat a = w₂.1) :
    castk w₁ A A (bw' w₁.1 A A ⟨a, h₁⟩) = castk w₂ A A (bw' w₂.1 A A ⟨a, h₂⟩) := by
  subst e; rfl

open Classical in
/-- **The weight-`k` part is a restriction of `G_k ⊗ S^k ⊗ T^{n-k}`.** -/
theorem rs_Dk [Nonempty V] (v₀ : V) (S T : (∀ v, X v) → ℚ) (n k : ℕ) :
    IsRationalTensorRestriction (Dk v₀ S T n k)
      (tensorKroneckerProduct (Gk V n k) (tensorKroneckerProduct (tensorPower k S) (tensorPower (n - k) T))) := by
  refine ⟨fun v a q => if h : pat a = q.1.1 then
      (if castk q.1 (X v) (X v) (bw' q.1.1 (X v) (X v) ⟨a, h⟩) = q.2 then 1 else 0) else 0, fun x => ?_⟩
  unfold applyTensorMaps
  by_cases hA : (∀ v, pat (x v) = pat (x v₀)) ∧ wt (pat (x v₀)) = k
  · obtain ⟨hpat, hwt⟩ := hA
    set w : Wk n k := ⟨pat (x v₀), hwt⟩
    have hx : ∀ v, pat (x v) = w.1 := hpat
    set q : ∀ v, Wk n k × ((Fin k → X v) × (Fin (n - k) → X v)) :=
      fun v => (w, castk w (X v) (X v) (bw' w.1 (X v) (X v) ⟨x v, hx v⟩))
    rw [Fintype.sum_eq_single q]
    · have hM : ∀ v, (if h : pat (x v) = (q v).1.1 then
          (if castk (q v).1 (X v) (X v) (bw' (q v).1.1 (X v) (X v) ⟨x v, h⟩) = (q v).2 then (1 : ℚ) else 0)
          else 0) = 1 := fun v => by
        rw [dif_pos (hx v), if_pos rfl]
      simp only [hM, prod_const_one, one_mul]
      unfold Dk
      rw [if_pos hwt]
      have e := dsum_pow_block' S T w.1 (fun v => ⟨x v, hx v⟩)
      simp only at e
      rw [e]
      simp only [tensorKroneckerProduct, Gk, equalityTensor, q]
      rw [if_pos (fun _ _ _ _ => trivial), one_mul]
      congr 1
      · rw [tp_cast w.2 S]
        rfl
      · rw [tp_cast (show n - wt w.1 = n - k by rw [w.2]) T]
        rfl
    · intro q' hq'
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hq'
      have : (if h : pat (x v) = (q' v).1.1 then
          (if castk (q' v).1 (X v) (X v) (bw' (q' v).1.1 (X v) (X v) ⟨x v, h⟩) = (q' v).2 then (1 : ℚ) else 0)
          else 0) = 0 := by
        by_cases h1 : pat (x v) = (q' v).1.1
        · rw [dif_pos h1, if_neg]
          intro h2
          apply hv
          have h3 : (q' v).1 = w := Subtype.ext (h1.symm.trans (hx v))
          refine Prod.ext h3 ?_
          rw [← h2]
          exact castk_congr h3 (X v) (x v) h1 (hx v)
        · rw [dif_neg h1]
      rw [prod_eq_zero (mem_univ v) this, zero_mul]
  · have hL : Dk v₀ S T n k x = 0 := by
      unfold Dk
      split_ifs with hw
      · have : ¬ ∀ v, pat (x v) = pat (x v₀) := fun h => hA ⟨h, hw⟩
        push Not at this
        obtain ⟨v, hv⟩ := this
        exact dsum_pow_mixed S T x v v₀ hv
      · rfl
    rw [hL]
    refine (sum_eq_zero fun q _ => ?_).symm
    by_contra hc
    have h1 := left_ne_zero_of_mul hc
    have h2 := right_ne_zero_of_mul hc
    have hM : ∀ v, pat (x v) = (q v).1.1 := fun v => by
      have := prod_ne_zero_iff.1 h1 v (mem_univ v)
      by_contra hv
      exact this (dif_neg hv)
    have hG : ∀ u v, (q u).1 = (q v).1 := by
      intro u v
      by_contra huv
      apply h2
      simp only [tensorKroneckerProduct, Gk, equalityTensor]
      rw [if_neg (fun h => huv (h u (mem_univ u) v (mem_univ v))), zero_mul]
    apply hA
    refine ⟨fun v => by rw [hM v, hM v₀, hG v v₀], ?_⟩
    rw [hM v₀]
    exact (q v₀).1.2

theorem ghz_pow (n : ℕ) (z : V → Fin n → Bool) :
    equalityTensor (A := Fin n → Bool) (univ : Finset V) z =
      tensorPower n (equalityTensor (A := Bool) (univ : Finset V)) z := by
  unfold tensorPower equalityTensor
  by_cases hz : ∀ u ∈ (univ : Finset V), ∀ v ∈ (univ : Finset V), z u = z v
  · rw [if_pos hz]
    symm
    refine prod_eq_one fun i _ => ?_
    rw [if_pos fun u hu v hv => congrFun (hz u hu v hv) i]
  · rw [if_neg hz]
    push Not at hz
    obtain ⟨u, -, v, -, huv⟩ := hz
    obtain ⟨i, hi⟩ := Function.ne_iff.1 huv
    symm
    refine prod_eq_zero (mem_univ i) ?_
    rw [if_neg fun h => hi (h u (mem_univ u) v (mem_univ v))]

end words

/-- **The binomial bound.** -/
theorem LPt.binom [Nonempty V] (h : LPt Ψ) {X : V → Type} [∀ v, Fintype (X v)] (S T : (∀ v, X v) → ℚ) :
    Ψ X (S + T) ≤ max (Ψ X S) (Ψ X T) * Ψ (fun _ => Bool) (equalityTensor (A := Bool) (univ : Finset V)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  set m := max (Ψ X S) (Ψ X T)
  set u := Ψ (fun _ => Bool) (equalityTensor (A := Bool) (univ : Finset V))
  have hm : 0 ≤ m := (h.nonneg S).trans (le_max_left _ _)
  have hu : 0 ≤ u := h.nonneg _
  refine le_of_pow_le (h.nonneg _) (mul_nonneg hm hu) fun n => ?_
  have hG : ∀ k, Ψ _ (Gk V n k) ≤ u ^ n := fun k => by
    have e : Ψ (fun _ => Fin n → Bool) (equalityTensor (A := Fin n → Bool) (univ : Finset V)) = u ^ n := by
      rw [← h.pow]
      exact congrArg _ (funext (ghz_pow n))
    rw [← e]
    refine h.mono _ _ _ _ (rs_reindex (fun _ w => w.1) fun z => ?_)
    unfold Gk equalityTensor
    congr 1
    exact propext ⟨fun H a ha b hb => congrArg Subtype.val (H a ha b hb),
      fun H a ha b hb => Subtype.ext (H a ha b hb)⟩
  have hk : ∀ k ∈ range (n + 1), Ψ _ (Dk v₀ S T n k) ≤ u ^ n * m ^ n := fun k hk => by
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    refine (h.mono _ _ _ _ (rs_Dk v₀ S T n k)).trans ?_
    rw [h.mul, h.mul, h.pow, h.pow]
    have h1 : Ψ X S ^ k ≤ m ^ k := pow_le_pow_left₀ (h.nonneg S) (le_max_left _ _) k
    have h2 : Ψ X T ^ (n - k) ≤ m ^ (n - k) := pow_le_pow_left₀ (h.nonneg T) (le_max_right _ _) _
    calc Ψ _ (Gk V n k) * (Ψ X S ^ k * Ψ X T ^ (n - k)) ≤ u ^ n * (m ^ k * m ^ (n - k)) := by
          exact mul_le_mul (hG k) (mul_le_mul h1 h2 (pow_nonneg (h.nonneg T) _) (pow_nonneg hm _))
            (mul_nonneg (pow_nonneg (h.nonneg S) _) (pow_nonneg (h.nonneg T) _)) (pow_nonneg hu _)
      _ = u ^ n * m ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  calc Ψ X (S + T) ^ n = Ψ _ (tensorPower n (S + T)) := (h.pow _ n).symm
    _ ≤ Ψ _ (tensorPower n (dsum S T)) := h.mono _ _ _ _ (rs_pow (rs_add_dsum S T) n)
    _ = Ψ _ (∑ k ∈ range (n + 1), Dk v₀ S T n k) := by rw [sum_Dk v₀]
    _ ≤ ∑ k ∈ range (n + 1), Ψ _ (Dk v₀ S T n k) := h.sum_le _ _
    _ ≤ ∑ _k ∈ range (n + 1), u ^ n * m ^ n := sum_le_sum hk
    _ = (n + 1) * (m * u) ^ n := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_pow]; push_cast; ring

end OwnAbc.Step9.Dual
