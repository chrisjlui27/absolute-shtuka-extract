module

public import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule

/-!
# A tensor valuation is a family of Strassen spectral points (track 50)

Fix a `TensorValuation P` and a placement `y : V → P` of the legs with positive GHZ price
`F.g y = val(GHZ₂, y) / log 2`. The normalized value

  `F.spec T y = exp (val (T, y) / F.g y)`   (and `0` on the zero tensor)

is a point of Strassen's asymptotic spectrum of `V`-party tensors over `ℚ`:

* `spec_mono`   monotone under restriction (`IsRationalTensorRestriction`);
* `spec_mul`    multiplicative under the Kronecker product;
* `spec_unit`   the unit tensor `⟨n⟩` (`equalityTensor` on `Fin n`) has value `n`;
* `spec_directSum` additive under the direct sum `tensorDirectSum` (separate blocks at every leg).

Additivity is not an axiom of `TensorValuation`: the release only has the max-plus axiom `add`.
Subadditivity comes from the release lemma `expBound_30`. Superadditivity is new here; it is the
binomial-block argument (Strassen; also OpenAI, *Euclidean geometry in the asymptotic spectrum of
tensors*, §2): the `k`-th block of `(S ⊕ T)^{⊗n}` is a restriction of the whole power and is
isomorphic to `⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n-k)}` (`block_restriction`).

The headline is `TensorValuation.isStrassenSpectralPoint`.
-/

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

/-- Direct sum of two tensors on the same legs: at every leg the two local spaces are put in
separate blocks (`X v ⊕ Y v`). -/
def tensorDirectSum (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, X v ⊕ Y v) : ℚ :=
  if h : ∀ v, (z v).isLeft then S fun v => (z v).getLeft (h v)
  else if h' : ∀ v, (z v).isRight then T fun v => (z v).getRight (h' v) else 0

namespace SpectralPointImpl

theorem elim_eq_getLeft {α β : Type} (w : α ⊕ β) (h : w.isLeft) (d : β → α) : Sum.elim id d w = w.getLeft h := by
  cases w with
  | inl a => rfl
  | inr b => simp at h

theorem elim_eq_getRight {α β : Type} (w : α ⊕ β) (h : w.isRight) (d : α → β) : Sum.elim d id w = w.getRight h := by
  cases w with
  | inl a => simp at h
  | inr b => rfl

theorem not_isLeft_of_isRight {α β : Type} {w : α ⊕ β} (h : w.isRight) : ¬ w.isLeft := by
  cases w <;> simp_all

theorem not_isRight_of_isLeft {α β : Type} {w : α ⊕ β} (h : w.isLeft) : ¬ w.isRight := by
  cases w <;> simp_all

end SpectralPointImpl

open SpectralPointImpl

theorem tensorDirectSum_inl (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    tensorDirectSum S T (fun v => Sum.inl (x v)) = S x := by
  simp [tensorDirectSum]

theorem tensorDirectSum_inr [Nonempty V] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, Y v) :
    tensorDirectSum S T (fun v => Sum.inr (x v)) = T x := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h : ¬ ∀ v, (Sum.inr (x v) : X v ⊕ Y v).isLeft := fun h => by simpa using h v₀
  simp only [tensorDirectSum, dite_eq_right h]
  simp

theorem tensorDirectSum_mixed (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, X v ⊕ Y v) (u v : V)
    (hu : (z u).isLeft) (hv : (z v).isRight) : tensorDirectSum S T z = 0 := by
  unfold tensorDirectSum
  rw [dite_eq_right fun h => not_isLeft_of_isRight hv (h v), dite_eq_right fun h => not_isRight_of_isLeft hu (h u)]

/-- The left block of a direct sum, as a tensor on the summed legs. -/
def tensorDirectSumLeft (S : (∀ v, X v) → ℚ) (Y : V → Type) (z : ∀ v, X v ⊕ Y v) : ℚ :=
  if h : ∀ v, (z v).isLeft then S fun v => (z v).getLeft (h v) else 0

/-- The right block of a direct sum. -/
def tensorDirectSumRight (X : V → Type) (T : (∀ v, Y v) → ℚ) (z : ∀ v, X v ⊕ Y v) : ℚ :=
  if h : ∀ v, (z v).isRight then T fun v => (z v).getRight (h v) else 0

theorem tensorDirectSum_eq_add [Nonempty V] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    tensorDirectSum S T = tensorDirectSumLeft S Y + tensorDirectSumRight X T := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  funext z
  simp only [tensorDirectSum, tensorDirectSumLeft, tensorDirectSumRight, Pi.add_apply]
  by_cases h : ∀ v, (z v).isLeft
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_right fun h' => not_isRight_of_isLeft (h v₀) (h' v₀), add_zero]
  · rw [dite_eq_right h, dite_eq_right h, zero_add]

theorem tensorDirectSumLeft_restriction (S : (∀ v, X v) → ℚ) (hS : S ≠ 0) :
    IsRationalTensorRestriction (tensorDirectSumLeft S Y) S := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hS
  refine IsRationalTensorRestriction.intermediateFieldGt (fun _ w => if w.isLeft then 1 else 0)
    (fun v w => Sum.elim id (fun _ => x₀ v) w) fun z => ?_
  unfold tensorDirectSumLeft
  by_cases h : ∀ v, (z v).isLeft
  · rw [dite_eq_left h, prod_eq_one fun v _ => by simp [h v], one_mul]
    exact congrArg S (funext fun v => (elim_eq_getLeft (z v) (h v) _).symm)
  · rw [dite_eq_right h]
    push Not at h
    obtain ⟨v, hv⟩ := h
    rw [prod_eq_zero (mem_univ v) (by simp [hv]), zero_mul]

theorem tensorDirectSumRight_restriction (T : (∀ v, Y v) → ℚ) (hT : T ≠ 0) :
    IsRationalTensorRestriction (tensorDirectSumRight X T) T := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hT
  refine IsRationalTensorRestriction.intermediateFieldGt (fun _ w => if w.isRight then 1 else 0)
    (fun v w => Sum.elim (fun _ => x₀ v) id w) fun z => ?_
  unfold tensorDirectSumRight
  by_cases h : ∀ v, (z v).isRight
  · rw [dite_eq_left h, prod_eq_one fun v _ => by simp [h v], one_mul]
    exact congrArg T (funext fun v => (elim_eq_getRight (z v) (h v) _).symm)
  · rw [dite_eq_right h]
    push Not at h
    obtain ⟨v, hv⟩ := h
    rw [prod_eq_zero (mem_univ v) (by simp [hv]), zero_mul]

theorem tensorDirectSumLeft_zero : tensorDirectSumLeft (0 : (∀ v, X v) → ℚ) Y = 0 := by
  funext z; simp [tensorDirectSumLeft]

theorem tensorDirectSumRight_zero : tensorDirectSumRight X (0 : (∀ v, Y v) → ℚ) = 0 := by
  funext z; simp [tensorDirectSumRight]

/-! ### The binomial blocks of `(S ⊕ T)^{⊗n}` -/

section Block

variable {n k : ℕ}

theorem card_compl_of_mem (a : powersetCard k (univ : Finset (Fin n))) : (a.1ᶜ).card = n - k := by
  rw [card_compl, Fintype.card_fin, (mem_powersetCard.1 a.2).2]

/-- Positions of `a` numbered by `Fin k`. -/
noncomputable def blockEquivIn (a : powersetCard k (univ : Finset (Fin n))) : a.1 ≃ Fin k :=
  a.1.equivFinOfCardEq (mem_powersetCard.1 a.2).2

/-- Positions outside `a` numbered by `Fin (n - k)`. -/
noncomputable def blockEquivOut (a : powersetCard k (univ : Finset (Fin n))) : (a.1ᶜ : Finset (Fin n)) ≃ Fin (n - k) :=
  (a.1ᶜ).equivFinOfCardEq (card_compl_of_mem a)

/-- The word of length `n` that reads `x` on the positions of `a` and `y` on the others. -/
noncomputable def blockWord {α β : Type} (a : powersetCard k (univ : Finset (Fin n))) (x : Fin k → α) (y : Fin (n - k) → β)
    (i : Fin n) : α ⊕ β :=
  if h : i ∈ a.1 then Sum.inl (x (blockEquivIn a ⟨i, h⟩)) else Sum.inr (y (blockEquivOut a ⟨i, mem_compl.2 h⟩))

theorem prod_blockWord [Nonempty V] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ)
    (a : powersetCard k (univ : Finset (Fin n))) (b : ∀ v, (Fin k → X v) × (Fin (n - k) → Y v)) :
    (∏ i, tensorDirectSum S T fun v => blockWord a (b v).1 (b v).2 i) =
      (∏ j : Fin k, S fun v => (b v).1 j) * ∏ j : Fin (n - k), T fun v => (b v).2 j := by
  rw [← prod_mul_prod_compl a.1, ← prod_coe_sort a.1, ← prod_coe_sort (a.1ᶜ)]
  congr 1
  · refine Fintype.prod_equiv (blockEquivIn a) _ _ fun i => ?_
    have : (fun v => blockWord a (b v).1 (b v).2 i.1) = fun v => Sum.inl ((b v).1 (blockEquivIn a i)) :=
      funext fun v => by simp [blockWord, i.2]
    rw [this, tensorDirectSum_inl]
  · refine Fintype.prod_equiv (blockEquivOut a) _ _ fun i => ?_
    have hi : i.1 ∉ a.1 := mem_compl.1 i.2
    have : (fun v => blockWord a (b v).1 (b v).2 i.1) = fun v => Sum.inr ((b v).2 (blockEquivOut a i)) :=
      funext fun v => by simp [blockWord, hi]
    rw [this, tensorDirectSum_inr]

/-- **The binomial block.** `⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n-k)}` is a restriction of `(S ⊕ T)^{⊗n}`. -/
theorem block_restriction [Nonempty V] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n k : ℕ) :
    IsRationalTensorRestriction
      (tensorKroneckerProduct (equalityTensor (A := powersetCard k (univ : Finset (Fin n))) (univ : Finset V))
        (tensorKroneckerProduct (tensorPower k S) (tensorPower (n - k) T)))
      (tensorPower n (tensorDirectSum S T)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine IsRationalTensorRestriction.sub' (fun v w => blockWord w.1 w.2.1 w.2.2) fun z => ?_
  simp only [tensorKroneckerProduct, tensorPower]
  by_cases hz : ∀ u ∈ (univ : Finset V), ∀ v ∈ (univ : Finset V), (z u).1 = (z v).1
  · have hz' : z = fun v => ((z v₀).1, (z v).2) :=
      funext fun v => Prod.ext (hz v (mem_univ _) v₀ (mem_univ _)) rfl
    rw [equalityTensor, ite_eq_left hz, one_mul, hz']
    exact (prod_blockWord S T (z v₀).1 fun v => (z v).2).symm
  · rw [equalityTensor, ite_eq_right hz, zero_mul]
    push Not at hz
    obtain ⟨u, -, v, -, huv⟩ := hz
    have hk : ∀ w, ((z w).1.1).card = k := fun w => (mem_powersetCard.1 (z w).1.2).2
    obtain ⟨i, hiu, hiv⟩ : ∃ i ∈ (z u).1.1, i ∉ (z v).1.1 := by
      by_contra H
      push Not at H
      exact huv (Subtype.ext (eq_of_subset_of_card_le (fun i hi => H i hi) (by rw [hk, hk])))
    refine (prod_eq_zero (mem_univ i) (tensorDirectSum_mixed S T _ u v ?_ ?_)).symm
    · simp [blockWord, hiu]
    · simp [blockWord, hiv]

end Block

/-! ### A real-number lemma -/

theorem le_of_pow_le_succ_mul_pow {x c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, x ^ n ≤ (n + 1) * c ^ n) : x ≤ c := by
  by_contra hlt
  push Not at hlt
  rcases hc.eq_or_lt with rfl | hc
  · have := h 1
    simp at this
    linarith
  have hr : 1 < x / c := (one_lt_div hc).2 hlt
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (zero_le_one.trans hr.le)) (inv_lt_one_of_one_lt₀ hr)
  have h3 := h1.add h2
  rw [zero_add] at h3
  obtain ⟨n, hn⟩ := (h3.eventually (gt_mem_nhds zero_lt_one)).exists
  have hpos : 0 < (x / c) ^ n := pow_pos (zero_lt_one.trans hr) n
  have key : ((n : ℝ) ^ 1 / (x / c) ^ n + ((x / c)⁻¹) ^ n) = (n + 1) / (x / c) ^ n := by
    rw [inv_pow, pow_one, add_div, one_div]
  rw [key, div_lt_one hpos, div_pow] at hn
  have hcn : 0 < c ^ n := pow_pos hc n
  rw [lt_div_iff₀ hcn] at hn
  linarith [h n]

namespace TensorValuation

variable {P : Type} (F : TensorValuation P)

/-- The normalized value `exp (val / g)` at a placement, with value `0` on the zero tensor. -/
noncomputable def spec (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  if T = 0 then 0 else Real.exp (F.val (labelledTensor T y) / F.g y)

theorem spec_zero (y : V → P) : F.spec (0 : (∀ v, X v) → ℚ) y = 0 := ite_eq_left rfl

theorem spec_of_ne {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P) :
    F.spec T y = Real.exp (F.val (labelledTensor T y) / F.g y) := ite_eq_right hT

theorem spec_nonneg (T : (∀ v, X v) → ℚ) (y : V → P) : 0 ≤ F.spec T y := by
  unfold spec; split_ifs <;> positivity

/-- Monotone under restriction. -/
theorem spec_mono {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsRationalTensorRestriction S T) (y : V → P) :
    F.spec S y ≤ F.spec T y := by
  by_cases hS : S = 0
  · rw [hS, spec_zero]; exact F.spec_nonneg _ _
  rw [F.spec_of_ne hS, F.spec_of_ne (h.lamNeZero hS)]
  exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.finrankBound h y) (F.valueNonneg_17 y))

theorem tensorKroneckerProduct_zero_left (T : (∀ v, Y v) → ℚ) :
    tensorKroneckerProduct (0 : (∀ v, X v) → ℚ) T = 0 := by
  funext z; simp [tensorKroneckerProduct]

theorem tensorKroneckerProduct_zero_right (S : (∀ v, X v) → ℚ) :
    tensorKroneckerProduct S (0 : (∀ v, Y v) → ℚ) = 0 := by
  funext z; simp [tensorKroneckerProduct]

/-- Multiplicative under the Kronecker product. -/
theorem spec_mul (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.spec (tensorKroneckerProduct S T) y = F.spec S y * F.spec T y := by
  by_cases hS : S = 0
  · rw [hS, tensorKroneckerProduct_zero_left, spec_zero, spec_zero, zero_mul]
  by_cases hT : T = 0
  · rw [hT, tensorKroneckerProduct_zero_right, spec_zero, spec_zero, mul_zero]
  rw [F.spec_of_ne (valueNeZero_9 hS hT), F.spec_of_ne hS, F.spec_of_ne hT, F.mul S T y hS hT, add_div,
    Real.exp_add]

theorem spec_pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) :
    F.spec (tensorPower n T) y = F.spec T y ^ n := by
  by_cases hT : T = 0
  · subst hT
    rcases n with _ | n
    · have h1 : tensorPower 0 (0 : (∀ v, X v) → ℚ) ≠ 0 := fun h => by
        simpa [tensorPower] using congrFun h fun v i => i.elim0
      rw [F.spec_of_ne h1, F.pow, Nat.cast_zero, zero_mul, zero_div, Real.exp_zero, pow_zero]
    · rw [show tensorPower (n + 1) (0 : (∀ v, X v) → ℚ) = 0 from funext fun _ => by simp [tensorPower],
        spec_zero, spec_zero, zero_pow (Nat.succ_ne_zero n)]
  rw [F.spec_of_ne (valueNeZero_8 hT n), F.spec_of_ne hT, F.pow, mul_div_assoc, Real.exp_nat_mul]

/-- Normalization: the unit tensor `⟨|A|⟩` has value `|A|`, once the GHZ price is positive. -/
theorem spec_unit (A : Type) [Fintype A] [DecidableEq A] (y : V → P) (hg : 0 < F.g y) :
    F.spec (equalityTensor (A := A) (univ : Finset V)) y = Fintype.card A := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · -- no legs: the unit tensor is the scalar `1`, and there is a single empty placement
      exfalso
      have := F.const (equalityTensor (A := Bool) (univ : Finset V)) y fun u => isEmptyElim u
      rw [TensorValuation.g, this, zero_div] at hg
      exact lt_irrefl _ hg
    · have h0 : equalityTensor (A := A) (univ : Finset V) = 0 := funext fun z => isEmptyElim (z v₀)
      rw [h0, spec_zero, Fintype.card_eq_zero, Nat.cast_zero]
  rw [F.spec_of_ne (neIffArbitrary _), F.mvPolynomialIdentity, mul_div_cancel_left₀ _ hg.ne',
    Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]

/-- Subadditive under ordinary sums (the release's `expBound_30`). -/
theorem spec_add_le (S T : (∀ v, X v) → ℚ) (y : V → P) (hg : 0 < F.g y) :
    F.spec (S + T) y ≤ F.spec S y + F.spec T y := by
  by_cases hS : S = 0
  · rw [hS, zero_add, spec_zero, zero_add]
  by_cases hT : T = 0
  · rw [hT, add_zero, spec_zero, add_zero]
  by_cases hST : S + T = 0
  · rw [hST, spec_zero]; exact add_nonneg (F.spec_nonneg _ _) (F.spec_nonneg _ _)
  rw [F.spec_of_ne hST, F.spec_of_ne hS, F.spec_of_ne hT]
  have := F.expBound_30 univ univ_nonempty (fun b : Bool => if b then S else T) y le_rfl hg
  simpa [Fintype.sum_bool] using this

/-- Subadditive under direct sums. -/
theorem spec_directSum_le [Nonempty V] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) (hg : 0 < F.g y) :
    F.spec (tensorDirectSum S T) y ≤ F.spec S y + F.spec T y := by
  rw [tensorDirectSum_eq_add]
  refine (F.spec_add_le _ _ y hg).trans (add_le_add ?_ ?_)
  · by_cases hS : S = 0
    · rw [hS, tensorDirectSumLeft_zero, spec_zero, spec_zero]
    · exact F.spec_mono (tensorDirectSumLeft_restriction S hS) y
  · by_cases hT : T = 0
    · rw [hT, tensorDirectSumRight_zero, spec_zero, spec_zero]
    · exact F.spec_mono (tensorDirectSumRight_restriction T hT) y

/-- Superadditive under direct sums: the binomial-block argument. Not in the release. -/
theorem le_spec_directSum [Nonempty V] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) (hg : 0 < F.g y) :
    F.spec S y + F.spec T y ≤ F.spec (tensorDirectSum S T) y := by
  set a := F.spec S y
  set b := F.spec T y
  set c := F.spec (tensorDirectSum S T) y
  refine le_of_pow_le_succ_mul_pow (F.spec_nonneg _ _)
    fun n => ?_
  have hblock : ∀ k ∈ range (n + 1), a ^ k * b ^ (n - k) * (n.choose k) ≤ c ^ n := fun k _ => by
    have h := F.spec_mono (block_restriction S T n k) y
    rw [F.spec_pow, F.spec_mul, F.spec_mul, F.spec_unit _ y hg, F.spec_pow, F.spec_pow, Fintype.card_coe,
      card_powersetCard, card_univ, Fintype.card_fin] at h
    linarith
  calc (a + b) ^ n = ∑ k ∈ range (n + 1), a ^ k * b ^ (n - k) * (n.choose k) := add_pow a b n
    _ ≤ ∑ _k ∈ range (n + 1), c ^ n := sum_le_sum hblock
    _ = (n + 1) * c ^ n := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Additive under direct sums. -/
theorem spec_directSum [Nonempty V] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) (hg : 0 < F.g y) :
    F.spec (tensorDirectSum S T) y = F.spec S y + F.spec T y :=
  le_antisymm (F.spec_directSum_le S T y hg) (F.le_spec_directSum S T y hg)

/-- **Track 50.** At every placement `y` of a nonempty leg set with positive GHZ price, the normalized
value `T ↦ exp (val (T, y) / g y)` (and `0 ↦ 0`) satisfies Strassen's axioms for a point of the asymptotic
spectrum of `V`-party tensors over `ℚ`: monotone, `⊗`-multiplicative, `⊕`-additive, `⟨n⟩ ↦ n`. -/
theorem isStrassenSpectralPoint [Nonempty V] (y : V → P) (hg : 0 < F.g y) :
    (∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ),
        IsRationalTensorRestriction S T → F.spec S y ≤ F.spec T y) ∧
    (∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ),
        F.spec (tensorKroneckerProduct S T) y = F.spec S y * F.spec T y) ∧
    (∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ),
        F.spec (tensorDirectSum S T) y = F.spec S y + F.spec T y) ∧
    (∀ n : ℕ, F.spec (equalityTensor (A := Fin n) (univ : Finset V)) y = n) ∧
    (∀ {X : V → Type} [∀ v, Fintype (X v)], F.spec (0 : (∀ v, X v) → ℚ) y = 0) :=
  ⟨fun S _ h => F.spec_mono h y, fun S T => F.spec_mul S T y, fun S T => F.spec_directSum S T y hg,
    fun n => by rw [F.spec_unit _ y hg, Fintype.card_fin], F.spec_zero y⟩

end TensorValuation

end ArithmeticProofFramework
