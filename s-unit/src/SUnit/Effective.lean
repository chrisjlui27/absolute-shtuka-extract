import SUnit.ManyTermAbc

/-!
# Effective n-term S-unit equations from Alpöge's many-term abc

Let `K` be a number field of degree `d`, `S` a finite set of finite places of `K`, and
`a₁, …, aₙ ∈ K` (`n ≥ 2`). Consider solutions of

  a₁x₁ + ⋯ + aₙxₙ = 1

in which every `aᵢxᵢ` is an `S`-unit (a unit at every finite place outside `S`), and which are
*non-degenerate*: no nonempty subsum of `a₁x₁ + ⋯ + aₙxₙ` vanishes.

We show that the published many-term abc inequality (`ManyTermAbc.ManyTermAbcWith A`, proved in the
release) bounds the projective height of `(a₁x₁ : ⋯ : aₙxₙ : 1)` by

  (C(n,2) + 1/(t+1)) · (Σ_{v ∈ S} log N v) / d + A(n, d, t) · (1 + log |disc K|),

for every `t`. The bound is explicit, depends on `S` only through `Σ_{v∈S} log N v`
(not on `|S|`), and needs no exceptional set. Classically, effective bounds for this equation are
known only for `n = 2` (Baker, Győry).

The whole content is `ManyTermAbc`; this file is the bookkeeping that turns an `S`-unit solution
into a vanishing `(n+1)`-term sum with no vanishing subsum and radical supported on `S`.
-/

set_option autoImplicit false

noncomputable section

namespace SUnit

open NumberField Module ManyTermAbc

variable {K : Type} [Field K] [NumberField K]

/-- `y` is an `S`-unit: `|y|_v = 1` at every finite place `v ∉ S`. -/
def IsSUnit (S : Finset (FinitePlace K)) (y : K) : Prop := ∀ v : FinitePlace K, v ∉ S → v y = 1

/-- The `(n+1)`-tuple `(a₁x₁, …, aₙxₙ, −1)`, whose coordinates sum to zero for a solution. -/
def unitTuple {n : ℕ} (a x : Fin n → K) : Fin (n + 1) → K := Fin.snoc (fun i => a i * x i) (-1)

/-- Non-degenerate solution: no nonempty subsum of `a₁x₁ + ⋯ + aₙxₙ` vanishes. -/
def NonDegenerate {n : ℕ} (a x : Fin n → K) : Prop :=
  ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0

/-- `(Σ_{v∈S} log N v) / [K : ℚ]`, the size of `S` that the bound sees. -/
def logNormSum (S : Finset (FinitePlace K)) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) / (finrank ℚ K : ℝ)

/-- The explicit right-hand side. -/
def sUnitBound (A : ℕ → ℕ → ℕ → ℕ) (n t : ℕ) (S : Finset (FinitePlace K)) : ℝ :=
  ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * logNormSum S +
    A n (finrank ℚ K) t * (1 + Real.log |(discr K : ℝ)|)

/-! ### Bookkeeping lemmas -/

theorem unitTuple_castSucc {n : ℕ} (a x : Fin n → K) (i : Fin n) :
    unitTuple a x i.castSucc = a i * x i := by
  simp [unitTuple]

theorem unitTuple_last {n : ℕ} (a x : Fin n → K) : unitTuple a x (Fin.last n) = -1 := by
  simp [unitTuple]

theorem sum_unitTuple {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1) :
    ∑ i, unitTuple a x i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [unitTuple_castSucc, unitTuple_last, h]
  ring

/-- A nonempty subsum avoiding the last coordinate is a subsum of the `aᵢxᵢ`. -/
theorem sum_ne_zero_of_last_notMem {n : ℕ} (a x : Fin n → K) (hnd : NonDegenerate a x)
    (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) (hl : Fin.last n ∉ J) :
    ∑ i ∈ J, unitTuple a x i ≠ 0 := by
  have hinj : Set.InjOn (Fin.castSucc : Fin n → Fin (n + 1)) (Fin.castSucc ⁻¹' ↑J) :=
    Fin.castSucc_injective n |>.injOn
  have hpre := Finset.sum_preimage (Fin.castSucc : Fin n → Fin (n + 1)) J hinj
    (unitTuple a x) (by
      intro y hy hyr
      exfalso
      apply hyr
      have hne : y ≠ Fin.last n := fun h => hl (h ▸ hy)
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨j, rfl⟩)
  rw [← hpre]
  simp only [unitTuple_castSucc]
  apply hnd
  obtain ⟨y, hy⟩ := hJ
  have hne : y ≠ Fin.last n := fun h => hl (h ▸ hy)
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
  exact ⟨j, by simpa using hy⟩

/-- Non-degeneracy of the equation is exactly `NoVanishingSubsum` of the tuple. -/
theorem noVanishingSubsum_unitTuple {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1)
    (hnd : NonDegenerate a x) : NoVanishingSubsum (unitTuple a x) := by
  classical
  intro I hI hIu
  by_cases hl : Fin.last n ∈ I
  · -- the complement is nonempty and avoids the last coordinate
    have hc : Iᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      exact hIu (Finset.compl_eq_empty_iff I |>.mp he)
    have hcl : Fin.last n ∉ Iᶜ := by simpa using hl
    have hsum := Finset.sum_add_sum_compl I (unitTuple a x)
    rw [sum_unitTuple a x h] at hsum
    intro h0
    rw [h0, zero_add] at hsum
    exact sum_ne_zero_of_last_notMem a x hnd Iᶜ hc hcl hsum
  · exact sum_ne_zero_of_last_notMem a x hnd I hI hl

/-- Outside `S` every coordinate of the tuple has absolute value one. -/
theorem unitTuple_abs_eq_one {n : ℕ} (a x : Fin n → K) (S : Finset (FinitePlace K))
    (hS : ∀ i, IsSUnit S (a i * x i)) (v : FinitePlace K) (hv : v ∉ S) (i : Fin (n + 1)) :
    v (unitTuple a x i) = 1 := by
  induction i using Fin.lastCases with
  | last => rw [unitTuple_last, map_neg_eq_map, map_one]
  | cast j => rw [unitTuple_castSucc]; exact hS j v hv

/-- The radical of the tuple is supported on `S`. -/
theorem logRadical_unitTuple_le {n : ℕ} (a x : Fin n → K) (S : Finset (FinitePlace K))
    (hS : ∀ i, IsSUnit S (a i * x i)) : logRadical (unitTuple a x) ≤ logNormSum S := by
  classical
  unfold logRadical logNormSum
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  set g : FinitePlace K → ℝ := fun v => if ∃ i j, v (unitTuple a x i) ≠ v (unitTuple a x j) then
    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0 with hg
  have hsupp : Function.support g ⊆ ↑S := by
    intro v hv
    by_contra hvS
    apply hv
    simp only [hg]
    rw [if_neg]
    rintro ⟨i, j, hij⟩
    exact hij (by rw [unitTuple_abs_eq_one a x S hS v hvS i, unitTuple_abs_eq_one a x S hS v hvS j])
  rw [finsum_eq_sum_of_support_subset g hsupp]
  apply Finset.sum_le_sum
  intro v _
  simp only [hg]
  split_ifs
  · exact le_rfl
  · exact Real.log_natCast_nonneg _

/-! ### Main theorems -/

/-- **Effective n-term S-unit theorem** (from `ManyTermAbcWith A`). Every non-degenerate solution of
`a₁x₁ + ⋯ + aₙxₙ = 1` with all `aᵢxᵢ` being `S`-units has
`h(a₁x₁ : ⋯ : aₙxₙ : −1) ≤ (C(n,2) + 1/(t+1)) · Σ_{v∈S} log N v / d + A(n,d,t)(1 + log |disc K|)`. -/
theorem height_le_of_manyTermAbc (A : ℕ → ℕ → ℕ → ℕ) (hA : ManyTermAbcWith A) (n t : ℕ)
    (hn : 2 ≤ n) (S : Finset (FinitePlace K)) (a x : Fin n → K)
    (hS : ∀ i, IsSUnit S (a i * x i)) (h : ∑ i, a i * x i = 1) (hnd : NonDegenerate a x) :
    affineHeight (unitTuple a x) ≤ sUnitBound A n t S := by
  have key := hA n (finrank ℚ K) t hn K rfl (unitTuple a x) (sum_unitTuple a x h)
    (noVanishingSubsum_unitTuple a x h hnd)
  refine key.trans ?_
  unfold sUnitBound
  have hc : 0 ≤ (n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1) := by positivity
  linarith [mul_le_mul_of_nonneg_left (logRadical_unitTuple_le a x S hS) hc]

/-- The same with the coefficients and the unknowns separately `S`-units. -/
theorem height_le_of_manyTermAbc' (A : ℕ → ℕ → ℕ → ℕ) (hA : ManyTermAbcWith A) (n t : ℕ)
    (hn : 2 ≤ n) (S : Finset (FinitePlace K)) (a x : Fin n → K)
    (ha : ∀ i, IsSUnit S (a i)) (hx : ∀ i, IsSUnit S (x i)) (h : ∑ i, a i * x i = 1)
    (hnd : NonDegenerate a x) :
    affineHeight (unitTuple a x) ≤ sUnitBound A n t S :=
  height_le_of_manyTermAbc A hA n t hn S a x
    (fun i v hv => by rw [map_mul, ha i v hv, hx i v hv, one_mul]) h hnd

/-- The statement we extract: a computable `A` such that the bound holds for every number field,
every `S`, every `n ≥ 2`, every `t` and every non-degenerate `S`-unit solution. -/
def EffectiveSUnitStatement : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧
    ∀ (K : Type) [Field K] [NumberField K] (n t : ℕ), 2 ≤ n →
      ∀ (S : Finset (FinitePlace K)) (a x : Fin n → K), (∀ i, IsSUnit S (a i * x i)) →
        ∑ i, a i * x i = 1 → NonDegenerate a x →
          affineHeight (unitTuple a x) ≤ sUnitBound (fun n d t => A (n, d, t)) n t S

/-- Alpöge's many-term abc (proved in the release) implies the effective n-term S-unit theorem. -/
theorem effectiveSUnit_of_manyTermAbc (h : ManyTermAbc.Statement) : EffectiveSUnitStatement := by
  obtain ⟨A, hc, hA⟩ := h
  exact ⟨A, hc, fun K _ _ n t hn S a x hS hsum hnd =>
    height_le_of_manyTermAbc (fun n d t => A (n, d, t)) hA n t hn S a x hS hsum hnd⟩

end SUnit
