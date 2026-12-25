/-
Wording decision (2) of the Dec 25 Definition, first half: the corrected Laurent form of the
cheapest lift along `t = ℓ`.

The release prices a *monomial lift* `∑ⱼ sⱼ t^(mⱼ)` (degrees may repeat) by `∑ⱼ w(mⱼ) ψ(sⱼ)`,
with `w(m) = ε^m` and `ψ = exp (F / G)`. The zl-grading memo merged repeated degrees into one
Laurent coefficient priced by `ψ`; that is false (Lean-anchor-gaps memo §3: `T = I₂`, log-rank
flattening, `G = 1/2`: `2` vs `4`). This file proves the correct merged form: price each Laurent
coefficient by the **subadditive hull**

  `hull ψ A s = inf { ∑ ψ(sᵢ) : sᵢ ∈ A, ∑ sᵢ = s }`,

the cheapest way to split `s` into admissible pieces. Then

  `inf over monomial lifts of T = inf over Laurent lifts L of T of ∑ₘ w(m) · hull(L m)`

(`sInf_presCost_eq_sInf_laurentCost`), with no hypothesis on `ψ` beyond `ψ ≥ 0`, `ψ 0 = 0`.
So the price *is* a function on Laurent tensors, the grading is a genuine degree-weighted norm on
`ℤ_(ℓ)[t, t⁻¹] ⊗ tensors`, and `hull = ψ` exactly when `ψ` is subadditive on `A`
(`hull_eq_of_subadditive`), which recovers `LiftInfimumMerged.sInf_mergedCostSet_eq`.

Abstract setting (Mathlib only): coefficients in an additive commutative monoid `M`, admissible
coefficients an `AddSubmonoid A` (the `ℓ`-integral tensors), evaluation `ev m : M →+ M`
(`s ↦ ℓ^m • s`), weights `w : ℤ → ℝ` positive. Monomial lifts are multisets of
`(degree, coefficient)` pairs. The release's `MonomialLift` indexes them by `Fin J` and asks
coefficients to be nonzero; with `ψ 0 = 0` zero coefficients change neither value nor cost.
-/
import Mathlib

set_option linter.deprecated false

noncomputable section

namespace DefinitionWordings.HullLaurent

open Finset

variable {M : Type*} [AddCommMonoid M]

/-- Costs of the ways to split `s` into admissible pieces. -/
def splitCosts (ψ : M → ℝ) (A : AddSubmonoid M) (s : M) : Set ℝ :=
  {r | ∃ f : Multiset M, (∀ x ∈ f, x ∈ A) ∧ f.sum = s ∧ r = (f.map ψ).sum}

/-- The subadditive hull of `ψ` on `A`. -/
def hull (ψ : M → ℝ) (A : AddSubmonoid M) (s : M) : ℝ := sInf (splitCosts ψ A s)

variable {ψ : M → ℝ} {A : AddSubmonoid M}

theorem splitCosts_nonneg (hψ : ∀ x, 0 ≤ ψ x) {s : M} {r : ℝ} (hr : r ∈ splitCosts ψ A s) :
    0 ≤ r := by
  obtain ⟨f, -, -, rfl⟩ := hr
  exact Multiset.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact hψ y

theorem bdd (hψ : ∀ x, 0 ≤ ψ x) (s : M) : BddBelow (splitCosts ψ A s) :=
  ⟨0, fun _ hr => splitCosts_nonneg hψ hr⟩

theorem mem_self {s : M} (hs : s ∈ A) : ψ s ∈ splitCosts ψ A s :=
  ⟨{s}, by simpa using hs, by simp, by simp⟩

theorem hull_le (hψ : ∀ x, 0 ≤ ψ x) {s : M} (hs : s ∈ A) : hull ψ A s ≤ ψ s :=
  csInf_le (bdd hψ s) (mem_self hs)

theorem hull_nonneg (hψ : ∀ x, 0 ≤ ψ x) (s : M) : 0 ≤ hull ψ A s := by
  rcases (splitCosts ψ A s).eq_empty_or_nonempty with h | h
  · simp [hull, h]
  · exact le_csInf h fun _ hr => splitCosts_nonneg hψ hr

theorem hull_zero (hψ : ∀ x, 0 ≤ ψ x) : hull ψ A 0 = 0 :=
  le_antisymm (csInf_le (bdd hψ 0) ⟨0, by simp, by simp, by simp⟩) (hull_nonneg hψ 0)

theorem splitCosts_nonempty {s : M} (hs : s ∈ A) : (splitCosts ψ A s).Nonempty :=
  ⟨_, mem_self hs⟩

/-- The hull is subadditive. -/
theorem hull_add_le (hψ : ∀ x, 0 ≤ ψ x) {s s' : M} (hs : s ∈ A) (hs' : s' ∈ A) :
    hull ψ A (s + s') ≤ hull ψ A s + hull ψ A s' := by
  have key : ∀ r ∈ splitCosts ψ A s, ∀ r' ∈ splitCosts ψ A s', hull ψ A (s + s') ≤ r + r' := by
    rintro _ ⟨f, hf, rfl, rfl⟩ _ ⟨f', hf', rfl, rfl⟩
    refine csInf_le (bdd hψ _) ⟨f + f', fun x hx => ?_, by simp, by simp⟩
    rcases Multiset.mem_add.1 hx with h | h
    exacts [hf x h, hf' x h]
  have h1 : ∀ r' ∈ splitCosts ψ A s', hull ψ A (s + s') - r' ≤ hull ψ A s := fun r' hr' =>
    le_csInf (splitCosts_nonempty hs) fun r hr => by linarith [key r hr r' hr']
  have h2 : hull ψ A (s + s') - hull ψ A s ≤ hull ψ A s' :=
    le_csInf (splitCosts_nonempty hs') fun r' hr' => by linarith [h1 r' hr']
  linarith

/-- If `ψ` is already subadditive on `A`, the hull is `ψ`. -/
theorem hull_eq_of_subadditive (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 0)
    (sub : ∀ x ∈ A, ∀ y ∈ A, ψ (x + y) ≤ ψ x + ψ y) {s : M} (hs : s ∈ A) :
    hull ψ A s = ψ s := by
  refine le_antisymm (hull_le hψ hs) (le_csInf (splitCosts_nonempty hs) ?_)
  rintro _ ⟨f, hf, rfl, rfl⟩
  induction f using Multiset.induction_on with
  | empty => simp [h0]
  | cons a f ih =>
    have ha : a ∈ A := hf a (Multiset.mem_cons_self a f)
    have hf' : ∀ x ∈ f, x ∈ A := fun x hx => hf x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact (sub a ha _ (A.multiset_sum_mem f hf')).trans
      (by linarith [ih hf' (A.multiset_sum_mem f hf')])

/-! ### Monomial lifts and Laurent lifts -/

variable (ψ A)
variable (w : ℤ → ℝ) (ev : ℤ → M →+ M)

/-- A monomial lift: a multiset of `(degree, admissible coefficient)` pairs. -/
def presEval (p : Multiset (ℤ × M)) : M := (p.map fun x => ev x.1 x.2).sum

def presCost (p : Multiset (ℤ × M)) : ℝ := (p.map fun x => w x.1 * ψ x.2).sum

/-- Costs of the monomial lifts of `T`. -/
def presCosts (T : M) : Set ℝ :=
  {r | ∃ p : Multiset (ℤ × M), (∀ x ∈ p, x.2 ∈ A) ∧ presEval ev p = T ∧ r = presCost ψ w p}

/-- A Laurent lift: one admissible coefficient per degree. -/
def laurentEval (L : ℤ →₀ M) : M := L.sum fun m s => ev m s

def laurentCost (L : ℤ →₀ M) : ℝ := L.sum fun m s => w m * hull ψ A s

/-- Costs of the Laurent lifts of `T`, each coefficient priced by the hull. -/
def laurentCosts (T : M) : Set ℝ :=
  {r | ∃ L : ℤ →₀ M, (∀ m, L m ∈ A) ∧ laurentEval ev L = T ∧ r = laurentCost ψ A w L}

variable {ψ A w ev}

theorem laurentEval_add (L L' : ℤ →₀ M) :
    laurentEval ev (L + L') = laurentEval ev L + laurentEval ev L' :=
  Finsupp.sum_add_index' (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)

theorem laurentCost_add_le (hψ : ∀ x, 0 ≤ ψ x) (hw : ∀ m, 0 < w m) {L L' : ℤ →₀ M}
    (hL : ∀ m, L m ∈ A) (hL' : ∀ m, L' m ∈ A) :
    laurentCost ψ A w (L + L') ≤ laurentCost ψ A w L + laurentCost ψ A w L' := by
  classical
  have z : ∀ m, w m * hull ψ A 0 = 0 := fun m => by rw [hull_zero hψ, mul_zero]
  unfold laurentCost
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_add (g₁ := L) (g₂ := L')) _
      (fun m _ => z m),
    Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := L'.support)) _
      (fun m _ => z m),
    Finsupp.sum_of_support_subset _ (Finset.subset_union_right (s₁ := L.support)) _
      (fun m _ => z m), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finsupp.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hull_add_le hψ (hL m) (hL' m)) (hw m).le

theorem laurentCost_single (hψ : ∀ x, 0 ≤ ψ x) (m : ℤ) (s : M) :
    laurentCost ψ A w (Finsupp.single m s) = w m * hull ψ A s :=
  Finsupp.sum_single_index (by rw [hull_zero hψ, mul_zero])

/-- **Grouping.** Every monomial lift merges, degree by degree, into a Laurent lift of the same
value and no larger hull cost. -/
theorem exists_laurent_le (hψ : ∀ x, 0 ≤ ψ x) (hw : ∀ m, 0 < w m) (p : Multiset (ℤ × M))
    (hp : ∀ x ∈ p, x.2 ∈ A) :
    ∃ L : ℤ →₀ M, (∀ m, L m ∈ A) ∧ laurentEval ev L = presEval ev p ∧
      laurentCost ψ A w L ≤ presCost ψ w p := by
  classical
  induction p using Multiset.induction_on with
  | empty => exact ⟨0, fun m => A.zero_mem, by simp [laurentEval, presEval],
      by simp [laurentCost, presCost]⟩
  | cons x p ih =>
    obtain ⟨L, hLA, hLe, hLc⟩ := ih fun y hy => hp y (Multiset.mem_cons_of_mem hy)
    have hx : x.2 ∈ A := hp x (Multiset.mem_cons_self x p)
    have hsA : ∀ m, (Finsupp.single x.1 x.2) m ∈ A := fun m => by
      rw [Finsupp.single_apply]; split_ifs
      exacts [hx, A.zero_mem]
    refine ⟨Finsupp.single x.1 x.2 + L, fun m => by
      rw [Finsupp.add_apply]; exact A.add_mem (hsA m) (hLA m), ?_, ?_⟩
    · rw [laurentEval_add, hLe]
      simp [presEval, laurentEval, Finsupp.sum_single_index]
    · refine (laurentCost_add_le hψ hw hsA hLA).trans ?_
      rw [laurentCost_single hψ]
      simp only [presCost, Multiset.map_cons, Multiset.sum_cons]
      have := mul_le_mul_of_nonneg_left (hull_le hψ hx) (hw x.1).le
      unfold presCost at hLc
      linarith

/-- **Splitting.** Every Laurent lift is approached from above by monomial lifts of the same value:
for every `r` above its hull cost there is a monomial lift costing less than `r`. -/
theorem exists_pres_lt (hψ : ∀ x, 0 ≤ ψ x) (hw : ∀ m, 0 < w m) (L : ℤ →₀ M)
    (hL : ∀ m, L m ∈ A) {r : ℝ} (hr : laurentCost ψ A w L < r) :
    ∃ p : Multiset (ℤ × M), (∀ x ∈ p, x.2 ∈ A) ∧ presEval ev p = laurentEval ev L ∧
      presCost ψ w p < r := by
  classical
  induction L using Finsupp.induction generalizing r with
  | zero => exact ⟨0, by simp, by simp [presEval, laurentEval], by
      simpa [presCost, laurentCost] using hr⟩
  | single_add m s L hm hs ih =>
    have hLm : L m = 0 := Finsupp.notMem_support_iff.1 hm
    have hsA : s ∈ A := by simpa [hLm] using hL m
    have hL' : ∀ k, L k ∈ A := fun k => by
      by_cases hk : k = m
      · subst hk; rw [hLm]; exact A.zero_mem
      · simpa [Finsupp.single_apply, Ne.symm hk] using hL k
    have disj : Disjoint (Finsupp.single m s).support L.support := by
      rw [Finsupp.support_single_ne_zero _ hs, Finset.disjoint_singleton_left]; exact hm
    have hcost : laurentCost ψ A w (Finsupp.single m s + L) =
        w m * hull ψ A s + laurentCost ψ A w L := by
      unfold laurentCost
      rw [Finsupp.sum_add_index_of_disjoint disj, Finsupp.sum_single_index
        (by rw [hull_zero hψ, mul_zero])]
    rw [hcost] at hr
    -- room `δ` to spend on the two parts
    set δ := r - (w m * hull ψ A s + laurentCost ψ A w L) with hδ
    have δpos : 0 < δ := by linarith
    obtain ⟨p, hpA, hpe, hpc⟩ := ih hL' (r := laurentCost ψ A w L + δ / 2) (by linarith)
    have hwm := hw m
    obtain ⟨_, ⟨f, hfA, hfs, rfl⟩, hflt⟩ := exists_lt_of_csInf_lt (splitCosts_nonempty hsA)
      (show hull ψ A s < hull ψ A s + δ / (2 * w m) by
        have : 0 < δ / (2 * w m) := by positivity
        linarith)
    refine ⟨f.map (fun x => (m, x)) + p, fun x hx => ?_, ?_, ?_⟩
    · rcases Multiset.mem_add.1 hx with h | h
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h; exact hfA y hy
      · exact hpA x h
    · simp only [presEval, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
        Function.comp_def] at hpe ⊢
      rw [hpe, laurentEval_add, ← hfs]
      congr 1
      rw [laurentEval, Finsupp.sum_single_index (by exact map_zero (ev m)), map_multiset_sum]
    · simp only [presCost, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
        Function.comp_def] at hpc ⊢
      rw [Multiset.sum_map_mul_left]
      have h1 : w m * (f.map ψ).sum < w m * hull ψ A s + δ / 2 := by
        have := mul_lt_mul_of_pos_left hflt hwm
        rw [mul_add, mul_div_assoc', mul_comm (w m) δ, mul_div_mul_comm, div_self hwm.ne',
          mul_one] at this
        · linarith
      linarith

/-- **The merged form of the lift infimum, unconditionally.** Monomial lifts priced by `ψ` and
Laurent lifts priced coefficientwise by the subadditive hull of `ψ` have the same infimum. -/
theorem sInf_presCost_eq_sInf_laurentCost (hψ : ∀ x, 0 ≤ ψ x) (hw : ∀ m, 0 < w m) (T : M) :
    sInf (presCosts ψ A w ev T) = sInf (laurentCosts ψ A w ev T) := by
  have bddP : BddBelow (presCosts ψ A w ev T) := ⟨0, by
    rintro _ ⟨p, -, -, rfl⟩
    exact Multiset.sum_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact mul_nonneg (hw _).le (hψ _)⟩
  have bddL : BddBelow (laurentCosts ψ A w ev T) := ⟨0, by
    rintro _ ⟨L, -, -, rfl⟩
    exact Finset.sum_nonneg fun m _ => mul_nonneg (hw m).le (hull_nonneg hψ _)⟩
  -- every monomial cost is above a Laurent cost
  have below : ∀ r ∈ presCosts ψ A w ev T, ∃ r' ∈ laurentCosts ψ A w ev T, r' ≤ r := by
    rintro _ ⟨p, hpA, rfl, rfl⟩
    obtain ⟨L, hLA, hLe, hLc⟩ := exists_laurent_le (ev := ev) hψ hw p hpA
    exact ⟨_, ⟨L, hLA, hLe, rfl⟩, hLc⟩
  -- every Laurent cost is above the monomial infimum
  have above : ∀ r ∈ laurentCosts ψ A w ev T, (presCosts ψ A w ev T).Nonempty ∧
      sInf (presCosts ψ A w ev T) ≤ r := by
    rintro _ ⟨L, hLA, rfl, rfl⟩
    refine ⟨?_, le_of_forall_gt_imp_ge_of_dense fun c hc => ?_⟩
    · obtain ⟨p, hpA, hpe, -⟩ := exists_pres_lt (ev := ev) hψ hw L hLA
        (lt_add_one (laurentCost ψ A w L))
      exact ⟨_, p, hpA, hpe, rfl⟩
    · obtain ⟨p, hpA, hpe, hpc⟩ := exists_pres_lt (ev := ev) hψ hw L hLA hc
      exact (csInf_le bddP ⟨p, hpA, hpe, rfl⟩).trans hpc.le
  rcases (laurentCosts ψ A w ev T).eq_empty_or_nonempty with hL | ⟨r₀, hr₀⟩
  · -- no Laurent lift, hence no monomial lift
    have hP : presCosts ψ A w ev T = ∅ := Set.eq_empty_of_forall_notMem fun r hr => by
      obtain ⟨r', hr', -⟩ := below r hr
      rw [hL] at hr'; exact hr'
    rw [hL, hP]
  · have hPne := (above r₀ hr₀).1
    refine le_antisymm (le_csInf ⟨r₀, hr₀⟩ fun r hr => (above r hr).2) ?_
    exact le_csInf hPne fun r hr => by
      obtain ⟨r', hr', le⟩ := below r hr
      exact (csInf_le bddL hr').trans le

/-! ### Sub-multiplicativity survives in the hull form

The zl-grading memo's "`c₁` is sub-multiplicative" fails for the same reason as its Laurent form:
the product of two Laurent lifts merges coefficients of equal degree. With the hull it holds: the
key step is `hull_mul_le` below (a product of splittings is a splitting of the product). With
`w (m + n) = w m * w n` and `hull_add_le`, the Laurent convolution then gives
`cost (L * L') ≤ cost L * cost L'` degree by degree (hand step, recorded in the memo).
-/

theorem le_sInf_mul {S : Set ℝ} (hS : S.Nonempty) {X c : ℝ} (hc : 0 ≤ c)
    (h : ∀ r ∈ S, X ≤ r * c) : X ≤ sInf S * c := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨r, hr⟩ := hS; simpa using h r hr
  · rw [← div_le_iff₀ hc]
    exact le_csInf hS fun r hr => (div_le_iff₀ hc).2 (h r hr)

/-- **The hull is sub-multiplicative** for a bilinear product `μ` that preserves admissibility,
as soon as `ψ` is. -/
theorem hull_mul_le (hψ : ∀ x, 0 ≤ ψ x) (μ : M →+ M →+ M)
    (hμA : ∀ x ∈ A, ∀ y ∈ A, μ x y ∈ A) (hμψ : ∀ x ∈ A, ∀ y ∈ A, ψ (μ x y) ≤ ψ x * ψ y)
    {s s' : M} (hs : s ∈ A) (hs' : s' ∈ A) :
    hull ψ A (μ s s') ≤ hull ψ A s * hull ψ A s' := by
  have key : ∀ r ∈ splitCosts ψ A s, ∀ r' ∈ splitCosts ψ A s',
      hull ψ A (μ s s') ≤ r * r' := by
    rintro _ ⟨f, hf, rfl, rfl⟩ _ ⟨g, hg, rfl, rfl⟩
    refine csInf_le (bdd hψ _) ⟨(f ×ˢ g).map fun x => μ x.1 x.2, ?_, ?_, rfl⟩ |>.trans ?_
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨h1, h2⟩ := Multiset.mem_product.1 hx
      exact hμA _ (hf _ h1) _ (hg _ h2)
    · clear hg hs'
      induction g using Multiset.induction_on with
      | empty => simp
      | cons b g ih =>
        rw [Multiset.product_cons, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_map,
          Multiset.sum_cons, map_add]
        congr 1
        rw [show ((fun x : M × M => μ x.1 x.2) ∘ fun a => (a, b)) = ⇑(μ.flip b) from rfl]
        exact (map_multiset_sum _ f).symm
    · rw [Multiset.map_map]
      clear hs'
      induction g using Multiset.induction_on with
      | empty => simp
      | cons b g ih =>
        have hb : b ∈ A := hg b (Multiset.mem_cons_self b g)
        have ih := ih fun y hy => hg y (Multiset.mem_cons_of_mem hy)
        rw [Multiset.product_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
          Multiset.sum_cons, mul_add, Multiset.map_map]
        refine add_le_add ?_ ih
        rw [← Multiset.sum_map_mul_right]
        exact Multiset.sum_map_le_sum_map _ _ fun a ha => by
          simpa using hμψ a (hf a ha) b hb
  have h1 : ∀ r' ∈ splitCosts ψ A s', hull ψ A (μ s s') ≤ hull ψ A s * r' := fun r' hr' =>
    le_sInf_mul (splitCosts_nonempty hs) (splitCosts_nonneg hψ hr') fun r hr => key r hr r' hr'
  rw [mul_comm]
  exact le_sInf_mul (splitCosts_nonempty hs') (hull_nonneg hψ _) fun r' hr' => by
    rw [mul_comm]; exact h1 r' hr'

/-! ### The two-leg case: the release's temperature range makes `ψ` subadditive

On a two-leg placement every flat is `F = g · log rank` with `g = F(equality)/log 2 = Vleft`
(mm-nine-fourths memo §8.1, `vleftIdentity`), and the release uses `sInfLog` only with
`Vleft ≤ G`. Then `ψ = exp (F / G) = rank ^ (g / G)` with exponent in `[0, 1]`, a power of a
subadditive function, hence subadditive, and the hull is `ψ`: the Laurent form with `ψ` itself is
correct there. The Lean-anchor-gaps counterexample (`G = 1/2`, `g = 1`) lies outside that range.
-/

/-- A power `ρ ^ λ`, `0 ≤ λ ≤ 1`, of a nonnegative subadditive `ρ` is subadditive. -/
theorem rpow_subadditive {ρ : M → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (sub : ∀ x y, ρ (x + y) ≤ ρ x + ρ y)
    {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) (x y : M) :
    ρ (x + y) ^ e ≤ ρ x ^ e + ρ y ^ e := by
  have := NNReal.rpow_add_le_add_rpow ⟨ρ x, hρ x⟩ ⟨ρ y, hρ y⟩ h0 h1
  have mono : ρ (x + y) ^ e ≤ (ρ x + ρ y) ^ e :=
    Real.rpow_le_rpow (hρ _) (sub x y) h0
  refine mono.trans ?_
  exact_mod_cast this

/-- **Two legs, admissible temperature.** For `ψ = ρ ^ λ` with `ρ` subadditive (rank) and
`0 ≤ λ ≤ 1` (`λ = g / G`, `G ≥ Vleft = g`), the hull is `ψ`. -/
theorem hull_eq_rpow {ρ : M → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hρ0 : ρ 0 = 0)
    (sub : ∀ x y, ρ (x + y) ≤ ρ x + ρ y) {e : ℝ} (h0 : 0 < e) (h1 : e ≤ 1) {s : M}
    (hs : s ∈ A) : hull (fun x => ρ x ^ e) A s = ρ s ^ e :=
  hull_eq_of_subadditive (fun x => Real.rpow_nonneg (hρ x) _)
    (by simp [hρ0, Real.zero_rpow h0.ne'])
    (fun x _ y _ => rpow_subadditive hρ sub h0.le h1 x y) hs

end DefinitionWordings.HullLaurent
