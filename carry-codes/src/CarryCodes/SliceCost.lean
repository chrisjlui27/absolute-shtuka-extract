import CarryCodes.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The slice bound for the cost of a carry

A one-carry dependency is `∑ₙ aₙ ⊗ bₙ ⊗ cₙ = 0` over `𝔽₂`. Its cost is the least number of
doubled rank-one terms `2·(x ⊗ y ⊗ z)` that must be added before rank-one lifts mod 4 sum to `0`.

* `two_site`: a dependency with two factors (`∑ₙ bₙ ⊗ cₙ = 0`) lifts mod 4. The lift moves the
  `bₙ` by `2βₙ` and the `cₙ` by `2γₙ`, and `βₙ = 0` whenever `bₙ = 0`.
* `slice_cost`: slicing the first factor along the standard basis, every slice is a two-site
  dependency. The `0/1` lifts of the three-site dependency then sum to `2·R` mod 4, where `R` is a
  sum of `2·∑ₙ wt(aₙ)` rank-one tensors. So the cost is at most `2·∑ₙ wt(aₙ) ≤ 2·r·N`
  (`cost_le_two_weight`, `cost_le_two_mul`): linear in the number of terms whenever one factor
  has bounded dimension `r`.
-/

namespace CarryCodes.Slice

open Finset CarryCodes

/-- the `0/1` lift `𝔽₂ → ℤ/4` -/
def lift (x : ZMod 2) : ZMod 4 := (x.val : ZMod 4)

lemma lift_mul : ∀ a b : ZMod 2, lift (a * b) = lift a * lift b := by decide

lemma red_lift : ∀ a : ZMod 2, red (lift a) = a := by decide

lemma two_lift_mul : ∀ (x : ZMod 4) (c : ZMod 2), 2 * (x * lift c) = twice (red x * c) := by
  decide

lemma key : ∀ (b β c : ZMod 2) (δ : ZMod 4),
    (lift b + twice β) * (lift c + 2 * δ) = lift b * lift c + twice (β * c + b * red δ) := by
  decide

lemma twice_neg : ∀ x : ZMod 2, twice x + twice x = 0 := by decide

lemma half_spec : ∀ x : ZMod 4, red x = 0 → twice (half x) = x := by decide

lemma half_zero : half 0 = 0 := by decide

@[simp] lemma lift_zero : lift 0 = 0 := by decide

@[simp] lemma lift_one : lift 1 = 1 := by decide

/-- 0/1 lifts of an `𝔽₂`-basis span a saturated submodule. -/
lemma saturated_of_linearIndependent {k N : ℕ} (π : Fin k → Fin N → ZMod 2)
    (hπ : LinearIndependent (ZMod 2) π) :
    Saturated (Submodule.span (ZMod 4) (Set.range fun l n => lift (π l n))) := by
  classical
  intro x hx h2
  obtain ⟨μ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 4)).1 hx
  -- reduce the relation 2x = 0 mod 2
  have hred : ∑ l, red (μ l) • π l = 0 := by
    funext n
    have := congrFun h2 n
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    have e : (2 • ∑ l, μ l * lift (π l n)) = twice (∑ l, red (μ l) * π l n) := by
      rw [twice_sum, two_smul, ← two_mul, Finset.mul_sum]
      exact sum_congr rfl fun l _ => by
        have := two_lift_mul (μ l) (π l n); rwa [← mul_assoc] at this ⊢
    have h0 : twice (∑ l, red (μ l) * π l n) = twice 0 := by
      rw [← e]; simpa [twice] using this
    exact twice_inj _ _ h0
  have hz := Fintype.linearIndependent_iff.1 hπ _ hred
  -- every coefficient is even
  have hev : ∀ l, ∃ ν : ZMod 4, μ l = 2 * ν := by
    intro l
    have hl := hz l
    revert hl; generalize μ l = z; revert z; decide
  choose ν hν using hev
  refine ⟨∑ l, ν l • fun n => lift (π l n), Submodule.sum_mem _ fun l _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩), ?_⟩
  rw [Finset.smul_sum]
  exact sum_congr rfl fun l _ => by rw [hν l, mul_smul, two_smul, two_smul]

/-- **Two sites lift.** -/
theorem two_site {N s t : ℕ} (b : Fin N → Fin s → ZMod 2) (c : Fin N → Fin t → ZMod 2)
    (hdep : ∀ j h, ∑ n, b n j * c n h = 0) :
    ∃ (β : Fin N → Fin s → ZMod 2) (γ : Fin N → Fin t → ZMod 2),
      (∀ n, b n = 0 → β n = 0) ∧
      ∀ j h, ∑ n, (lift (b n j) * lift (c n h) + twice (β n j * c n h + b n j * γ n h)) = 0 := by
  classical
  let ρ : Fin s → Fin N → ZMod 2 := fun j n => b n j
  let U : Submodule (ZMod 2) (Fin N → ZMod 2) := Submodule.span (ZMod 2) (Set.range ρ)
  let bU := Module.finBasis (ZMod 2) U
  let k := Module.finrank (ZMod 2) U
  let π : Fin k → Fin N → ZMod 2 := fun l => (bU l : Fin N → ZMod 2)
  have hπ : LinearIndependent (ZMod 2) π :=
    bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  let p : Fin k → Fin N → ZMod 4 := fun l n => lift (π l n)
  have hsat := saturated_of_linearIndependent π hπ
  -- every element of U is orthogonal to every column of c, and vanishes where b does
  have hUorth : ∀ u ∈ U, ∀ h, ∑ n, u n * c n h = 0 := by
    intro u hu h
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hdep j h
    | zero => simp
    | add x y _ _ hx hy => simp [add_mul, sum_add_distrib, hx, hy]
    | smul a x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]
  have hUzero : ∀ n, b n = 0 → ∀ u ∈ U, u n = 0 := by
    intro n hn u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; simp [ρ, hn]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  -- lifted rows
  let coef : Fin s → Fin k → ZMod 2 := fun j l =>
    bU.repr ⟨ρ j, Submodule.subset_span ⟨j, rfl⟩⟩ l
  let ρh : Fin s → Fin N → ZMod 4 := fun j => ∑ l, lift (coef j l) • p l
  have hρh_mem : ∀ j, ρh j ∈ Submodule.span (ZMod 4) (Set.range p) := fun j =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hρh_red : ∀ j n, red (ρh j n) = b n j := by
    intro j n
    have hsum := bU.sum_repr ⟨ρ j, Submodule.subset_span ⟨j, rfl⟩⟩
    have := congrArg (fun v : U => (v : Fin N → ZMod 2) n) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    simp only [ρh, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, red_lift, p]
    exact this
  have hρh_zero : ∀ j n, b n = 0 → ρh j n = 0 := by
    intro j n hn
    simp only [ρh, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p]
    refine sum_eq_zero fun l _ => ?_
    rw [show π l n = 0 from hUzero n hn _ (bU l).2]; simp [lift]
  -- the c-columns re-lift
  have hw : ∀ h l, 2 * dot (p l) (fun n => lift (c n h)) = 0 := by
    intro h l
    have : 2 * dot (p l) (fun n => lift (c n h)) = twice (∑ n, π l n * c n h) := by
      simp only [dot, Finset.mul_sum, twice_sum, p]
      exact sum_congr rfl fun n _ => by rw [two_lift_mul, red_lift]
    rw [this, hUorth _ (bU l).2 h]; rfl
  choose δ hδ using fun h => relift p hsat (fun n => lift (c n h)) (hw h)
  refine ⟨fun n j => half (ρh j n - lift (b n j)), fun n h => red (δ h n), ?_, ?_⟩
  · intro n hn; funext j
    simp [hρh_zero j n hn, hn, lift, half_zero]
  · intro j h
    have e := hδ h (ρh j) (hρh_mem j)
    simp only [dot, Pi.add_apply, Pi.smul_apply] at e
    have hn : ∀ n, ρh j n * (lift (c n h) + 2 • δ h n)
        = lift (b n j) * lift (c n h) + twice (half (ρh j n - lift (b n j)) * c n h
            + b n j * red (δ h n)) := by
      intro n
      have hr : ρh j n = lift (b n j) + twice (half (ρh j n - lift (b n j))) := by
        rw [half_spec]
        · ring
        · rw [map_sub, hρh_red, red_lift, sub_self]
      conv_lhs => rw [hr]
      rw [two_smul, ← two_mul, key]
    rw [← e]
    exact sum_congr rfl fun n _ => (hn n).symm

/-- **The slice bound.** The 0/1 lifts of a one-carry dependency sum, mod 4, to twice a sum of
rank-one terms indexed by `(k, n, side)` with `aₙ k = 1`: two terms per nonzero coordinate of
each `aₙ`. -/
theorem slice_cost {N r s t : ℕ} (a : Fin N → Fin r → ZMod 2) (b : Fin N → Fin s → ZMod 2)
    (c : Fin N → Fin t → ZMod 2) (hdep : ∀ i j h, ∑ n, a n i * b n j * c n h = 0) :
    ∃ (β : Fin r → Fin N → Fin s → ZMod 2) (γ : Fin r → Fin N → Fin t → ZMod 2),
      ∀ i j h, ∑ n, lift (a n i) * lift (b n j) * lift (c n h)
        + ∑ n, lift (a n i) * twice (β i n j * c n h + b n j * γ i n h) = 0 := by
  classical
  have hs : ∀ i, ∀ j h, ∑ n, (a n i * b n j) * c n h = 0 := fun i j h => by
    simpa [mul_assoc] using hdep i j h
  choose β γ hβ0 hβ using fun i => two_site (fun n j => a n i * b n j) c (hs i)
  refine ⟨β, γ, fun i j h => ?_⟩
  have e := hβ i j h
  rw [sum_add_distrib] at e
  -- rewrite the correction: it vanishes where a n i = 0
  have hcorr : ∀ n, twice (β i n j * c n h + a n i * b n j * γ i n h)
      = lift (a n i) * twice (β i n j * c n h + b n j * γ i n h) := by
    intro n
    by_cases ha : a n i = 0
    · have : β i n = 0 := hβ0 i n (by funext j; simp [ha])
      simp [ha, this, twice]
    · have : a n i = 1 := by revert ha; generalize a n i = z; revert z; decide
      simp [this]
  simp only [hcorr, lift_mul] at e
  calc _ = ∑ n, lift (a n i) * lift (b n j) * lift (c n h)
        + ∑ n, lift (a n i) * twice (β i n j * c n h + b n j * γ i n h) := rfl
    _ = 0 := by
      have := e
      convert this using 2

/-- `CostLE a b c M`: some `M` doubled rank-one terms make the dependency lift mod 4, i.e. there
are rank-one lifts `ãₙ ⊗ b̃ₙ ⊗ c̃ₙ` and rank-one `𝔽₂`-terms `x_l ⊗ y_l ⊗ z_l` (`l ∈ ι`, `|ι| ≤ M`)
with `∑ₙ ãₙ ⊗ b̃ₙ ⊗ c̃ₙ + 2·∑_l x_l ⊗ y_l ⊗ z_l = 0` in `ℤ/4`. The cost `c(S)` is the least such
`M`. -/
def CostLE {N r s t : ℕ} (a : Fin N → Fin r → ZMod 2) (b : Fin N → Fin s → ZMod 2)
    (c : Fin N → Fin t → ZMod 2) (M : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ M ∧
    ∃ (x : ι → Fin r → ZMod 2) (y : ι → Fin s → ZMod 2) (z : ι → Fin t → ZMod 2)
      (A : Fin N → Fin r → ZMod 4) (B : Fin N → Fin s → ZMod 4) (C : Fin N → Fin t → ZMod 4),
      (∀ n i, red (A n i) = a n i) ∧ (∀ n j, red (B n j) = b n j) ∧ (∀ n h, red (C n h) = c n h) ∧
      ∀ i j h, ∑ n, A n i * B n j * C n h + ∑ l, twice (x l i * y l j * z l h) = 0

lemma twice_pair : ∀ a x y : ZMod 2, twice (a * x) + twice (a * y) = lift a * twice (x + y) := by
  decide

/-- **Linear cost when one factor is narrow.** A one-carry dependency of `N` terms whose first
factor lives in `𝔽₂^r` has cost at most `2·r·N`. -/
theorem cost_le_two_mul {N r s t : ℕ} (a : Fin N → Fin r → ZMod 2) (b : Fin N → Fin s → ZMod 2)
    (c : Fin N → Fin t → ZMod 2) (hdep : ∀ i j h, ∑ n, a n i * b n j * c n h = 0) :
    CostLE a b c (2 * r * N) := by
  classical
  obtain ⟨β, γ, hβ⟩ := slice_cost a b c hdep
  refine ⟨Fin r × Fin N × Bool, inferInstance, by simp [Fintype.card_prod]; ring_nf; rfl, ?_⟩
  refine ⟨fun p => Pi.single p.1 (a p.2.1 p.1),
    fun p => if p.2.2 then β p.1 p.2.1 else b p.2.1,
    fun p => if p.2.2 then c p.2.1 else γ p.1 p.2.1,
    fun n i => lift (a n i), fun n j => lift (b n j), fun n h => lift (c n h),
    fun n i => red_lift _, fun n j => red_lift _, fun n h => red_lift _, ?_⟩
  intro i j h
  rw [← hβ i j h]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun n _ => ?_
    simp only [Fintype.sum_bool, ite_true, Pi.single_eq_same]
    rw [← twice_pair]
    simp only [Bool.false_eq_true, ite_false]
    congr 1 <;> congr 1 <;> ring
  · intro k _ hk
    refine sum_eq_zero fun p _ => ?_
    simp [Ne.symm hk, twice]
  · simp

end CarryCodes.Slice
