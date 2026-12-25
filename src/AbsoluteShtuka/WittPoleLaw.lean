import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.InitTail
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The pole law at Witt length 2

Lean anchor for `research/radical-entry/radical-entry-memo.md` (Dec 25 2026), §3 row "4 carries" and §7
property 1, at Witt length 2.

`R` is a commutative ring of characteristic `p`. For a Witt vector `x` write `x₀ = x.coeff 0`,
`x₁ = x.coeff 1`.

* `mul_coeff_one`: `(x y)₁ = x₀^p y₁ + x₁ y₀^p`. The first Witt coordinate is a derivation over Frobenius.
* `pow_coeff_one`: `(x^k)₁ = k x₀^(p (k - 1)) x₁`.
* `pole_law`: **`(u^k w)₁ = u₀^(p (k - 1)) (k u₁ w₀^p + u₀^p w₁)`** for `k ≥ 1`. Along a chart `x = u^k w` the
  coordinate `x₁` vanishes to order `p (k - 1)` in `u₀`, not `p k`: it behaves like `dx`, which vanishes to
  order `k - 1` where `x` vanishes to order `k`. The cofactor is `k u₁ w₀^p` modulo `u₀`.
* `pole_law_of_dvd`: if `p ∣ k` the cofactor's first term vanishes and `(u^k w)₁ = u₀^(p k) w₁` (wild case).
* `wittDlog`, `wittDlog_mul`, `wittDlog_pow`, `wittDlog_chart`: over a field, `θ x = x₁ / x₀^p` satisfies
  `θ (x y) = θ x + θ y`, so **`θ (u^k w) = k θ u + θ w`**: a logarithmic derivative with a simple pole along
  `u₀ = 0` and residue `k`, which is nonzero in `R` exactly when `p ∤ k`. The multiplicity `k` enters only
  through its residue, never through the pole order: this truncation is where the radical is read.

The file uses Mathlib only. It is not connected to `ShiftDerivation` / `WittTranslationBase` of
`AbsoluteShtuka.WittDerivative` (those are translation derivatives of the additive Witt group; this is the
multiplicative law for the first coordinate).
-/

namespace AbsoluteShtuka.WittPoleLaw

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

/-- A Witt vector is its Teichmüller head plus the shift of its tail. -/
theorem eq_teichmuller_add_verschiebung (x : 𝕎 R) :
    x = teichmuller p (x.coeff 0) + verschiebung (x.shift 1) := by
  have disjoint : ∀ n, (teichmuller p (x.coeff 0)).coeff n = 0 ∨
      (verschiebung (x.shift 1)).coeff n = 0 := by
    rintro (_ | n)
    · exact Or.inr (verschiebung_coeff_zero _)
    · exact Or.inl (teichmuller_coeff_pos p _ _ n.succ_pos)
  ext (_ | n)
  · rw [coeff_add_of_disjoint _ _ _ disjoint, teichmuller_coeff_zero, verschiebung_coeff_zero,
      add_zero]
  · rw [coeff_add_of_disjoint _ _ _ disjoint, teichmuller_coeff_pos p _ _ n.succ_pos,
      verschiebung_coeff_succ, shift_coeff, zero_add, add_comm]

variable [CharP R p]

/-- **The first Witt coordinate of a product**, in characteristic `p`:
`(x y)₁ = x₀^p y₁ + x₁ y₀^p`. -/
theorem mul_coeff_one (x y : 𝕎 R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p := by
  -- The product is `[x₀ y₀] + V z`.
  let a := teichmuller p (x.coeff 0)
  let b := teichmuller p (y.coeff 0)
  let x' := x.shift 1
  let y' := y.shift 1
  let z : 𝕎 R := y' * frobenius a + x' * frobenius b + x' * (y' * (p : 𝕎 R))
  have e1 : verschiebung (y' * frobenius a) = a * verschiebung y' := by
    rw [verschiebung_mul_frobenius, mul_comm]
  have e2 : verschiebung (x' * frobenius b) = verschiebung x' * b :=
    verschiebung_mul_frobenius _ _
  have e3 : verschiebung (x' * (y' * (p : 𝕎 R))) = verschiebung x' * verschiebung y' := by
    rw [← frobenius_verschiebung, verschiebung_mul_frobenius]
  have product : x * y = teichmuller p (x.coeff 0 * y.coeff 0) + verschiebung z := by
    have hz : verschiebung z =
        a * verschiebung y' + verschiebung x' * b + verschiebung x' * verschiebung y' := by
      simp only [z, map_add, e1, e2, e3]
    rw [hz, map_mul]
    conv_lhs => rw [eq_teichmuller_add_verschiebung x, eq_teichmuller_add_verschiebung y]
    ring
  have disjoint : ∀ n, (teichmuller p (x.coeff 0 * y.coeff 0)).coeff n = 0 ∨
      (verschiebung z).coeff n = 0 := by
    rintro (_ | n)
    · exact Or.inr (verschiebung_coeff_zero _)
    · exact Or.inl (teichmuller_coeff_pos p _ _ n.succ_pos)
  have zero : (x' * (y' * (p : 𝕎 R))).coeff 0 = 0 := by
    rw [← mul_assoc, mul_charP_coeff_zero]
  rw [product, coeff_add_of_disjoint _ _ _ disjoint, teichmuller_coeff_pos p _ 1 one_pos,
    zero_add, show (1 : ℕ) = Nat.succ 0 from rfl, verschiebung_coeff_succ]
  simp only [z, a, b, x', y', add_coeff_zero, mul_coeff_zero, coeff_frobenius_charP, zero,
    add_zero, teichmuller_coeff_zero, shift_coeff]
  ring

/-- `(x^k)₁ = k x₀^(p (k - 1)) x₁`. -/
theorem pow_coeff_one (x : 𝕎 R) (k : ℕ) :
    (x ^ k).coeff 1 = k * x.coeff 0 ^ (p * (k - 1)) * x.coeff 1 := by
  have zero (k : ℕ) : (x ^ k).coeff 0 = x.coeff 0 ^ k := by
    induction k with
    | zero => simp [one_coeff_zero]
    | succ k ih => rw [pow_succ, mul_coeff_zero, ih, pow_succ]
  induction k with
  | zero => simp [one_coeff_eq_of_pos]
  | succ k ih =>
    rw [pow_succ, mul_coeff_one, ih, zero]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

/-- **The pole law at Witt length 2.** For `k ≥ 1`,
`(u^k w)₁ = u₀^(p (k - 1)) (k u₁ w₀^p + u₀^p w₁)`. -/
theorem pole_law (u w : 𝕎 R) {k : ℕ} (hk : 0 < k) :
    (u ^ k * w).coeff 1 =
      u.coeff 0 ^ (p * (k - 1)) * (k * u.coeff 1 * w.coeff 0 ^ p + u.coeff 0 ^ p * w.coeff 1) := by
  have zero : (u ^ k).coeff 0 = u.coeff 0 ^ k := by
    clear hk
    induction k with
    | zero => simp [one_coeff_zero]
    | succ k ih => rw [pow_succ, mul_coeff_zero, ih, pow_succ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [mul_coeff_one, pow_coeff_one, zero]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- The vanishing order of `(u^k w)₁` along `u₀ = 0` is at least `p (k - 1)`. -/
theorem pow_dvd_coeff_one (u w : 𝕎 R) {k : ℕ} (hk : 0 < k) :
    u.coeff 0 ^ (p * (k - 1)) ∣ (u ^ k * w).coeff 1 :=
  ⟨_, pole_law u w hk⟩

/-- The cofactor of `u₀^(p (k - 1))` is `k u₁ w₀^p` modulo `u₀`: the residue is the multiplicity. -/
theorem exists_cofactor (u w : 𝕎 R) {k : ℕ} (hk : 0 < k) :
    ∃ r, (u ^ k * w).coeff 1 =
      u.coeff 0 ^ (p * (k - 1)) * (k * u.coeff 1 * w.coeff 0 ^ p + u.coeff 0 * r) := by
  refine ⟨u.coeff 0 ^ (p - 1) * w.coeff 1, ?_⟩
  rw [pole_law u w hk, ← mul_assoc (u.coeff 0), ← pow_succ',
    Nat.sub_add_cancel hp.out.one_lt.le]

/-- **The wild case.** If `p ∣ k`, the residue vanishes and `(u^k w)₁ = u₀^(p k) w₁`. -/
theorem pole_law_of_dvd (u w : 𝕎 R) {k : ℕ} (hk : 0 < k) (dvd : p ∣ k) :
    (u ^ k * w).coeff 1 = u.coeff 0 ^ (p * k) * w.coeff 1 := by
  have cast : (k : R) = 0 := (CharP.cast_eq_zero_iff R p k).2 dvd
  rw [pole_law u w hk, cast]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

/-! ### The logarithmic derivative over a field -/

section Field

variable {K : Type*} [Field K] [CharP K p]

/-- The Witt logarithmic derivative at length 2: `θ x = x₁ / x₀^p`. -/
noncomputable def wittDlog (x : 𝕎 K) : K := x.coeff 1 / x.coeff 0 ^ p

/-- `θ (x y) = θ x + θ y` for units mod `V`. -/
theorem wittDlog_mul {x y : 𝕎 K} (hx : x.coeff 0 ≠ 0) (hy : y.coeff 0 ≠ 0) :
    wittDlog (x * y) = wittDlog x + wittDlog y := by
  rw [wittDlog, wittDlog, wittDlog, mul_coeff_one, mul_coeff_zero]
  field_simp
  ring

/-- `θ (x^k) = k θ x`. -/
theorem wittDlog_pow {x : 𝕎 K} (hx : x.coeff 0 ≠ 0) (k : ℕ) :
    wittDlog (x ^ k) = k * wittDlog x := by
  have zero (k : ℕ) : (x ^ k).coeff 0 = x.coeff 0 ^ k := by
    induction k with
    | zero => simp [one_coeff_zero]
    | succ k ih => rw [pow_succ, mul_coeff_zero, ih, pow_succ]
  induction k with
  | zero => simp [wittDlog, one_coeff_eq_of_pos]
  | succ k ih =>
    rw [pow_succ, wittDlog_mul (by rw [zero]; exact pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

/-- **Simple pole with residue the multiplicity:** `θ (u^k w) = k θ u + θ w`. -/
theorem wittDlog_chart {u w : 𝕎 K} (hu : u.coeff 0 ≠ 0) (hw : w.coeff 0 ≠ 0) (k : ℕ) :
    wittDlog (u ^ k * w) = k * wittDlog u + wittDlog w := by
  have zero (k : ℕ) : (u ^ k).coeff 0 = u.coeff 0 ^ k := by
    induction k with
    | zero => simp [one_coeff_zero]
    | succ k ih => rw [pow_succ, mul_coeff_zero, ih, pow_succ]
  rw [wittDlog_mul (by rw [zero]; exact pow_ne_zero _ hu) hw, wittDlog_pow hu]

omit hp in
/-- The residue `k` is zero in `K` exactly when `p ∣ k`: for `p ∤ k` the pole is tame. -/
theorem residue_ne_zero_iff (k : ℕ) : (k : K) ≠ 0 ↔ ¬ p ∣ k :=
  not_congr (CharP.cast_eq_zero_iff K p k)

end Field

end AbsoluteShtuka.WittPoleLaw
