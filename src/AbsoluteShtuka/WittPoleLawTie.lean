import AbsoluteShtuka.WittPoleLaw
import AbsoluteShtuka.WittDerivative

/-!
# One pole law for the shift derivation and for the first Witt coordinate

`WittPoleLaw.pole_law` (the radical clause of the Definition) is a law for the first Witt coordinate
`x ↦ x₁`. `WittDerivative.ShiftDerivation` (the derivative clause) is a derivation on
`A[y]`. This file ties them: both are *σ-derivations*, `δ (a b) = σ a · δ b + σ b · δ a` for a
multiplicative `σ`, and the pole law is a theorem about σ-derivations.

* `pole_law_of_twisted`: for every σ-derivation, `δ (u^k w) = σ(u)^(k-1) (k δu σw + σu δw)`, `k ≥ 1`.
  The multiplicity enters as the residue `k` of the cofactor; if `k = 0` in the target (in
  characteristic `p`, if `p ∣ k`) the residue vanishes (`pole_law_of_twisted_of_cast`).
* `ShiftDerivation.pole_law`, `ShiftDerivation.pole_law_of_dvd`: the instance `σ = id`, `δ = T`, for
  every shift derivation, in particular for the release's Witt translation derivative
  (`ShiftDerivation.ofWitt`).
* `wittTwist`, `witt_pole_law`: the instance `σ x = x₀^p`, `δ x = x₁` on Witt vectors over a ring of
  characteristic `p` (from `WittPoleLaw.mul_coeff_one`); it re-derives `WittPoleLaw.pole_law`.

So the two clauses read the radical the same way: a chart `u^k w` contributes the residue `k`, which
vanishes exactly in the wild case. What the tie does not say: the twists differ (`σ = id` for the
translation derivative, Frobenius on the head for `x₁`), so neither law is the other; and
`WittTranslationBase` as stated has no Leibniz field, so it carries the pole law only through its
instance `ofWitt`, whose operators are derivations.
-/

namespace AbsoluteShtuka.WittPoleLawTie

open Polynomial

section Twisted

variable {R S : Type*} [CommMonoid R] [CommRing S] (σ : R →* S) (δ : R → S)

/-- **The pole law for a σ-derivation.** If `δ (a b) = σ a δ b + σ b δ a`, then for `k ≥ 1`
`δ (u^k w) = σ(u)^(k-1) (k δu σw + σu δw)`. -/
theorem pole_law_of_twisted (h : ∀ a b, δ (a * b) = σ a * δ b + σ b * δ a) (u w : R) {k : ℕ}
    (hk : 0 < k) : δ (u ^ k * w) = σ u ^ (k - 1) * (k * δ u * σ w + σ u * δ w) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  induction n with
  | zero => rw [pow_one, h]; simp; ring
  | succ n ih =>
    rw [pow_succ', mul_assoc, h, ih (Nat.succ_pos n), map_mul, map_pow]
    push_cast
    ring

/-- **The wild case.** If `k = 0` in `S`, the residue vanishes: `δ (u^k w) = σ(u)^k δw`. -/
theorem pole_law_of_twisted_of_cast (h : ∀ a b, δ (a * b) = σ a * δ b + σ b * δ a) (u w : R)
    {k : ℕ} (hk : 0 < k) (cast : (k : S) = 0) : δ (u ^ k * w) = σ u ^ k * δ w := by
  rw [pole_law_of_twisted σ δ h u w hk, cast]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

end Twisted

/-! ### Instance 1: the shift derivation (`σ = id`) -/

section Shift

variable {p : ℕ} {A : Type*} [CommRing A]

/-- **The pole law of a shift derivation.** `T (u^k w) = u^(k-1) (k T(u) w + u T(w))`. -/
theorem _root_.AbsoluteShtuka.WittDerivative.ShiftDerivation.pole_law
    (D : WittDerivative.ShiftDerivation p A) (u w : A[X]) {k : ℕ} (hk : 0 < k) :
    D.T (u ^ k * w) = u ^ (k - 1) * (k * D.T u * w + u * D.T w) :=
  pole_law_of_twisted (MonoidHom.id A[X]) D.T
    (fun a b => by rw [D.leibniz]; simp) u w hk

/-- The wild case for a shift derivation: if `p ∣ k` in characteristic `p`,
`T (u^k w) = u^k T(w)`, so `T` does not see the multiplicity. -/
theorem _root_.AbsoluteShtuka.WittDerivative.ShiftDerivation.pole_law_of_dvd [CharP A p]
    (D : WittDerivative.ShiftDerivation p A) (u w : A[X]) {k : ℕ} (hk : 0 < k) (dvd : p ∣ k) :
    D.T (u ^ k * w) = u ^ k * D.T w :=
  pole_law_of_twisted_of_cast (MonoidHom.id A[X]) D.T
    (fun a b => by rw [D.leibniz]; simp) u w hk
    (by rw [← map_natCast (C : A →+* A[X]), (CharP.cast_eq_zero_iff A p k).2 dvd, map_zero])

end Shift

/-! ### Instance 2: the first Witt coordinate (`σ x = x₀^p`) -/

section Witt

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

local notation "𝕎" => WittVector p

/-- The twist of the first Witt coordinate: `x ↦ x₀^p`, multiplicative. -/
noncomputable def wittTwist : 𝕎 R →* R where
  toFun x := x.coeff 0 ^ p
  map_one' := by simp [WittVector.one_coeff_zero]
  map_mul' x y := by rw [WittVector.mul_coeff_zero, mul_pow]

/-- `x ↦ x₁` is a `wittTwist`-derivation: this is `WittPoleLaw.mul_coeff_one`. -/
theorem coeff_one_twisted (x y : 𝕎 R) :
    (x * y).coeff 1 = wittTwist x * y.coeff 1 + wittTwist y * x.coeff 1 := by
  rw [WittPoleLaw.mul_coeff_one]
  simp only [wittTwist, MonoidHom.coe_mk, OneHom.coe_mk]
  ring

/-- The Witt pole law, re-derived from the σ-derivation law; it is `WittPoleLaw.pole_law`. -/
theorem witt_pole_law (u w : 𝕎 R) {k : ℕ} (hk : 0 < k) :
    (u ^ k * w).coeff 1 =
      u.coeff 0 ^ (p * (k - 1)) * (k * u.coeff 1 * w.coeff 0 ^ p + u.coeff 0 ^ p * w.coeff 1) := by
  rw [pole_law_of_twisted wittTwist (fun x : 𝕎 R => x.coeff 1) coeff_one_twisted u w hk]
  simp only [wittTwist, MonoidHom.coe_mk, OneHom.coe_mk, ← pow_mul]

end Witt

end AbsoluteShtuka.WittPoleLawTie
