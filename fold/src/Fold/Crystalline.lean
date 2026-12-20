import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Teichmuller

/-!
# Legs of the square's local model and their crystalline specialization

The Ш paper's local ring at `p` is `A = W(O_{C_p^♭})` (A_inf), and the branch factor at shift `j` is
`P_j = p − Θ_{ℓ p^{-j}} = p − [ϖ^{1/p^j}]`, the Frobenius translate `φ^{-j}(ξ)` of the untilt divisor
`ξ = p − [ϖ]` (`ϖ = p^♭`; Ш paper Def. 15.12, §16.3.1). Its lattices are `T / ∏ β^m`: modifications
of a trivial bundle along these legs, to order `m` (Def. 15.13). That is the Fargues–Fontaine picture.

Alpöge's geometry, by contrast, works with Witt digits over `F̄_P` (`res P`, digit models at Witt
depth `m`, `W_m(F̄_P)`). This file proves, over any ring of Witt vectors, the two facts that connect
the pictures:

* `frobenius_leg`: Witt Frobenius moves the leg at `y` to the leg at `y^p`
  (so the legs `p − [y]` with `y^{p^j} = ϖ` are the Frobenius orbit of `ξ`);
* `map_leg_of_root`: along any map `f : R → k` to a reduced ring that kills `ϖ` (the
  *crystalline point* `O_{C^♭} → k̄`), **every** leg of the orbit specializes to `p`;
* `map_span_leg_pow`: so the order-`m` modification `(ξ_j^m)` specializes to `(p^m)`, i.e. the
  square's thickness-`m` leg lattice becomes the Witt-length-`m` digit lattice `W(k)/p^m = W_m(k)`
  that AGG's proof uses.

Reading: AGG's local data are the square's local data at the crystalline point, where the Frobenius
orbit of legs collapses to the single divisor `(p)` and Frobenius acts on digits.
-/

namespace Fold

open WittVector

variable (p : ℕ) [hp : Fact p.Prime] {R k : Type*} [CommRing R] [CommRing k]

/-- The leg at `y`: `p − [y]` in `W(R)`. For `y = ϖ^{1/p^j}` this is the square's `P_j = φ^{-j}(ξ)`. -/
noncomputable def leg (y : R) : WittVector p R := (p : WittVector p R) - teichmuller p y

/-- **Frobenius moves legs along the orbit**: `φ(p − [y]) = p − [y^p]` in characteristic `p`. -/
theorem frobenius_leg [CharP R p] (y : R) : frobenius (leg p y) = leg p (y ^ p) := by
  rw [leg, leg, frobenius_eq_map_frobenius, map_sub, map_natCast, map_teichmuller]
  rfl

/-- Iterating: `φ^j(p − [y]) = p − [y^{p^j}]`. So the leg at a `p^j`-th root of `ϖ` is carried to
`ξ = p − [ϖ]` by `φ^j`. -/
theorem frobenius_iterate_leg [CharP R p] (y : R) (j : ℕ) :
    (WittVector.frobenius (p := p) (R := R))^[j] (leg p y) = leg p (y ^ p ^ j) := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, frobenius_leg, ih, ← pow_mul, ← pow_succ']

/-- **Crystalline specialization of a leg**: if `f` kills `y`, the leg `p − [y]` maps to `p`. -/
theorem map_leg (f : R →+* k) (y : R) (h : f y = 0) : WittVector.map f (leg p y) = (p : WittVector p k) := by
  rw [leg, map_sub, map_natCast, map_teichmuller, h, teichmuller_zero, sub_zero]

/-- **All legs of the orbit coalesce**: if `f` kills `ϖ` and `k` is reduced, then `f` kills every
`p^j`-th root `y` of `ϖ`, so the leg at `y` also maps to `p`. -/
theorem map_leg_of_root [IsReduced k] (f : R →+* k) {ϖ y : R} (j : ℕ) (hy : y ^ p ^ j = ϖ)
    (h : f ϖ = 0) : WittVector.map f (leg p y) = (p : WittVector p k) := by
  apply map_leg
  have : f y ^ p ^ j = 0 := by rw [← map_pow, hy, h]
  exact IsReduced.eq_zero _ ⟨_, this⟩

/-- **Thickness `m` at a leg becomes Witt length `m`**: the ideal of the order-`m` modification at
the leg maps onto `(p^m)`, whose quotient is `W_m(k)` (`W(k)/p^m`). -/
theorem map_span_leg_pow [IsReduced k] (f : R →+* k) {ϖ y : R} (j m : ℕ) (hy : y ^ p ^ j = ϖ)
    (h : f ϖ = 0) :
    Ideal.map (WittVector.map f) (Ideal.span {leg p y ^ m}) = Ideal.span {(p : WittVector p k) ^ m} := by
  rw [Ideal.map_span, Set.image_singleton, map_pow, map_leg_of_root p f j hy h]

end Fold
