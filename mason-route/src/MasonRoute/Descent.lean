/-
What the route proves in equal characteristic `p`.

In `𝔽_q(t)` the digit ring at a place is `k_P[[π]]`: Teichmüller is additive, there are no carries,
and the translation derivation has `p`-th power `0` (over `ℤ` it is the next digit's derivation).
So the elimination step only reaches `ker(d/dt) = k[t^p]`, and Frobenius pullbacks escape.

* `pullback_escapes`  : `X^p + 1 = (X+1)^p` over `ZMod p` passes Liouville and the pole law,
                        its auxiliary form is `0`, and the Mason bound fails.
* `pth_root_of_derivative_eq_zero` : over a perfect field, `f' = 0` makes `f` a `p`-th power.
* `mason_inseparable` : the exact output of the route in characteristic `p` over a perfect field:
                        `deg a + p^e ≤ p^e · deg rad(abc)` for some `e` (the inseparable exponent),
                        for every non-constant coprime triple.
-/
import MasonRoute.Route

open Polynomial UniqueFactorizationMonoid EuclideanDomain

namespace MasonRoute

section Escape

variable (p : ℕ) [hp : Fact p.Prime]

/-- **The pullback triple escapes.** Over `ZMod p`, `X^p + 1 - (X+1)^p = 0`, the legs are
coprime, the shared form vanishes, every leg lies in the kernel of `d/dt`, and the Mason bound
fails on the `a`-leg: `deg rad(abc) ≤ 2 < p + 1`. -/
theorem pullback_escapes :
    let a : (ZMod p)[X] := X ^ p
    let b : (ZMod p)[X] := 1
    let c : (ZMod p)[X] := -(X + 1) ^ p
    a + b + c = 0 ∧ IsCoprime a b ∧ wronskian a b = 0 ∧
      derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0 ∧
      (radical (a * b * c)).natDegree ≤ 2 ∧ a.natDegree = p := by
  intro a b c
  have hfrob : ((X : (ZMod p)[X]) + 1) ^ p = X ^ p + 1 := by
    rw [add_pow_char, one_pow]
  have hda : derivative a = 0 := by
    simp only [a, derivative_X_pow, CharP.cast_eq_zero, C_0, zero_mul]
  have hdc : derivative c = 0 := by
    simp only [c, derivative_neg, hfrob, derivative_add, derivative_X_pow, CharP.cast_eq_zero,
      C_0, zero_mul, derivative_one, add_zero, neg_zero]
  refine ⟨?_, isCoprime_one_right, ?_, hda, derivative_one, hdc, ?_, natDegree_X_pow p⟩
  · simp only [a, b, c, hfrob]; ring
  · simp only [wronskian, hda, b, derivative_one]; ring
  · -- rad(abc) divides X·(X+1), which has degree 2
    have hX1 : ((X : (ZMod p)[X]) + 1) ≠ 0 := X_add_C_ne_zero 1
    have habc : a * b * c = -(X * (X + 1)) ^ p := by
      simp only [a, b, c]; rw [mul_pow]; ring
    have hrad : radical (a * b * c) = radical (X * (X + 1) : (ZMod p)[X]) := by
      rw [habc, radical_eq_of_associated (Associated.neg_left (Associated.refl _)),
        radical_pow _ hp.out.ne_zero]
    have hne : (X * (X + 1) : (ZMod p)[X]) ≠ 0 := mul_ne_zero X_ne_zero hX1
    have hdeg : (X * (X + 1) : (ZMod p)[X]).natDegree = 2 := by
      have h1 : ((X : (ZMod p)[X]) + 1).natDegree = 1 := by
        simp
      rw [natDegree_mul X_ne_zero hX1, natDegree_X, h1]
    rw [hrad, ← hdeg]
    exact natDegree_le_of_dvd radical_dvd_self hne


/-- **The `p`-map of the equal-characteristic derivation is zero.** Over any ring of
characteristic `p`, `(d/dt)^p = 0` on `R[X]`. This is the function-field side of track 48: the
Witt translation derivation satisfies `(D_x)^p = ∂_y` (the next digit), the jet derivation
`(d/dt)^p = 0`, so `d/dt` cannot see `t ↦ t^p` and the elimination stops at `k[t^p]`. -/
theorem derivative_pow_char_eq_zero {R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    (hp0 : p ≠ 0) (f : R[X]) : derivative^[p] f = 0 := by
  ext m
  rw [coeff_iterate_derivative, coeff_zero]
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_descFactorial (m + p) p
  have hpd : p ∣ (m + p).descFactorial p := by
    rw [hq]
    exact Dvd.dvd.mul_right (Nat.dvd_factorial (Nat.pos_of_ne_zero hp0) le_rfl) _
  obtain ⟨r, hr⟩ := hpd
  rw [hr, nsmul_eq_mul, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, zero_mul]

end Escape

section Perfect

set_option linter.unusedSectionVars false

variable {k : Type*} [Field k] [DecidableEq k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
  [PerfectRing k p]

/-- Over a perfect field of characteristic `p`, a polynomial killed by `d/dt` is a `p`-th power. -/
theorem pth_root_of_derivative_eq_zero {f : k[X]} (hf : derivative f = 0) :
    ∃ g : k[X], g ^ p = f := by
  refine ⟨map (frobeniusEquiv k p).symm.toRingHom (contract p f), ?_⟩
  rw [← map_frobenius_expand, map_expand, map_map]
  have : (frobenius k p).comp (frobeniusEquiv k p).symm.toRingHom = RingHom.id k := by
    ext x; exact frobenius_apply_frobeniusEquiv_symm k p x
  rw [this, map_id]
  exact expand_contract p hf hp.out.ne_zero

/-- **Mason–Stothers up to the inseparable degree.** What the route proves in characteristic `p`
over a perfect field: after `e` Frobenius descents the elimination closes, so
`deg a + p^e ≤ p^e · deg rad(abc)` on every leg, for every non-constant coprime triple. -/
theorem mason_inseparable :
    ∀ (n : ℕ) {a b c : k[X]}, a.natDegree + b.natDegree + c.natDegree = n →
      a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b + c = 0 →
      ¬ (a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0) →
      ∃ e : ℕ, a.natDegree + p ^ e ≤ p ^ e * (radical (a * b * c)).natDegree ∧
        b.natDegree + p ^ e ≤ p ^ e * (radical (a * b * c)).natDegree ∧
        c.natDegree + p ^ e ≤ p ^ e * (radical (a * b * c)).natDegree := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c hn ha hb hc hab h hnc
  rcases route_mason ha hb hc hab h with hms | ⟨da, db, dc⟩
  · exact ⟨0, by simpa using hms⟩
  obtain ⟨A, rfl⟩ := pth_root_of_derivative_eq_zero p da
  obtain ⟨B, rfl⟩ := pth_root_of_derivative_eq_zero p db
  obtain ⟨C, rfl⟩ := pth_root_of_derivative_eq_zero p dc
  have p0 : 0 < p := hp.out.pos
  have hA : A ≠ 0 := fun h0 => ha (by rw [h0, zero_pow p0.ne'])
  have hB : B ≠ 0 := fun h0 => hb (by rw [h0, zero_pow p0.ne'])
  have hC : C ≠ 0 := fun h0 => hc (by rw [h0, zero_pow p0.ne'])
  have hAB : IsCoprime A B := (IsCoprime.pow_iff p0 p0).mp hab
  have hsum : A + B + C = 0 := by
    have : (A + B + C) ^ p = 0 := by rw [add_pow_char, add_pow_char, h]
    exact pow_eq_zero_iff p0.ne' |>.mp this
  rw [natDegree_pow, natDegree_pow, natDegree_pow] at hn hnc ⊢
  have hnc' : ¬ (A.natDegree = 0 ∧ B.natDegree = 0 ∧ C.natDegree = 0) := by
    rintro ⟨h1, h2, h3⟩; exact hnc ⟨by simp [h1], by simp [h2], by simp [h3]⟩
  have hpos : 0 < A.natDegree + B.natDegree + C.natDegree := by omega
  have hlt : A.natDegree + B.natDegree + C.natDegree < n := by
    rw [← hn]
    have h2 : 2 ≤ p := hp.out.two_le
    nlinarith
  obtain ⟨e, h1, h2, h3⟩ := ih _ hlt rfl hA hB hC hAB hsum hnc'
  have hrad : radical (A ^ p * B ^ p * C ^ p) = radical (A * B * C) := by
    rw [← mul_pow, ← mul_pow, radical_pow _ p0.ne']
  refine ⟨e + 1, ?_, ?_, ?_⟩ <;> rw [hrad, pow_succ] <;> nlinarith

end Perfect

end MasonRoute
