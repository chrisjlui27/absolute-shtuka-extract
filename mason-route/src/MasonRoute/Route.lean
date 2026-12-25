/-
Mason–Stothers along the working Definition's proof route, over a polynomial ring `k[X]`.

Each step of the route is stated as its own theorem and named by the Definition clause it
instantiates in the function field `k(t)`:

* clause 6, meter   : `meter_exact`        (the grouping is exact: deg divRadical + deg rad = deg)
* clause 5+7        : `three_legs`         (a + b + c = 0 makes the three legs share one form)
* clause 6, pole law: `pole_law`           (the non-reduced part of every leg divides that form)
* clause 1          : `liouville`          (product formula: a divisible, small polynomial is 0)
* the route         : `aux_form_vanishes`  (if the bound fails on a leg, the auxiliary form is 0)
* elimination       : `elimination`        (the kernel of the derivation; the only step that
                                            needs more than degree counting)

`route_mason` assembles them into exactly the statement of Mathlib's `Polynomial.abc`.
`route_mason_char_zero` drops the derivative alternative in characteristic 0.
-/
import Mathlib

open Polynomial UniqueFactorizationMonoid EuclideanDomain

namespace MasonRoute

set_option linter.unusedSectionVars false

variable {k : Type*} [Field k] [DecidableEq k]

/-- **Clause 6, meter.** In `k[X]` the every-place pole count is exact: the non-reduced part
`divRadical x` (the sum over places of `(e - 1)·deg P`) and the radical add up to the degree. -/
theorem meter_exact {x : k[X]} (hx : x ≠ 0) :
    (divRadical x).natDegree + (radical x).natDegree = x.natDegree := by
  rw [← natDegree_mul (divRadical_ne_zero hx) radical_ne_zero, divRadical_mul_radical]

/-- **Clause 5+7, three legs.** The relation `a + b + c = 0` makes the three legs carry one
and the same logarithmic form (the Euler form `x dy - y dx` pulled back). -/
theorem three_legs {a b c : k[X]} (h : a + b + c = 0) :
    wronskian a b = wronskian b c ∧ wronskian a b = wronskian c a := by
  refine ⟨wronskian_eq_of_sum_zero h, ?_⟩
  have h' : b + c + a = 0 := by rwa [add_rotate] at h
  rw [wronskian_eq_of_sum_zero h, wronskian_eq_of_sum_zero h']

/-- Coprimality propagates around the triangle. -/
theorem coprime_legs {a b c : k[X]} (hab : IsCoprime a b) (h : a + b + c = 0) :
    IsCoprime b c ∧ IsCoprime c a := by
  have hbc : IsCoprime b c := by
    rw [add_eq_zero_iff_neg_eq] at h
    rw [← h, IsCoprime.neg_right_iff]
    convert IsCoprime.add_mul_left_right hab.symm 1
    rw [mul_one]
  refine ⟨hbc, ?_⟩
  have h' : b + c + a = 0 := by rwa [add_rotate] at h
  rw [add_eq_zero_iff_neg_eq] at h'
  rw [← h', IsCoprime.neg_right_iff]
  convert IsCoprime.add_mul_left_right hbc.symm 1
  rw [mul_one]

/-- **Clause 6, pole law.** At every place above `0, 1, ∞` the shared form vanishes to order
`e - 1`, so the whole non-reduced part of `abc` divides it. Uses clause 5+7 for the third leg. -/
theorem pole_law {a b c : k[X]} (hab : IsCoprime a b) (h : a + b + c = 0) :
    divRadical (a * b * c) ∣ wronskian a b := by
  obtain ⟨hbc, hca⟩ := coprime_legs hab h
  have wbc : wronskian a b = wronskian b c := (three_legs h).1
  have adr := divRadical_dvd_wronskian_left a b
  have bdr := divRadical_dvd_wronskian_right a b
  have cdr := divRadical_dvd_wronskian_right b c
  rw [← wbc] at cdr
  rw [divRadical_mul (hca.symm.mul_left hbc), divRadical_mul hab]
  exact (hca.divRadical.symm.mul_left hbc.divRadical).mul_dvd
    (hab.divRadical.mul_dvd adr bdr) cdr

/-- **Clause 1, Liouville.** The product formula on `ℙ¹`: a polynomial divisible by `q` and of
smaller degree than `q` is zero. In `k[X]` this holds at every place at once, so no place
has to be selected. -/
theorem liouville {q F : k[X]} (hdvd : q ∣ F) (hlt : F.natDegree < q.natDegree) : F = 0 := by
  by_contra hF
  exact absurd (natDegree_le_of_dvd hdvd hF) (not_le.mpr hlt)

/-- **Size budget.** The auxiliary form is small: one derivative lowers the degree by one. -/
theorem budget {a b : k[X]} (hW : wronskian a b ≠ 0) :
    (wronskian a b).natDegree < a.natDegree + b.natDegree :=
  natDegree_wronskian_lt_add hW

/-- **The route.** If the Mason bound fails on the `c`-leg, i.e. `deg rad(abc) ≤ deg c`, then the
auxiliary form lies under the Liouville line and therefore vanishes. -/
theorem aux_form_vanishes {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (h : a + b + c = 0)
    (hfail : (radical (a * b * c)).natDegree ≤ c.natDegree) : wronskian a b = 0 := by
  by_contra hW
  have hx : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have h1 := natDegree_le_of_dvd (pole_law hab h) hW
  have h2 := budget hW
  have h3 := meter_exact hx
  rw [natDegree_mul (mul_ne_zero ha hb) hc, natDegree_mul ha hb] at h3
  omega

/-- **Elimination.** The kernel of the derivation: a vanishing shared form forces both legs into
the kernel of `d/dt`. Over `ℤ` this step is the Witt-translation elimination (`(D_x)^p = ∂_y`);
in equal characteristic it only reaches `k[t^p]`. -/
theorem elimination {a b : k[X]} (hab : IsCoprime a b) (hW : wronskian a b = 0) :
    derivative a = 0 ∧ derivative b = 0 :=
  hab.wronskian_eq_zero_iff.mp hW

/-- One leg of the bound, by the route. -/
theorem route_leg {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (h : a + b + c = 0) :
    c.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∨
      derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0 := by
  by_cases hfail : (radical (a * b * c)).natDegree ≤ c.natDegree
  · right
    have hW := aux_form_vanishes ha hb hc hab h hfail
    obtain ⟨hbc, _⟩ := coprime_legs hab h
    obtain ⟨da, db⟩ := elimination hab hW
    have hW' : wronskian b c = 0 := by rw [← (three_legs h).1]; exact hW
    exact ⟨da, db, (elimination hbc hW').2⟩
  · left; omega

/-- **Mason–Stothers by the Definition's route**: the statement of Mathlib's `Polynomial.abc`. -/
theorem route_mason {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (h : a + b + c = 0) :
    (natDegree a + 1 ≤ (radical (a * b * c)).natDegree ∧
      natDegree b + 1 ≤ (radical (a * b * c)).natDegree ∧
      natDegree c + 1 ≤ (radical (a * b * c)).natDegree) ∨
      derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0 := by
  obtain ⟨hbc, hca⟩ := coprime_legs hab h
  have h1 : b + c + a = 0 := by rwa [add_rotate] at h
  have h2 : c + a + b = 0 := by rwa [add_rotate] at h1
  have rc := route_leg ha hb hc hab h
  have ra := route_leg hb hc ha hbc h1
  have rb := route_leg hc ha hb hca h2
  have e1 : b * c * a = a * b * c := by ring
  have e2 : c * a * b = a * b * c := by ring
  rw [e1] at ra
  rw [e2] at rb
  rcases rc with rc | rc
  · rcases ra with ra | ra
    · rcases rb with rb | rb
      · exact Or.inl ⟨ra, rb, rc⟩
      · exact Or.inr ⟨rb.2.1, rb.2.2, rb.1⟩
    · exact Or.inr ⟨ra.2.2, ra.1, ra.2.1⟩
  · exact Or.inr rc

/-- **Characteristic 0.** The kernel of `d/dt` is the constants, so the elimination always
closes: Mason–Stothers holds for every non-constant coprime triple. -/
theorem route_mason_char_zero [CharZero k] {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : IsCoprime a b) (h : a + b + c = 0)
    (hnc : ¬ (a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0)) :
    natDegree a + 1 ≤ (radical (a * b * c)).natDegree ∧
      natDegree b + 1 ≤ (radical (a * b * c)).natDegree ∧
      natDegree c + 1 ≤ (radical (a * b * c)).natDegree := by
  rcases route_mason ha hb hc hab h with h' | ⟨da, db, dc⟩
  · exact h'
  · exact absurd ⟨derivative_eq_zero.mp da, derivative_eq_zero.mp db,
      derivative_eq_zero.mp dc⟩ hnc

end MasonRoute
