import Mathlib

/-!
# DeltaWronskian (round 3, slug `delta-wronskian`)
Buium p-derivation δ_p x = (x − x^p)/p on ℤ, its truncation property, the carry defect,
the per-prime Wronskian and its valuation (lifting the exponent), and log rad as a
δ_p-truncation.
-/

namespace AdelesModPrimes.DeltaWronskian

open Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-- Fermat: p ∣ x − x^p. -/
theorem fermat_dvd (x : ℤ) : (p : ℤ) ∣ x - x ^ p := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

variable (p) in
/-- Buium's p-derivation on ℤ. -/
def delta (x : ℤ) : ℤ := (x - x ^ p) / p

theorem p_mul_delta (x : ℤ) : (p : ℤ) * delta p x = x - x ^ p :=
  Int.mul_ediv_cancel' (fermat_dvd x)

theorem p_ne_zero_int : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

theorem prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out

theorem emult_self : emultiplicity (p : ℤ) (p : ℤ) = 1 := by
  rw [Int.natCast_emultiplicity]; exact hp.out.emultiplicity_self

theorem emult_p_mul (z : ℤ) :
    emultiplicity (p : ℤ) ((p : ℤ) * z) = 1 + emultiplicity (p : ℤ) z := by
  rw [emultiplicity_mul prime_int, emult_self]

omit hp in
theorem emult_eq_zero_of_not_dvd {z : ℤ} (h : ¬ (p : ℤ) ∣ z) : emultiplicity (p : ℤ) z = 0 :=
  emultiplicity_eq_zero.mpr h

/-- **Truncation at p.** If p ∣ x then v_p(δ_p x) = v_p(x) − 1 (in ℕ∞; x = 0 allowed, both ⊤). -/
theorem emult_delta_of_dvd {x : ℤ} (hx : (p : ℤ) ∣ x) :
    emultiplicity (p : ℤ) (delta p x) + 1 = emultiplicity (p : ℤ) x := by
  have h2 : 2 ≤ p := hp.out.two_le
  have hfac : x - x ^ p = x * (1 - x ^ (p - 1)) := by
    have : x ^ p = x * x ^ (p - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; ring
  have hunit : ¬ (p : ℤ) ∣ 1 - x ^ (p - 1) := by
    intro h
    have h1 : (p : ℤ) ∣ x ^ (p - 1) := dvd_pow hx (by omega)
    have : (p : ℤ) ∣ 1 := by simpa using dvd_add h h1
    exact prime_int.not_dvd_one this
  have key := congrArg (emultiplicity (p : ℤ)) (p_mul_delta (p := p) x)
  rw [emult_p_mul, hfac, emultiplicity_mul prime_int, emult_eq_zero_of_not_dvd hunit,
    add_zero, add_comm] at key
  exact key

variable (p) in
/-- Fermat quotient q_p(x) = (x^{p−1} − 1)/p. -/
def fermatQuot (x : ℤ) : ℤ := (x ^ (p - 1) - 1) / p

/-- **Off p.** For p ∤ x, δ_p x = −x · q_p(x) exactly (q_p the Fermat quotient). -/
theorem delta_eq_neg_mul_fermatQuot {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) :
    delta p x = -x * fermatQuot p x := by
  have h2 : 2 ≤ p := hp.out.two_le
  have hdvd : (p : ℤ) ∣ x ^ (p - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have : (x : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [ZMod.pow_card_sub_one_eq_one this, sub_self]
  have hq : (p : ℤ) * fermatQuot p x = x ^ (p - 1) - 1 := Int.mul_ediv_cancel' hdvd
  apply mul_left_cancel₀ (p_ne_zero_int (p := p))
  rw [p_mul_delta]
  have : x ^ p = x * x ^ (p - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this]
  linear_combination x * hq

/-- For p ∤ x: p ∣ δ_p x ↔ p ∣ q_p(x) ↔ x^{p−1} ≡ 1 mod p² (Wieferich condition). -/
theorem dvd_delta_iff {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) :
    (p : ℤ) ∣ delta p x ↔ (p : ℤ) ^ 2 ∣ x ^ (p - 1) - 1 := by
  have h2 : 2 ≤ p := hp.out.two_le
  have hdvd : (p : ℤ) ∣ x ^ (p - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have : (x : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [ZMod.pow_card_sub_one_eq_one this, sub_self]
  have hq : (p : ℤ) * fermatQuot p x = x ^ (p - 1) - 1 := Int.mul_ediv_cancel' hdvd
  rw [delta_eq_neg_mul_fermatQuot hx, ← hq, pow_two, mul_dvd_mul_iff_left p_ne_zero_int]
  constructor
  · intro h
    rw [neg_mul] at h
    rcases (prime_int.dvd_or_dvd ((dvd_neg).mp h)) with h | h
    · exact absurd h hx
    · exact h
  · intro h; exact Dvd.dvd.mul_left h _

variable (p) in
/-- The carry polynomial C_p(x,y) = ((x+y)^p − x^p − y^p)/p. -/
def carry (x y : ℤ) : ℤ := ((x + y) ^ p - x ^ p - y ^ p) / p

theorem carry_dvd (x y : ℤ) : (p : ℤ) ∣ (x + y) ^ p - x ^ p - y ^ p := by
  have h := dvd_sub (dvd_add (fermat_dvd (p := p) x) (fermat_dvd (p := p) y))
    (fermat_dvd (p := p) (x + y))
  have e : x - x ^ p + (y - y ^ p) - (x + y - (x + y) ^ p) = (x + y) ^ p - x ^ p - y ^ p := by
    ring
  rwa [e] at h

/-- **Non-additivity (carry defect).** δ_p(x+y) = δ_p x + δ_p y − C_p(x,y). -/
theorem delta_add (x y : ℤ) : delta p (x + y) = delta p x + delta p y - carry p x y := by
  apply mul_left_cancel₀ (p_ne_zero_int (p := p))
  have hc : (p : ℤ) * carry p x y = (x + y) ^ p - x ^ p - y ^ p := Int.mul_ediv_cancel' (carry_dvd x y)
  rw [mul_sub, mul_add, p_mul_delta, p_mul_delta, p_mul_delta, hc]
  ring

/-- **Twisted Leibniz rule.** δ_p(xy) = x^p δ_p y + y δ_p x (Frobenius-twisted). -/
theorem delta_mul (x y : ℤ) : delta p (x * y) = x ^ p * delta p y + y * delta p x := by
  apply mul_left_cancel₀ (p_ne_zero_int (p := p))
  have e : (p : ℤ) * (x ^ p * delta p y + y * delta p x)
      = x ^ p * ((p : ℤ) * delta p y) + y * ((p : ℤ) * delta p x) := by ring
  rw [e, p_mul_delta, p_mul_delta, p_mul_delta]
  ring


/-! ## Part 2: the per-prime Wronskian -/

variable (p) in
/-- Per-prime Wronskian W_p(a,y) = a δ_p y − y δ_p a. -/
def wr (a y : ℤ) : ℤ := a * delta p y - y * delta p a

theorem p_mul_wr (a y : ℤ) : (p : ℤ) * wr p a y = a * y * (a ^ (p - 1) - y ^ (p - 1)) := by
  have h2 : 2 ≤ p := hp.out.two_le
  have e : (p : ℤ) * wr p a y = a * ((p : ℤ) * delta p y) - y * ((p : ℤ) * delta p a) := by
    unfold wr; ring
  have ha : a ^ p = a * a ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
  have hy : y ^ p = y * y ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
  rw [e, p_mul_delta, p_mul_delta, ha, hy]; ring

/-- W_p(a, b) = a b (a^{p−1} − b^{p−1}) / p, the memo's closed form. -/
theorem wr_eq_div (a y : ℤ) : wr p a y = a * y * (a ^ (p - 1) - y ^ (p - 1)) / p := by
  rw [← p_mul_wr, Int.mul_ediv_cancel_left _ p_ne_zero_int]

omit hp in
theorem wr_antisymm (a y : ℤ) : wr p y a = - wr p a y := by unfold wr; ring

/-- **Leg change costs a carry.** Over k[t], W(a,c) = W(a,b) by additivity of d/dt. Over ℤ,
W_p(a, a+b) = W_p(a,b) − a·C_p(a,b): the Wronskians of the three legs differ by carries. -/
theorem wr_leg_change (a b : ℤ) : wr p a (a + b) = wr p a b - a * carry p a b := by
  unfold wr; rw [delta_add]; ring

/-- v_p(W_p(a,y)) = v_p(a − y) − 1 when p ∣ a − y, p ∤ a. Lifting the exponent for odd p;
for p = 2 the exponent p − 1 = 1 and it is immediate. -/
theorem emult_wr_of_dvd_sub {a y : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hd : (p : ℤ) ∣ a - y) :
    emultiplicity (p : ℤ) (wr p a y) + 1 = emultiplicity (p : ℤ) (a - y) := by
  have hy : ¬ (p : ℤ) ∣ y := by
    intro h; apply ha; have := dvd_add hd h; simpa using this
  have key := congrArg (emultiplicity (p : ℤ)) (p_mul_wr (p := p) a y)
  rw [emult_p_mul, emultiplicity_mul prime_int, emultiplicity_mul prime_int,
    emult_eq_zero_of_not_dvd ha, emult_eq_zero_of_not_dvd hy, zero_add, zero_add,
    add_comm] at key
  rw [key]
  rcases hp.out.eq_two_or_odd' with h2 | hodd
  · subst h2; simp
  · rw [Int.emultiplicity_pow_sub_pow hp.out hodd hd ha (p - 1)]
    have : ¬ p ∣ p - 1 := by
      have := hp.out.two_le
      intro h; have := Nat.le_of_dvd (by omega) h; omega
    rw [emultiplicity_eq_zero.mpr this, add_zero]

/-- v_p(W_p(a,y)) = v_p(a) − 1 when p ∣ a, p ∤ y. -/
theorem emult_wr_of_dvd_left {a y : ℤ} (ha : (p : ℤ) ∣ a) (hy : ¬ (p : ℤ) ∣ y) :
    emultiplicity (p : ℤ) (wr p a y) + 1 = emultiplicity (p : ℤ) a := by
  have h2 : 2 ≤ p := hp.out.two_le
  have hu : ¬ (p : ℤ) ∣ a ^ (p - 1) - y ^ (p - 1) := by
    intro h
    have h1 : (p : ℤ) ∣ a ^ (p - 1) := dvd_pow ha (by omega)
    have : (p : ℤ) ∣ y ^ (p - 1) := by have := dvd_sub h1 h; simpa using this
    exact hy (prime_int.dvd_of_dvd_pow this)
  have key := congrArg (emultiplicity (p : ℤ)) (p_mul_wr (p := p) a y)
  rw [emult_p_mul, emultiplicity_mul prime_int, emultiplicity_mul prime_int,
    emult_eq_zero_of_not_dvd hy, emult_eq_zero_of_not_dvd hu, add_zero, add_zero,
    add_comm] at key
  exact key

/-- For a + b = c, the triple Wronskian is W_p(a, −b) (the pair whose difference is c). -/
abbrev W3 (p : ℕ) (a b : ℤ) : ℤ := wr p a (-b)

/-- For odd p, W3 is (up to sign) the memo's W_p(a,b) = ab(a^{p−1} − b^{p−1})/p. -/
theorem W3_eq_neg_wr_of_odd (hodd : Odd p) (a b : ℤ) : W3 p a b = - wr p a b := by
  apply mul_left_cancel₀ (p_ne_zero_int (p := p))
  rw [mul_neg, p_mul_wr, p_mul_wr]
  have he : Even (p - 1) := by
    rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  rw [he.neg_pow]; ring

/-- At p = 2 the memo's W_2 fails, but W3 is exactly −abc/2. -/
theorem two_mul_W3_two (a b : ℤ) : 2 * W3 2 a b = -(a * b * (a + b)) := by
  have := p_mul_wr (p := 2) (hp := ⟨Nat.prime_two⟩) a (-b)
  push_cast at this
  rw [this]; ring

/-- **Per-prime Mason mechanism.** For coprime a, b and ANY prime p ∣ ab(a+b)
(p = 2 included): v_p(W3_p(a,b)) = v_p(ab(a+b)) − 1. -/
theorem emult_W3 {a b : ℤ} (hab : IsCoprime a b) (hpd : (p : ℤ) ∣ a * b * (a + b)) :
    emultiplicity (p : ℤ) (W3 p a b) + 1 = emultiplicity (p : ℤ) (a * b * (a + b)) := by
  have pr := prime_int (p := p)
  have notboth : ∀ x y : ℤ, IsCoprime x y → (p : ℤ) ∣ x → ¬ (p : ℤ) ∣ y := by
    intro x y hxy hx hy
    exact pr.not_isUnit (hxy.isUnit_of_dvd' hx hy)
  rw [emultiplicity_mul pr, emultiplicity_mul pr]
  rcases pr.dvd_or_dvd hpd with h | hc
  · rcases pr.dvd_or_dvd h with ha | hb
    · have hb : ¬ (p : ℤ) ∣ b := notboth a b hab ha
      have hc : ¬ (p : ℤ) ∣ a + b := by
        intro hc; apply hb; have := dvd_sub hc ha; simpa using this
      rw [emult_eq_zero_of_not_dvd hb, emult_eq_zero_of_not_dvd hc, add_zero, add_zero]
      exact emult_wr_of_dvd_left ha (by simpa using hb)
    · have ha : ¬ (p : ℤ) ∣ a := notboth b a hab.symm hb
      have hc : ¬ (p : ℤ) ∣ a + b := by
        intro hc; apply ha; have := dvd_sub hc hb; simpa using this
      rw [emult_eq_zero_of_not_dvd ha, emult_eq_zero_of_not_dvd hc, add_zero, zero_add]
      unfold W3
      rw [← emultiplicity_neg, ← wr_antisymm, ← emultiplicity_neg (p : ℤ) b]
      exact emult_wr_of_dvd_left (by simpa using hb) ha
  · have ha : ¬ (p : ℤ) ∣ a := by
      intro ha
      exact notboth a b hab ha (by have := dvd_sub hc ha; simpa using this)
    have hb : ¬ (p : ℤ) ∣ b := by
      intro hb
      exact notboth b a hab.symm hb (by have := dvd_sub hc hb; simpa using this)
    rw [emult_eq_zero_of_not_dvd ha, emult_eq_zero_of_not_dvd hb, zero_add, zero_add]
    have := emult_wr_of_dvd_sub (p := p) (y := -b) ha (by simpa using hc)
    simpa using this


/-! ## Part 3: log rad as δ_p-truncation -/

/-- Bridge: for z ≠ 0, emultiplicity in ℤ is the factorization exponent of |z|. -/
theorem emult_eq_factorization {z : ℤ} (hz : z ≠ 0) :
    emultiplicity (p : ℤ) z = ((z.natAbs.factorization p : ℕ) : ℕ∞) := by
  rw [← Int.emultiplicity_natAbs, ← Nat.multiplicity_eq_factorization hp.out,
    FiniteMultiplicity.emultiplicity_eq_multiplicity]
  exact Nat.finiteMultiplicity_iff.2 ⟨hp.out.ne_one, Int.natAbs_pos.2 hz⟩

/-- Turn `emult(w) + 1 = emult(n)` with n ≠ 0 into w ≠ 0 and v_p(w) + 1 = v_p(n). -/
theorem fact_of_emult {w n : ℤ} (hn : n ≠ 0)
    (h : emultiplicity (p : ℤ) w + 1 = emultiplicity (p : ℤ) n) :
    w ≠ 0 ∧ w.natAbs.factorization p + 1 = n.natAbs.factorization p := by
  have hw : w ≠ 0 := by
    rintro rfl
    rw [emultiplicity_zero_right, emult_eq_factorization hn] at h
    simp at h
  refine ⟨hw, ?_⟩
  rw [emult_eq_factorization hw, emult_eq_factorization hn] at h
  exact_mod_cast h

end AdelesModPrimes.DeltaWronskian

namespace AdelesModPrimes.DeltaWronskian

open Finset

/-- rad of a natural number. -/
def rad (n : ℕ) : ℕ := ∏ q ∈ n.primeFactors, q

theorem log_rad (n : ℕ) : Real.log (rad n) = ∑ q ∈ n.primeFactors, Real.log q := by
  unfold rad; push_cast
  rw [Real.log_prod]
  intro q hq; exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero

/-- **Single integer: log rad as δ_p-truncation.** For n ≠ 0,
  Σ_{p ∣ n} log p · (v_p(n) − v_p(δ_p n)) = log rad |n|, each term being exactly log p. -/
theorem log_rad_eq_delta_truncation {n : ℤ} (hn : n ≠ 0) :
    ∑ q ∈ n.natAbs.primeFactors,
      Real.log q * ((n.natAbs.factorization q : ℝ)
        - ((delta q n).natAbs.factorization q : ℝ)) = Real.log (rad n.natAbs) := by
  rw [log_rad]
  refine Finset.sum_congr rfl fun q hq => ?_
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  have hdvd : (q : ℤ) ∣ n := by
    have := Nat.dvd_of_mem_primeFactors hq
    exact Int.natCast_dvd.mpr this
  obtain ⟨_, h⟩ := fact_of_emult hn (emult_delta_of_dvd (p := q) hdvd)
  have : (n.natAbs.factorization q : ℝ) = (delta q n).natAbs.factorization q + 1 := by
    exact_mod_cast h.symm
  rw [this]; ring

/-- **Triple: log rad(abc) as Wronskian truncation, prime by prime.** For coprime a, b with
abc ≠ 0 (c = a + b), with W3_p = W_p(a, −b):
  Σ_{p ∣ abc} log p · (v_p(abc) − v_p(W3_p)) = log rad(abc).
This is the Mason–Stothers divisibility (abc/rad ∣ W) done one prime at a time. -/
theorem log_rad_eq_wronskian_truncation {a b : ℤ} (hab : IsCoprime a b)
    (hn : a * b * (a + b) ≠ 0) :
    ∑ q ∈ (a * b * (a + b)).natAbs.primeFactors,
      Real.log q * (((a * b * (a + b)).natAbs.factorization q : ℝ)
        - ((W3 q a b).natAbs.factorization q : ℝ))
      = Real.log (rad (a * b * (a + b)).natAbs) := by
  rw [log_rad]
  refine Finset.sum_congr rfl fun q hq => ?_
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  have hdvd : (q : ℤ) ∣ a * b * (a + b) :=
    Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨_, h⟩ := fact_of_emult hn (emult_W3 (p := q) hab hdvd)
  have : ((a * b * (a + b)).natAbs.factorization q : ℝ)
      = (W3 q a b).natAbs.factorization q + 1 := by exact_mod_cast h.symm
  rw [this]; ring

/-- Same, restricted to the primes of c (the form in the brief): Σ_{p∣c} log p·(v_p c − v_p W3_p)
= log rad c, for coprime a, b, c = a + b ≠ 0. -/
theorem log_rad_c_eq_wronskian_truncation {a b : ℤ} (hab : IsCoprime a b) (hc : a + b ≠ 0) :
    ∑ q ∈ (a + b).natAbs.primeFactors,
      Real.log q * (((a + b).natAbs.factorization q : ℝ)
        - ((W3 q a b).natAbs.factorization q : ℝ)) = Real.log (rad (a + b).natAbs) := by
  rw [log_rad]
  refine Finset.sum_congr rfl fun q hq => ?_
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  have pr := prime_int (p := q)
  have hdc : (q : ℤ) ∣ a + b := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hq)
  have ha : ¬ (q : ℤ) ∣ a := by
    intro ha
    have hb : (q : ℤ) ∣ b := by have := dvd_sub hdc ha; simpa using this
    exact pr.not_isUnit (hab.isUnit_of_dvd' ha hb)
  have := emult_wr_of_dvd_sub (p := q) (y := -b) ha (by simpa using hdc)
  rw [sub_neg_eq_add] at this
  obtain ⟨_, h⟩ := fact_of_emult hc this
  have : ((a + b).natAbs.factorization q : ℝ)
      = (W3 q a b).natAbs.factorization q + 1 := by exact_mod_cast h.symm
  rw [this]; ring


/-! ## Part 4: gluing per-prime Wronskians across primes is a restatement -/

/-- The excess E(N) = ∏_{q ∣ N} q^{v_q(N) − 1} = N / rad N. -/
def excess (N : ℕ) : ℕ := ∏ q ∈ N.primeFactors, q ^ (N.factorization q - 1)

theorem excess_ne_zero (N : ℕ) : excess N ≠ 0 := by
  unfold excess
  rw [Finset.prod_ne_zero_iff]
  intro q hq; exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero

theorem rad_ne_zero (N : ℕ) : rad N ≠ 0 := by
  unfold rad; rw [Finset.prod_ne_zero_iff]
  intro q hq; exact (Nat.prime_of_mem_primeFactors hq).ne_zero

theorem factorization_excess (N r : ℕ) :
    (excess N).factorization r = if r ∈ N.primeFactors then N.factorization r - 1 else 0 := by
  unfold excess
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by
    rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow])]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem factorization_rad (N r : ℕ) :
    (rad N).factorization r = if r ∈ N.primeFactors then 1 else 0 := by
  unfold rad
  rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by
    rw [(Nat.prime_of_mem_primeFactors hq).factorization])]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

/-- E(N) · rad(N) = N. -/
theorem excess_mul_rad {N : ℕ} (hN : N ≠ 0) : excess N * rad N = N := by
  apply Nat.eq_of_factorization_eq (Nat.mul_ne_zero (excess_ne_zero N) (rad_ne_zero N)) hN
  intro r
  rw [Nat.factorization_mul (excess_ne_zero N) (rad_ne_zero N), Finsupp.add_apply,
    factorization_excess, factorization_rad]
  split_ifs with h
  · have := (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hN
      (Nat.dvd_of_mem_primeFactors h)
    omega
  · simp only [add_zero]
    symm
    rw [Nat.factorization_eq_zero_iff]
    by_contra hc; push Not at hc
    exact h (Nat.mem_primeFactors.2 ⟨hc.1, hc.2.1, hN⟩)

/-- A glued Wronskian: any W ≠ 0 with v_q(W) ≥ v_q(N) − 1 at every q ∣ N is a multiple of E(N). -/
theorem excess_dvd {N W : ℕ} (hW : W ≠ 0)
    (h : ∀ q ∈ N.primeFactors, q ^ (N.factorization q - 1) ∣ W) : excess N ∣ W := by
  rw [← Nat.factorization_le_iff_dvd (excess_ne_zero N) hW]
  intro r
  rw [factorization_excess]
  split_ifs with hr
  · exact ((Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization hW).1 (h r hr)
  · exact Nat.zero_le _

/-- **Gluing = restatement.** For a, b > 0, N = ab(a+b): a CRT-glued "Wronskian" W (nonzero,
v_q(W) ≥ v_q(N) − 1 at every q ∣ N) with a Mason-type archimedean bound W ≤ K·ab exists
iff a + b ≤ K · rad(N). (Minimal W is E(N) = N / rad N.) -/
theorem glued_wronskian_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (K : ℕ) :
    (∃ W : ℕ, W ≠ 0 ∧ (∀ q ∈ (a * b * (a + b)).primeFactors,
        q ^ ((a * b * (a + b)).factorization q - 1) ∣ W) ∧ W ≤ K * (a * b))
      ↔ a + b ≤ K * rad (a * b * (a + b)) := by
  set N := a * b * (a + b) with hNdef
  have hN : N ≠ 0 := by positivity
  have hER := excess_mul_rad hN
  have hab : 0 < a * b := Nat.mul_pos ha hb
  constructor
  · rintro ⟨W, hW, hdiv, hle⟩
    have hEW : excess N ≤ W := Nat.le_of_dvd (Nat.pos_of_ne_zero hW) (excess_dvd hW hdiv)
    have : a * b * (a + b) ≤ a * b * (K * rad N) := by
      calc a * b * (a + b) = excess N * rad N := hER.symm
        _ ≤ (K * (a * b)) * rad N := Nat.mul_le_mul_right _ (hEW.trans hle)
        _ = a * b * (K * rad N) := by ring
    exact Nat.le_of_mul_le_mul_left this hab
  · intro hc
    refine ⟨excess N, excess_ne_zero N, fun q hq => Finset.dvd_prod_of_mem _ hq, ?_⟩
    have hr : 0 < rad N := Nat.pos_of_ne_zero (rad_ne_zero N)
    have : excess N * rad N ≤ K * (a * b) * rad N := by
      rw [hER]
      calc N = a * b * (a + b) := rfl
        _ ≤ a * b * (K * rad N) := Nat.mul_le_mul_left _ hc
        _ = K * (a * b) * rad N := by ring
    exact Nat.le_of_mul_le_mul_right this hr

/-- 2^{n+3} ∣ 9^{2^n} − 1. -/
theorem two_pow_dvd_nine (n : ℕ) : 2 ^ (n + 3) ∣ 9 ^ 2 ^ n - 1 := by
  have h := Int.two_pow_two_pow_sub_pow_two_pow (x := 9) (y := 1) n (by decide) (by decide)
  have h8 : emultiplicity (2 : ℤ) (9 - 1) = 3 := by
    rw [show (9 : ℤ) - 1 = ((8 : ℕ) : ℤ) by norm_num, show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num,
      Int.natCast_emultiplicity]
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, emultiplicity_pow_self_of_prime
      (Nat.prime_iff.mp Nat.prime_two) ]
    · rfl
  rw [h8, one_pow] at h
  have hz : ((2 : ℕ) : ℤ) ^ (n + 3) ∣ ((9 ^ 2 ^ n - 1 : ℕ) : ℤ) := by
    rw [pow_dvd_iff_le_emultiplicity]
    have : ((9 ^ 2 ^ n - 1 : ℕ) : ℤ) = 9 ^ 2 ^ n - 1 := by
      have : 1 ≤ 9 ^ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
      push_cast [this]; ring
    rw [this]
    have h2 : ((2 : ℕ) : ℤ) = 2 := by norm_num
    rw [h2, h]; push_cast; rw [add_comm]
  exact_mod_cast hz

/-- **The ε = 0 Mason bound fails over ℚ.** For every K there is a coprime triple with
a + b > K · rad(ab(a+b)) (family 1 + (9^{2^n} − 1) = 9^{2^n}). By `glued_wronskian_iff`,
no constant-K archimedean bound on CRT-glued per-prime Wronskians can hold. -/
theorem mason_eps_zero_false (K : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ K * rad (a * b * (a + b)) < a + b := by
  obtain ⟨n, hn⟩ : ∃ n, 3 * K < 2 ^ (n + 2) := ⟨3 * K, by
    calc 3 * K < 2 ^ (3 * K) := Nat.lt_two_pow_self
      _ ≤ 2 ^ (3 * K + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)⟩
  set c := 9 ^ 2 ^ n with hc
  set b := c - 1 with hb
  have hc1 : 9 ≤ c := by
    calc 9 = 9 ^ 1 := by norm_num
      _ ≤ 9 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
  have hbpos : 0 < b := by omega
  have hbc : 1 + b = c := by omega
  refine ⟨1, b, one_pos, hbpos, Nat.coprime_one_left _, ?_⟩
  rw [hbc, one_mul]
  -- rad(b c) ≤ rad b * 3
  have h3b : ¬ 3 ∣ b := by
    intro h
    have h3c : 3 ∣ c := by rw [hc]; exact dvd_pow (by norm_num) (by positivity)
    have : 3 ∣ c - b := Nat.dvd_sub h3c h
    rw [show c - b = 1 by omega] at this; omega
  have hsub : (b * c).primeFactors ⊆ insert 3 b.primeFactors := by
    intro q hq
    have hq' := Nat.mem_primeFactors.1 hq
    rcases (Nat.Prime.dvd_mul hq'.1).1 hq'.2.1 with h | h
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.2 ⟨hq'.1, h, hbpos.ne'⟩)
    · have : q ∣ 9 := hq'.1.dvd_of_dvd_pow (by rw [hc] at h; exact h)
      have h93 : q ∣ 3 ^ 2 := by simpa using this
      have := (Nat.prime_dvd_prime_iff_eq hq'.1 Nat.prime_three).1 (hq'.1.dvd_of_dvd_pow h93)
      rw [this]; exact Finset.mem_insert_self _ _
  have hradN : rad (b * c) ≤ 3 * rad b := by
    unfold rad
    calc ∏ q ∈ (b * c).primeFactors, q ≤ ∏ q ∈ insert 3 b.primeFactors, q :=
          Finset.prod_le_prod_of_subset_of_one_le hsub
            (fun q hq _ => by
              rcases Finset.mem_insert.1 hq with h | h
              · rw [h]; norm_num
              · exact (Nat.prime_of_mem_primeFactors h).one_le)
      _ = 3 * ∏ q ∈ b.primeFactors, q := by
          rw [Finset.prod_insert]
          intro h; exact h3b (Nat.dvd_of_mem_primeFactors h)
  -- rad b * 2^(n+2) ≤ b
  have hEb : 2 ^ (n + 2) ∣ excess b := by
    have hf : n + 3 ≤ b.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hbpos.ne').1 (two_pow_dvd_nine n)
    have hmem : 2 ∈ b.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two,
      (dvd_pow_self 2 (by omega : n + 3 ≠ 0)).trans (two_pow_dvd_nine n), hbpos.ne'⟩
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (excess_ne_zero b), factorization_excess]
    simp only [hmem, ite_true]
    omega
  have hEle : 2 ^ (n + 2) ≤ excess b := Nat.le_of_dvd (Nat.pos_of_ne_zero (excess_ne_zero b)) hEb
  have hrb : rad b * 2 ^ (n + 2) ≤ b := by
    calc rad b * 2 ^ (n + 2) ≤ rad b * excess b := Nat.mul_le_mul_left _ hEle
      _ = b := by rw [mul_comm]; exact excess_mul_rad hbpos.ne'
  have hr0 : 0 < rad b := Nat.pos_of_ne_zero (rad_ne_zero b)
  calc K * rad (b * c) ≤ K * (3 * rad b) := Nat.mul_le_mul_left _ hradN
    _ = (3 * K) * rad b := by ring
    _ < 2 ^ (n + 2) * rad b := Nat.mul_lt_mul_of_pos_right hn hr0
    _ ≤ b := by rw [mul_comm]; exact hrb
    _ < c := by omega

end AdelesModPrimes.DeltaWronskian

open AdelesModPrimes.DeltaWronskian in
section
#print axioms emult_delta_of_dvd
#print axioms delta_eq_neg_mul_fermatQuot
#print axioms dvd_delta_iff
#print axioms delta_add
#print axioms delta_mul
#print axioms wr_eq_div
#print axioms emult_wr_of_dvd_sub
#print axioms emult_wr_of_dvd_left
#print axioms W3_eq_neg_wr_of_odd
#print axioms two_mul_W3_two
#print axioms emult_W3
#print axioms wr_leg_change
#print axioms log_rad_eq_delta_truncation
#print axioms log_rad_eq_wronskian_truncation
#print axioms log_rad_c_eq_wronskian_truncation
#print axioms excess_mul_rad
#print axioms glued_wronskian_iff
#print axioms mason_eps_zero_false
end
