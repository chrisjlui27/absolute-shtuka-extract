import Mathlib
import AdelesModPrimes.DeltaWronskian

/-!
# CoherenceSheaf (round 5, slug `coherence-sheaf`)

The Wronskian idele w = (W_∞ ; W3_p) and its class in C_ℚ = ℝ_{>0} × Ẑ^×.
Clean identities behind the memo:

* `p_mul_W3_odd`      : p·W3_p(a,b) = a b^p − b a^p  (odd p).
* `W3_eq_fq`          : p ∤ ab, odd p ⇒ W3_p(a,b) = ab (q_p(b) − q_p(a)), q_p = Fermat quotient
                        (the Ẑ^× component at p ∉ S is a Fermat-quotient character).
* `W3_left`, `W3_left_digit`   : p^{j+1} ∥-leg a : W3 = p^j·U, U ≡ a'·b (mod p).
* `W3_right`, `W3_right_digit` : leg b         : W3 = p^j·U, U ≡ −a·b' (mod p).
* `W3_sum_digit`      : leg c = a+b = p^{j+1}c' : W3 ≡ p^j·b·c' (mod p^{j+1})  (any p, p = 2 incl.).
* `wronsk_smul`, `ff_cross_ratio` : function field: local derivations s_P•D give local
                        Wronskians s_P·W(a,b); the family is coherent (cross ratio independent of P).
* `no_coherent_family`, `no_coherent_family_padic` : over ℤ there is NO global W : ℤ×ℤ → ℚ and
                        per-place scalars s_3, s_5 (in any char-0 fields, e.g. ℚ_3, ℚ_5) with
                        W3_p(a,b) = s_p·W(a,b).  Exact coherence fails already at {3,5}.
-/

namespace AdelesModPrimes.CoherenceSheaf

open AdelesModPrimes.DeltaWronskian

section ZZ

variable {p : ℕ} [hp : Fact p.Prime]

theorem pow_eq_mul_pow_pred (x : ℤ) : x ^ p = x * x ^ (p - 1) := by
  have h2 : 2 ≤ p := hp.out.two_le
  rw [← pow_succ']; congr 1; omega

/-- For odd p: p·W3_p(a,b) = a b^p − b a^p. -/
theorem p_mul_W3_odd (hodd : Odd p) (a b : ℤ) :
    (p : ℤ) * W3 p a b = a * b ^ p - b * a ^ p := by
  have h := p_mul_wr (p := p) a (-b)
  have he : Even (p - 1) := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  rw [he.neg_pow] at h
  rw [W3, h, pow_eq_mul_pow_pred (p := p) a, pow_eq_mul_pow_pred (p := p) b]; ring

variable (p) in
/-- Fermat quotient q_p(x) = (x^{p−1} − 1)/p. -/
def fq (x : ℤ) : ℤ := (x ^ (p - 1) - 1) / p

theorem coprime_of_not_dvd {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) : IsCoprime x (p : ℤ) :=
  ((Irreducible.coprime_iff_not_dvd (prime_int (p := p)).irreducible).mpr hx).symm

theorem p_mul_fq {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) : (p : ℤ) * fq p x = x ^ (p - 1) - 1 := by
  have h := Int.ModEq.pow_card_sub_one_eq_one hp.out (coprime_of_not_dvd hx)
  exact Int.mul_ediv_cancel' (Int.ModEq.dvd h.symm)

/-- The Fermat quotient is a logarithm: q(xy) = q(x) + q(y) + p·q(x)q(y) (exactly), so
x ↦ q_p(x) mod p is a homomorphism (ℤ/p²)^× → ℤ/p. -/
theorem fq_mul {x y : ℤ} (hx : ¬ (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) :
    fq p (x * y) = fq p x + fq p y + p * fq p x * fq p y := by
  have hxy : ¬ (p : ℤ) ∣ x * y := fun h =>
    ((prime_int (p := p)).dvd_or_dvd h).elim hx hy
  apply mul_left_cancel₀ (p_ne_zero_int (p := p))
  have h1 := p_mul_fq hx; have h2 := p_mul_fq hy; have h3 := p_mul_fq hxy
  rw [mul_pow] at h3
  linear_combination h3 - (1 + (p : ℤ) * fq p y) * h1 - (x ^ (p - 1)) * h2

/-- **Fermat-quotient form.** For odd p ∤ ab: W3_p(a,b) = ab·(q_p(b) − q_p(a)). -/
theorem W3_eq_fq (hodd : Odd p) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    W3 p a b = a * b * (fq p b - fq p a) := by
  apply mul_left_cancel₀ (p_ne_zero_int (p := p))
  have h1 := p_mul_W3_odd hodd a b
  have h2 := p_mul_fq ha
  have h3 := p_mul_fq hb
  rw [h1, pow_eq_mul_pow_pred (p := p) a, pow_eq_mul_pow_pred (p := p) b]
  linear_combination (a * b) * h2 - (a * b) * h3

/-- Leg a = p^{j+1} a' : W3 = p^j·(a' b^p − b a'^p p^{(j+1)(p−1)}). -/
theorem W3_left (hodd : Odd p) (j : ℕ) (a' b : ℤ) :
    W3 p ((p : ℤ) ^ (j + 1) * a') b
      = (p : ℤ) ^ j * (a' * b ^ p - b * a' ^ p * (p : ℤ) ^ ((j + 1) * (p - 1))) := by
  have h2 : 2 ≤ p := hp.out.two_le
  apply mul_left_cancel₀ (p_ne_zero_int (p := p))
  rw [p_mul_W3_odd hodd, mul_pow, ← pow_mul]
  have e : (j + 1) * p = (j + 1) + (j + 1) * (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  rw [e, pow_add]; ring

/-- First unit digit at a prime of leg a: U ≡ a'·b (mod p). -/
theorem W3_left_digit (j : ℕ) (a' b : ℤ) :
    (((a' * b ^ p - b * a' ^ p * (p : ℤ) ^ ((j + 1) * (p - 1))) : ℤ) : ZMod p) = a' * b := by
  have h2 : 2 ≤ p := hp.out.two_le
  have hpos : (j + 1) * (p - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  push_cast
  rw [ZMod.pow_card, ZMod.natCast_self, zero_pow hpos]; ring

/-- Leg b = p^{j+1} b' : W3 = p^j·(a b'^p p^{(j+1)(p−1)} − b' a^p). -/
theorem W3_right (hodd : Odd p) (j : ℕ) (a b' : ℤ) :
    W3 p a ((p : ℤ) ^ (j + 1) * b')
      = (p : ℤ) ^ j * (a * b' ^ p * (p : ℤ) ^ ((j + 1) * (p - 1)) - b' * a ^ p) := by
  have h2 : 2 ≤ p := hp.out.two_le
  apply mul_left_cancel₀ (p_ne_zero_int (p := p))
  rw [p_mul_W3_odd hodd, mul_pow, ← pow_mul]
  have e : (j + 1) * p = (j + 1) + (j + 1) * (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  rw [e, pow_add]; ring

/-- First unit digit at a prime of leg b: U ≡ −a·b' (mod p). -/
theorem W3_right_digit (j : ℕ) (a b' : ℤ) :
    (((a * b' ^ p * (p : ℤ) ^ ((j + 1) * (p - 1)) - b' * a ^ p) : ℤ) : ZMod p) = -(a * b') := by
  have h2 : 2 ≤ p := hp.out.two_le
  have hpos : (j + 1) * (p - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  push_cast
  simp only [ZMod.pow_card, ZMod.natCast_self, zero_pow hpos]; ring

/-- **Leg c.** If a + b = p^{j+1} c' and p ∤ a then W3_p(a,b) ≡ p^j·b·c' (mod p^{j+1}).
Valid for every prime, p = 2 included. -/
theorem W3_sum_digit (j : ℕ) {a b c' : ℤ} (hc : a + b = (p : ℤ) ^ (j + 1) * c')
    (ha : ¬ (p : ℤ) ∣ a) :
    (p : ℤ) ^ (j + 1) ∣ W3 p a b - (p : ℤ) ^ j * (b * c') := by
  have h2 : 2 ≤ p := hp.out.two_le
  have h1 := p_mul_wr (p := p) a (-b)
  obtain ⟨M, hM⟩ := sq_dvd_add_pow_sub_sub (-((p : ℤ) ^ (j + 1) * c')) a (p - 1)
  have hb' : a + -((p : ℤ) ^ (j + 1) * c') = -b := by linarith
  rw [hb'] at hM
  have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at hM
  have hfq := p_mul_fq ha
  have h4 : a ^ (p - 1) = a * a ^ (p - 1 - 1) := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨-b * c' * (a ^ (p - 1) - fq p a) + (p : ℤ) ^ j * a * b * c' ^ 2 * M, ?_⟩
  apply mul_left_cancel₀ (p_ne_zero_int (p := p))
  have hW : W3 p a b = wr p a (-b) := rfl
  rw [hW, mul_sub, h1]
  linear_combination (a * b) * hM
    - (b * (-((p : ℤ) ^ (j + 1) * c')) * ((p : ℤ) - 1)) * h4
    - ((p : ℤ) ^ (j + 1) * b * c') * hfq

/-- **Exact glue at p = valuation glue + one unit digit.** W ≡ p^j·U (mod p^{j+1}) iff
W = p^j·m with m ≡ U (mod p). So matching the Ẑ^×-digit at p shrinks the admissible lattice
p^jℤ to a coset of p^{j+1}ℤ: index exactly p, i.e. it undoes the drop at p. -/
theorem exact_glue_iff (j : ℕ) (W U : ℤ) :
    (p : ℤ) ^ (j + 1) ∣ W - (p : ℤ) ^ j * U ↔ ∃ m, W = (p : ℤ) ^ j * m ∧ (p : ℤ) ∣ m - U := by
  have hpj : (p : ℤ) ^ j ≠ 0 := pow_ne_zero _ (p_ne_zero_int (p := p))
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨U + p * t, ?_, ⟨t, by ring⟩⟩
    rw [pow_succ] at ht; linear_combination ht
  · rintro ⟨m, rfl, t, ht⟩
    exact ⟨t, by rw [pow_succ]; linear_combination (p : ℤ) ^ j * ht⟩

end ZZ

section FunctionField

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Wronskian of a derivation. -/
def wronsk (D : Derivation R A A) (a b : A) : A := a * D b - b * D a

/-- Rescaling a derivation by s rescales every Wronskian by s. -/
theorem wronsk_smul (D : Derivation R A A) (s a b : A) :
    wronsk (s • D) a b = s * wronsk D a b := by
  simp [wronsk]; ring

/-- **Function-field coherence.** If the local derivation at each place P is s_P • D for one
global D, then the local Wronskians of any two pairs have a P-independent cross ratio:
the Wronskian idele of (a,b) is the global W(a,b) times the fixed idele (s_P). -/
theorem ff_cross_ratio {ι : Type*} (D : Derivation R A A) (s : ι → A) (a b a' b' : A) (P : ι) :
    wronsk (s P • D) a b * wronsk D a' b' = wronsk (s P • D) a' b' * wronsk D a b := by
  rw [wronsk_smul, wronsk_smul]; ring

end FunctionField

section NoGo

instance fact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem W3_vals : W3 3 1 2 = 2 ∧ W3 3 1 3 = 8 ∧ W3 5 1 2 = 6 ∧ W3 5 1 3 = 48 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **No exact coherence over ℤ.** There is no global W : ℤ → ℤ → ℚ and scalars s₃ ∈ K₃,
s₅ ∈ K₅ (any fields of characteristic 0) with W3_p(a,b) = s_p·W(a,b) at p = 3, 5. -/
theorem no_coherent_family (K₃ K₅ : Type*) [Field K₃] [CharZero K₃] [Field K₅] [CharZero K₅] :
    ¬ ∃ (W : ℤ → ℤ → ℚ) (s₃ : K₃) (s₅ : K₅),
      (∀ a b, ((W3 3 a b : ℤ) : K₃) = s₃ * ((W a b : ℚ) : K₃)) ∧
      (∀ a b, ((W3 5 a b : ℤ) : K₅) = s₅ * ((W a b : ℚ) : K₅)) := by
  rintro ⟨W, s₃, s₅, h3, h5⟩
  obtain ⟨v1, v2, v3, v4⟩ := W3_vals
  have e1 := h3 1 2; have e2 := h3 1 3; have e3 := h5 1 2; have e4 := h5 1 3
  rw [v1] at e1; rw [v2] at e2; rw [v3] at e3; rw [v4] at e4
  push_cast at e1 e2 e3 e4
  -- in K₃ : W13 = 4 W12
  have k3 : ((W 1 3 : ℚ) : K₃) = ((4 * W 1 2 : ℚ) : K₃) := by
    have hs : s₃ ≠ 0 := by rintro rfl; norm_num at e1
    push_cast
    apply mul_left_cancel₀ hs
    linear_combination e1 * 4 - e2
  have k5 : ((W 1 3 : ℚ) : K₅) = ((8 * W 1 2 : ℚ) : K₅) := by
    have hs : s₅ ≠ 0 := by rintro rfl; norm_num at e3
    push_cast
    apply mul_left_cancel₀ hs
    linear_combination e3 * 8 - e4
  have q3 := Rat.cast_injective k3
  have q5 := Rat.cast_injective k5
  have hz : W 1 2 = 0 := by linarith
  rw [hz] at e1; norm_num at e1

/-- The same at the completions: no W with W3_p = s_p·W in ℚ_3 and ℚ_5. -/
theorem no_coherent_family_padic :
    ¬ ∃ (W : ℤ → ℤ → ℚ) (s₃ : ℚ_[3]) (s₅ : ℚ_[5]),
      (∀ a b, ((W3 3 a b : ℤ) : ℚ_[3]) = s₃ * ((W a b : ℚ) : ℚ_[3])) ∧
      (∀ a b, ((W3 5 a b : ℤ) : ℚ_[5]) = s₅ * ((W a b : ℚ) : ℚ_[5])) :=
  no_coherent_family ℚ_[3] ℚ_[5]

end NoGo

end AdelesModPrimes.CoherenceSheaf

#print axioms AdelesModPrimes.CoherenceSheaf.p_mul_W3_odd
#print axioms AdelesModPrimes.CoherenceSheaf.fq_mul
#print axioms AdelesModPrimes.CoherenceSheaf.W3_eq_fq
#print axioms AdelesModPrimes.CoherenceSheaf.W3_left
#print axioms AdelesModPrimes.CoherenceSheaf.W3_left_digit
#print axioms AdelesModPrimes.CoherenceSheaf.W3_right
#print axioms AdelesModPrimes.CoherenceSheaf.W3_right_digit
#print axioms AdelesModPrimes.CoherenceSheaf.W3_sum_digit
#print axioms AdelesModPrimes.CoherenceSheaf.exact_glue_iff
#print axioms AdelesModPrimes.CoherenceSheaf.wronsk_smul
#print axioms AdelesModPrimes.CoherenceSheaf.ff_cross_ratio
#print axioms AdelesModPrimes.CoherenceSheaf.no_coherent_family
#print axioms AdelesModPrimes.CoherenceSheaf.no_coherent_family_padic
