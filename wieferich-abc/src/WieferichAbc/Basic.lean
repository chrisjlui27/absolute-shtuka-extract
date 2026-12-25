import Mathlib

/-!
# abc with a Wieferich (ramification) term, from abc by a Kummer pullback

`AbcStatement` is word for word `Statements.abc` of lsernau/abc-lean (@6b1a33c), a proposition on
Mathlib alone, proved there. From it: if `c ^ L - a ^ L = (c - a) * (E * T)` and every prime of `E`
divides `T`, then `c ^ L ≤ K * (rad (a (c - a) c) * (L * c ^ (L - 1)) / E) ^ (1 + ε)`,
with the same `K` as for abc. The proof applies abc to `a ^ L + (c ^ L - a ^ L) = c ^ L`.
For a prime `P ∤ c - a` with `P ^ (e + 1) ∣ c ^ (P - 1) - a ^ (P - 1)` take `L = P - 1`,
`E = P ^ e`: the Wieferich depth `e` is saved from the radical.
-/

open UniqueFactorizationMonoid

/-- The abc conjecture, in the form of `Statements.abc`. -/
def AbcStatement : Prop :=
  ∀ {ε : ℝ} (_ : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

/-- `c ^ L - a ^ L ≤ (c - a) L c ^ (L - 1)`, stated without subtraction of exponents. -/
theorem pow_sub_pow_le_real {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (L : ℕ) :
    c ^ (L + 1) - a ^ (L + 1) ≤ (c - a) * ((L + 1) * c ^ L) := by
  induction L with
  | zero => simp
  | succ n ih =>
    have hc : 0 ≤ c := ha.trans hac
    have h1 : a ^ (n + 1) ≤ c ^ (n + 1) := pow_le_pow_left₀ ha hac _
    have h2 : (0 : ℝ) ≤ c ^ (n + 1) := by positivity
    have h3 : (0 : ℝ) ≤ c ^ n := by positivity
    have e1 : c ^ (n + 1 + 1) - a ^ (n + 1 + 1) =
        c * (c ^ (n + 1) - a ^ (n + 1)) + a ^ (n + 1) * (c - a) := by ring
    have e2 : (c - a) * ((↑(n + 1) + 1) * c ^ (n + 1)) =
        c * ((c - a) * ((↑n + 1) * c ^ n)) + c ^ (n + 1) * (c - a) := by push_cast; ring
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left ih hc
    have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hac)
    linarith

/-- The radical of the pulled-back triple divides `rad (a b c) * T`. -/
theorem radical_pullback_dvd {a c L E T : ℕ} (ha : 0 < a) (hac : a < c) (hL : 0 < L)
    (hQ : c ^ L - a ^ L = (c - a) * (E * T)) (hE : ∀ p : ℕ, p.Prime → p ∣ E → p ∣ T) :
    radical (a ^ L * (c ^ L - a ^ L) * c ^ L) ∣ radical (a * (c - a) * c) * T := by
  have hc : 0 < c := by omega
  have hb : 0 < c - a := by omega
  have hlt : a ^ L < c ^ L := Nat.pow_lt_pow_left hac (by omega)
  have hN : 0 < c ^ L - a ^ L := by omega
  have hET : 0 < E * T := by
    rcases Nat.eq_zero_or_pos (E * T) with h | h
    · rw [h, mul_zero] at hQ; omega
    · exact h
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h' | h'
    · rw [h', mul_zero] at hET; omega
    · exact h'
  have habc : a * (c - a) * c ≠ 0 := by positivity
  have hne : radical (a * (c - a) * c) * T ≠ 0 := by positivity
  rw [Nat.radical_dvd_iff hne]
  intro p hp
  rw [Nat.mem_primeFactors] at hp ⊢
  obtain ⟨pp, hpd, -⟩ := hp
  refine ⟨pp, ?_, hne⟩
  have key : p ∣ a * (c - a) * c ∨ p ∣ T := by
    rcases (pp.dvd_mul.mp hpd) with h | h
    · rcases (pp.dvd_mul.mp h) with h | h
      · exact .inl (((pp.dvd_of_dvd_pow h).mul_right _).mul_right _)
      · rw [hQ] at h
        rcases (pp.dvd_mul.mp h) with h | h
        · exact .inl ((h.mul_left _).mul_right _)
        · rcases (pp.dvd_mul.mp h) with h | h
          · exact .inr (hE p pp h)
          · exact .inr h
    · exact .inl ((pp.dvd_of_dvd_pow h).mul_left _)
  rcases key with h | h
  · exact ((dvd_radical_iff_of_irreducible pp.prime.irreducible habc).mpr h).mul_right _
  · exact h.mul_left _

/-- **abc with a ramification term.** -/
theorem abc_wieferich (abc : AbcStatement) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ a c L E T : ℕ, 0 < a → a < c → a.Coprime c → 0 < L →
      c ^ L - a ^ L = (c - a) * (E * T) → (∀ p : ℕ, p.Prime → p ∣ E → p ∣ T) →
      (c : ℝ) ^ L ≤
        K * ((radical (a * (c - a) * c) : ℕ) * (L * (c : ℝ) ^ (L - 1)) / E) ^ (1 + ε) := by
  obtain ⟨K, hK⟩ := abc hε
  have K0 : 0 ≤ K := by
    have h := hK 1 1 2 one_pos one_pos (by simp) rfl
    by_contra hneg
    have hpos : (0 : ℝ) ≤ ((radical (1 * 1 * 2) : ℕ) : ℝ) ^ (1 + ε) := by positivity
    have : K * ((radical (1 * 1 * 2) : ℕ) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hneg) hpos
    have h2 : ((2 : ℕ) : ℝ) ≤ 0 := h.trans this
    norm_num at h2
  refine ⟨K, fun a c L E T ha hac cop hL hQ hE ↦ ?_⟩
  have hc : 0 < c := by omega
  have hlt : a ^ L < c ^ L := Nat.pow_lt_pow_left hac (by omega)
  have hN : 0 < c ^ L - a ^ L := by omega
  have hET : 0 < E * T := by
    rcases Nat.eq_zero_or_pos (E * T) with h | h
    · rw [h, mul_zero] at hQ; omega
    · exact h
  have hE0 : 0 < E := by
    rcases Nat.eq_zero_or_pos E with h' | h'
    · rw [h', zero_mul] at hET; omega
    · exact h'
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h' | h'
    · rw [h', mul_zero] at hET; omega
    · exact h'
  -- abc for the pulled-back triple
  have cop' : (a ^ L).Coprime (c ^ L - a ^ L) :=
    (Nat.coprime_sub_self_right hlt.le).mpr (cop.pow L L)
  have h := hK (a ^ L) (c ^ L - a ^ L) (c ^ L) (by positivity) hN cop' (by omega)
  -- compare radicals
  have hdvd := radical_pullback_dvd ha hac hL hQ hE
  have hle : radical (a ^ L * (c ^ L - a ^ L) * c ^ L) ≤ radical (a * (c - a) * c) * T :=
    Nat.le_of_dvd (by positivity) hdvd
  -- size of the cofactor
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have hsz : ((c - a : ℕ) : ℝ) * ((E : ℝ) * T) ≤ ((c - a : ℕ) : ℝ) * ((n + 1) * (c : ℝ) ^ n) := by
    have h1 := pow_sub_pow_le_real (a := (a : ℝ)) (c := c) (by positivity)
      (by exact_mod_cast hac.le) n
    have h2 : (((c ^ (n + 1) - a ^ (n + 1) : ℕ) : ℝ)) = (c : ℝ) ^ (n + 1) - (a : ℝ) ^ (n + 1) := by
      rw [Nat.cast_sub hlt.le]; push_cast; ring
    have h3 : ((c - a : ℕ) : ℝ) = (c : ℝ) - a := by rw [Nat.cast_sub hac.le]
    have h4 : (((c ^ (n + 1) - a ^ (n + 1) : ℕ) : ℝ)) = ((c - a : ℕ) : ℝ) * ((E : ℝ) * T) := by
      rw [hQ]; push_cast; ring
    rw [← h4, h2, h3]; exact h1
  have hb : (0 : ℝ) < ((c - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < c - a)
  have hsz' : (E : ℝ) * T ≤ (n + 1) * (c : ℝ) ^ n := le_of_mul_le_mul_left hsz hb
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE0
  have hTle : (T : ℝ) ≤ (n + 1) * (c : ℝ) ^ n / E := by
    rw [le_div_iff₀ hE']; linarith
  have hrad : ((radical (a ^ (n + 1) * (c ^ (n + 1) - a ^ (n + 1)) * c ^ (n + 1)) : ℕ) : ℝ) ≤
      (radical (a * (c - a) * c) : ℕ) * ((↑(n + 1) : ℝ) * (c : ℝ) ^ (n + 1 - 1)) / E := by
    have : ((radical (a ^ (n + 1) * (c ^ (n + 1) - a ^ (n + 1)) * c ^ (n + 1)) : ℕ) : ℝ) ≤
        (radical (a * (c - a) * c) : ℕ) * (T : ℝ) := by exact_mod_cast hle
    refine this.trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using hTle
  calc (c : ℝ) ^ (n + 1) = ((c ^ (n + 1) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ K * ((radical (a ^ (n + 1) * (c ^ (n + 1) - a ^ (n + 1)) * c ^ (n + 1)) : ℕ) : ℝ)
          ^ (1 + ε) := h
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ K0
      exact Real.rpow_le_rpow (by positivity) hrad (by linarith)

/-- **One Wieferich prime.** If `P ∤ c - a` and `P ^ (e + 1) ∣ c ^ (P - 1) - a ^ (P - 1)`, then
`c ^ (P - 1) ≤ K * (rad (a b c) * (P - 1) c ^ (P - 2) / P ^ e) ^ (1 + ε)`. -/
theorem abc_wieferich_prime (abc : AbcStatement) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ a c P e : ℕ, 0 < a → a < c → a.Coprime c → P.Prime → 2 < P → ¬ P ∣ c - a →
      P ^ (e + 1) ∣ c ^ (P - 1) - a ^ (P - 1) →
      (c : ℝ) ^ (P - 1) ≤ K * ((radical (a * (c - a) * c) : ℕ) *
        (((P - 1 : ℕ) : ℝ) * (c : ℝ) ^ (P - 1 - 1)) / (P ^ e : ℕ)) ^ (1 + ε) := by
  obtain ⟨K, hK⟩ := abc_wieferich abc hε
  refine ⟨K, fun a c P e ha hac cop pp hP hnd hdiv ↦ ?_⟩
  have hbd : c - a ∣ c ^ (P - 1) - a ^ (P - 1) := Nat.sub_dvd_pow_sub_pow c a (P - 1)
  obtain ⟨Q, hQ⟩ := hbd
  have hcop : (P ^ (e + 1)).Coprime (c - a) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd pp).mpr hnd)
  have hdQ : P ^ (e + 1) ∣ Q := by
    rw [hQ] at hdiv; exact hcop.dvd_of_dvd_mul_left hdiv
  obtain ⟨S, hS⟩ := hdQ
  refine hK a c (P - 1) (P ^ e) (P * S) ha hac cop (by omega) ?_ ?_
  · rw [hQ, hS]; ring
  · intro p hp hpe
    have : p = P := (Nat.prime_dvd_prime_iff_eq hp pp).mp (hp.dvd_of_dvd_pow hpe)
    subst this; exact dvd_mul_right _ _
