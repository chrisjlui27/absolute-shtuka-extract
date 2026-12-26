/-
Kato height of the abc triple's 1-motive (memo: kato-triple/memo.md).

M_T = [ℤ → 𝔾_m³/𝔾_m, 1 ↦ (a : b : c)].  The cocharacter space ℝ³/ℝ(1,1,1) is modelled by any
seminormed real vector space `V` with three vectors `ea eb ec` summing to zero (the images of the
basis vectors; the diagonal is killed).  The norm is an arbitrary polarisation (or any seminorm).

* Monodromy at a prime p: `N_p = -(v_p a)•ea - (v_p b)•eb - (v_p c)•ec`; Kato's local height is
  `log p * ‖N_p‖` (d = 2, so the d-th root of the quadratic pairing is the norm).
* Period at ∞: `δ = (log a)•ea + (log b)•eb + (log c)•ec`; local height `‖δ‖`.

Main results
* `finitePart_eq` : for coprime a + b = c, Σ_p log p ‖N_p‖ = ‖ea‖ log a + ‖eb‖ log b + ‖ec‖ log c.
* `katoHeight_bounds` : κ log c - 2‖eb‖ log 2 ≤ H ≤ κ log c, κ = ‖ea‖ + ‖eb‖ + ‖ec‖ (a ≤ b).
* `monodromy_nonconst_iff` and `conductor_eq_rad` : the valuation vector at p is non-constant
  (N_p ≠ 0 mod the diagonal, conductor exponent 1) iff p ∣ abc, so ∏ p^{f_p} = rad(abc).

The identification "conductor exponent = rank of the unipotent tame monodromy" is standard Galois
theory and is not formalised here; we formalise its arithmetic content.
-/
import Mathlib

namespace AbsoluteShtuka.KatoTriple

open Real Finset

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Monodromy at `p` of the triple's 1-motive, as a vector in the cocharacter space. -/
noncomputable def monodromy (ea eb ec : V) (a b c p : ℕ) : V :=
  (-(a.factorization p : ℝ)) • ea + (-(b.factorization p : ℝ)) • eb + (-(c.factorization p : ℝ)) • ec

/-- Finite part of Kato's height: Σ over primes of abc of `log p * ‖N_p‖`. -/
noncomputable def finitePart (ea eb ec : V) (a b c : ℕ) : ℝ :=
  ∑ p ∈ (a * b * c).primeFactors, Real.log p * ‖monodromy ea eb ec a b c p‖

/-- Archimedean part: the norm of the period vector. -/
noncomputable def archPart (ea eb ec : V) (a b c : ℕ) : ℝ :=
  ‖(Real.log a) • ea + (Real.log b) • eb + (Real.log c) • ec‖

/-- Kato's d = 2 height (log H♦,0,2) of the triple's motive. -/
noncomputable def katoHeight (ea eb ec : V) (a b c : ℕ) : ℝ :=
  finitePart ea eb ec a b c + archPart ea eb ec a b c

/-- Σ_{p ∈ S} v_p(n) log p = log n whenever S contains the prime factors of n. -/
lemma sum_factorization_log {n : ℕ} (S : Finset ℕ) (hS : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  symm
  apply Finset.sum_subset (by rwa [Nat.support_factorization])
  intro p _ hp
  rw [Finsupp.notMem_support_iff.1 hp]
  simp

lemma norm_neg_smul_nat (k : ℕ) (e : V) : ‖(-(k : ℝ)) • e‖ = (k : ℝ) * ‖e‖ := by
  rw [norm_smul, norm_neg, Real.norm_natCast]

/-- At each prime, coprimality leaves at most one leg, so ‖N_p‖ splits as a sum. -/
lemma norm_monodromy (ea eb ec : V) {a b c p : ℕ}
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) :
    ‖monodromy ea eb ec a b c p‖ =
      (a.factorization p : ℝ) * ‖ea‖ + (b.factorization p : ℝ) * ‖eb‖ +
        (c.factorization p : ℝ) * ‖ec‖ := by
  by_cases hp : p.Prime
  swap
  · simp [monodromy, Nat.factorization_eq_zero_of_not_prime _ hp]
  have z : ∀ {x : ℕ}, ¬ p ∣ x → x.factorization p = 0 :=
    fun h => Nat.factorization_eq_zero_of_not_dvd h
  have two : ∀ {x y : ℕ}, Nat.Coprime x y → p ∣ x → ¬ p ∣ y := fun hxy hx hy =>
    hp.not_dvd_one (by rw [← hxy.gcd_eq_one]; exact Nat.dvd_gcd hx hy)
  by_cases ha : p ∣ a
  · have hb := two hab ha; have hc := two hac ha
    simp only [monodromy, z hb, z hc, Nat.cast_zero, neg_zero, zero_smul, add_zero, zero_mul]
    exact norm_neg_smul_nat _ _
  by_cases hb : p ∣ b
  · have hc := two hbc hb
    simp only [monodromy, z ha, z hc, Nat.cast_zero, neg_zero, zero_smul, add_zero, zero_add,
      zero_mul]
    exact norm_neg_smul_nat _ _
  · by_cases hc : p ∣ c
    · simp only [monodromy, z ha, z hb, Nat.cast_zero, neg_zero, zero_smul, zero_add, zero_mul]
      exact norm_neg_smul_nat _ _
    · simp [monodromy, z ha, z hb, z hc]

lemma coprime_triple {a b c : ℕ} (habc : a + b = c) (hab : Nat.Coprime a b) :
    Nat.Coprime a c ∧ Nat.Coprime b c := by
  subst habc
  refine ⟨?_, ?_⟩
  · simpa [Nat.Coprime, Nat.gcd_add_self_right] using hab
  · simpa [Nat.Coprime, Nat.gcd_comm, Nat.gcd_add_self_right, add_comm] using hab.symm

/-- **Finite part.** For a coprime triple, Kato's finite height is ‖ea‖ log a + ‖eb‖ log b + ‖ec‖ log c. -/
theorem finitePart_eq (ea eb ec : V) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (habc : a + b = c) (hab : Nat.Coprime a b) :
    finitePart ea eb ec a b c =
      ‖ea‖ * Real.log a + ‖eb‖ * Real.log b + ‖ec‖ * Real.log c := by
  obtain ⟨hac, hbc⟩ := coprime_triple habc hab
  have hc : 0 < c := by omega
  unfold finitePart
  simp_rw [norm_monodromy ea eb ec hab hac hbc, mul_add, Finset.sum_add_distrib]
  have h0 : a * b ≠ 0 := by positivity
  have sa : a.primeFactors ⊆ (a * b * c).primeFactors := by
    rw [Nat.primeFactors_mul h0 hc.ne', Nat.primeFactors_mul ha.ne' hb.ne']
    exact fun x hx => by simp [hx]
  have sb : b.primeFactors ⊆ (a * b * c).primeFactors := by
    rw [Nat.primeFactors_mul h0 hc.ne', Nat.primeFactors_mul ha.ne' hb.ne']
    exact fun x hx => by simp [hx]
  have sc : c.primeFactors ⊆ (a * b * c).primeFactors := by
    rw [Nat.primeFactors_mul h0 hc.ne']
    exact fun x hx => by simp [hx]
  have ka := sum_factorization_log _ sa
  have kb := sum_factorization_log _ sb
  have kc := sum_factorization_log _ sc
  have e : ∀ (n : ℕ) (r : ℝ), ∑ p ∈ (a * b * c).primeFactors,
      Real.log p * ((n.factorization p : ℝ) * r) =
      r * ∑ p ∈ (a * b * c).primeFactors, (n.factorization p : ℝ) * Real.log p := by
    intro n r; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [e, e, e, ka, kb, kc]

/-- **Archimedean estimate**, for any seminorm: with ea + eb + ec = 0, A ≤ C and B ≤ C,
`‖ea‖(C-A) - ‖eb‖(C-B) ≤ ‖A•ea + B•eb + C•ec‖ ≤ ‖ea‖(C-A) + ‖eb‖(C-B)`. -/
lemma arch_bounds (ea eb ec : V) (hsum : ea + eb + ec = 0) {A B C : ℝ}
    (hA : A ≤ C) (hB : B ≤ C) :
    ‖ea‖ * (C - A) - ‖eb‖ * (C - B) ≤ ‖A • ea + B • eb + C • ec‖ ∧
      ‖A • ea + B • eb + C • ec‖ ≤ ‖ea‖ * (C - A) + ‖eb‖ * (C - B) := by
  have hec : ec = -(ea + eb) := eq_neg_of_add_eq_zero_right hsum
  have hw : A • ea + B • eb + C • ec = (A - C) • ea + (B - C) • eb := by
    rw [hec, smul_neg, smul_add, sub_smul, sub_smul]; abel
  have n1 : ‖(A - C) • ea‖ = ‖ea‖ * (C - A) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  have n2 : ‖(B - C) • eb‖ = ‖eb‖ * (C - B) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  rw [hw]
  constructor
  · have := norm_sub_norm_le ((A - C) • ea) (-((B - C) • eb))
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  · have := norm_add_le ((A - C) • ea) ((B - C) • eb)
    linarith

/-- **Height formula.** For coprime a + b = c with 0 < a ≤ b, and any seminorm on the
cocharacter space, `κ log c - 2‖eb‖ log 2 ≤ H(M_T) ≤ κ log c`, κ = ‖ea‖ + ‖eb‖ + ‖ec‖. -/
theorem katoHeight_bounds (ea eb ec : V) (hsum : ea + eb + ec = 0) {a b c : ℕ}
    (ha : 0 < a) (hle : a ≤ b) (habc : a + b = c) (hab : Nat.Coprime a b) :
    (‖ea‖ + ‖eb‖ + ‖ec‖) * Real.log c - 2 * ‖eb‖ * Real.log 2 ≤ katoHeight ea eb ec a b c ∧
      katoHeight ea eb ec a b c ≤ (‖ea‖ + ‖eb‖ + ‖ec‖) * Real.log c := by
  have hb : 0 < b := lt_of_lt_of_le ha hle
  have hfin := finitePart_eq ea eb ec ha hb habc hab
  have hA : Real.log a ≤ Real.log c :=
    Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c))
  have hB : Real.log b ≤ Real.log c :=
    Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c))
  have hCB : Real.log c - Real.log b ≤ Real.log 2 := by
    have : (c : ℝ) ≤ 2 * b := by exact_mod_cast (by omega : c ≤ 2 * b)
    have h2 := Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) this
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hb.ne')] at h2
    linarith
  obtain ⟨lo, hi⟩ := arch_bounds ea eb ec hsum hA hB
  have neb := norm_nonneg eb
  unfold katoHeight archPart
  rw [hfin]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hCB neb]
  · nlinarith [mul_le_mul_of_nonneg_left hCB neb]

/-- Radical of n: the product of its prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- **Conductor step.** At a prime p, the valuation vector (v_p a, v_p b, v_p c) is non-constant
(i.e. N_p ≠ 0 modulo the diagonal) iff p ∣ abc. -/
theorem monodromy_nonconst_iff {a b c p : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (habc : a + b = c) (hab : Nat.Coprime a b) :
    ¬ (a.factorization p = b.factorization p ∧ b.factorization p = c.factorization p) ↔
      p ∣ a * b * c := by
  obtain ⟨hac, hbc⟩ := coprime_triple habc hab
  have hc : 0 < c := by omega
  have z : ∀ {x : ℕ}, ¬ p ∣ x → x.factorization p = 0 :=
    fun h => Nat.factorization_eq_zero_of_not_dvd h
  have pos : ∀ {x : ℕ}, 0 < x → p ∣ x → 0 < x.factorization p := fun hx h =>
    hp.factorization_pos_of_dvd hx.ne' h
  have two : ∀ {x y : ℕ}, Nat.Coprime x y → p ∣ x → ¬ p ∣ y := fun hxy hx hy =>
    hp.not_dvd_one (by rw [← hxy.gcd_eq_one]; exact Nat.dvd_gcd hx hy)
  constructor
  · intro h
    by_contra hd
    simp only [hp.dvd_mul, not_or] at hd
    exact h ⟨by rw [z hd.1.1, z hd.1.2], by rw [z hd.1.2, z hd.2]⟩
  · intro hd ⟨e1, e2⟩
    rcases (hp.dvd_mul.1 hd) with h | h
    · rcases hp.dvd_mul.1 h with h | h
      · have := pos ha h; rw [e1, z (two hab h)] at this; omega
      · have := pos hb h; rw [e2, z (two hbc h)] at this; omega
    · have := pos hc h; rw [← e2, z (two hbc.symm h)] at this; omega

/-- Conductor exponent at p: 1 if the monodromy is nonzero mod the diagonal, else 0. -/
noncomputable def condExp (a b c p : ℕ) : ℕ := by
  classical
  exact if a.factorization p = b.factorization p ∧ b.factorization p = c.factorization p
    then 0 else 1

/-- **Conductor = rad(abc).** -/
theorem conductor_eq_rad {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (habc : a + b = c) (hab : Nat.Coprime a b) :
    ∏ p ∈ (a * b * c).primeFactors, p ^ condExp a b c p = rad (a * b * c) := by
  classical
  unfold rad
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have := (monodromy_nonconst_iff hpr ha hb habc hab).2 hd
  simp [condExp, this]

/-- Log form: Σ_p log p · f_p = log rad(abc). -/
theorem log_conductor_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (habc : a + b = c) (hab : Nat.Coprime a b) :
    ∑ p ∈ (a * b * c).primeFactors, Real.log p * (condExp a b c p : ℝ) =
      Real.log (rad (a * b * c)) := by
  rw [← conductor_eq_rad ha hb habc hab, Nat.cast_prod,
    Real.log_prod (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_pow, Real.log_pow]; ring

end AbsoluteShtuka.KatoTriple
