import Mathlib

/-!
# AffineCarry: the carry cocycle of a+b=c and the affine quotient (round 2)

* `carry n x y = (x.val + y.val) / n` on `ZMod n` (the digit carry, 0 or 1).
* `carry_cocycle`: the 2-cocycle identity (as natural numbers).
* `not_coboundary_smul`: `u • carry` is a coboundary only for `u = 0` (n ≥ 2);
  so `[carry]` generates a faithful copy of `ZMod n` in H²(ℤ/n, ℤ/n) (non-split ℤ/n²).
* `carry_mul_equivariant`: exact integer identity
  `carry (α x) (α y) + g x + g y = α.val * carry x y + g (x+y)`, `g x = α.val*x.val / n`.
  Hence ×α multiplies the class by α (`carry_class_mul`), and the class is
  ×α-invariant iff α = 1 (`carry_class_invariant_iff`).
* Kummer globally: `log_choose_eq_sum_carries`: log C(a+b,a) = Σ_ℓ carries_ℓ(a,b) log ℓ.
* `dvd_choose_of_coprime`: gcd(a,c)=1 ⇒ c ∣ C(c,a): carries at ℓ ∣ c are ≥ v_ℓ(c)
  (`height_le_carries`) and always ≤ log_ℓ c (`carries_le_log`).
-/

namespace AffineCarry

open Finset

/-- The carry of adding the digits `x.val` and `y.val` in base `n`. -/
def carry (n : ℕ) (x y : ZMod n) : ℕ := (x.val + y.val) / n

variable {n : ℕ} [NeZero n]

lemma val_add_eq (x y : ZMod n) : x.val + y.val = (x + y).val + n * carry n x y := by
  rw [ZMod.val_add, carry]; exact (Nat.mod_add_div _ _).symm

lemma carry_le_one (x y : ZMod n) : carry n x y ≤ 1 := by
  unfold carry
  have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Nat.div_le_iff_le_mul_add_pred hn]; omega

lemma carry_eq_one_iff (x y : ZMod n) : carry n x y = 1 ↔ n ≤ x.val + y.val := by
  have h1 := carry_le_one x y
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  unfold carry at *
  constructor
  · intro h; by_contra h'; rw [not_le] at h'; rw [Nat.div_eq_of_lt h'] at h; exact absurd h (by norm_num)
  · intro h
    have h2 : 1 ≤ (x.val + y.val) / n := (Nat.le_div_iff_mul_le hn).2 (by rw [one_mul]; exact h)
    omega

/-- The 2-cocycle identity of the carry (exact, in ℕ). -/
theorem carry_cocycle (x y z : ZMod n) :
    carry n x y + carry n (x + y) z = carry n y z + carry n x (y + z) := by
  have h1 := val_add_eq x y
  have h2 := val_add_eq (x + y) z
  have h3 := val_add_eq y z
  have h4 := val_add_eq x (y + z)
  rw [add_assoc] at h2
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [mul_add, mul_add]; omega

lemma carry_one_right (x : ZMod n) (hn : 1 < n) :
    carry n x 1 = if x = -1 then 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have : Fact (1 < m + 2) := ⟨by omega⟩
  have hv1 : (1 : ZMod (m + 2)).val = 1 := ZMod.val_one _
  have hneg : (-1 : ZMod (m + 2)).val = m + 1 := ZMod.val_neg_one (m + 1)
  have hx := ZMod.val_lt x
  split_ifs with h
  · subst h; rw [carry_eq_one_iff, hv1, hneg]
  · have hne : x.val ≠ m + 1 := fun e => h (ZMod.val_injective _ (by rw [e, hneg]))
    have : carry (m + 2) x 1 ≠ 1 := by
      intro h1; rw [carry_eq_one_iff, hv1] at h1; omega
    have := carry_le_one x (1 : ZMod (m + 2)); omega

/-- `u · carry` is a coboundary only when `u = 0`. In particular the carry cocycle is not a
coboundary: the extension `0 → ℤ/n → ℤ/n² → ℤ/n → 0` does not split. -/
theorem not_coboundary_smul (hn : 1 < n) (u : ZMod n) (f : ZMod n → ZMod n)
    (hf : ∀ x y, u * (carry n x y : ZMod n) = f x + f y - f (x + y)) : u = 0 := by
  have hsum : ∑ x : ZMod n, u * (carry n x 1 : ZMod n) = ∑ x : ZMod n, (f x + f 1 - f (x + 1)) :=
    Finset.sum_congr rfl (fun x _ => hf x 1)
  have hL : ∑ x : ZMod n, u * (carry n x 1 : ZMod n) = u := by
    simp_rw [carry_one_right _ hn]
    simp
  have hshift : ∑ x : ZMod n, f (x + 1) = ∑ x : ZMod n, f x :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  have hR : ∑ x : ZMod n, (f x + f 1 - f (x + 1)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, ZMod.natCast_self]
    ring
  rw [← hL, hsum, hR]

theorem carry_not_coboundary (hn : 1 < n) :
    ¬ ∃ f : ZMod n → ZMod n, ∀ x y, (carry n x y : ZMod n) = f x + f y - f (x + y) := by
  rintro ⟨f, hf⟩
  have h0 := not_coboundary_smul hn 1 f (fun x y => by rw [one_mul]; exact hf x y)
  have : Fact (1 < n) := ⟨hn⟩
  exact (one_ne_zero (α := ZMod n)) h0

/-- Equivariance under `×α`, as an exact identity in ℕ. -/
theorem carry_mul_equivariant (α x y : ZMod n) :
    carry n (α * x) (α * y) + α.val * x.val / n + α.val * y.val / n
      = α.val * carry n x y + α.val * (x + y).val / n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have e1 : α.val * x.val = (α * x).val + n * (α.val * x.val / n) := by
    rw [ZMod.val_mul]; exact (Nat.mod_add_div _ _).symm
  have e2 : α.val * y.val = (α * y).val + n * (α.val * y.val / n) := by
    rw [ZMod.val_mul]; exact (Nat.mod_add_div _ _).symm
  have e3 : α.val * (x + y).val = (α * (x + y)).val + n * (α.val * (x + y).val / n) := by
    rw [ZMod.val_mul]; exact (Nat.mod_add_div _ _).symm
  have c1 := val_add_eq x y
  have c2 := val_add_eq (α * x) (α * y)
  rw [← mul_add] at c2
  have : α.val * (x.val + y.val) = α.val * (x + y).val + n * (α.val * carry n x y) := by
    rw [c1]; ring
  apply Nat.eq_of_mul_eq_mul_left hn
  simp only [mul_add]
  nlinarith [this]

/-- The pull-back of the carry class along `×α` is `α` times the class (mod a coboundary). -/
theorem carry_class_mul (α : ZMod n) :
    ∃ g : ZMod n → ZMod n, ∀ x y,
      (carry n (α * x) (α * y) : ZMod n) = α * carry n x y + (g (x + y) - g x - g y) := by
  refine ⟨fun x => ((α.val * x.val / n : ℕ) : ZMod n), fun x y => ?_⟩
  have h := congrArg (fun m : ℕ => (m : ZMod n)) (carry_mul_equivariant α x y)
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id] at h
  linear_combination h

/-- The carry class is invariant under `×α` iff `α = 1`. -/
theorem carry_class_invariant_iff (hn : 1 < n) (α : ZMod n) :
    (∃ f : ZMod n → ZMod n, ∀ x y,
      (carry n (α * x) (α * y) : ZMod n) = carry n x y + (f x + f y - f (x + y))) ↔ α = 1 := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := carry_class_mul α
    have := not_coboundary_smul hn (α - 1) (fun x => f x + g x) (fun x y => by
      have h1 := hf x y; have h2 := hg x y
      linear_combination h1 - h2)
    exact sub_eq_zero.mp this
  · rintro rfl; exact ⟨fun _ => 0, fun x y => by simp⟩

/-! ## Kummer: carries in base ℓ, globally -/

/-- Number of carries when adding `a` and `b` in base `ℓ` (Kummer's count). -/
def carries (ℓ a b : ℕ) : ℕ :=
  #{i ∈ Ico 1 (Nat.log ℓ (b + a) + 1) | ℓ ^ i ≤ a % ℓ ^ i + b % ℓ ^ i}

theorem kummer {ℓ : ℕ} (hℓ : ℓ.Prime) (a b : ℕ) :
    (Nat.choose (b + a) a).factorization ℓ = carries ℓ a b :=
  Nat.factorization_choose' hℓ (Nat.lt_add_one _)

/-- The global identity: Σ_ℓ carries_ℓ(a,b)·log ℓ = log C(a+b, a). -/
theorem log_choose_eq_sum_carries (a b : ℕ) :
    Real.log (Nat.choose (b + a) a) =
      ∑ ℓ ∈ (Nat.choose (b + a) a).primeFactors, (carries ℓ a b : ℝ) * Real.log ℓ := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
  rw [kummer (Nat.prime_of_mem_primeFactors hℓ)]

/-- Carries vanish off the prime support of C(a+b,a); in particular for ℓ > a+b. -/
theorem carries_eq_zero_of_not_mem {ℓ a b : ℕ} (hℓ : ℓ.Prime)
    (h : ℓ ∉ (Nat.choose (b + a) a).primeFactors) : carries ℓ a b = 0 := by
  rw [← kummer hℓ]; exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
    h (Nat.mem_primeFactors.2 ⟨hℓ, hd, (Nat.choose_pos (Nat.le_add_left a b)).ne'⟩))

/-- Upper bound: carries_ℓ ≤ log_ℓ c (number of base-ℓ digits). -/
theorem carries_le_log {ℓ : ℕ} (hℓ : ℓ.Prime) (a b : ℕ) :
    carries ℓ a b ≤ Nat.log ℓ (b + a) := by
  rw [← kummer hℓ]; exact Nat.factorization_choose_le_log

/-- gcd(a,c) = 1, 0 < a ≤ c ⇒ c ∣ C(c,a). -/
theorem dvd_choose_of_coprime {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (hcop : Nat.Coprime c a) :
    c ∣ Nat.choose c a := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq c' a'
  have : c' + 1 ∣ Nat.choose (c' + 1) (a' + 1) * (a' + 1) := ⟨_, h.symm⟩
  exact hcop.dvd_of_dvd_mul_right this

/-- Carries at ℓ ∣ c see the full iterate v_ℓ(c) (height), not the indicator (radical). -/
theorem height_le_carries {ℓ a b : ℕ} (hℓ : ℓ.Prime) (ha : 0 < a) (hcop : Nat.Coprime (b + a) a) :
    (b + a).factorization ℓ ≤ carries ℓ a b := by
  rw [← kummer hℓ]
  exact (Nat.factorization_le_iff_dvd (by omega) (Nat.choose_pos (by omega)).ne').2
    (dvd_choose_of_coprime ha (by omega) hcop) ℓ

/-- Global: log c ≤ Σ_{ℓ} carries_ℓ log ℓ = log C(c,a). -/
theorem log_le_log_choose {a b : ℕ} (ha : 0 < a) (hcop : Nat.Coprime (b + a) a) :
    Real.log (b + a : ℕ) ≤ Real.log (Nat.choose (b + a) a) := by
  apply Real.log_le_log (by exact_mod_cast (show 0 < b + a by omega))
  exact_mod_cast Nat.le_of_dvd (Nat.choose_pos (by omega)) (dvd_choose_of_coprime ha (by omega) hcop)

/-! ## The affine involution λ ↦ 1−λ, the a = 1 family, and the support sum -/

/-- Carries are symmetric: the affine involution a/c ↦ b/c = 1 − a/c preserves them. -/
theorem carries_comm {ℓ : ℕ} (hℓ : ℓ.Prime) (a b : ℕ) : carries ℓ a b = carries ℓ b a := by
  rw [← kummer hℓ, ← kummer hℓ, add_comm a b, Nat.choose_symm_add]

/-- For a = 1 the carries ARE the height: carries_ℓ(1,b) = v_ℓ(b+1) at every prime ℓ.
So no inequality can force a carry at a prime ℓ ∤ abc (e.g. 1 + 8 = 9). -/
theorem carries_one {ℓ : ℕ} (hℓ : ℓ.Prime) (b : ℕ) : carries ℓ 1 b = (b + 1).factorization ℓ := by
  rw [← kummer hℓ, Nat.choose_one_right]

theorem carries_one_eq_zero_of_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) (b : ℕ) (h : ¬ ℓ ∣ b + 1) :
    carries ℓ 1 b = 0 := by
  rw [carries_one hℓ]; exact Nat.factorization_eq_zero_of_not_dvd h

/-- Support sum ≥ height: log c ≤ Σ_{ℓ ∣ c} carries_ℓ(a,b) · log ℓ (gcd(a,c) = 1). -/
theorem log_le_support_carries {a b : ℕ} (ha : 0 < a) (hcop : Nat.Coprime (b + a) a) :
    Real.log (b + a : ℕ) ≤
      ∑ ℓ ∈ (b + a).primeFactors, (carries ℓ a b : ℝ) * Real.log ℓ := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
  have hp := Nat.prime_of_mem_primeFactors hℓ
  have := height_le_carries (a := a) (b := b) hp ha hcop
  have hlog : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hlog

/-- Any rad-shaped bound on the support carries already implies the abc-shaped bound
on log c: the carry form is at least as strong as abc (restatement direction). -/
theorem carryRad_implies_heightRad {a b : ℕ} (ha : 0 < a) (hcop : Nat.Coprime (b + a) a)
    (K R C : ℝ)
    (h : ∑ ℓ ∈ (b + a).primeFactors, (carries ℓ a b : ℝ) * Real.log ℓ ≤ K * R + C) :
    Real.log (b + a : ℕ) ≤ K * R + C :=
  (log_le_support_carries ha hcop).trans h

/-- Upper sandwich: Σ_{ℓ ∈ S} carries_ℓ · log ℓ ≤ #S · log c, for any finite set S of primes. -/
theorem support_carries_le_card_mul_log {a b : ℕ} (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (hc : 0 < b + a) :
    ∑ ℓ ∈ S, (carries ℓ a b : ℝ) * Real.log ℓ ≤ S.card * Real.log (b + a : ℕ) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
  have hp := hS ℓ hℓ
  have h1 := carries_le_log hp a b
  have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hp.one_lt
  have hlog : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ1.le
  have hpow : ((ℓ ^ Nat.log ℓ (b + a) : ℕ) : ℝ) ≤ ((b + a : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self ℓ hc.ne'
  calc (carries ℓ a b : ℝ) * Real.log ℓ ≤ (Nat.log ℓ (b + a) : ℝ) * Real.log ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hlog
    _ = Real.log ((ℓ ^ Nat.log ℓ (b + a) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
    _ ≤ Real.log ((b + a : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast pow_pos hp.pos _) hpow

end AffineCarry

#print axioms AffineCarry.carry_cocycle
#print axioms AffineCarry.not_coboundary_smul
#print axioms AffineCarry.carry_not_coboundary
#print axioms AffineCarry.carry_mul_equivariant
#print axioms AffineCarry.carry_class_mul
#print axioms AffineCarry.carry_class_invariant_iff
#print axioms AffineCarry.kummer
#print axioms AffineCarry.log_choose_eq_sum_carries
#print axioms AffineCarry.carries_eq_zero_of_not_mem
#print axioms AffineCarry.carries_le_log
#print axioms AffineCarry.dvd_choose_of_coprime
#print axioms AffineCarry.height_le_carries
#print axioms AffineCarry.log_le_log_choose
#print axioms AffineCarry.carries_comm
#print axioms AffineCarry.carries_one
#print axioms AffineCarry.carries_one_eq_zero_of_not_dvd
#print axioms AffineCarry.log_le_support_carries
#print axioms AffineCarry.carryRad_implies_heightRad
#print axioms AffineCarry.support_carries_le_card_mul_log
