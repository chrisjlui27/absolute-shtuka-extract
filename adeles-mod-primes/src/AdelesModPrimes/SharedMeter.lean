import Mathlib

/-!
# SharedMeter: one law shared by all primes (round 2, slug `shared-meter`)

Memo: `research/adeles-mod-primes/round2/shared-meter/shared-meter-memo.md`.

Clause 3 "primes orthogonal" was posed in round 1 as `F_shared = F_sum`.  It fails:

* untruncated (cost `∑_ℓ log ℓ · v_ℓ`), two primes already make the shared meter `+∞`;
* truncated to the fibre `Ẑ/NẐ` (cost `log gcd(entry, N)`), the shared meter is
  `≥ log N − max_ℓ log ℓ^{k_ℓ}` (height-shaped), against the per-prime sum `≈ ½ log rad N`.

Lean pieces (combinatorial core; the tensor/basis set-up is in the memo):

* `shift_cells_disjoint` : the cells `a + b = c + s` (one "shift class" per prime) are
  disjoint for distinct shifts `s`;
* `expectation_ge_of_pointwise` : a probability law pays at least any pointwise lower bound;
* `cost_ge_of_cheap_at_most_one` : if each cell is cheap at most at one prime, its shared cost
  is `≥ ∑ K − max K`;
* `two_prime_cell_cost` : the explicit two-prime basis `shift + p^M`, `id + q^M`:
  every cell costs `≥ M · min(log p, log q)` (so the untruncated shared meter is unbounded);
* `crt_haar_product` : finite CRT step — the uniform (Haar) measure on `ℤ/mn` is the product
  of the uniform measures on `ℤ/m` and `ℤ/n` (`m, n` coprime).
-/

open Finset BigOperators

namespace SharedMeter

/-- Shift classes are disjoint: a cell `(a,b,c)` of the addition tensor of `ℤ/N` lies in the
cheap set `{a + b = c + s}` for at most one shift `s`. -/
theorem shift_cells_disjoint {N : ℕ} (a b c s s' : ZMod N)
    (h : a + b = c + s) (h' : a + b = c + s') : s = s' := by
  have := h.symm.trans h'
  exact add_left_cancel this

/-- A probability law pays at least any pointwise lower bound of the cost. -/
theorem expectation_ge_of_pointwise {X : Type*} [Fintype X] (P w : X → ℝ) (m : ℝ)
    (hP : ∀ x, 0 ≤ P x) (hsum : ∑ x, P x = 1) (hw : ∀ x, m ≤ w x) :
    m ≤ ∑ x, P x * w x := by
  calc m = ∑ x, P x * m := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ x, P x * w x := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hw x) (hP x)

/-- Shared cost of one cell.  Primes `t ∈ T` carry weight `K t ≥ 0`; the local cost `c t` equals
`K t` except at the prime(s) where the cell is cheap (local cost `≥ 0` there).  If the cell is cheap
at most at one prime, then the shared cost `∑_t c t` is at least `∑ K − Kmax`. -/
theorem cost_ge_of_cheap_at_most_one {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (K c : ι → ℝ) (Kmax : ℝ) (hKmax0 : 0 ≤ Kmax) (hKmax : ∀ t ∈ T, K t ≤ Kmax)
    (hc0 : ∀ t ∈ T, 0 ≤ c t)
    (cheap : ι → Prop) (hcK : ∀ t ∈ T, ¬ cheap t → c t = K t)
    (hone : ∀ t ∈ T, ∀ t' ∈ T, cheap t → cheap t' → t = t') :
    (∑ t ∈ T, K t) - Kmax ≤ ∑ t ∈ T, c t := by
  by_cases hex : ∃ t0 ∈ T, cheap t0
  · obtain ⟨t0, ht0, hch⟩ := hex
    have hsplitK := Finset.add_sum_erase T K ht0
    have hsplitc := Finset.add_sum_erase T c ht0
    have hrest : ∑ t ∈ T.erase t0, c t = ∑ t ∈ T.erase t0, K t := by
      apply Finset.sum_congr rfl
      intro t ht
      have htT := Finset.mem_of_mem_erase ht
      have hne := Finset.ne_of_mem_erase ht
      apply hcK t htT
      intro hct; exact hne (hone t htT t0 ht0 hct hch)
    have := hKmax t0 ht0
    have := hc0 t0 ht0
    linarith
  · push Not at hex
    have : ∑ t ∈ T, c t = ∑ t ∈ T, K t :=
      Finset.sum_congr rfl fun t ht => hcK t ht (hex t ht)
    linarith

/-- Truncated shared meter, lower bound: if every cell is cheap at most at one prime (e.g. by
`shift_cells_disjoint`), every probability law has shared cost `≥ ∑ K − Kmax`
(with `K ℓ = k_ℓ log ℓ`, this is `log N − max_ℓ log ℓ^{k_ℓ}`). -/
theorem shared_law_cost_ge {X ι : Type*} [Fintype X] [DecidableEq ι] (T : Finset ι)
    (K : ι → ℝ) (Kmax : ℝ) (hKmax0 : 0 ≤ Kmax) (hKmax : ∀ t ∈ T, K t ≤ Kmax)
    (c : ι → X → ℝ) (hc0 : ∀ t ∈ T, ∀ x, 0 ≤ c t x)
    (cheap : ι → X → Prop) (hcK : ∀ t ∈ T, ∀ x, ¬ cheap t x → c t x = K t)
    (hone : ∀ x, ∀ t ∈ T, ∀ t' ∈ T, cheap t x → cheap t' x → t = t')
    (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hsum : ∑ x, P x = 1) :
    (∑ t ∈ T, K t) - Kmax ≤ ∑ x, P x * ∑ t ∈ T, c t x :=
  expectation_ge_of_pointwise P _ _ hP hsum fun x =>
    cost_ge_of_cheap_at_most_one T K (fun t => c t x) Kmax hKmax0 hKmax
      (fun t ht => hc0 t ht x) (fun t => cheap t x) (fun t ht => hcK t ht x) (hone x)

/-- `v_p(p^M) = M` and `v_p(1 + p^M) = 0` (Mathlib now writes `v_p` as `multiplicity p`) for `M ≥ 1`: the entries of `δ + p^M`. -/
theorem padicVal_entry (p M : ℕ) [hp : Fact p.Prime] (hM : 1 ≤ M) :
    multiplicity p (0 + p ^ M) = M ∧ multiplicity p (1 + p ^ M) = 0 := by
  refine ⟨by simp [Nat.multiplicity_prime_pow (p := p) M], ?_⟩
  apply multiplicity_eq_zero_of_not_dvd
  intro h
  have h2 : p ∣ p ^ M := dvd_pow_self p (by omega)
  have : p ∣ 1 := (Nat.dvd_add_right h2).mp (by simpa [add_comm] using h)
  exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)

/-- **Untruncated shared meter is unbounded (two primes).**  Basis at `p`: leg 3 = shift `+ p^M`
(entry `[l = c+1] + p^M`); basis at `q`: leg 3 = identity `+ q^M` (entry `[l = c] + q^M`).
For `N ≥ 2` every cell `(c, l)` has shared cost `≥ M · min (log p) (log q)`. -/
theorem two_prime_cell_cost {N : ℕ} [Fact (1 < N)] (p q M : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hM : 1 ≤ M) (c l : ZMod N) :
    (M : ℝ) * min (Real.log p) (Real.log q) ≤
      (multiplicity p ((if l = c + 1 then 1 else 0) + p ^ M) : ℝ) * Real.log p +
      (multiplicity q ((if l = c then 1 else 0) + q ^ M) : ℝ) * Real.log q := by
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
  have hM0 : (0:ℝ) ≤ M := by positivity
  have hne : ¬ (l = c + 1 ∧ l = c) := by
    rintro ⟨h1, h2⟩
    rw [h2] at h1
    have : (1 : ZMod N) = 0 := by
      have := congrArg (fun z => z - c) h1; simpa using this.symm
    exact one_ne_zero this
  by_cases h1 : l = c + 1
  · have h2 : ¬ l = c := fun h => hne ⟨h1, h⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_right_iff.mpr (fun h => absurd h h2), (padicVal_entry q M hM).1]
    have : min (Real.log p) (Real.log q) ≤ Real.log q := min_le_right _ _
    have hv : (0:ℝ) ≤ (multiplicity p (1 + p ^ M) : ℝ) * Real.log p := by positivity
    nlinarith
  · simp only [h1, ite_false]
    rw [(padicVal_entry p M hM).1]
    have : min (Real.log p) (Real.log q) ≤ Real.log p := min_le_left _ _
    have hv : (0:ℝ) ≤ (multiplicity q ((if l = c then 1 else 0) + q ^ M) : ℝ) * Real.log q := by
      positivity
    nlinarith

/-- **Finite CRT step (product Haar).** For coprime `m, n` the uniform measure on `ℤ/mn` is the
product of the uniform measures on `ℤ/m` and `ℤ/n`: a product test function integrates to the
product of the integrals. -/
theorem crt_haar_product (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n)
    (f : ZMod m → ℝ) (g : ZMod n → ℝ) :
    ∑ x : ZMod (m * n), f (ZMod.castHom (dvd_mul_right m n) (ZMod m) x) *
        g (ZMod.castHom (dvd_mul_left n m) (ZMod n) x) =
      (∑ a, f a) * (∑ b, g b) := by
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  exact Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv _ _ (fun x => by
    show _ = f (ZMod.cast x : ZMod m × ZMod n).1 * g (ZMod.cast x : ZMod m × ZMod n).2
    rw [Prod.fst_zmod_cast, Prod.snd_zmod_cast]; rfl)

end SharedMeter

#print axioms SharedMeter.shift_cells_disjoint
#print axioms SharedMeter.expectation_ge_of_pointwise
#print axioms SharedMeter.cost_ge_of_cheap_at_most_one
#print axioms SharedMeter.shared_law_cost_ge
#print axioms SharedMeter.padicVal_entry
#print axioms SharedMeter.two_prime_cell_cost
#print axioms SharedMeter.crt_haar_product
