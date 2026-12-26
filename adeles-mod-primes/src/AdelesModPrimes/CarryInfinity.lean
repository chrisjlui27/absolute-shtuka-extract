import Mathlib
import AdelesModPrimes.EpsTemplate
import AdelesModPrimes.DeltaWronskian
import AdelesModPrimes.DeltaInfinity

/-!
# CarryInfinity (round 5, slug `carry-infinity`)

Part 1 (carry-relaxed leg invariance `W(x,x+y) = W(x,y) − x·C(x,y)`):
* `unit_carry_witness`: `W x y = y`, carry `C ≡ −1`, second-slot truncation: a bounded carry
  suffices (round 4: carry `0` is impossible).
* `third_leg_iff_carry_dvd`, `carry_ge_cofactor`: the third-leg truncation `drad(x+y) ∣ W(x,y)`
  holds iff `drad(x+y) ∣ C(x,y)`; a nonzero carry is at least the cofactor of the sum.
* `carry_total_lower`, `carry_total_lower_gen`: forced total carry along `x = 1`.
* `entropy_carry_one_ge_log`: the `δ_∞` entropy carry at `a = 1` is `≥ log c`.

Part 2 (exact-residue gluing `W ≡ W3_q (mod q^{v_q(abc)})`):
* `res_b`, `res_c`: local residues at `a = 1` are `−b/q`, `−c/q` (no Fermat quotient).
* `assemble`, `exactGlue_one`, `exactGlue_one_class`: `W ≡ bc(σ_c − σ_b) (mod bc)`.
* `mersenne_factor_ge`, `mersenne_sigma_small`, `crt_lower`, `exactGlue_mersenne`:
  on `1 + (2^n − 1) = 2^n` (n prime ≥ 3) every exact-glue `W` has `|W| ≳ abc/4`.
* `exactGlue_fails`: for every `ε < 1`, `K`, the exact-glue size field fails (unconditional).
-/

namespace AdelesModPrimes.CarryInfinity

open Finset
open AdelesModPrimes.MasonTemplate (radZ radZ_dvd)
open AdelesModPrimes.EpsTemplate (radZ_two_pow)

/-! ## Part 1: carry-relaxed leg invariance -/

/-- A unit carry suffices: `W x y = y` is leg-invariant up to the carry `C ≡ -1`,
truncating in the second slot, and nonzero off `y = 0`. -/
theorem unit_carry_witness :
    (∀ x y : ℤ, (fun _ y : ℤ => y) x (x + y) = (fun _ y : ℤ => y) x y - x * (-1)) ∧
    (∀ x y : ℤ, y / radZ y ∣ (fun _ y : ℤ => y) x y) ∧
    (∀ y : ℤ, y ≠ 0 → (fun _ y : ℤ => y) 1 y ≠ 0) := by
  refine ⟨fun x y => by ring, fun x y => Int.ediv_dvd_of_dvd (radZ_dvd y), fun y hy => hy⟩

/-- Third leg ⇔ carry divisibility. If `W' = W − x·C`, `d ∣ W'` and `d` is coprime to `x`
then `d ∣ W ↔ d ∣ C`. With `W' = W(x,x+y)`, `d = drad(x+y)`: the cofactor of the sum
divides `W(x,y)` iff it divides the carry. -/
theorem third_leg_iff_carry_dvd {W W' x C d : ℤ} (hrel : W' = W - x * C) (hd' : d ∣ W')
    (hcop : IsCoprime d x) : d ∣ W ↔ d ∣ C := by
  have hW : W = W' + x * C := by rw [hrel]; ring
  constructor
  · intro h
    have : d ∣ x * C := by
      have := dvd_sub h hd'; rwa [hW, add_sub_cancel_left] at this
    exact hcop.dvd_of_dvd_mul_left this
  · intro h; rw [hW]; exact dvd_add hd' (dvd_mul_of_dvd_right h x)

/-- So a nonzero carry is at least the cofactor of the sum. -/
theorem carry_ge_cofactor {W W' x C d : ℤ} (hrel : W' = W - x * C) (hd' : d ∣ W')
    (hcop : IsCoprime d x) (hd : d ∣ W) (hC : C ≠ 0) : |d| ≤ |C| := by
  have := (third_leg_iff_carry_dvd hrel hd' hcop).1 hd
  exact Int.le_of_dvd (abs_pos.mpr hC) ((abs_dvd_abs _ _).2 this)

/-- Telescoping along `x = 1`. -/
theorem telescope_one (W C : ℤ → ℤ → ℤ) (hleg : ∀ x y, W x (x + y) = W x y - x * C x y)
    (m : ℕ) : W 1 (1 + m) = W 1 1 - ∑ k ∈ range m, C 1 (1 + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := hleg 1 (1 + m)
    rw [sum_range_succ]
    have e : (1 : ℤ) + ((m + 1 : ℕ) : ℤ) = 1 + (1 + m) := by push_cast; ring
    rw [e, h, ih]; ring

/-- **Forced total carry along `x = 1` (lower bound).** Leg relation with carry `C` and
second-slot truncation: if `W(1, 2^n) ≠ 0` then the carries on `[1, 2^n)` total at least
`2^(n-1) − |W(1,1)|`. With `unit_carry_witness` (total `2^n − 1`) this is sharp up to a
factor 2: the forced archimedean carry is `Θ(Y)` on `[1, Y]`, i.e. `O(1)` per step. -/
theorem carry_total_lower (W C : ℤ → ℤ → ℤ) (hleg : ∀ x y, W x (x + y) = W x y - x * C x y)
    (hdvd : ∀ y, y / radZ y ∣ W 1 y) {n : ℕ} (hn : n ≠ 0) (hne : W 1 (2 ^ n) ≠ 0) :
    (2 : ℤ) ^ (n - 1) ≤ |W 1 1| + ∑ k ∈ range (2 ^ n - 1), |C 1 (1 + k)| := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have tel := telescope_one W C hleg (2 ^ n - 1)
  have e : (1 : ℤ) + ((2 ^ n - 1 : ℕ) : ℤ) = 2 ^ n := by push_cast [Nat.cast_sub hpos]; ring
  rw [e] at tel
  have hd := hdvd ((2 : ℤ) ^ n)
  rw [radZ_two_pow hn] at hd
  have e2 : (2 : ℤ) ^ n / 2 = 2 ^ (n - 1) := by
    have : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ) ≠ 0)]
  rw [e2] at hd
  have h1 : (2 : ℤ) ^ (n - 1) ≤ |W 1 (2 ^ n)| := by
    have := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).2 hd); simpa using this
  have h2 : |W 1 (2 ^ n)| ≤ |W 1 1| + ∑ k ∈ range (2 ^ n - 1), |C 1 (1 + k)| := by
    rw [tel]
    calc |W 1 1 - ∑ k ∈ range (2 ^ n - 1), C 1 (1 + k)|
        ≤ |W 1 1| + |∑ k ∈ range (2 ^ n - 1), C 1 (1 + k)| := abs_sub _ _
      _ ≤ _ := by gcongr; exact abs_sum_le_sum_abs _ _
  linarith


/-- **Generic forced-carry bound along `x = 1`.** If any `d` divides `W(1, y) ≠ 0`, the carries
on `[1, y)` total at least `|d| − |W(1,1)|`. With full truncation take
`d = drad(y)·drad(y+1)`; at `y = 9^{2^k} − 1` this is `≥ 2^{k+2}·3^{2^{k+1}−1} ≍ y·log y`
(paper, using `DeltaWronskian.two_pow_dvd_nine`): the entropy-carry scale. -/
theorem carry_total_lower_gen (W C : ℤ → ℤ → ℤ) (hleg : ∀ x y, W x (x + y) = W x y - x * C x y)
    {y : ℕ} (hy : 1 ≤ y) {d : ℤ} (hd : d ∣ W 1 y) (hne : W 1 y ≠ 0) :
    |d| ≤ |W 1 1| + ∑ k ∈ range (y - 1), |C 1 (1 + k)| := by
  have tel := telescope_one W C hleg (y - 1)
  have e : (1 : ℤ) + ((y - 1 : ℕ) : ℤ) = y := by push_cast [Nat.cast_sub hy]; ring
  rw [e] at tel
  have h1 : |d| ≤ |W 1 y| := Int.le_of_dvd (abs_pos.mpr hne) ((abs_dvd_abs _ _).2 hd)
  have h2 : |W 1 (y : ℤ)| ≤ |W 1 1| + ∑ k ∈ range (y - 1), |C 1 (1 + k)| := by
    rw [tel]
    calc |W 1 1 - ∑ k ∈ range (y - 1), C 1 (1 + k)|
        ≤ |W 1 1| + |∑ k ∈ range (y - 1), C 1 (1 + k)| := abs_sub _ _
      _ ≤ _ := by gcongr; exact abs_sum_le_sum_abs _ _
  linarith

/-- The entropy carry of `δ_∞ = x log|x|` at `a = 1` is at least `log c`: it overpays the
forced `O(1)` carry by a factor `log c` (the Kummer carry at `a = 1` is `log C(c,1) = log c`). -/
theorem entropy_carry_one_ge_log {b : ℝ} (hb : 0 < b) :
    Real.log (1 + b) ≤ DeltaInfinity.dInf (1 + b) - DeltaInfinity.dInf 1 - DeltaInfinity.dInf b := by
  unfold DeltaInfinity.dInf
  have h1 : 0 < 1 + b := by linarith
  rw [abs_of_pos h1, abs_of_pos hb]
  simp only [abs_one, Real.log_one, mul_zero, sub_zero]
  have : Real.log b ≤ Real.log (1 + b) := Real.log_le_log hb (by linarith)
  nlinarith

/-! ## Part 2: exact-residue gluing -/

/-- Buium's δ_q, without a primality instance (definitionally `DeltaWronskian.delta`). -/
def deltaB (q : ℕ) (x : ℤ) : ℤ := (x - x ^ q) / q

/-- The per-prime triple Wronskian `W3_q(a,b) = a δ_q(−b) + b δ_q(a)`. -/
def W3B (q : ℕ) (a b : ℤ) : ℤ := a * deltaB q (-b) + b * deltaB q a

theorem W3B_eq (q : ℕ) [Fact q.Prime] (a b : ℤ) : W3B q a b = DeltaWronskian.W3 q a b := by
  simp only [W3B, deltaB, DeltaWronskian.W3, DeltaWronskian.wr, DeltaWronskian.delta]; ring

/-- **Exact-residue glue**: `W ≡ W3_q(a,b) (mod q^{v_q(abc)})` at every `q ∣ abc`. -/
def ExactGlue (a b : ℕ) (W : ℤ) : Prop :=
  ∀ q ∈ (a * b * (a + b)).primeFactors,
    (q : ℤ) ^ ((a * b * (a + b)).factorization q) ∣ W - W3B q a b

lemma deltaB_one (q : ℕ) : deltaB q 1 = 0 := by simp [deltaB]

lemma q_mul_deltaB {q : ℕ} {x : ℤ} (h : (q : ℤ) ∣ x - x ^ q) : (q : ℤ) * deltaB q x = x - x ^ q :=
  Int.mul_ediv_cancel' h

/-- cancel one `q` -/
lemma pow_dvd_of_mul {q : ℕ} (hq : q ≠ 0) {k : ℕ} {X : ℤ} (h : (q : ℤ) ^ (k + 1) ∣ q * X) :
    (q : ℤ) ^ k ∣ X := by
  rw [pow_succ'] at h
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hq)).1 h

/-- **Residue at `q ∣ b` (a = 1).** `W3_q(1,b) ≡ −b/q (mod q^k)` when `q^k ∣ b`, `k ≥ 1`. -/
theorem res_b {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) {b : ℤ} (hb : (q : ℤ) ^ k ∣ b) :
    (q : ℤ) ^ k ∣ W3B q 1 b + b / q := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hqb : (q : ℤ) ∣ b := (dvd_pow_self _ (by omega)).trans hb
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hdiv : (q : ℤ) ∣ -b - (-b) ^ q :=
    dvd_sub (dvd_neg.2 hqb) (dvd_pow (dvd_neg.2 hqb) (by omega))
  apply pow_dvd_of_mul hq0
  have e : (q : ℤ) * (W3B q 1 b + b / q) = -(-b) ^ q := by
    simp only [W3B, deltaB_one, mul_zero, add_zero, one_mul, mul_add]
    rw [q_mul_deltaB hdiv, Int.mul_ediv_cancel' hqb]; ring
  rw [e, dvd_neg]
  have h1 : ((q : ℤ) ^ k) ^ q ∣ (-b) ^ q := pow_dvd_pow_of_dvd (dvd_neg.2 hb) q
  rw [← pow_mul] at h1
  refine (pow_dvd_pow _ ?_).trans h1
  have : 2 ≤ q := hq.two_le
  nlinarith

/-- **Residue at `q ∣ c` (a = 1, b = c − 1).** `W3_q(1, c−1) ≡ −c/q (mod q^k)` when `q^k ∣ c`. -/
theorem res_c {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) {c : ℤ} (hc : (q : ℤ) ^ k ∣ c) :
    (q : ℤ) ^ k ∣ W3B q 1 (c - 1) + c / q := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hqc : (q : ℤ) ∣ c := (dvd_pow_self _ (by omega)).trans hc
  have hneg : -(c - 1) = 1 - c := by ring
  -- q^{k+1} ∣ (1-c)^q - 1 via the geometric sum
  have hgeo : (q : ℤ) ^ (k + 1) ∣ (1 - c) ^ q - 1 := by
    have hs : (q : ℤ) ∣ ∑ i ∈ range q, (1 - c) ^ i * (1 : ℤ) ^ (q - 1 - i) := by
      apply dvd_geom_sum₂_self
      have : (1 - c) - 1 = -c := by ring
      rw [this]; exact dvd_neg.2 hqc
    have hg := geom_sum₂_mul (1 - c) (1 : ℤ) q
    rw [one_pow] at hg
    rw [← hg, pow_succ']
    exact mul_dvd_mul hs (by rw [show (1 - c) - 1 = -c by ring]; exact dvd_neg.2 hc)
  have hdiv : (q : ℤ) ∣ (1 - c) - (1 - c) ^ q := by
    have h1 : (q : ℤ) ∣ (1 - c) ^ q - 1 := (dvd_pow_self _ (by omega)).trans hgeo
    have : (1 - c) - (1 - c) ^ q = -c - ((1 - c) ^ q - 1) := by ring
    rw [this]; exact dvd_sub (dvd_neg.2 hqc) h1
  apply pow_dvd_of_mul hq0
  have e : (q : ℤ) * (W3B q 1 (c - 1) + c / q) = -((1 - c) ^ q - 1) := by
    simp only [W3B, deltaB_one, mul_zero, add_zero, one_mul, mul_add, hneg]
    rw [q_mul_deltaB hdiv, Int.mul_ediv_cancel' hqc]; ring
  rw [e, dvd_neg]; exact hgeo

/-- **CRT assembly.** If at every `q ∣ m` the glue holds mod `q^{v_q m}` and the local residue
is `−m/q`, then `m ∣ W + Σ_{q ∣ m} m/q`. -/
theorem assemble {m : ℕ} (hm : m ≠ 0) (W : ℤ) (R : ℕ → ℤ)
    (hglue : ∀ q ∈ m.primeFactors, (q : ℤ) ^ (m.factorization q) ∣ W - R q)
    (hres : ∀ q ∈ m.primeFactors, (q : ℤ) ^ (m.factorization q) ∣ R q + (m / q : ℕ)) :
    (m : ℤ) ∣ W + ((∑ q ∈ m.primeFactors, m / q : ℕ) : ℤ) := by
  set X := W + ((∑ q ∈ m.primeFactors, m / q : ℕ) : ℤ) with hX
  have local_ : ∀ q ∈ m.primeFactors, (q : ℤ) ^ (m.factorization q) ∣ X := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have others : ∀ q' ∈ m.primeFactors.erase q, q ^ (m.factorization q) ∣ m / q' := by
      intro q' hq'
      have hne := Finset.ne_of_mem_erase hq'
      have hq'p := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq')
      have hdm : q' ∣ m := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq')
      have hpow : q ^ (m.factorization q) ∣ m := Nat.ordProj_dvd m q
      have hcop : Nat.Coprime (q ^ (m.factorization q)) q' :=
        Nat.Coprime.pow_left _ ((Nat.coprime_primes hqp hq'p).2 (Ne.symm hne))
      have hpow' : q ^ (m.factorization q) ∣ q' * (m / q') := by
        rwa [Nat.mul_div_cancel' hdm]
      exact hcop.dvd_of_dvd_mul_left hpow'
    have hsplit : ((∑ q ∈ m.primeFactors, m / q : ℕ) : ℤ)
        = ((m / q : ℕ) : ℤ) + ((∑ q' ∈ m.primeFactors.erase q, m / q' : ℕ) : ℤ) := by
      rw [← Finset.add_sum_erase _ _ hq]; push_cast; ring
    have hrest : (q : ℤ) ^ (m.factorization q) ∣ ((∑ q' ∈ m.primeFactors.erase q, m / q' : ℕ) : ℤ) := by
      have : q ^ (m.factorization q) ∣ ∑ q' ∈ m.primeFactors.erase q, m / q' :=
        Finset.dvd_sum others
      exact_mod_cast this
    have e : X = (W - R q) + (R q + ((m / q : ℕ) : ℤ))
        + ((∑ q' ∈ m.primeFactors.erase q, m / q' : ℕ) : ℤ) := by
      rw [hX, hsplit]; ring
    rw [e]; exact dvd_add (dvd_add (hglue q hq) (hres q hq)) hrest
  rcases eq_or_ne X 0 with h0 | h0
  · rw [h0]; exact dvd_zero _
  rw [Int.natCast_dvd]
  have hXn : X.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
  refine (Nat.factorization_prime_le_iff_dvd hm hXn).1 (fun p hp => ?_)
  by_cases hpm : p ∈ m.primeFactors
  · have := local_ p hpm
    rw [← Int.natCast_pow, Int.natCast_dvd] at this
    exact (hp.pow_dvd_iff_le_factorization hXn).1 this
  · have : m.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      simp only [Nat.mem_primeFactors, not_and, not_not] at hpm
      by_contra hc; push Not at hc
      exact absurd (hpm hp hc.2.1) hm
    omega

/-- **The exact-glue class for `a = 1` (Lean).** With `β = Σ_{q∣b} b/q`, `γ = Σ_{q∣c} c/q`
(`c = b+1`): exact glue forces `b ∣ W + β`, `c ∣ W + γ`, hence `bc ∣ W − (γ b − β c)`, i.e.
`W ≡ bc·(σ_c − σ_b) (mod bc)` with `σ_x = Σ_{q∣x} 1/q`. No Fermat quotient survives. -/
theorem exactGlue_one {b : ℕ} (hb : 0 < b) {W : ℤ} (h : ExactGlue 1 b W) :
    (b : ℤ) ∣ W + ((∑ q ∈ b.primeFactors, b / q : ℕ) : ℤ) ∧
    ((b + 1 : ℕ) : ℤ) ∣ W + ((∑ q ∈ (b + 1).primeFactors, (b + 1) / q : ℕ) : ℤ) := by
  have hN : 1 * b * (1 + b) = b * (b + 1) := by ring
  have hN0 : b * (b + 1) ≠ 0 := by positivity
  unfold ExactGlue at h
  rw [hN] at h
  simp only [Nat.cast_one] at h
  constructor
  · refine assemble hb.ne' W (fun q => W3B q 1 b) (fun q hq => ?_) (fun q hq => ?_)
    · have hqN : q ∈ (b * (b + 1)).primeFactors :=
        Nat.primeFactors_mono (dvd_mul_right b (b + 1)) hN0 hq
      have hle : b.factorization q ≤ (b * (b + 1)).factorization q :=
        (Nat.factorization_le_iff_dvd hb.ne' hN0).2 (dvd_mul_right _ _) q
      exact (pow_dvd_pow _ hle).trans (h q hqN)
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hk : 1 ≤ b.factorization q :=
        hqp.factorization_pos_of_dvd hb.ne' (Nat.dvd_of_mem_primeFactors hq)
      have hd : (q : ℤ) ^ (b.factorization q) ∣ (b : ℤ) := by
        exact_mod_cast Nat.ordProj_dvd b q
      have := res_b hqp hk hd
      simpa [Int.natCast_div] using this
  · refine assemble (by omega) W (fun q => W3B q 1 b) (fun q hq => ?_) (fun q hq => ?_)
    · have hqN : q ∈ (b * (b + 1)).primeFactors :=
        Nat.primeFactors_mono (dvd_mul_left (b + 1) b) hN0 hq
      have hle : (b + 1).factorization q ≤ (b * (b + 1)).factorization q :=
        (Nat.factorization_le_iff_dvd (by omega) hN0).2 (dvd_mul_left _ _) q
      exact (pow_dvd_pow _ hle).trans (h q hqN)
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hk : 1 ≤ (b + 1).factorization q :=
        hqp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      have hd : (q : ℤ) ^ ((b + 1).factorization q) ∣ ((b + 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.ordProj_dvd (b + 1) q
      have := res_c hqp hk hd
      have e : ((b + 1 : ℕ) : ℤ) - 1 = (b : ℤ) := by push_cast; ring
      rw [e] at this
      simpa [Int.natCast_div] using this

theorem exactGlue_one_class {b : ℕ} (hb : 0 < b) {W : ℤ} (h : ExactGlue 1 b W) :
    ((b : ℤ) * (b + 1)) ∣ W - (((∑ q ∈ (b + 1).primeFactors, (b + 1) / q : ℕ) : ℤ) * b
        - ((∑ q ∈ b.primeFactors, b / q : ℕ) : ℤ) * (b + 1)) := by
  obtain ⟨h1, h2⟩ := exactGlue_one hb h
  set β := ((∑ q ∈ b.primeFactors, b / q : ℕ) : ℤ)
  set γ := ((∑ q ∈ (b + 1).primeFactors, (b + 1) / q : ℕ) : ℤ)
  push_cast at h2
  have hcop : IsCoprime (b : ℤ) ((b : ℤ) + 1) := ⟨-1, 1, by ring⟩
  apply hcop.mul_dvd
  · have : W - (γ * b - β * (b + 1)) = (W + β) + (β - γ) * b := by ring
    rw [this]; exact dvd_add h1 (dvd_mul_left _ _)
  · have : W - (γ * b - β * (b + 1)) = (W + γ) + (β - γ) * (b + 1) := by ring
    rw [this]; exact dvd_add h2 (dvd_mul_left _ _)

/-- **Prime factors of a Mersenne number with prime exponent** satisfy `q ≥ 2n+1`. -/
theorem mersenne_factor_ge {n q : ℕ} (hn : n.Prime) (h3 : 3 ≤ n) (hq : q.Prime)
    (hd : q ∣ 2 ^ n - 1) : 2 * n + 1 ≤ q := by
  have := Fact.mk hq
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hodd : ¬ 2 ∣ 2 ^ n - 1 := by
    rw [← even_iff_two_dvd, Nat.even_sub hpos]
    have : n ≠ 0 := by omega
    simp [Nat.even_pow, this]
  have hq2 : q ≠ 2 := by rintro rfl; exact hodd hd
  have h2n : (2 : ZMod q) ^ n = 1 := by
    have : ((2 ^ n - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [Nat.cast_sub hpos] at this
    push_cast at this
    exact sub_eq_zero.1 this
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this)
  have hferm : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h20
  have hdvd : n ∣ q - 1 := by
    by_contra hnd
    have hcop : Nat.Coprime n (q - 1) := (Nat.Prime.coprime_iff_not_dvd hn).2 hnd
    have := (pow_gcd_eq_one (a := (2 : ZMod q))).2 ⟨h2n, hferm⟩
    rw [hcop.gcd_eq_one, pow_one] at this
    have h1 : ((1 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) - 1 = 0 := by rw [this]; ring
      have e : (2 : ZMod q) - 1 = 1 := by ring
      rw [e] at this; exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
  have hqodd : 2 ∣ q - 1 := by
    rcases hq.eq_two_or_odd' with h | h
    · exact absurd h hq2
    · rcases h with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hnodd : Nat.Coprime 2 n := by
    rw [Nat.coprime_two_left]
    rcases hn.eq_two_or_odd' with h | h
    · omega
    · exact h
  have h2n' : 2 * n ∣ q - 1 := hnodd.mul_dvd_of_dvd_of_dvd hqodd hdvd
  have := Nat.le_of_dvd (by have := hq.two_le; omega) h2n'
  omega

/-- **`σ_b < 1/4` on Mersenne numbers with prime exponent**: `4·Σ_{q∣b} b/q < 2^n`. -/
theorem mersenne_sigma_small {n : ℕ} (hn : n.Prime) (h3 : 3 ≤ n) :
    4 * ∑ q ∈ (2 ^ n - 1).primeFactors, (2 ^ n - 1) / q < 2 ^ n := by
  set b := 2 ^ n - 1 with hbdef
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hbn : b < 2 ^ n := by omega
  have hb0 : b ≠ 0 := by
    have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
    omega
  set ω := b.primeFactors.card
  have hge : ∀ q ∈ b.primeFactors, 2 * n + 1 ≤ q := fun q hq =>
    mersenne_factor_ge hn h3 (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  -- 4^ω < 2^n
  have h4 : 4 ^ ω ≤ ∏ q ∈ b.primeFactors, q :=
    Finset.pow_card_le_prod _ _ _ (fun q hq => by have := hge q hq; omega)
  have hprod : ∏ q ∈ b.primeFactors, q ≤ b := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd b)
  have hω : 2 * ω < n := by
    have : 2 ^ (2 * ω) < 2 ^ n := by
      rw [pow_mul]; norm_num; omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  -- each term ≤ b/(2n+1)
  set D := b / (2 * n + 1)
  have hterm : ∀ q ∈ b.primeFactors, b / q ≤ D := fun q hq =>
    Nat.div_le_div_left (hge q hq) (by omega)
  have hsum : ∑ q ∈ b.primeFactors, b / q ≤ ω * D := by
    have := Finset.sum_le_card_nsmul _ _ _ hterm
    simpa using this
  have hD : (2 * n + 1) * D ≤ b := Nat.mul_div_le b (2 * n + 1)
  have : 4 * (ω * D) ≤ (2 * n + 1) * D := by
    have : 4 * ω ≤ 2 * n + 1 := by omega
    calc 4 * (ω * D) = (4 * ω) * D := by ring
      _ ≤ (2 * n + 1) * D := Nat.mul_le_mul_right _ this
  omega

/-- Pure CRT size lemma: `b = 2M − 1`, `b ∣ W + β`, `2M ∣ W + M`, `0 ≤ 2β ≤ M`
⇒ `(2M − 2)·M ≤ 2|W|`. -/
theorem crt_lower {M β W : ℤ} (hM : 1 ≤ M) (hβ : 0 ≤ β) (hβM : 2 * β ≤ M)
    (hb : (2 * M - 1) ∣ W + β) (hc : 2 * M ∣ W + M) : (2 * M - 2) * M ≤ 2 * |W| := by
  obtain ⟨t, ht⟩ := hb
  obtain ⟨u, hu⟩ := hc
  -- t + β − M = 2M (t − u)
  have key : t + β - M = 2 * M * (t - u) := by linarith
  set s := t - u
  rcases le_or_gt 0 s with hs | hs
  · have ht' : M - β ≤ t := by nlinarith
    have : (2 * M - 1) * (M - β) - β ≤ W := by nlinarith
    have : (2 * M - 2) * M ≤ 2 * W := by nlinarith
    linarith [le_abs_self W]
  · have hs' : s ≤ -1 := by omega
    have ht' : t ≤ -M - β := by nlinarith
    have : (2 * M - 1) * (M + β) + β ≤ -W := by nlinarith
    have : (2 * M - 2) * M ≤ -2 * W := by nlinarith
    linarith [neg_abs_le W]

/-- **Exact-residue gluing is archimedean-large on `1 + (2^n − 1) = 2^n`, n prime ≥ 3 (Lean).**
Every `W` in the exact-glue class has `|W| ≥ (2^n − 2)·2^(n−1)/2 ≈ abc/4`. -/
theorem exactGlue_mersenne {n : ℕ} (hn : n.Prime) (h3 : 3 ≤ n) {W : ℤ}
    (h : ExactGlue 1 (2 ^ n - 1) W) :
    ((2 : ℤ) ^ n - 2) * 2 ^ (n - 1) ≤ 2 * |W| := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h8 : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
  have hb : 0 < 2 ^ n - 1 := by omega
  obtain ⟨h1, h2⟩ := exactGlue_one hb h
  have e1 : 2 ^ n - 1 + 1 = 2 ^ n := by omega
  rw [e1] at h2
  have hn0 : n ≠ 0 := by omega
  rw [Nat.primeFactors_prime_pow hn0 Nat.prime_two] at h2
  simp only [Finset.sum_singleton] at h2
  have e2 : 2 ^ n / 2 = 2 ^ (n - 1) := by
    rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]; simp
  rw [e2] at h2
  have hσ := mersenne_sigma_small hn h3
  set β := ∑ q ∈ (2 ^ n - 1).primeFactors, (2 ^ n - 1) / q
  have eM : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have eb : (((2 ^ n - 1 : ℕ)) : ℤ) = 2 * 2 ^ (n - 1) - 1 := by
    push_cast [Nat.cast_sub hpos]; rw [eM]
  rw [eb] at h1
  push_cast at h2
  rw [eM] at h2
  have hM : (1 : ℤ) ≤ 2 ^ (n - 1) := one_le_pow₀ (by norm_num)
  have hβM : 2 * (β : ℤ) ≤ 2 ^ (n - 1) := by
    have : (4 * β : ℤ) < 2 ^ n := by exact_mod_cast hσ
    rw [eM] at this; linarith
  have := crt_lower hM (by positivity) hβM h1 h2
  rw [eM]; linarith

/-- **Exact-residue gluing fails for every ε < 1 (Lean, unconditional).** For all `ε < 1` and
`K`, some coprime triple `1 + b = c` has every exact-glue `W` with `|W| > K·a·b·c^ε`. -/
theorem exactGlue_fails (ε K : ℝ) (hε : ε < 1) :
    ∃ b : ℕ, 0 < b ∧ ∀ W : ℤ, ExactGlue 1 b W →
      K * 1 * b * ((1 + b : ℕ) : ℝ) ^ ε < |(W : ℝ)| := by
  have hlim : Filter.Tendsto (fun x : ℝ => x ^ (1 - ε)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1 (hlim.eventually_gt_atTop (8 * |K| + 8))
  obtain ⟨n, hnge, hn⟩ := Nat.exists_infinite_primes (max 3 (Nat.ceil X0))
  have h3 : 3 ≤ n := le_trans (le_max_left _ _) hnge
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h8 : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
  refine ⟨2 ^ n - 1, by omega, fun W hW => ?_⟩
  have hlow := exactGlue_mersenne hn h3 hW
  set c : ℝ := ((1 + (2 ^ n - 1) : ℕ) : ℝ) with hcdef
  have hc : c = (2 : ℝ) ^ n := by rw [hcdef]; push_cast [Nat.cast_sub hpos]; ring
  have hbR : (((2 ^ n - 1 : ℕ)) : ℝ) = c - 1 := by rw [hc]; push_cast [Nat.cast_sub hpos]; ring
  rw [hbR]
  have hc8 : (8 : ℝ) ≤ c := by rw [hc]; exact_mod_cast h8
  have hcpos : 0 < c := by linarith
  have hXc : X0 ≤ c := by
    have h1 : X0 ≤ (Nat.ceil X0 : ℝ) := Nat.le_ceil X0
    have h2 : (Nat.ceil X0 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hnge
    have h3' : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    rw [hc]; linarith
  have hbig := hX0 c hXc
  have hsplit : c ^ ε * c ^ (1 - ε) = c := by
    rw [← Real.rpow_add hcpos]; simp
  have hcε : 0 < c ^ ε := Real.rpow_pos_of_pos hcpos ε
  -- lower bound for |W| in ℝ
  have hlowR : (c - 2) * (c / 2) ≤ 2 * |(W : ℝ)| := by
    have : (((2 : ℤ) ^ n - 2) * 2 ^ (n - 1) : ℤ) ≤ 2 * |W| := hlow
    have e : ((2 : ℝ) ^ (n - 1)) = c / 2 := by
      rw [hc, show n = (n - 1) + 1 by omega, pow_succ]; simp
    have : ((((2 : ℤ) ^ n - 2) * 2 ^ (n - 1) : ℤ) : ℝ) ≤ ((2 * |W| : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this
    rw [e, ← hc] at this; exact this
  -- K (c-1) c^ε ≤ |K| c · c^ε and c^ε·(8|K|+8) < c
  have hKle : K * 1 * (c - 1) * c ^ ε ≤ |K| * c * c ^ ε := by
    have : K * (c - 1) ≤ |K| * c := by
      nlinarith [le_abs_self K, abs_nonneg K]
    nlinarith
  have : c ^ ε * (8 * |K| + 8) < c := by
    calc c ^ ε * (8 * |K| + 8) < c ^ ε * c ^ (1 - ε) := mul_lt_mul_of_pos_left hbig hcε
      _ = c := hsplit
  -- |K| c c^ε < c^2/8 ≤ ...
  have hA : |K| * c * c ^ ε < c * c / 8 := by nlinarith [abs_nonneg K]
  nlinarith

end AdelesModPrimes.CarryInfinity

#print axioms AdelesModPrimes.CarryInfinity.unit_carry_witness
#print axioms AdelesModPrimes.CarryInfinity.third_leg_iff_carry_dvd
#print axioms AdelesModPrimes.CarryInfinity.carry_ge_cofactor
#print axioms AdelesModPrimes.CarryInfinity.carry_total_lower
#print axioms AdelesModPrimes.CarryInfinity.carry_total_lower_gen
#print axioms AdelesModPrimes.CarryInfinity.entropy_carry_one_ge_log
#print axioms AdelesModPrimes.CarryInfinity.W3B_eq
#print axioms AdelesModPrimes.CarryInfinity.res_b
#print axioms AdelesModPrimes.CarryInfinity.res_c
#print axioms AdelesModPrimes.CarryInfinity.assemble
#print axioms AdelesModPrimes.CarryInfinity.exactGlue_one
#print axioms AdelesModPrimes.CarryInfinity.exactGlue_one_class
#print axioms AdelesModPrimes.CarryInfinity.mersenne_factor_ge
#print axioms AdelesModPrimes.CarryInfinity.mersenne_sigma_small
#print axioms AdelesModPrimes.CarryInfinity.crt_lower
#print axioms AdelesModPrimes.CarryInfinity.exactGlue_mersenne
#print axioms AdelesModPrimes.CarryInfinity.exactGlue_fails
