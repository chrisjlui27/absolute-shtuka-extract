import Mathlib
import AdelesModPrimes.ProductFormula
import AdelesModPrimes.SemilocalTrace

/-!
# P1Truncated: clause 1 (height) vs clause 6 (truncated counting) on ℙ¹ ∖ {0, 1, ∞}

Round 2, slug `p1-truncated`.

## Part A: local Weil functions of coordinate hyperplanes, for any rational representative
For `w : ι → ℚ` with all coordinates nonzero (a point of `ℙ(ℚ^ι)` off the coordinate
hyperplanes `D = Σ_i H_i`):
* `lamP p w i = log (max_j |w_j|_p / |w_i|_p)`, `lamInf w i = log (max_j |w_j| / |w_i|)`
  (Weil functions of `H_i` at `p` and at `∞`);
* `countS S w = Σ_{p ∈ S} Σ_i lamP p w i`     (counting function `N_D`),
  `truncS S w = Σ_{p ∈ S} log p · 1[Σ_i lamP p w i > 0]`  (truncated `N^(1)_D`),
  `proxInf w = Σ_i lamInf w i`                (archimedean proximity `m_{D,∞}`).
Theorems: ℚ^×-invariance of every local term (`lamP_smul`, `lamInf_smul`, hence of `countS`,
`truncS`, `proxInf`), independence of `S`, positivity, the integrality step
`weilP > 0 ⇒ weilP ≥ log p`, and

  **first main theorem** `countS S w + proxInf w = card ι · heightS S w` (exact),
  hence `truncS ≤ countS ≤ card ι · heightS`.

## Part B: ℙ¹ with D = 0 + 1 + ∞, P = (x : y), z = y − x
The three sections `x, y, y − x` of `O(1)` embed ℙ¹ as the line `X + Z = Y` in ℙ²; we use
the vector `w = (x, y, y − x)`.  For primitive integer `(x, y)` off `D`:
`countS = log |x y z|`, `truncS = log rad (x y z)`, `heightS = log max(|x|,|y|,|z|)`.

## Part C: abc(ε, C) ⇔ Vojta truncated form on ℙ¹ ⇔ S-unit ℓ¹ form (same ε; constants C, C, 2C);
trivial reverse bound `log rad(abc) ≤ 3 h(a:b:c)`.  (`abc_iff_vojtaP1`, `abc_iff_sUnitL1`,
`vojtaP1_iff_sUnitL1`, `logRad_le_three_height`.)

## Part D: bridge `ProductFormula.height = Height.logHeight` (Mathlib) on all of `ℚ^ι ∖ 0`
(`height_eq_logHeight`), via `Rat.logHeight_eq_max_abs_of_gcd_eq_one` and ℚ^×-invariance.

## Part E: projective form. `VojtaProj ε C`: for EVERY rational representative `v` of a point
of the line `X₂ = X₁ − X₀` off `D`, `h(v) ≤ (1+ε) N^(1)_D(v) + C` with canonical primes.
`abc_iff_vojtaProj`: abc(ε,C) ⇔ VojtaProj ε C.

Note on normalisation: `h` here is the height of the ℙ²-vector `(x, y, y−x)`, i.e.
`log max(|x|,|y|,|y−x|)`, which is the height for `O(1)` measured with the sections of `D`;
it differs from `log max(|x|,|y|)` by at most `log 2`.
-/

namespace AdelesModPrimes.P1Truncated

open Finset Real AdelesModPrimes.ProductFormula

/-! ## Part A -/

section PartA

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Local Weil function of the coordinate hyperplane `H_i` at the prime `p`. -/
noncomputable def lamP (p : ℕ) (w : ι → ℚ) (i : ι) : ℝ :=
  Real.log (pMax p w) - Real.log ((padicNorm p (w i) : ℚ) : ℝ)

/-- Local Weil function of the coordinate hyperplane `H_i` at `∞`. -/
noncomputable def lamInf (w : ι → ℚ) (i : ι) : ℝ :=
  Real.log (archMax w) - Real.log |((w i : ℚ) : ℝ)|

/-- Local Weil function of `D = Σ_i H_i` at `p`. -/
noncomputable def weilP (p : ℕ) (w : ι → ℚ) : ℝ := ∑ i, lamP p w i

/-- Archimedean proximity function `m_{D,∞}(w)`. -/
noncomputable def proxInf (w : ι → ℚ) : ℝ := ∑ i, lamInf w i

/-- Counting function `N_D` over the primes of `S`. -/
noncomputable def countS (S : Finset ℕ) (w : ι → ℚ) : ℝ := ∑ p ∈ S, weilP p w

/-- Truncated counting function `N^(1)_D` over the primes of `S`. -/
noncomputable def truncS (S : Finset ℕ) (w : ι → ℚ) : ℝ :=
  ∑ p ∈ S, if 0 < weilP p w then Real.log p else 0

lemma padicNorm_pos {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ≠ 0) :
    (0 : ℝ) < ((padicNorm p q : ℚ) : ℝ) := by
  have := Fact.mk hp
  exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.ne_zero hq).symm

lemma archMax_smul (q : ℚ) (v : ι → ℚ) : archMax (q • v) = |(q : ℝ)| * archMax v := by
  unfold archMax
  rw [← sup'_const_mul _ (abs_nonneg _)]
  congr 1; funext i; simp [abs_mul]

lemma pMax_smul (p : ℕ) (hp : p.Prime) (q : ℚ) (v : ι → ℚ) :
    pMax p (q • v) = (padicNorm p q : ℝ) * pMax p v := by
  have := Fact.mk hp
  unfold pMax
  rw [← sup'_const_mul _ (by exact_mod_cast padicNorm.nonneg q)]
  congr 1; funext i; simp

/-- ℚ^×-invariance of the `p`-adic Weil function (no admissibility needed). -/
theorem lamP_smul {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ≠ 0) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0)
    (i : ι) : lamP p (q • w) i = lamP p w i := by
  have := Fact.mk hp
  have hne : w ≠ 0 := fun h => hw i (by simp [h])
  unfold lamP
  rw [pMax_smul p hp, Pi.smul_apply, smul_eq_mul, padicNorm.mul, Rat.cast_mul,
    Real.log_mul (padicNorm_pos hp hq).ne' (pMax_pos p hp w hne).ne',
    Real.log_mul (padicNorm_pos hp hq).ne' (padicNorm_pos hp (hw i)).ne']
  ring

/-- ℚ^×-invariance of the archimedean Weil function. -/
theorem lamInf_smul {q : ℚ} (hq : q ≠ 0) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0) (i : ι) :
    lamInf (q • w) i = lamInf w i := by
  have hne : w ≠ 0 := fun h => hw i (by simp [h])
  have hq' : |(q : ℝ)| ≠ 0 := by simpa using hq
  have hwi : |((w i : ℚ) : ℝ)| ≠ 0 := by simpa using hw i
  unfold lamInf
  rw [archMax_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul,
    Real.log_mul hq' (archMax_pos w hne).ne', Real.log_mul hq' hwi]
  ring

theorem weilP_smul {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ≠ 0) (w : ι → ℚ)
    (hw : ∀ i, w i ≠ 0) : weilP p (q • w) = weilP p w := by
  unfold weilP; exact Finset.sum_congr rfl fun i _ => lamP_smul hp hq w hw i

/-- `N_D` is a function on the projective point (any `S` consisting of primes). -/
theorem countS_smul (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {q : ℚ} (hq : q ≠ 0) (w : ι → ℚ)
    (hw : ∀ i, w i ≠ 0) : countS S (q • w) = countS S w := by
  unfold countS; exact Finset.sum_congr rfl fun p hp => weilP_smul (hS p hp) hq w hw

/-- `N^(1)_D` is a function on the projective point. -/
theorem truncS_smul (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {q : ℚ} (hq : q ≠ 0) (w : ι → ℚ)
    (hw : ∀ i, w i ≠ 0) : truncS S (q • w) = truncS S w := by
  unfold truncS
  exact Finset.sum_congr rfl fun p hp => by rw [weilP_smul (hS p hp) hq w hw]

/-- `m_{D,∞}` is a function on the projective point. -/
theorem proxInf_smul {q : ℚ} (hq : q ≠ 0) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0) :
    proxInf (q • w) = proxInf w := by
  unfold proxInf; exact Finset.sum_congr rfl fun i _ => lamInf_smul hq w hw i

lemma lamP_nonneg {p : ℕ} (hp : p.Prime) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0) (i : ι) :
    0 ≤ lamP p w i := by
  unfold lamP
  exact sub_nonneg.mpr (Real.log_le_log (padicNorm_pos hp (hw i)) (le_pMax p w i))

lemma lamInf_nonneg (w : ι → ℚ) (hw : ∀ i, w i ≠ 0) (i : ι) : 0 ≤ lamInf w i := by
  unfold lamInf
  exact sub_nonneg.mpr (Real.log_le_log (by simpa using hw i) (le_archMax w i))

lemma weilP_nonneg {p : ℕ} (hp : p.Prime) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0) : 0 ≤ weilP p w :=
  Finset.sum_nonneg fun i _ => lamP_nonneg hp w hw i

lemma proxInf_nonneg (w : ι → ℚ) (hw : ∀ i, w i ≠ 0) : 0 ≤ proxInf w :=
  Finset.sum_nonneg fun i _ => lamInf_nonneg w hw i

/-- Outside an admissible set the local Weil function vanishes (`S`-independence). -/
lemma weilP_eq_zero_of_not_mem {S : Finset ℕ} {w : ι → ℚ} (hw : ∀ i, w i ≠ 0)
    (hadm : ∀ i, Admissible S (w i)) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) : weilP p w = 0 := by
  have hne : w ≠ 0 := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι); exact fun h => hw i (by simp [h])
  unfold weilP lamP
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pMax_eq_one hne (fun i _ => hadm i) hp hpS,
    padicNorm_eq_one_of_not_mem (hw i) (hadm i) hp hpS]
  simp

theorem countS_mono_eq {S T : Finset ℕ} (hST : S ⊆ T) (hT : ∀ p ∈ T, p.Prime) {w : ι → ℚ}
    (hw : ∀ i, w i ≠ 0) (hadm : ∀ i, Admissible S (w i)) : countS T w = countS S w := by
  unfold countS
  rw [← Finset.sum_sdiff hST, Finset.sum_eq_zero, zero_add]
  intro p hp
  obtain ⟨hpT, hpS⟩ := Finset.mem_sdiff.mp hp
  exact weilP_eq_zero_of_not_mem hw hadm (hT p hpT) hpS

theorem truncS_mono_eq {S T : Finset ℕ} (hST : S ⊆ T) (hT : ∀ p ∈ T, p.Prime) {w : ι → ℚ}
    (hw : ∀ i, w i ≠ 0) (hadm : ∀ i, Admissible S (w i)) : truncS T w = truncS S w := by
  unfold truncS
  rw [← Finset.sum_sdiff hST, Finset.sum_eq_zero, zero_add]
  intro p hp
  obtain ⟨hpT, hpS⟩ := Finset.mem_sdiff.mp hp
  rw [weilP_eq_zero_of_not_mem hw hadm (hT p hpT) hpS]; simp

/-- **First main theorem (exact Weil / Nevanlinna identity)**:
`N_D(P) + m_{D,∞}(P) = deg D · h(P)` with `deg D = card ι`, for any admissible `S`.
This is the product formula applied coordinatewise. -/
theorem first_main (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0)
    (hadm : ∀ i, Admissible S (w i)) :
    countS S w + proxInf w = (Fintype.card ι : ℝ) * heightS S w := by
  have hpf : ∀ i, Real.log |((w i : ℚ) : ℝ)| + ∑ p ∈ S, Real.log ((padicNorm p (w i) : ℚ) : ℝ)
      = 0 := fun i => log_prod_formula S hS (hw i) (hadm i)
  unfold countS proxInf weilP lamP lamInf heightS
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ i : ι, ∑ p ∈ S, Real.log ((padicNorm p (w i) : ℚ) : ℝ)
      = -∑ i : ι, Real.log |((w i : ℚ) : ℝ)| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by linarith [hpf i]
  rw [h2]
  ring

/-- `N_D ≤ deg D · h`. -/
theorem countS_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0)
    (hadm : ∀ i, Admissible S (w i)) : countS S w ≤ (Fintype.card ι : ℝ) * heightS S w := by
  linarith [first_main S hS w hw hadm, proxInf_nonneg w hw]

/-- Integrality: the local Weil function is an integer multiple of `log p`. -/
lemma weilP_eq_int_mul {p : ℕ} (hp : p.Prime) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0) :
    ∃ k : ℤ, weilP p w = (k : ℝ) * Real.log p := by
  have := Fact.mk hp
  have hne : w ≠ 0 := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι); exact fun h => hw i (by simp [h])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' univ_nonempty
    (fun i => ((padicNorm p (w i) : ℚ) : ℝ))
  have hpm : pMax p w = ((padicNorm p (w j) : ℚ) : ℝ) := hj
  have hlog : ∀ i, Real.log ((padicNorm p (w i) : ℚ) : ℝ)
      = -(padicValRat p (w i) : ℝ) * Real.log p := by
    intro i
    rw [padicNorm.eq_zpow_of_ne_zero (hw i)]
    push_cast
    rw [Real.log_zpow]; push_cast; ring
  refine ⟨∑ i, (padicValRat p (w i) - padicValRat p (w j)), ?_⟩
  unfold weilP lamP
  rw [hpm, hlog j]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [hlog i]; ring

/-- If `P mod p` meets `D` then the local contribution is at least `log p`. -/
lemma log_le_weilP {p : ℕ} (hp : p.Prime) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0)
    (hpos : 0 < weilP p w) : Real.log p ≤ weilP p w := by
  obtain ⟨k, hk⟩ := weilP_eq_int_mul hp w hw
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [hk] at hpos ⊢
  have hk0 : (0 : ℝ) < k := by
    by_contra h; push Not at h; nlinarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by exact_mod_cast hk0)
  nlinarith

/-- `N^(1)_D ≤ N_D`. -/
theorem truncS_le_countS (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (w : ι → ℚ)
    (hw : ∀ i, w i ≠ 0) : truncS S w ≤ countS S w := by
  unfold truncS countS
  refine Finset.sum_le_sum fun p hp => ?_
  split_ifs with h
  · exact log_le_weilP (hS p hp) w hw h
  · exact weilP_nonneg (hS p hp) w hw

/-- `N^(1)_D ≤ N_D ≤ deg D · h`, i.e. the trivial direction. -/
theorem truncS_le_height (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (w : ι → ℚ)
    (hw : ∀ i, w i ≠ 0) (hadm : ∀ i, Admissible S (w i)) :
    truncS S w ≤ (Fintype.card ι : ℝ) * heightS S w :=
  (truncS_le_countS S hS w hw).trans (countS_le S hS w hw hadm)

end PartA


/-! ## Part B: ℙ¹ with D = 0 + 1 + ∞ -/

section PartB

/-- `log rad n = Σ_{p ∣ n} log p`. -/
noncomputable def logRad (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, Real.log p

lemma logRad_eq_log_prod (n : ℕ) : logRad n = Real.log (∏ p ∈ n.primeFactors, (p : ℝ)) := by
  unfold logRad
  rw [Real.log_prod]
  intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- The three sections `x, y, y − x` of `O(1)` on ℙ¹ (zeros at `0`, `∞`, `1`). -/
def vecZ (x y : ℤ) : Fin 3 → ℤ := ![x, y, y - x]

/-- The same vector over ℚ (an `𝔸`-point of ℙ² on the line `X + Z = Y`, up to `ℚ^×`). -/
def vecQ (x y : ℤ) : Fin 3 → ℚ := fun i => (vecZ x y i : ℚ)

/-- The finite set of primes where `P = (x : y)` meets `D` mod `p`. -/
def supp (x y : ℤ) : Finset ℕ := (x * y * (y - x)).natAbs.primeFactors

/-- `log max(|x|, |y|, |y − x|)`: the height of `P` w.r.t. `O_{ℙ¹}(1)` via the sections of `D`. -/
noncomputable def ht3 (x y : ℤ) : ℝ :=
  Real.log ((max (max x.natAbs y.natAbs) (y - x).natAbs : ℕ) : ℝ)

variable {x y : ℤ}

lemma supp_prime (x y : ℤ) : ∀ p ∈ supp x y, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp

lemma vecQ_ne_zero (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) : ∀ i, vecQ x y i ≠ 0 := by
  intro i
  have h3 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  fin_cases i
  · simpa [vecQ, vecZ] using hx
  · simpa [vecQ, vecZ] using hy
  · simp only [vecQ, vecZ]; exact_mod_cast h3

lemma vecZ_dvd_prod (i : Fin 3) : vecZ x y i ∣ x * y * (y - x) := by
  fin_cases i <;> simp [vecZ]
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

lemma admissible_supp (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ∀ i, Admissible (supp x y) (vecQ x y i) := by
  intro i p hp hd
  have hn : (x * y * (y - x)).natAbs ≠ 0 := by
    simp only [ne_eq, Int.natAbs_eq_zero, mul_eq_zero, not_or]; omega
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hn⟩
  simp only [vecQ, Rat.num_intCast, Rat.den_intCast] at hd
  rcases hd with hd | hd
  · exact hd.trans (Int.natAbs_dvd_natAbs.mpr (vecZ_dvd_prod i))
  · exact absurd (Nat.dvd_one.mp hd) hp.ne_one

lemma primitive_of_coprime (hc : IsCoprime x y) :
    ∀ p : ℕ, p.Prime → ∃ i, ¬ (p : ℤ) ∣ vecZ x y i := by
  intro p hp
  by_contra h
  push Not at h
  have hu := hc.isUnit_of_dvd' (h 0) (h 1)
  rw [Int.isUnit_iff] at hu
  have := hp.two_le
  omega

lemma archMax_vecQ : archMax (vecQ x y) = ((max (max x.natAbs y.natAbs) (y - x).natAbs : ℕ) : ℝ) := by
  have habs : ∀ i, |((vecQ x y i : ℚ) : ℝ)| = (((vecZ x y i).natAbs : ℕ) : ℝ) := by
    intro i; simp [vecQ, Nat.cast_natAbs]
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    rw [habs]
    fin_cases i <;> simp [vecZ]
  · have key : ∃ i, (vecZ x y i).natAbs = max (max x.natAbs y.natAbs) (y - x).natAbs := by
      rcases (by omega : max (max x.natAbs y.natAbs) (y - x).natAbs = x.natAbs ∨
        max (max x.natAbs y.natAbs) (y - x).natAbs = y.natAbs ∨
        max (max x.natAbs y.natAbs) (y - x).natAbs = (y - x).natAbs) with h | h | h
      · exact ⟨0, by simp [vecZ, h]⟩
      · exact ⟨1, by simp [vecZ, h]⟩
      · exact ⟨2, by simp [vecZ, h]⟩
    obtain ⟨i, hi⟩ := key
    rw [← hi, ← habs]
    exact le_archMax _ i

/-- For primitive `(x : y)`, the clause-1 datum is `log max(|x|,|y|,|y−x|)` for every `S`. -/
theorem heightS_P1 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hc : IsCoprime x y) :
    heightS S (vecQ x y) = ht3 x y := by
  unfold vecQ
  rw [heightS_primitive S hS _ (primitive_of_coprime hc)]
  exact congrArg Real.log archMax_vecQ

theorem height_P1 (hc : IsCoprime x y) : height (vecQ x y) = ht3 x y :=
  heightS_P1 _ (primesOfVec_prime _) hc

/-- `N_D(P) = log |x y (y − x)|` for primitive `P` off `D`. -/
theorem countS_P1 (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hc : IsCoprime x y) :
    countS (supp x y) (vecQ x y) = Real.log ((x * y * (y - x)).natAbs : ℝ) := by
  have hfm := first_main (supp x y) (supp_prime x y) (vecQ x y) (vecQ_ne_zero hx hy hxy)
    (admissible_supp hx hy hxy)
  have hh := heightS_P1 (supp x y) (supp_prime x y) hc
  rw [hh] at hfm
  have hamax : Real.log (archMax (vecQ x y)) = ht3 x y := congrArg Real.log archMax_vecQ
  unfold proxInf lamInf at hfm
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hamax] at hfm
  have hlog : ∑ i, Real.log |((vecQ x y i : ℚ) : ℝ)| = Real.log ((x * y * (y - x)).natAbs : ℝ) := by
    rw [Fin.sum_univ_three]
    simp only [vecQ, vecZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have h1 : |(((x : ℤ) : ℚ) : ℝ)| ≠ 0 := by simpa using hx
    have h2 : |(((y : ℤ) : ℚ) : ℝ)| ≠ 0 := by simpa using hy
    have h3 : |((((y - x : ℤ)) : ℚ) : ℝ)| ≠ 0 := by
      simp only [ne_eq, abs_eq_zero, Rat.cast_eq_zero, Int.cast_eq_zero]; omega
    rw [← Real.log_mul h1 h2, ← Real.log_mul (mul_ne_zero h1 h2) h3]
    congr 1
    simp [Int.natAbs_mul, Nat.cast_natAbs]
  rw [hlog] at hfm
  simp only [Fintype.card_fin] at hfm
  push_cast at hfm
  linarith

/-- At a prime dividing `x y (y − x)`, `P mod p` lies on `D`: the local Weil function is `> 0`. -/
lemma weilP_pos_of_dvd (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hc : IsCoprime x y)
    {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ x * y * (y - x)) : 0 < weilP p (vecQ x y) := by
  have := Fact.mk hp
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hex : ∃ i, (p : ℤ) ∣ vecZ x y i := by
    rcases hpZ.dvd_or_dvd hd with h | h
    · rcases hpZ.dvd_or_dvd h with h | h
      · exact ⟨0, by simpa [vecZ] using h⟩
      · exact ⟨1, by simpa [vecZ] using h⟩
    · exact ⟨2, by simpa [vecZ] using h⟩
  obtain ⟨i, hi⟩ := hex
  have hw := vecQ_ne_zero hx hy hxy
  have hpm : pMax p (vecQ x y) = 1 := pMax_primitive _ hp (primitive_of_coprime hc p hp)
  have hlt : ((padicNorm p (vecQ x y i) : ℚ) : ℝ) < 1 := by
    have := (padicNorm.int_lt_one_iff (p := p) (vecZ x y i)).mpr hi
    exact_mod_cast this
  have hli : 0 < lamP p (vecQ x y) i := by
    unfold lamP
    rw [hpm, Real.log_one, zero_sub, neg_pos]
    exact Real.log_neg (padicNorm_pos hp (hw i)) hlt
  unfold weilP
  exact lt_of_lt_of_le hli (Finset.single_le_sum (fun j _ => lamP_nonneg hp _ hw j)
    (Finset.mem_univ i))

/-- **`N^(1)_D(P) = log rad (x y (y − x))`** for primitive `P` off `D`. -/
theorem truncS_P1 (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hc : IsCoprime x y) :
    truncS (supp x y) (vecQ x y) = logRad (x * y * (y - x)).natAbs := by
  unfold truncS logRad
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x * y * (y - x) :=
    Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  simp only [weilP_pos_of_dvd hx hy hxy hc hp' hd, ite_true]

/-- The trivial direction on ℙ¹: `log rad(xyz) ≤ log|xyz| ≤ 3 h(P)`. -/
theorem trunc_le_count_le_three_height (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hc : IsCoprime x y) :
    logRad (x * y * (y - x)).natAbs ≤ Real.log ((x * y * (y - x)).natAbs : ℝ) ∧
      Real.log ((x * y * (y - x)).natAbs : ℝ) ≤ 3 * ht3 x y := by
  have hw := vecQ_ne_zero hx hy hxy
  have h1 := truncS_le_countS (supp x y) (supp_prime x y) (vecQ x y) hw
  have h2 := countS_le (supp x y) (supp_prime x y) (vecQ x y) hw (admissible_supp hx hy hxy)
  rw [truncS_P1 hx hy hxy hc, countS_P1 hx hy hxy hc] at h1
  rw [countS_P1 hx hy hxy hc, heightS_P1 _ (supp_prime x y) hc] at h2
  simp only [Fintype.card_fin] at h2
  push_cast at h2
  exact ⟨h1, h2⟩

/-- **Exact first main theorem on ℙ¹**: `N_D(P) + m_{D,∞}(P) = 3 h(P)`, where
`m_{D,∞}(P) = Σ_{s ∈ {x, y, y−x}} log (max(|x|,|y|,|y−x|) / |s|)`. -/
theorem first_main_P1 (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hc : IsCoprime x y) :
    countS (supp x y) (vecQ x y) + proxInf (vecQ x y) = 3 * ht3 x y := by
  have := first_main (supp x y) (supp_prime x y) (vecQ x y) (vecQ_ne_zero hx hy hxy)
    (admissible_supp hx hy hxy)
  rw [heightS_P1 _ (supp_prime x y) hc] at this
  simpa using this

end PartB


/-! ## Part C: abc ⇔ Vojta on ℙ¹ ⇔ S-unit ℓ¹ form -/

section PartC

/-- `abc(ε, C)`: for all coprime `a + b = c` (`a, b > 0`), `log c ≤ (1+ε) log rad(abc) + C`. -/
def AbcHolds (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    Real.log c ≤ (1 + ε) * logRad (a * b * c) + C

/-- Vojta's truncated inequality on `ℙ¹ ∖ {0, 1, ∞}` (primitive representatives):
`h(P) ≤ (1+ε) N^(1)_D(P) + C`, with `h` the clause-1 datum and `N^(1)_D` the clause-6 count. -/
def VojtaP1 (ε C : ℝ) : Prop :=
  ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → x ≠ y → IsCoprime x y →
    height (vecQ x y) ≤ (1 + ε) * truncS (supp x y) (vecQ x y) + C

/-- S-unit ℓ¹ form (SemilocalTrace): the ℓ¹ length of `λ = a/c` in the log embedding of
`O_S^×` is at most `2(1+ε)` times the primitive-orbit perimeter `log rad`, plus `2C`. -/
def SUnitL1 (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    |SemilocalTrace.ellInf a c| + ∑ p ∈ (a * c).primeFactors, |SemilocalTrace.ell a c p|
      ≤ 2 * ((1 + ε) * logRad (a * b * c) + C)

/-- Every primitive point of `ℙ¹ ∖ {0,1,∞}` is an abc triple up to signs and order. -/
lemma triple_of_P1 {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hc : IsCoprime x y) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧
      a * b * c = (x * y * (y - x)).natAbs ∧
      max (max x.natAbs y.natAbs) (y - x).natAbs = c := by
  obtain ⟨u, v, huv⟩ := hc
  have cxy : Nat.Coprime x.natAbs y.natAbs :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨u, v, huv⟩
  have cxz : Nat.Coprime x.natAbs (y - x).natAbs :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨u + v, v, by linear_combination huv⟩
  have cyz : Nat.Coprime y.natAbs (y - x).natAbs :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨u + v, -u, by linear_combination huv⟩
  have hprod : (x * y * (y - x)).natAbs = x.natAbs * y.natAbs * (y - x).natAbs := by
    simp [Int.natAbs_mul]
  rw [hprod]
  rcases (by omega : (y.natAbs = x.natAbs + (y-x).natAbs) ∨ (x.natAbs = y.natAbs + (y-x).natAbs)
      ∨ ((y-x).natAbs = x.natAbs + y.natAbs)) with h | h | h
  · exact ⟨x.natAbs, (y - x).natAbs, y.natAbs, by omega, by omega, cxz, h.symm,
      by ring, by omega⟩
  · exact ⟨y.natAbs, (y - x).natAbs, x.natAbs, by omega, by omega, cyz, h.symm,
      by ring, by omega⟩
  · exact ⟨x.natAbs, y.natAbs, (y - x).natAbs, by omega, by omega, cxy, h.symm,
      by ring, by omega⟩

lemma natAbs_triple {a b c : ℕ} (habc : a + b = c) :
    ((a : ℤ) * c * (c - a)).natAbs = a * b * c := by
  subst habc
  rw [show ((a : ℤ) * ((a + b : ℕ) : ℤ) * (((a + b : ℕ) : ℤ) - a)) = ((a * b * (a + b) : ℕ) : ℤ) by
    push_cast; ring]
  exact Int.natAbs_natCast _

lemma ht3_triple {a b c : ℕ} (habc : a + b = c) : ht3 a c = Real.log c := by
  unfold ht3
  congr 2
  subst habc
  simp only [Int.natAbs_natCast]
  omega

lemma coprime_ac {a b c : ℕ} (hab : Nat.Coprime a b) (habc : a + b = c) : Nat.Coprime a c :=
  habc ▸ Nat.coprime_self_add_right.mpr hab

/-- Vojta data of the point `(a : c)` attached to an abc triple. -/
lemma P1_of_triple {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (habc : a + b = c) :
    height (vecQ a c) = Real.log c ∧ truncS (supp a c) (vecQ a c) = logRad (a * b * c) ∧
      (a : ℤ) ≠ 0 ∧ (c : ℤ) ≠ 0 ∧ (a : ℤ) ≠ c ∧ IsCoprime (a : ℤ) c := by
  have hcop : IsCoprime (a : ℤ) c := Nat.isCoprime_iff_coprime.mpr (coprime_ac hab habc)
  have h1 : (a : ℤ) ≠ 0 := by omega
  have h2 : (c : ℤ) ≠ 0 := by omega
  have h3 : (a : ℤ) ≠ c := by omega
  refine ⟨?_, ?_, h1, h2, h3, hcop⟩
  · rw [height_P1 hcop, ht3_triple habc]
  · rw [truncS_P1 h1 h2 h3 hcop, natAbs_triple habc]

/-- **abc(ε, C) ⇔ Vojta's truncated inequality on ℙ¹ ∖ {0,1,∞} with the same (ε, C).** -/
theorem abc_iff_vojtaP1 (ε C : ℝ) : AbcHolds ε C ↔ VojtaP1 ε C := by
  constructor
  · intro habc x y hx hy hxy hc
    obtain ⟨a, b, c, ha, hb, hab, hsum, hprod, hmax⟩ := triple_of_P1 hx hy hxy hc
    rw [height_P1 hc, truncS_P1 hx hy hxy hc, ← hprod]
    unfold ht3; rw [hmax]
    exact habc a b c ha hb hab hsum
  · intro hv a b c ha hb hab hsum
    obtain ⟨hh, ht, h1, h2, h3, hcop⟩ := P1_of_triple ha hb hab hsum
    have := hv a c h1 h2 h3 hcop
    rwa [hh, ht] at this

/-- **abc(ε, C) ⇔ the S-unit ℓ¹ form** (constant `2C`, factor `2(1+ε)`). -/
theorem abc_iff_sUnitL1 (ε C : ℝ) : AbcHolds ε C ↔ SUnitL1 ε C := by
  have key : ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      |SemilocalTrace.ellInf a c| + ∑ p ∈ (a * c).primeFactors, |SemilocalTrace.ell a c p|
        = 2 * Real.log c := by
    intro a b c ha hb hab hsum
    rw [SemilocalTrace.l1_norm a c (by omega) (by omega) (coprime_ac hab hsum)]
    congr 2
    exact max_eq_right (by exact_mod_cast (show a ≤ c by omega))
  constructor
  · intro h a b c ha hb hab hsum
    rw [key a b c ha hb hab hsum]; linarith [h a b c ha hb hab hsum]
  · intro h a b c ha hb hab hsum
    have := h a b c ha hb hab hsum
    rw [key a b c ha hb hab hsum] at this; linarith

/-- **Vojta on ℙ¹ ⇔ S-unit ℓ¹ form.** -/
theorem vojtaP1_iff_sUnitL1 (ε C : ℝ) : VojtaP1 ε C ↔ SUnitL1 ε C :=
  (abc_iff_vojtaP1 ε C).symm.trans (abc_iff_sUnitL1 ε C)

/-- **Second-main-theorem (defect) form.** By the exact first main theorem
`N_D + m_{D,∞} = 3h`, Vojta's inequality `h ≤ (1+ε) N^(1)_D + C` is equivalent to
`(1+ε)·(m_{D,∞} + (N_D − N^(1)_D)) ≤ (2+3ε)·h + C`: archimedean proximity plus the
ramification excess `Σ_p (v_p − 1)^+ log p` is at most `(2+ε')·h` — Nevanlinna's SMT shape,
with `2 = −deg K_{ℙ¹}`. -/
theorem vojtaP1_iff_defect (ε C : ℝ) : VojtaP1 ε C ↔
    ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → x ≠ y → IsCoprime x y →
      (1 + ε) * (proxInf (vecQ x y) + (countS (supp x y) (vecQ x y) - truncS (supp x y) (vecQ x y)))
        ≤ (2 + 3 * ε) * height (vecQ x y) + C := by
  have e : ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → x ≠ y → IsCoprime x y →
      proxInf (vecQ x y) + (countS (supp x y) (vecQ x y) - truncS (supp x y) (vecQ x y))
        = 3 * height (vecQ x y) - truncS (supp x y) (vecQ x y) := by
    intro x y hx hy hxy hc
    have := first_main_P1 hx hy hxy hc
    rw [height_P1 hc]; linarith
  constructor
  · intro h x y hx hy hxy hc
    rw [e x y hx hy hxy hc]; have := h x y hx hy hxy hc; linarith
  · intro h x y hx hy hxy hc
    have := h x y hx hy hxy hc
    rw [e x y hx hy hxy hc] at this; linarith

/-- The trivial (reverse) direction for triples: `log rad(abc) ≤ log(abc) ≤ 3 log c = 3h`. -/
theorem logRad_le_three_height {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hsum : a + b = c) :
    logRad (a * b * c) ≤ 3 * height (![(a : ℚ), b, c]) := by
  obtain ⟨-, -, h1, h2, h3, hcop⟩ := P1_of_triple ha hb hab hsum
  have := (trunc_le_count_le_three_height h1 h2 h3 hcop)
  rw [natAbs_triple hsum, ht3_triple hsum] at this
  rw [height_abc hab hsum]
  linarith [this.1, this.2]

end PartC

/-! ## Part D: bridge to Mathlib's `Height.logHeight` -/

section PartD

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
/-- Clearing denominators. -/
lemma exists_int_smul (v : ι → ℚ) :
    ∃ d : ℚ, d ≠ 0 ∧ ∃ w : ι → ℤ, d • v = fun i => (w i : ℚ) := by
  classical
  refine ⟨((∏ j, (v j).den : ℕ) : ℚ), ?_,
    fun i => (v i).num * (((∏ j, (v j).den) / (v i).den : ℕ) : ℤ), ?_⟩
  · have : (∏ j, (v j).den) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (v j).den_nz
    exact_mod_cast this
  · funext i
    obtain ⟨k, hk⟩ : (v i).den ∣ ∏ j, (v j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hk, Nat.mul_div_cancel_left _ (v i).pos]
    push_cast
    linear_combination (k : ℚ) * Rat.mul_den_eq_num (v i)

/-- Every nonzero rational vector is a `ℚ^×`-multiple of a primitive integer vector. -/
lemma exists_primitive (v : ι → ℚ) (hv : v ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧ ∃ g : ι → ℤ, Finset.univ.gcd g = 1 ∧ v = q • (fun i => (g i : ℚ)) := by
  obtain ⟨d, hd, w, hw⟩ := exists_int_smul v
  obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd w (Finset.univ_nonempty (α := ι))
  have hG : Finset.univ.gcd w ≠ 0 := by
    intro h
    apply hv
    funext i
    have h2 := congrFun hw i
    rw [hg i (Finset.mem_univ _), h, zero_mul] at h2
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_zero, mul_eq_zero, hd, false_or] at h2
    simpa using h2
  refine ⟨d⁻¹ * (Finset.univ.gcd w : ℤ), mul_ne_zero (inv_ne_zero hd) (by exact_mod_cast hG),
    g, hg1, ?_⟩
  funext i
  have h2 := congrFun hw i
  rw [hg i (Finset.mem_univ _)] at h2
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul] at h2 ⊢
  rw [mul_assoc, ← h2, inv_mul_cancel_left₀ hd]

omit [Nonempty ι] in
lemma primitive_of_gcd {g : ι → ℤ} (hg1 : Finset.univ.gcd g = 1) :
    ∀ p : ℕ, p.Prime → ∃ i, ¬ (p : ℤ) ∣ g i := by
  intro p hp
  by_contra h
  push Not at h
  have hd : (p : ℤ) ∣ Finset.univ.gcd g := Finset.dvd_gcd fun i _ => h i
  rw [hg1] at hd
  have := Int.eq_one_of_dvd_one (by positivity) hd
  have := hp.two_le
  omega

lemma archMax_int (g : ι → ℤ) :
    archMax (fun i => (g i : ℚ)) = (((⨆ i, |g i|) : ℤ) : ℝ) := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i => |g i|)
  rw [← hj]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    have := le_ciSup (Finite.bddAbove_range (fun i => |g i|)) i
    rw [← hj] at this
    simpa using (show ((|g i| : ℤ) : ℝ) ≤ ((|g j| : ℤ) : ℝ) by exact_mod_cast this)
  · have := le_archMax (fun i => (g i : ℚ)) j
    simpa using this

/-- **Bridge**: the round-1 datum `ProductFormula.height` equals Mathlib's
`Height.logHeight` on every nonzero vector of `ℚ^ι`. -/
theorem height_eq_logHeight (v : ι → ℚ) (hv : v ≠ 0) : height v = Height.logHeight v := by
  obtain ⟨q, hq, g, hg1, rfl⟩ := exists_primitive v hv
  have hg0 : (fun i => (g i : ℚ)) ≠ 0 := by
    intro h; apply hv; rw [h, smul_zero]
  rw [height_smul hq _ hg0, Height.logHeight_smul_eq_logHeight _ hq]
  have hm := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg1
  change height (Int.cast ∘ g) = Height.logHeight (Int.cast ∘ g)
  rw [hm]
  unfold height
  rw [show (Int.cast ∘ g : ι → ℚ) = fun i => (g i : ℚ) from rfl,
    heightS_primitive _ (primesOfVec_prime _) g (primitive_of_gcd hg1), archMax_int]

/-- On ℙ¹: `ht3 x y = Height.logHeight (x, y, y − x)` for primitive `(x : y)`. -/
theorem ht3_eq_logHeight {x y : ℤ} (hc : IsCoprime x y) (hne : vecQ x y ≠ 0) :
    ht3 x y = Height.logHeight (vecQ x y) := by
  rw [← height_P1 hc, height_eq_logHeight _ hne]

end PartD

/-! ## Part E: the Vojta form on all rational representatives (projective statement) -/

section PartE

/-- `N^(1)_D` with the canonical set of primes equals it for any admissible set. -/
lemma truncS_eq_canonical {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℚ) (hw : ∀ i, w i ≠ 0)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hadm : ∀ i, Admissible S (w i)) :
    truncS S w = truncS (primesOfVec w) w := by
  have hT : ∀ p ∈ S ∪ primesOfVec w, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hS p h
    · exact primesOfVec_prime w p h
  rw [← truncS_mono_eq Finset.subset_union_left hT hw hadm,
    truncS_mono_eq Finset.subset_union_right hT hw (fun i => admissible_primesOfVec' w i (hw i))]

/-- Vojta's truncated inequality stated on projective points: any rational vector
`v = (v₀, v₁, v₂)` on the line `X₂ = X₁ − X₀`, off `D = {X₀X₁X₂ = 0}`, with canonical primes. -/
def VojtaProj (ε C : ℝ) : Prop :=
  ∀ v : Fin 3 → ℚ, (∀ i, v i ≠ 0) → v 2 = v 1 - v 0 →
    height v ≤ (1 + ε) * truncS (primesOfVec v) v + C

lemma vecQ_eq (g : Fin 3 → ℤ) (h2 : g 2 = g 1 - g 0) :
    (fun i => (g i : ℚ)) = vecQ (g 0) (g 1) := by
  funext i; fin_cases i <;> simp [vecQ, vecZ, h2]

theorem vojtaProj_iff_vojtaP1 (ε C : ℝ) : VojtaProj ε C ↔ VojtaP1 ε C := by
  constructor
  · intro h x y hx hy hxy hc
    have hw := vecQ_ne_zero hx hy hxy
    have := h (vecQ x y) hw (by simp [vecQ, vecZ])
    rwa [← truncS_eq_canonical _ hw _ (supp_prime x y) (admissible_supp hx hy hxy)] at this
  · intro h v hv hrel
    have hv0 : v ≠ 0 := fun h0 => hv 0 (by simp [h0])
    obtain ⟨q, hq, g, hg1, rfl⟩ := exists_primitive v hv0
    have hgi : ∀ i, g i ≠ 0 := fun i hi => hv i (by simp [hi])
    have h2 : g 2 = g 1 - g 0 := by
      simp only [Pi.smul_apply, smul_eq_mul] at hrel
      have : (q : ℚ) * ((g 2 : ℚ) - (g 1 - g 0)) = 0 := by linear_combination hrel
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hq
      · exact_mod_cast (sub_eq_zero.mp h0)
    have hcop : IsCoprime (g 0) (g 1) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hdvd : ((Int.gcd (g 0) (g 1) : ℕ) : ℤ) ∣ Finset.univ.gcd g := by
        refine Finset.dvd_gcd fun i _ => ?_
        fin_cases i
        · exact Int.gcd_dvd_left _ _
        · exact Int.gcd_dvd_right _ _
        · simp only [Fin.reduceFinMk, Fin.isValue]
          rw [h2]; exact dvd_sub (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
      rw [hg1] at hdvd
      exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hdvd
    have hx : g 0 ≠ 0 := hgi 0
    have hy : g 1 ≠ 0 := hgi 1
    have hxy : g 0 ≠ g 1 := by intro he; apply hgi 2; rw [h2, he, sub_self]
    have hP := h (g 0) (g 1) hx hy hxy hcop
    have hw := vecQ_ne_zero hx hy hxy
    have hgv := vecQ_eq g h2
    rw [hgv] at hv ⊢
    set w := vecQ (g 0) (g 1)
    have hqw : ∀ i, (q • w) i ≠ 0 := hv
    set T := primesOfVec (q • w) ∪ supp (g 0) (g 1)
    have hT : ∀ p ∈ T, p.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact primesOfVec_prime _ p h
      · exact supp_prime _ _ p h
    have e1 : truncS (primesOfVec (q • w)) (q • w) = truncS T (q • w) :=
      (truncS_eq_canonical _ hqw T hT fun i p hp hd =>
        Finset.mem_union_left _ (admissible_primesOfVec' _ i (hqw i) p hp hd)).symm
    have e2 : truncS T (q • w) = truncS T w := truncS_smul T hT hq w hw
    have e3 : truncS T w = truncS (supp (g 0) (g 1)) w := by
      rw [truncS_eq_canonical _ hw T hT fun i p hp hd =>
          Finset.mem_union_right _ (admissible_supp hx hy hxy i p hp hd),
        truncS_eq_canonical _ hw _ (supp_prime _ _) (admissible_supp hx hy hxy)]
    rw [e1, e2, e3, height_smul hq w (fun h0 => hw 0 (by simp [h0]))]
    exact hP

/-- **Main equivalence**: abc(ε,C) ⇔ projective Vojta on ℙ¹(ℚ) ∖ {0,1,∞}. -/
theorem abc_iff_vojtaProj (ε C : ℝ) : AbcHolds ε C ↔ VojtaProj ε C :=
  (abc_iff_vojtaP1 ε C).trans (vojtaProj_iff_vojtaP1 ε C).symm

end PartE

end AdelesModPrimes.P1Truncated

#print axioms AdelesModPrimes.P1Truncated.first_main
#print axioms AdelesModPrimes.P1Truncated.truncS_smul
#print axioms AdelesModPrimes.P1Truncated.countS_smul
#print axioms AdelesModPrimes.P1Truncated.truncS_le_height
#print axioms AdelesModPrimes.P1Truncated.first_main_P1
#print axioms AdelesModPrimes.P1Truncated.truncS_P1
#print axioms AdelesModPrimes.P1Truncated.countS_P1
#print axioms AdelesModPrimes.P1Truncated.trunc_le_count_le_three_height
#print axioms AdelesModPrimes.P1Truncated.abc_iff_vojtaP1
#print axioms AdelesModPrimes.P1Truncated.abc_iff_sUnitL1
#print axioms AdelesModPrimes.P1Truncated.vojtaP1_iff_sUnitL1
#print axioms AdelesModPrimes.P1Truncated.vojtaP1_iff_defect
#print axioms AdelesModPrimes.P1Truncated.logRad_le_three_height
#print axioms AdelesModPrimes.P1Truncated.height_eq_logHeight
#print axioms AdelesModPrimes.P1Truncated.vojtaProj_iff_vojtaP1
#print axioms AdelesModPrimes.P1Truncated.abc_iff_vojtaProj
