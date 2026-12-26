import Mathlib

/-!
# Product formula and the height datum on ℙ(ℚⁿ) = (𝔸-points)/ℚ^×

Round 1, slug `product-formula`.  Elementary, self-contained (only `padicNorm`):

* `prod_formula` / `log_prod_formula` : `|q|_∞ · ∏_{p ∈ S} |q|_p = 1` for any finite set
  `S` of primes containing the primes of `num q · den q`  (additive form: sum of logs = 0).
* `heightS S v = log max_i |v_i|_∞ + ∑_{p ∈ S} log max_i |v_i|_p`.
  - `heightS_nonneg` : `0 ≤ heightS S v` as soon as `S` contains the primes of ONE nonzero
    coordinate ("covolume of ℚ in 𝔸 is 1", at the level of heights).
  - `heightS_mono_eq` : independence of `S` once `S` is admissible for every coordinate.
  - `heightS_smul` / `height_smul` : `h(q • v) = h(v)` for `q ∈ ℚ^×` (projective invariance).
* `heightS_primitive` : for a primitive integer vector every finite-place term vanishes,
  so the datum is `log max |v_i|_∞`; `height_abc` : `h(a : b : c) = log c` for coprime
  `a + b = c`.  The radical is invisible to this datum.

Mathlib also has the general framework `Height.AdmissibleAbsValues`, `Height.logHeight`,
`Projectivization.logHeight` (Mathlib/NumberTheory/Height/*) and the number-field product
formula `NumberField.prod_abs_eq_one` (NumberField/ProductFormula.lean); the present file is a
hands-on ℚ-version using only `padicNorm`.
-/

namespace AdelesModPrimes.ProductFormula

open Finset Real

/-- `S` is admissible for `q`: it contains every prime dividing the numerator or denominator. -/
def Admissible (S : Finset ℕ) (q : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → (p ∣ q.num.natAbs ∨ p ∣ q.den) → p ∈ S

/-- The canonical finite set of primes of `q`. -/
def primesOf (q : ℚ) : Finset ℕ := (q.num.natAbs * q.den).primeFactors

lemma primesOf_prime (q : ℚ) : ∀ p ∈ primesOf q, p.Prime :=
  fun _ hp => (Nat.mem_primeFactors.mp hp).1

lemma admissible_primesOf {q : ℚ} (hq : q ≠ 0) : Admissible (primesOf q) q := by
  intro p hp h
  have hn : q.num.natAbs ≠ 0 := by simpa using hq
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, mul_ne_zero hn q.den_ne_zero⟩
  rcases h with h | h
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right h _

lemma Admissible.mono {S T : Finset ℕ} {q : ℚ} (h : Admissible S q) (hST : S ⊆ T) :
    Admissible T q := fun p hp hd => hST (h p hp hd)

/-- Product formula for natural numbers. -/
lemma prod_padicNorm_nat (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ n : ℕ, n ≠ 0 → (∀ p, p.Prime → p ∣ n → p ∈ S) →
      ∏ p ∈ S, padicNorm p (n : ℚ) = (n : ℚ)⁻¹ := by
  intro n
  induction n using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one =>
    intro _ _
    simp
  | prime q hq =>
    intro _ hdiv
    have hqS : q ∈ S := hdiv q hq dvd_rfl
    rw [← Finset.mul_prod_erase S _ hqS]
    have := Fact.mk hq
    rw [padicNorm.padicNorm_p_of_prime, Finset.prod_eq_one, mul_one]
    intro p hp
    have := Fact.mk (hS p (Finset.mem_of_mem_erase hp))
    exact padicNorm.padicNorm_of_prime_of_ne (Finset.ne_of_mem_erase hp)
  | mul a b iha ihb =>
    intro hab hdiv
    have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    rw [Nat.cast_mul,
      Finset.prod_congr rfl (fun p hp => by
        have := Fact.mk (hS p hp); exact padicNorm.mul (p := p) (a : ℚ) (b : ℚ)),
      Finset.prod_mul_distrib,
      iha ha (fun p hp h => hdiv p hp (dvd_mul_of_dvd_left h b)),
      ihb hb (fun p hp h => hdiv p hp (dvd_mul_of_dvd_right h a)), mul_inv]

lemma padicNorm_abs (p : ℕ) (x : ℚ) : padicNorm p |x| = padicNorm p x := by
  rcases abs_choice x with h | h <;> simp [h, padicNorm.neg]

/-- **Product formula for ℚ^×** (multiplicative form). -/
theorem prod_formula (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {q : ℚ} (hq : q ≠ 0)
    (hadm : Admissible S q) : |q| * ∏ p ∈ S, padicNorm p q = 1 := by
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hn : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum
  have habs : ((q.num.natAbs : ℕ) : ℚ) = |(q.num : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h1 : ∏ p ∈ S, padicNorm p q
      = (∏ p ∈ S, padicNorm p ((q.num.natAbs : ℕ) : ℚ)) / ∏ p ∈ S, padicNorm p (q.den : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have := Fact.mk (hS p hp)
    conv_lhs => rw [← Rat.num_div_den q]
    rw [padicNorm.div, habs, padicNorm_abs]
  rw [h1, prod_padicNorm_nat S hS _ hn (fun p hp h => hadm p hp (Or.inl h)),
    prod_padicNorm_nat S hS _ q.den_ne_zero (fun p hp h => hadm p hp (Or.inr h)), habs]
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have ha : |(q.num : ℚ)| ≠ 0 := by simpa using hnum
  have hq' : |q| = |(q.num : ℚ)| / (q.den : ℚ) := by
    calc |q| = |((q.num : ℚ) / (q.den : ℚ))| := by rw [Rat.num_div_den]
      _ = _ := by rw [abs_div, Nat.abs_cast]
  rw [hq']
  field_simp

/-- **Product formula for ℚ^×**, additive (log) form over ℝ:
`log |q|_∞ + ∑_{p ∈ S} log |q|_p = 0`. -/
theorem log_prod_formula (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {q : ℚ} (hq : q ≠ 0)
    (hadm : Admissible S q) :
    Real.log |(q : ℝ)| + ∑ p ∈ S, Real.log (padicNorm p q : ℝ) = 0 := by
  have hne : ∀ p ∈ S, (padicNorm p q : ℝ) ≠ 0 := fun p hp => by
    have := Fact.mk (hS p hp)
    exact_mod_cast padicNorm.ne_zero hq
  rw [← Real.log_prod hne, ← Real.log_mul (by simpa using hq)
    (Finset.prod_ne_zero_iff.mpr hne)]
  have := congrArg (fun x : ℚ => (x : ℝ)) (prod_formula S hS hq hadm)
  push_cast at this
  rw [this, Real.log_one]

/-- Canonical version: sum over the primes of `num · den`. -/
theorem log_prod_formula_canonical {q : ℚ} (hq : q ≠ 0) :
    Real.log |(q : ℝ)| + ∑ p ∈ primesOf q, Real.log (padicNorm p q : ℝ) = 0 :=
  log_prod_formula _ (primesOf_prime q) hq (admissible_primesOf hq)

/-! ## The height datum -/

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `max_i |v_i|_∞`. -/
noncomputable def archMax (v : ι → ℚ) : ℝ := univ.sup' univ_nonempty (fun i => |((v i : ℚ) : ℝ)|)

/-- `max_i |v_i|_p`. -/
noncomputable def pMax (p : ℕ) (v : ι → ℚ) : ℝ :=
  univ.sup' univ_nonempty (fun i => ((padicNorm p (v i) : ℚ) : ℝ))

/-- The (logarithmic Weil) height datum with respect to a finite set of primes `S`. -/
noncomputable def heightS (S : Finset ℕ) (v : ι → ℚ) : ℝ :=
  Real.log (archMax v) + ∑ p ∈ S, Real.log (pMax p v)

/-- The canonical finite set of primes of a vector. -/
def primesOfVec (v : ι → ℚ) : Finset ℕ := univ.biUnion (fun i => primesOf (v i))

/-- The canonical height: `S` = all primes of numerators and denominators of the coordinates. -/
noncomputable def height (v : ι → ℚ) : ℝ := heightS (primesOfVec v) v

lemma primesOfVec_prime (v : ι → ℚ) : ∀ p ∈ primesOfVec v, p.Prime := by
  intro p hp
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
  exact primesOf_prime _ p hi

lemma admissible_primesOfVec {v : ι → ℚ} (i : ι) (hi : v i ≠ 0) :
    Admissible (primesOfVec v) (v i) := fun p hp hd =>
  Finset.mem_biUnion.mpr ⟨i, mem_univ _, admissible_primesOf hi p hp hd⟩

lemma admissible_primesOfVec' (v : ι → ℚ) :
    ∀ i, v i ≠ 0 → Admissible (primesOfVec v) (v i) :=
  fun i hi => admissible_primesOfVec i hi

lemma sup'_const_mul (c : ℝ) (hc : 0 ≤ c) (f : ι → ℝ) :
    univ.sup' univ_nonempty (fun i => c * f i) = c * univ.sup' univ_nonempty f := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' f (mem_univ i)) hc)
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' univ_nonempty f
    rw [hj]
    exact Finset.le_sup' (fun i => c * f i) (mem_univ j)

lemma le_archMax (v : ι → ℚ) (i : ι) : |((v i : ℚ) : ℝ)| ≤ archMax v :=
  Finset.le_sup' (fun i => |((v i : ℚ) : ℝ)|) (mem_univ i)

lemma le_pMax (p : ℕ) (v : ι → ℚ) (i : ι) : ((padicNorm p (v i) : ℚ) : ℝ) ≤ pMax p v :=
  Finset.le_sup' (fun i => ((padicNorm p (v i) : ℚ) : ℝ)) (mem_univ i)

/-- **Height positivity** ("covolume of ℚ in 𝔸 is 1"): `0 ≤ h_S(v)` whenever `S` is a set
of primes containing the primes of one nonzero coordinate `v i`. -/
theorem heightS_nonneg (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (v : ι → ℚ) (i : ι)
    (hi : v i ≠ 0) (hadm : Admissible S (v i)) : 0 ≤ heightS S v := by
  rw [← log_prod_formula S hS hi hadm, heightS]
  have harch : 0 < |((v i : ℚ) : ℝ)| := by simpa using hi
  refine add_le_add (Real.log_le_log harch (le_archMax v i)) (Finset.sum_le_sum ?_)
  intro p hp
  have : Fact p.Prime := Fact.mk (hS p hp)
  have hpos : (0 : ℝ) < (padicNorm p (v i) : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.ne_zero hi).symm
  exact Real.log_le_log hpos (le_pMax p v i)

theorem height_nonneg (v : ι → ℚ) (hv : v ≠ 0) : 0 ≤ height v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact heightS_nonneg _ (primesOfVec_prime v) v i hi (admissible_primesOfVec i hi)

lemma archMax_pos (v : ι → ℚ) (hv : v ≠ 0) : 0 < archMax v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (by simpa using hi) (le_archMax v i)

lemma pMax_pos (p : ℕ) (hp : p.Prime) (v : ι → ℚ) (hv : v ≠ 0) : 0 < pMax p v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have := Fact.mk hp
  have : (0 : ℝ) < (padicNorm p (v i) : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.ne_zero hi).symm
  exact lt_of_lt_of_le this (le_pMax p v i)

/-- **Projective invariance** (ℚ^× acts trivially on the datum), for fixed admissible `S`. -/
theorem heightS_smul (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {q : ℚ} (hq : q ≠ 0)
    (hadm : Admissible S q) (v : ι → ℚ) (hv : v ≠ 0) :
    heightS S (q • v) = heightS S v := by
  have harch : archMax (q • v) = |(q : ℝ)| * archMax v := by
    unfold archMax
    rw [← sup'_const_mul _ (abs_nonneg _)]
    congr 1; funext i; simp [abs_mul]
  have hp' : ∀ p ∈ S, pMax p (q • v) = (padicNorm p q : ℝ) * pMax p v := by
    intro p hp
    have := Fact.mk (hS p hp)
    unfold pMax
    rw [← sup'_const_mul _ (by exact_mod_cast padicNorm.nonneg q)]
    congr 1; funext i; simp
  have hq0 : |(q : ℝ)| ≠ 0 := by simpa using hq
  unfold heightS
  have hlog : ∀ p ∈ S, Real.log (pMax p (q • v))
      = Real.log (padicNorm p q : ℝ) + Real.log (pMax p v) := by
    intro p hp
    have : Fact p.Prime := Fact.mk (hS p hp)
    have h1 : (padicNorm p q : ℝ) ≠ 0 := by exact_mod_cast padicNorm.ne_zero hq
    rw [hp' p hp, Real.log_mul h1 (pMax_pos p (hS p hp) v hv).ne']
  rw [harch, Real.log_mul hq0 (archMax_pos v hv).ne', Finset.sum_congr rfl hlog,
    Finset.sum_add_distrib]
  linarith [log_prod_formula S hS hq hadm]

/-- A prime outside an admissible set has `|q|_p = 1`. -/
lemma padicNorm_eq_one_of_not_mem {S : Finset ℕ} {q : ℚ} (_hq : q ≠ 0) (hadm : Admissible S q)
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) : padicNorm p q = 1 := by
  have := Fact.mk hp
  have h1 : padicNorm p (q.num : ℚ) = 1 := by
    rw [padicNorm.int_eq_one_iff, Int.natCast_dvd]
    exact fun h => hpS (hadm p hp (Or.inl h))
  have h2 : padicNorm p (q.den : ℚ) = 1 := by
    rw [padicNorm.nat_eq_one_iff]
    exact fun h => hpS (hadm p hp (Or.inr h))
  rw [← Rat.num_div_den q, padicNorm.div, h1, h2, div_one]

lemma pMax_eq_one {S : Finset ℕ} {v : ι → ℚ} (hv : v ≠ 0)
    (hadm : ∀ i, v i ≠ 0 → Admissible S (v i))
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) : pMax p v = 1 := by
  have := Fact.mk hp
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    by_cases hi : v i = 0
    · simp [hi]
    · rw [padicNorm_eq_one_of_not_mem hi (hadm i hi) hp hpS]; simp
  · have := le_pMax p v j
    rw [padicNorm_eq_one_of_not_mem hj (hadm j hj) hp hpS] at this
    simpa using this

/-- **Independence of `S`**: enlarging an admissible set of primes does not change the datum. -/
theorem heightS_mono_eq {S T : Finset ℕ} (hST : S ⊆ T) (hT : ∀ p ∈ T, p.Prime) {v : ι → ℚ}
    (hv : v ≠ 0) (hadm : ∀ i, v i ≠ 0 → Admissible S (v i)) : heightS T v = heightS S v := by
  unfold heightS
  rw [← Finset.sum_sdiff hST, Finset.sum_eq_zero, zero_add]
  intro p hp
  obtain ⟨hpT, hpS⟩ := Finset.mem_sdiff.mp hp
  rw [pMax_eq_one hv hadm (hT p hpT) hpS, Real.log_one]

/-- **Projective invariance of the canonical height**: `h(q • v) = h(v)` for `q ∈ ℚ^×`.
So `height` is a function on `ℙ(ℚ^ι) = (ℚ^ι ∖ 0)/ℚ^×`. -/
theorem height_smul {q : ℚ} (hq : q ≠ 0) (v : ι → ℚ) (hv : v ≠ 0) :
    height (q • v) = height v := by
  have hqv : q • v ≠ 0 := smul_ne_zero hq hv
  set T := primesOfVec v ∪ primesOfVec (q • v) ∪ primesOf q
  have hT : ∀ p ∈ T, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact primesOfVec_prime v p h
      · exact primesOfVec_prime _ p h
    · exact primesOf_prime q p h
  unfold height
  rw [← heightS_mono_eq (T := T) (fun p hp => by simp [T, hp]) hT hqv
      (admissible_primesOfVec' _),
    heightS_smul T hT hq ((admissible_primesOf hq).mono (by intro p hp; simp [T, hp])) v hv,
    heightS_mono_eq (fun p hp => by simp [T, hp]) hT hv (admissible_primesOfVec' _)]

/-! ## Primitive integer vectors and abc triples: the radical is invisible -/

/-- For a primitive integer vector, every finite-place term of the datum vanishes. -/
theorem pMax_primitive (v : ι → ℤ) {p : ℕ} (hp : p.Prime) (hprim : ∃ i, ¬ (p : ℤ) ∣ v i) :
    pMax p (fun i => (v i : ℚ)) = 1 := by
  have := Fact.mk hp
  obtain ⟨j, hj⟩ := hprim
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => by exact_mod_cast padicNorm.of_int (v i))
  · have := le_pMax p (fun i => (v i : ℚ)) j
    rw [(padicNorm.int_eq_one_iff (v j)).mpr hj] at this
    simpa using this

theorem heightS_primitive (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (v : ι → ℤ)
    (hprim : ∀ p : ℕ, p.Prime → ∃ i, ¬ (p : ℤ) ∣ v i) :
    heightS S (fun i => (v i : ℚ)) = Real.log (archMax (fun i => (v i : ℚ))) := by
  unfold heightS
  rw [Finset.sum_eq_zero, add_zero]
  intro p hp
  rw [pMax_primitive v (hS p hp) (hprim p (hS p hp)), Real.log_one]

/-- **abc triples**: for coprime `a, b` with `a + b = c` (`c ≠ 0`), the height datum of
the projective point `(a : b : c)` is `log c`, for every admissible set of primes `S`;
in particular every per-prime contribution is `0` and the radical never appears. -/
theorem heightS_abc (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {a b c : ℕ}
    (hab : Nat.Coprime a b) (habc : a + b = c) :
    heightS S (![(a : ℚ), b, c]) = Real.log c := by
  have hv : (![(a : ℚ), b, c]) = fun i => ((![(a : ℤ), b, c] i : ℤ) : ℚ) := by
    funext i; fin_cases i <;> simp
  rw [hv, heightS_primitive S hS]
  · congr 1
    unfold archMax
    apply le_antisymm
    · refine Finset.sup'_le _ _ (fun i _ => ?_)
      fin_cases i <;> simp <;> omega
    · exact le_trans (le_of_eq (by simp))
        (Finset.le_sup' (fun i : Fin 3 => |(((![(a : ℤ), b, c] i : ℤ) : ℚ) : ℝ)|)
          (mem_univ (2 : Fin 3)))
  · intro p hp
    by_contra h
    push Not at h
    have ha := h 0
    have hb := h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.natCast_dvd_natCast] at ha hb
    exact hp.ne_one (Nat.dvd_one.mp (hab ▸ Nat.dvd_gcd ha hb))

theorem height_abc {a b c : ℕ} (hab : Nat.Coprime a b) (habc : a + b = c) :
    height (![(a : ℚ), b, c]) = Real.log c :=
  heightS_abc _ (primesOfVec_prime _) hab habc

/-- Same datum, different radicals: `(1 : 8 : 9)` (rad 6), `(2 : 7 : 9)` (rad 42) and
`(4 : 5 : 9)` (rad 30) all have height `log 9`. -/
example : height (![(1 : ℚ), 8, 9]) = height (![(4 : ℚ), 5, 9]) ∧
    height (![(2 : ℚ), 7, 9]) = Real.log 9 := by
  have h1 := height_abc (a := 1) (b := 8) (c := 9) (by norm_num) (by norm_num)
  have h2 := height_abc (a := 4) (b := 5) (c := 9) (by norm_num) (by norm_num)
  have h3 := height_abc (a := 2) (b := 7) (c := 9) (by norm_num) (by norm_num)
  push_cast at h1 h2 h3
  exact ⟨h1.trans h2.symm, h3⟩

end AdelesModPrimes.ProductFormula

open AdelesModPrimes.ProductFormula in
section
#print axioms prod_formula
#print axioms log_prod_formula
#print axioms heightS_nonneg
#print axioms height_nonneg
#print axioms heightS_smul
#print axioms heightS_mono_eq
#print axioms height_smul
#print axioms heightS_primitive
#print axioms height_abc
end
