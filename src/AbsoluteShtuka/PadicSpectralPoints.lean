/-
Track 51: are the ℓ-adic prime functionals Strassen spectral points?

The release's ℓ-adic functional `sInfPolynomial F ℓ G T y`
(`P/Framework/FlatPrimeFunctionals/PadicTensorValuations/SInfIntegral.lean`, project 11)
satisfies `subIdentity_60`: ψ(ℓ • T) = ψ(T) - 1. This file records, independently of the
release code, the three facts the memo
`research/padic-spectral-points/padic-spectral-points-memo.md` relies on.

1. `no_rational_point`: no functional that is monotone under ℚ-restriction can satisfy
   ψ(ℓ • T) = ψ(T) - 1. So the prime functionals are not points of Strassen's spectrum Δ(ℚ);
   their natural home is integral tensors under ℤ-restriction (`MaxCondition`), and
   `maxCondition_smul` shows ℓ • T ≤ T there.
2. `smith_identity`, `coprime_one_of_smith`, `smith_point_eq_pow`: on the scalar/diagonal
   layer of integral matrices, the Smith equivalence diag(d, e) ~ diag(1, d e) forces every
   multiplicative, additive point to see at most one prime ℓ, and then f(n) = f(ℓ)^{v_ℓ(n)}.
   `pow_padicValNat_smith` is the converse.
3. `log_eq_sum_valuation`, `log_rad_eq_sum`, `rad_not_homogeneous`: weighted by log ℓ, the
   valuation-linear points (ε > 0) sum to log c; the residue endpoints (ε = 0) sum to log rad c;
   and log rad is not ⊗-homogeneous, so no homogeneous functional (such as `mulIdentity_675`)
   can produce it.
-/
import P.Framework.TensorValuations.LabelledTensors.LabelledTensor

namespace AbsoluteShtuka.PadicSpectralPoints

open ArithmeticProofFramework Finset

/-! ## 1. Rational monotonicity forces scale invariance -/

section NoGo

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- Multiply leg `v₀` by `c`, identity on the other legs. -/
def scaleMaps (v₀ : V) (c : ℚ) : ∀ v, X v → X v → ℚ :=
  fun v a b => if a = b then (if v = v₀ then c else 1) else 0

theorem applyTensorMaps_scaleMaps (v₀ : V) (c : ℚ) (T : (∀ v, X v) → ℚ) (x : ∀ v, X v) :
    applyTensorMaps (scaleMaps v₀ c) T x = c * T x := by
  unfold applyTensorMaps
  rw [Fintype.sum_eq_single x]
  · simp [scaleMaps, Finset.prod_ite_eq']
  · intro z hz
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ z v := by
      by_contra h
      push Not at h
      exact hz (funext fun v => (h v).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [scaleMaps, hv]), zero_mul]

theorem isRationalTensorRestriction_smul (v₀ : V) (c : ℚ) (T : (∀ v, X v) → ℚ) :
    IsRationalTensorRestriction (c • T) T :=
  ⟨scaleMaps v₀ c, fun x => by rw [applyTensorMaps_scaleMaps]; rfl⟩

/-- Integral scaling is an integral restriction: ℓ • T ≤ T for `MaxCondition`. -/
theorem maxCondition_smul (v₀ : V) (n : ℤ) (T : (∀ v, X v) → ℚ) :
    MaxCondition ((n : ℚ) • T) T := by
  refine ⟨fun v a b => if a = b then (if v = v₀ then n else 1) else 0, fun x => ?_⟩
  have h : (fun v a b => (((if a = b then (if v = v₀ then n else 1) else 0 : ℤ)) : ℚ)) =
      (scaleMaps (X := X) v₀ (n : ℚ)) := by
    funext v a b
    by_cases hab : a = b <;> by_cases hv : v = v₀ <;> simp [scaleMaps, hab, hv]
  rw [h, applyTensorMaps_scaleMaps]
  rfl

/-- Any functional monotone under ℚ-restriction is invariant under nonzero scaling. -/
theorem scale_invariant (ψ : ((∀ v, X v) → ℚ) → ℝ)
    (hmono : ∀ S T : (∀ v, X v) → ℚ, IsRationalTensorRestriction S T → S ≠ 0 → ψ S ≤ ψ T)
    (v₀ : V) {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : ψ (c • T) = ψ T := by
  apply le_antisymm (hmono _ _ (isRationalTensorRestriction_smul v₀ c T) (smul_ne_zero hc hT))
  have h := hmono T (c • T) (by
    have := isRationalTensorRestriction_smul v₀ c⁻¹ (c • T)
    rwa [inv_smul_smul₀ hc] at this) hT
  exact h

/-- **No-go.** The ℓ-adic rule ψ(ℓ • T) = ψ(T) - 1 (`subIdentity_60` in the release) is
incompatible with monotonicity under ℚ-restriction. So the prime functionals are not points
of Strassen's spectrum of ℚ-tensors, and this failure is essential: ℓ is a unit in ℚ. -/
theorem no_rational_point (ψ : ((∀ v, X v) → ℚ) → ℝ)
    (hmono : ∀ S T : (∀ v, X v) → ℚ, IsRationalTensorRestriction S T → S ≠ 0 → ψ S ≤ ψ T)
    (v₀ : V) {ℓ : ℕ} (hℓ : ℓ ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0)
    (hscale : ψ ((ℓ : ℚ) • T) = ψ T - 1) : False := by
  rw [scale_invariant ψ hmono v₀ (by exact_mod_cast hℓ) hT] at hscale
  linarith

end NoGo

/-! ## 2. The two-site layer: Smith equivalence forces one prime per point -/

/-- The explicit unimodular change of basis diag(d, e) ~ diag(1, d e) when u d + v e = 1. -/
theorem smith_identity (d e u v : ℤ) (h : u * d + v * e = 1) :
    !![u, v; -e, d] * !![d, 0; 0, e] * !![1, -(v * e); 1, u * d] = !![1, 0; 0, d * e] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | linear_combination h
    | linear_combination (d * e) * h
    | ring

theorem smith_left_det (d e u v : ℤ) (h : u * d + v * e = 1) : (!![u, v; -e, d]).det = 1 := by
  rw [Matrix.det_fin_two_of]; linear_combination h

theorem smith_right_det (d e u v : ℤ) (h : u * d + v * e = 1) :
    (!![1, -(v * e); 1, u * d]).det = 1 := by
  rw [Matrix.det_fin_two_of]; linear_combination h

/-- A point evaluated on 1×1 diagonal blocks: additive on blocks, so diag(d, e) has value
f d + f e, and multiplicative, so diag(1, d e) has value 1 + f d * f e. Smith equivalence
makes these equal, which forces one of f d, f e to be 1. -/
theorem coprime_one_of_smith (f : ℕ → ℝ) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hsmith : ∀ d e, Nat.Coprime d e → f d + f e = 1 + f (d * e)) {d e : ℕ}
    (h : Nat.Coprime d e) : f d = 1 ∨ f e = 1 := by
  have h1 := hsmith d e h
  rw [hmul] at h1
  have : (f d - 1) * (f e - 1) = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 this with h2 | h2
  · left; linarith
  · right; linarith

/-- Two distinct primes cannot both be seen by one point. -/
theorem at_most_one_prime (f : ℕ → ℝ) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hsmith : ∀ d e, Nat.Coprime d e → f d + f e = 1 + f (d * e)) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : f p = 1 ∨ f q = 1 :=
  coprime_one_of_smith f hmul hsmith ((Nat.coprime_primes hp hq).2 hpq)

/-- Classification on the scalar layer: if f is completely multiplicative, f 1 = 1, and f is 1 on
every prime other than ℓ, then f n = (f ℓ) ^ v_ℓ(n). (Smith compatibility supplies the hypothesis
`hother` via `at_most_one_prime`.) -/
theorem smith_point_eq_pow (f : ℕ → ℝ) (hmul : ∀ a b, f (a * b) = f a * f b) (h1 : f 1 = 1)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hother : ∀ p, p.Prime → p ≠ ℓ → f p = 1) {n : ℕ} (hn : n ≠ 0) :
    f n = f ℓ ^ n.factorization ℓ := by
  induction n using Nat.recOnPrimePow with
  | zero => exact absurd rfl hn
  | one => simp [h1]
  | prime_pow_mul a p k hp hpa hk ih =>
    have ha : a ≠ 0 := by rintro rfl; exact hpa (dvd_zero p)
    have hpow : ∀ m : ℕ, f (p ^ m) = f p ^ m := by
      intro m; induction m with
      | zero => simp [h1]
      | succ m ihm => rw [pow_succ, hmul, ihm, pow_succ]
    rw [hmul, hpow, ih ha, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha,
      Finsupp.add_apply, hp.factorization_pow]
    by_cases hpl : p = ℓ
    · subst hpl
      rw [Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpa]
      simp
    · rw [hother p hp hpl, one_pow, one_mul, Finsupp.single_eq_of_ne (Ne.symm hpl), zero_add]

/-- Converse: f(n) = ε ^ v_ℓ(n) satisfies the Smith identity. -/
theorem pow_padicValNat_smith (ℓ : ℕ) [Fact ℓ.Prime] (ε : ℝ) {d e : ℕ} (hd : d ≠ 0)
    (he : e ≠ 0) (h : Nat.Coprime d e) :
    ε ^ padicValNat ℓ d + ε ^ padicValNat ℓ e = 1 + ε ^ padicValNat ℓ (d * e) := by
  rw [padicValNat.mul hd he, pow_add]
  have : padicValNat ℓ d = 0 ∨ padicValNat ℓ e = 0 := by
    by_contra hc
    push Not at hc
    have h1 : ℓ ∣ d := dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.2 hc.1)
    have h2 : ℓ ∣ e := dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.2 hc.2)
    exact (Fact.out : ℓ.Prime).one_lt.ne' (Nat.eq_one_of_dvd_coprimes h h1 h2)
  rcases this with h0 | h0 <;> rw [h0] <;> ring

/-! ## 3. Where the radical sits -/

/-- Valuation-linear points (ε > 0), weighted by log ℓ: Σ_ℓ log ℓ · v_ℓ(c) = log c. -/
theorem log_eq_sum_valuation {c : ℕ} (hc : c ≠ 0) :
    ∑ p ∈ c.primeFactors, Real.log p * c.factorization p = Real.log c := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hc]
  rw [Nat.prod_factorization_eq_prod_primeFactors, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow, mul_comm]
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- Residue endpoints (ε = 0: rank mod ℓ, which kills c exactly when ℓ ∣ c), weighted by log ℓ:
Σ_{ℓ ∣ c} log ℓ = log rad c. -/
theorem log_rad_eq_sum (c : ℕ) :
    ∑ p ∈ c.primeFactors, Real.log p = Real.log (∏ p ∈ c.primeFactors, p : ℕ) := by
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- log rad is not ⊗-homogeneous on scalars (rad (c ^ k) = rad c), so it is not
Σ_ℓ log ℓ · (deficiency of any homogeneous functional), e.g. one obeying `mulIdentity_675`. -/
theorem rad_not_homogeneous :
    ¬ ∃ D : ℕ → ℝ, (∀ c k : ℕ, D (c ^ k) = k * D c) ∧
      ∀ c : ℕ, 0 < c → D c = Real.log (∏ p ∈ c.primeFactors, p : ℕ) := by
  rintro ⟨D, hhom, hrad⟩
  have h2 := hrad 2 (by norm_num)
  have h4 := hrad (2 ^ 2) (by norm_num)
  have hk := hhom 2 2
  rw [Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two] at h4
  rw [Nat.Prime.primeFactors Nat.prime_two] at h2
  simp only [Finset.prod_singleton] at h2 h4
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  push_cast at hk h2 h4
  linarith

end AbsoluteShtuka.PadicSpectralPoints
