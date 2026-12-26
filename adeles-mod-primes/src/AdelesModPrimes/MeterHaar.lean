import Mathlib

/-!
# MeterHaar: the every-prime meter measured against Ẑ (round 1, slug `meter-haar`)

Memo: `research/adeles-mod-primes/round1/meter-haar/meter-haar-memo.md`.

Pieces closed here (open items of the every-prime memo, §4 item 3):

* `integral_ceil_sub` : `∫₀¹ ⌈c − a⌉ dc = 1 − a` for every real `a`
  (the scale/orbit averaging step: the "½" of the meter);
* `sum_card_pow_dvd` : `∑_{x=1}^{ℓ^k} #{i < k : ℓ^{i+1} ∣ x} = 1 + ℓ + ⋯ + ℓ^{k−1}`
  (Haar average of the truncated valuation on ℤ/ℓ^k equals the index `ι`
  of ℤ_ℓ[ℤ/ℓ^k] in its maximal order);
* `card_pow_dvd_eq_min` : the count above is `min (v_ℓ x) k`;
* `iota_div_q_le`, `upper_le_two` : `ι/q ≤ 1/(ℓ−1)`, so the per-prime upper value
  `½ + ι/q + 1/(ℓ−1)` is `≤ ½ + 2/(ℓ−1)` (constant 3 of the memo improves to 2);
* `global_meter_bounds` : summing per-prime bounds over the primes of `N`
  gives `½ log rad N ≤ F ≤ ½ log rad N + 2 ∑ log ℓ/(ℓ−1)`;
* `log_eq_sum_factorization` : product formula on ℕ (`log n = ∑ v_ℓ(n) log ℓ`),
  and `log_rad_le_log` (easy direction);
* `lp_duality_step` : the Farkas / LP-duality step, finite form: if every dual
  potential has objective `≤ U` then a primal law exists with cost `≤ U`;
* `uniform_marginal_law_exists` : its three-leg specialisation (uniform marginals).
-/

open Finset BigOperators

namespace MeterHaar

/-! ## 1. The averaging identity over one scale period -/

/-- `∫₀¹ ⌈c − a⌉ dc = 1 − a` for every real `a`; equivalently the mean of
`⌈u⌉ − u` over a period is `½`. -/
theorem integral_ceil_sub (a : ℝ) :
    ∫ c in (0:ℝ)..1, ((⌈c - a⌉ : ℤ) : ℝ) = 1 - a := by
  set m : ℤ := ⌈-a⌉ with hm
  have h1 : ((m : ℝ)) - 1 < -a := by
    have := Int.ceil_lt_add_one (-a); linarith
  have h2 : -a ≤ (m : ℝ) := Int.le_ceil _
  set b : ℝ := a + m with hb
  have hb0 : 0 ≤ b := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hmono : Monotone (fun c : ℝ => ((⌈c - a⌉ : ℤ) : ℝ)) := by
    intro x y hxy
    exact Int.cast_le.mpr (Int.ceil_mono (by linarith))
  have hint : ∀ p q : ℝ, IntervalIntegrable (fun c : ℝ => ((⌈c - a⌉ : ℤ) : ℝ))
      MeasureTheory.volume p q := fun p q => hmono.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 b) (hint b 1)]
  have e1 : ∫ c in (0:ℝ)..b, ((⌈c - a⌉ : ℤ) : ℝ) = ∫ c in (0:ℝ)..b, (m : ℝ) := by
    apply intervalIntegral.integral_congr
    intro c hc
    rw [Set.uIcc_of_le hb0] at hc
    simp only
    congr 1
    rw [Int.ceil_eq_iff]
    constructor <;> linarith [hc.1, hc.2]
  have e2 : ∫ c in b..1, ((⌈c - a⌉ : ℤ) : ℝ) = ∫ c in b..1, ((m : ℝ) + 1) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun c hc => ?_
    rw [Set.uIoc_of_le hb1] at hc
    have : ⌈c - a⌉ = m + 1 := by
      rw [Int.ceil_eq_iff]; push_cast
      constructor <;> linarith [hc.1, hc.2]
    rw [this]; push_cast; ring
  rw [e1, e2]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [hb]; ring

/-- The same identity in "excess" form: `∫₀¹ (⌈c − a⌉ − (c − a)) dc = ½`. -/
theorem integral_ceil_excess (a : ℝ) :
    ∫ c in (0:ℝ)..1, (((⌈c - a⌉ : ℤ) : ℝ) - (c - a)) = 1 / 2 := by
  have hmono : Monotone (fun c : ℝ => ((⌈c - a⌉ : ℤ) : ℝ)) := by
    intro x y hxy
    exact Int.cast_le.mpr (Int.ceil_mono (by linarith))
  rw [intervalIntegral.integral_sub hmono.intervalIntegrable
    (by exact (continuous_id.sub continuous_const).intervalIntegrable _ _),
    integral_ceil_sub, intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
    intervalIntegrable_const]
  simp
  ring

/-! ## 2. Haar averages on ℤ/ℓ^k: the index ι as an expected valuation -/

/-- Counting form of `E_{x ∈ ℤ/ℓ^k} min(v_ℓ x, k) = ι/ℓ^k`: summing, over the representatives
`1, …, ℓ^k` (with `ℓ^k` standing for `0`), the number of `i < k` with `ℓ^{i+1} ∣ x` gives
`1 + ℓ + ⋯ + ℓ^{k−1}`. -/
theorem sum_card_pow_dvd (p k : ℕ) (hp : 0 < p) :
    ∑ x ∈ Ioc 0 (p ^ k), #{i ∈ range k | p ^ (i + 1) ∣ x} = ∑ i ∈ range k, p ^ i := by
  simp_rw [card_filter]
  rw [Finset.sum_comm]
  have h : ∀ i ∈ range k, (∑ x ∈ Ioc 0 (p ^ k), if p ^ (i + 1) ∣ x then 1 else 0)
      = p ^ (k - 1 - i) := by
    intro i hi
    rw [← card_filter, Nat.Ioc_filter_dvd_card_eq_div]
    have hik : i + 1 ≤ k := mem_range.mp hi
    rw [Nat.pow_div hik hp]; congr 1; omega
  rw [Finset.sum_congr rfl h, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1; have := mem_range.mp hi; omega

/-- The count `#{i < k : ℓ^{i+1} ∣ x}` is the truncated valuation `min (v_ℓ x) k`. -/
theorem card_pow_dvd_eq_min (p k x : ℕ) [hp : Fact p.Prime] (hx : x ≠ 0) :
    #{i ∈ range k | p ^ (i + 1) ∣ x} = min (multiplicity p x) k := by
  have : {i ∈ range k | p ^ (i + 1) ∣ x} = range (min (multiplicity p x) k) := by
    ext i
    simp only [mem_filter, mem_range, multiplicity_dvd_iff_le hx]
    omega
  rw [this, card_range]

/-- `ι/q ≤ 1/(ℓ−1)`: with `ι = 1 + ℓ + ⋯ + ℓ^{k−1}` and `q = ℓ^k`. -/
theorem iota_div_q_le (l : ℝ) (hl : 2 ≤ l) (k : ℕ) :
    (∑ i ∈ range k, l ^ i) / l ^ k ≤ 1 / (l - 1) := by
  have hq : 0 < l ^ k := pow_pos (by linarith) k
  have hg : (l - 1) * ∑ i ∈ range k, l ^ i = l ^ k - 1 := by rw [mul_comm, geom_sum_mul]
  rw [div_le_div_iff₀ hq (by linarith)]
  nlinarith

/-- The per-prime upper value of the every-prime memo, `U = ½ + ι/q + 1/(ℓ−1)`,
is at most `½ + 2/(ℓ−1)` (the memo states `< ½ + 3/(ℓ−1)`). -/
theorem upper_le_two (l : ℝ) (hl : 2 ≤ l) (k : ℕ) :
    1 / 2 + (∑ i ∈ range k, l ^ i) / l ^ k + 1 / (l - 1) ≤ 1 / 2 + 2 / (l - 1) := by
  have := iota_div_q_le l hl k
  have h2 : 2 / (l - 1) = 1 / (l - 1) + 1 / (l - 1) := by ring
  linarith

/-! ## 3. Global summation over the primes of `N` -/

/-- The radical. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem log_rad (n : ℕ) : Real.log (rad n) = ∑ p ∈ n.primeFactors, Real.log p := by
  unfold rad
  push_cast
  rw [Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- Global meter from per-prime bounds: if the local slope `σ ℓ` at each `ℓ ∣ N` satisfies
`½ ≤ σ ℓ ≤ ½ + 2/(ℓ−1)` (and is `0` at `ℓ ∤ N`), then
`F(N) = ∑_{ℓ ∣ N} σ ℓ · log ℓ` lies in `[½ log rad N, ½ log rad N + 2 ∑_{ℓ∣N} log ℓ/(ℓ−1)]`. -/
theorem global_meter_bounds (N : ℕ) (σ : ℕ → ℝ)
    (hσ : ∀ p ∈ N.primeFactors, 1 / 2 ≤ σ p ∧ σ p ≤ 1 / 2 + 2 / ((p : ℝ) - 1)) :
    1 / 2 * Real.log (rad N) ≤ ∑ p ∈ N.primeFactors, σ p * Real.log p ∧
    ∑ p ∈ N.primeFactors, σ p * Real.log p ≤
      1 / 2 * Real.log (rad N) + 2 * ∑ p ∈ N.primeFactors, Real.log p / ((p : ℝ) - 1) := by
  rw [log_rad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hlog : ∀ p ∈ N.primeFactors, 0 ≤ Real.log p := fun p _ =>
    Real.log_nonneg (by exact_mod_cast (Nat.one_le_cast.mpr
      (Nat.prime_of_mem_primeFactors ‹_›).one_lt.le))
  constructor
  · refine Finset.sum_le_sum fun p hp => ?_
    have := (hσ p hp).1
    nlinarith [hlog p hp]
  · refine Finset.sum_le_sum fun p hp => ?_
    have h := (hσ p hp).2
    have hl := hlog p hp
    have : σ p * Real.log p ≤ (1 / 2 + 2 / ((p : ℝ) - 1)) * Real.log p :=
      mul_le_mul_of_nonneg_right h hl
    calc σ p * Real.log p ≤ (1 / 2 + 2 / ((p : ℝ) - 1)) * Real.log p := this
      _ = 1 / 2 * Real.log p + 2 * (Real.log p / ((p : ℝ) - 1)) := by ring

/-! ## 4. Product formula on ℕ and the easy direction -/

/-- Product formula for a positive integer: `log n = ∑_{ℓ ∣ n} v_ℓ(n) log ℓ`
(the archimedean size equals the finite-adelic content). -/
theorem log_eq_sum_factorization (n : ℕ) (hn : n ≠ 0) :
    Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  push_cast
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- Easy direction: `log rad n ≤ log n` (truncation at multiplicity one). -/
theorem log_rad_le_log (n : ℕ) (hn : n ≠ 0) : Real.log (rad n) ≤ Real.log n := by
  rw [log_rad, log_eq_sum_factorization n hn]
  refine Finset.sum_le_sum fun p hp => ?_
  have h1 : (1 : ℝ) ≤ n.factorization p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
  have h2 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast
    (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  nlinarith

/-! ## 5. The Farkas / LP-duality step (finite form) -/

/-- **LP duality step (one direction of strong duality, finite form).**
`S` finite (the support), `v s ∈ E` the constraint column of `s` (its three marginal
indicators), `w s` its cost (valuation), `u` the target (uniform marginals).
A dual potential is a continuous linear `g` with an offset `D`; it is feasible when
`g (v s) − D ≤ w s` on `S`, with objective `g u − D`.  If every feasible potential has
objective `≤ U`, then there is a probability law `P` on `S` with `∑ P s • v s = u`
and expected cost `≤ U`.  (Proof: separate the compact convex image of the simplex
from the closed ray `{u} × (−∞, U]` by Hahn–Banach.) -/
theorem lp_duality_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Type*} [Fintype S] (v : S → E) (w : S → ℝ) (u : E) (U : ℝ)
    (hdual : ∀ (g : E →L[ℝ] ℝ) (D : ℝ), (∀ s, g (v s) - D ≤ w s) → g u - D ≤ U) :
    ∃ P : S → ℝ, (∀ s, 0 ≤ P s) ∧ ∑ s, P s = 1 ∧ ∑ s, P s • v s = u ∧
      ∑ s, P s * w s ≤ U := by
  classical
  let φ : S → E × ℝ := fun s => (v s, w s)
  let L : (S → ℝ) →ₗ[ℝ] E × ℝ := Fintype.linearCombination ℝ φ
  have hL : ∀ P, L P = ∑ s, P s • φ s := fun P => by
    simp [L, Fintype.linearCombination_apply]
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  set A : Set (E × ℝ) := L '' stdSimplex ℝ S with hA
  set R : Set (E × ℝ) := ({u} : Set E) ×ˢ Set.Iic U with hR
  by_contra hcon
  have hdisj : Disjoint A R := by
    rw [Set.disjoint_left]
    rintro x ⟨P, hP, rfl⟩ hxR
    apply hcon
    refine ⟨P, hP.1, hP.2, ?_, ?_⟩
    · have := (Set.mem_prod.mp hxR).1
      rw [Set.mem_singleton_iff, hL] at this
      rw [← this, Prod.fst_sum]; rfl
    · have := (Set.mem_prod.mp hxR).2
      rw [Set.mem_Iic, hL, Prod.snd_sum] at this
      simpa [φ] using this
  have hAc : IsCompact A := (isCompact_stdSimplex ℝ S).image hLc
  have hAv : Convex ℝ A := (convex_stdSimplex ℝ S).linear_image L
  have hRc : IsClosed R := isClosed_singleton.prod isClosed_Iic
  have hRv : Convex ℝ R := (convex_singleton u).prod (convex_Iic U)
  obtain ⟨f, a, b, hfA, hab, hfR⟩ := geometric_hahn_banach_compact_closed hAv hAc hRv hRc hdisj
  let g : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  set lam : ℝ := f (0, 1) with hlam
  have hf : ∀ x t, f (x, t) = g x + t * lam := by
    intro x t
    have : (x, t) = (x, (0:ℝ)) + t • ((0:E), (1:ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]; rfl
  -- points of A
  have hpt : ∀ s, g (v s) + w s * lam < a := by
    intro s
    have hmem : φ s ∈ A := by
      refine ⟨Pi.single s 1, ⟨fun t => ?_, ?_⟩, ?_⟩
      · by_cases h : t = s <;> simp [h]
      · simp
      · rw [hL]; simp [Pi.single_apply]
    have := hfA _ hmem
    rwa [show φ s = (v s, w s) from rfl, hf] at this
  -- points of R
  have hray : ∀ t ≤ U, b < g u + t * lam := by
    intro t ht
    have := hfR (u, t) (Set.mem_prod.mpr ⟨rfl, ht⟩)
    rwa [hf] at this
  have hlam0 : lam ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set t : ℝ := U - (|g u| + |U| * lam + |b|) / lam - 1 with ht
    have htU : t ≤ U := by
      have : 0 ≤ (|g u| + |U| * lam + |b|) / lam := by positivity
      linarith
    have h := hray t htU
    have : t * lam = U * lam - (|g u| + |U| * lam + |b|) - lam := by
      rw [ht]; field_simp
    rw [this] at h
    have h1 : g u ≤ |g u| := le_abs_self _
    have h2 : U * lam ≤ |U| * lam := mul_le_mul_of_nonneg_right (le_abs_self U) hpos.le
    have h3 : -|b| ≤ b := neg_abs_le b
    linarith
  rcases hlam0.lt_or_eq with hneg | hzero
  · -- λ < 0: rescale to a feasible potential with objective > U
    set μ : ℝ := -lam with hμ
    have hμpos : 0 < μ := by linarith
    have hfeas : ∀ s, (μ⁻¹ • g) (v s) - μ⁻¹ * a ≤ w s := by
      intro s
      have h := hpt s
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [← mul_sub, inv_mul_le_iff₀ hμpos]
      nlinarith
    have hobj := hdual (μ⁻¹ • g) (μ⁻¹ * a) hfeas
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at hobj
    rw [← mul_sub, inv_mul_le_iff₀ hμpos] at hobj
    have := hray U le_rfl
    nlinarith
  · -- λ = 0: an infeasibility certificate, so the dual is unbounded
    have hpt0 : ∀ s, g (v s) < a := fun s => by simpa [hzero] using hpt s
    have hu0 : b < g u := by simpa [hzero] using hray U le_rfl
    set W0 : ℝ := -∑ s, |w s| with hW0
    have hW0le : ∀ s, W0 ≤ w s := by
      intro s
      have : |w s| ≤ ∑ s, |w s| :=
        Finset.single_le_sum (f := fun s => |w s|) (fun _ _ => abs_nonneg _) (mem_univ s)
      have := neg_abs_le (w s)
      linarith
    set δ : ℝ := g u - a with hδ
    have hδpos : 0 < δ := by linarith
    set t : ℝ := |U - W0| / δ + 1 with ht
    have ht0 : 0 ≤ t := by positivity
    have hfeas : ∀ s, (t • g) (v s) - (t * a - W0) ≤ w s := by
      intro s
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      have := hpt0 s
      nlinarith [hW0le s]
    have hobj := hdual (t • g) (t * a - W0) hfeas
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at hobj
    have : t * δ = |U - W0| + δ := by rw [ht]; field_simp
    have h1 : U - W0 ≤ |U - W0| := le_abs_self _
    have : t * g u - (t * a - W0) = t * δ + W0 := by rw [hδ]; ring
    nlinarith

/-- **Three-leg form (the memo's Farkas step).** On a finite support `S` with legs
`leg₁ leg₂ leg₃ : S → ι` and cost `w` (the valuation of the entry), if every potential triple
`(α, β, γ)` with `α i + β j + γ l ≤ w` on the support has `(∑α + ∑β + ∑γ)/q ≤ U`, then the
support carries a law with all three marginals uniform and expected cost `≤ U`. -/
theorem uniform_marginal_law_exists {ι S : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype S] (leg₁ leg₂ leg₃ : S → ι) (w : S → ℝ) (U : ℝ)
    (hdual : ∀ α β γ : ι → ℝ, (∀ s, α (leg₁ s) + β (leg₂ s) + γ (leg₃ s) ≤ w s) →
      (∑ i, α i + ∑ j, β j + ∑ l, γ l) / (Fintype.card ι : ℝ) ≤ U) :
    ∃ P : S → ℝ, (∀ s, 0 ≤ P s) ∧
      (∀ i, ∑ s with leg₁ s = i, P s = 1 / (Fintype.card ι : ℝ)) ∧
      (∀ j, ∑ s with leg₂ s = j, P s = 1 / (Fintype.card ι : ℝ)) ∧
      (∀ l, ∑ s with leg₃ s = l, P s = 1 / (Fintype.card ι : ℝ)) ∧
      ∑ s, P s * w s ≤ U := by
  classical
  set q : ℝ := (Fintype.card ι : ℝ) with hq
  have hq0 : 0 < q := by rw [hq]; exact_mod_cast Fintype.card_pos
  let e1 : ι → (ι → ℝ) × (ι → ℝ) × (ι → ℝ) := fun i => (Pi.single i 1, 0, 0)
  let e2 : ι → (ι → ℝ) × (ι → ℝ) × (ι → ℝ) := fun j => (0, Pi.single j 1, 0)
  let e3 : ι → (ι → ℝ) × (ι → ℝ) × (ι → ℝ) := fun l => (0, 0, Pi.single l 1)
  let v : S → (ι → ℝ) × (ι → ℝ) × (ι → ℝ) := fun s => e1 (leg₁ s) + e2 (leg₂ s) + e3 (leg₃ s)
  let u : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) := (fun _ => 1 / q, fun _ => 1 / q, fun _ => 1 / q)
  have hu : u = ∑ i, (1 / q) • e1 i + ∑ j, (1 / q) • e2 j + ∑ l, (1 / q) • e3 l := by
    ext x <;> simp [u, e1, e2, e3, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  obtain ⟨P, hP0, -, hPv, hPw⟩ := lp_duality_step v w u U (by
    intro g D hfeas
    have h := hdual (fun i => g (e1 i) - D) (fun j => g (e2 j)) (fun l => g (e3 l)) (by
      intro s
      have := hfeas s
      simp only [v, map_add] at this
      linarith)
    rw [hu, map_add, map_add, map_sum, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hq,
      div_le_iff₀ hq0] at h
    have : (1 / q) * (∑ i, g (e1 i)) + (1 / q) * (∑ j, g (e2 j)) + (1 / q) * (∑ l, g (e3 l))
        - D = (∑ i, g (e1 i) - q * D + ∑ j, g (e2 j) + ∑ l, g (e3 l)) / q := by
      field_simp; ring
    rw [this, div_le_iff₀ hq0]
    linarith)
  refine ⟨P, hP0, ?_, ?_, ?_, hPw⟩
  · intro i
    have h := congrFun (congrArg Prod.fst hPv) i
    simp only [v, u, e1, e2, e3, Prod.fst_sum, Prod.smul_fst, Prod.fst_add, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] at h
    rw [Finset.sum_filter, ← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  · intro j
    have h := congrFun (congrArg (fun z => z.2.1) hPv) j
    simp only [v, u, e1, e2, e3, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul] at h
    rw [Finset.sum_filter, ← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  · intro l
    have h := congrFun (congrArg (fun z => z.2.2) hPv) l
    simp only [v, u, e1, e2, e3, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul] at h
    rw [Finset.sum_filter, ← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

end MeterHaar

#print axioms MeterHaar.integral_ceil_sub
#print axioms MeterHaar.integral_ceil_excess
#print axioms MeterHaar.sum_card_pow_dvd
#print axioms MeterHaar.card_pow_dvd_eq_min
#print axioms MeterHaar.iota_div_q_le
#print axioms MeterHaar.upper_le_two
#print axioms MeterHaar.global_meter_bounds
#print axioms MeterHaar.log_eq_sum_factorization
#print axioms MeterHaar.log_rad_le_log
#print axioms MeterHaar.lp_duality_step
#print axioms MeterHaar.uniform_marginal_law_exists
