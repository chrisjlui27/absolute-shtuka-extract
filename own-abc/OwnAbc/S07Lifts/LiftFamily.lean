import P.ResidueGeometry.ResidueBoundAssembly.Arithmetic
import P.AbcPolynomialMethod.TowerConstants.ArithmeticCondition
import OwnAbc.Audit

/-!
# Step 7, part A: the lift family and the root-prime data (level-2 treatment)

Status of this file (Dec 26 2026, thread "step 7 core", part A).

* **Ours** (written here from the plain math in `research/step7-core/lift-family-memo.md`). `#audit_direct` (below)
  finds that none of them cites a release theorem; `#audit_ours` finds release theorems only in the closure of the
  statements' vocabulary (the metric on filtrations is defined with release theorems inside it) plus field
  projections of the hypotheses' Prop-structures (see `audit-output.txt`):
  - `dyadic`            : the dyadic range induction (sizes `[10Δ, 30Δ]` → `[10Δ, 2J]` by `z ↦ z/2 + Δ`);
  - `floorExpHalf`      : `Q = ⌊e^{z/2}⌋` has `1 ≤ Q`, `z/2 − 1 ≤ log Q ≤ z/2`;
  - `errRec`, `degRec`  : the two recurrences `(5R^j − 4)u` and `(2R^j − 1)L`;
  - `params`            : the scale-regime inequalities the induction needs (`16 ≤ t ≤ λ`, `κ ≤ λ`, `n(Δ+1) ≤ λ`, …);
  - `isRatVal_mono`     : monotonicity of "lifts at size `z` with error `ε` and degree `D`" in `ε` and `D`;
  - `levelInduction`    : sub-lemma (e), the induction on the level `j`, from the base case (d), the
                          radius-doubling step (c) and the level-0 lift (the zero filtration);
  - `liftFamily_of`     : `MaxLogCondition` from the named inputs, assembled along the dependency graph;
  - `logScaleData_of`   : the parameter package `LogBoundLogScaleData` at `b = maxInProof_5 n`;
  - `rootPrimeData_of`  : `LogCardCondition_4` from the lift family, the per-prime residue data (`primesRes`) and the
                          root-prime construction (`CardSizesCondition`).
* **Imported**: every hypothesis of `liftFamily_of` and `rootPrimeData_of`. The applications to the release theorems
  are `liftFamily_imported` and `rootPrimeData_imported` at the bottom; their audit count is the imported size.

Release definitions are used as vocabulary only (the statements are the release's own propositions).
-/

set_option autoImplicit false

noncomputable section

namespace OwnAbc.S07Lifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open Arithmetic.E.WidthExponentTheory
open Arithmetic.ScaleRegime (subringInProof sumIffAeval erImpl valuationIdentity_5)

/-! ## 1. Elementary lemmas (Mathlib only) -/

/-- **Dyadic range induction.** If `P r` holds on the base range `[10Δ, 30Δ]` for every `r`, and `P r` at size
`z/2 + Δ` gives `P (r+1)` at size `z` (for `z ≥ 30Δ`, `r < N`), then `P r` holds at every `z ≥ 10Δ` with
`z ≤ 30Δ (5/3)^r`. (Each halving `z ↦ z/2 + Δ` shrinks `z` by at least the factor `3/5` once `z ≥ 30Δ`.) -/
theorem dyadic {P : ℕ → ℝ → Prop} {Δ Z : ℝ} {N : ℕ} (hΔ : 0 ≤ Δ)
    (base : ∀ r z, 10 * Δ ≤ z → z ≤ 30 * Δ → P r z)
    (step : ∀ r < N, ∀ z, 30 * Δ ≤ z → z ≤ Z → P r (z / 2 + Δ) → P (r + 1) z) :
    ∀ r ≤ N, ∀ z, 10 * Δ ≤ z → z ≤ Z → z ≤ 30 * Δ * (5 / 3) ^ r → P r z := by
  intro r
  induction r with
  | zero =>
    intro _ z h₁ _ h₂
    exact base 0 z h₁ (by simpa using h₂)
  | succ r ih =>
    intro hr z h₁ h₂ h₃
    rcases le_total z (30 * Δ) with hz | hz
    · exact base _ z h₁ hz
    · have hp : (1 : ℝ) ≤ (5 / 3) ^ r := one_le_pow₀ (by norm_num)
      have hq : Δ ≤ Δ * (5 / 3) ^ r := le_mul_of_one_le_right hΔ hp
      rw [pow_succ] at h₃
      refine step r (by omega) z hz h₂ (ih (by omega) _ (by linarith) (by linarith) ?_)
      nlinarith

/-- `Q = ⌊e^{z/2}⌋₊` (release `expSubIff`) satisfies `1 ≤ Q` and `z/2 − 1 ≤ log Q ≤ z/2`. -/
theorem floorExpHalf {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ expSubIff z ∧ z / 2 - 1 ≤ Real.log (expSubIff z) ∧ Real.log (expSubIff z) ≤ z / 2 := by
  have he : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : 1 ≤ expSubIff z := by
    unfold expSubIff
    exact Nat.le_floor (by exact_mod_cast he)
  have hQr : (1 : ℝ) ≤ (expSubIff z : ℝ) := by exact_mod_cast hQ
  have hfl : (expSubIff z : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (by positivity)
  have hlt : Real.exp (z / 2) < (expSubIff z : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨hQ, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith)]
    have h2 : Real.exp (z / 2 - 1) * Real.exp 1 = Real.exp (z / 2) := by
      rw [← Real.exp_add]; ring_nf
    have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpos : 0 < Real.exp (z / 2 - 1) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left he1 hpos.le]
  · rw [Real.log_le_iff_le_exp (by linarith)]
    exact hfl

/-- The error recurrence: with `x = R^j ≥ 1`, `r ≤ R − 1` steps of cost `5xu` on top of `e ≤ u` stay below
`(5Rx − 4)u = (5R^{j+1} − 4)u`. -/
theorem errRec {R x u e r : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (he : e ≤ u) (hr : r ≤ R - 1) :
    e + r * (5 * x * u) ≤ (5 * (R * x) - 4) * u := by
  have h0 : 0 ≤ 5 * x * u := mul_nonneg (by linarith) hu
  have h1 : r * (5 * x * u) ≤ (R - 1) * (5 * x * u) := mul_le_mul_of_nonneg_right hr h0
  have h2 : u ≤ x * u := by nlinarith
  nlinarith

/-- The degree recurrence: `L + r·2xL ≤ (2Rx − 1)L` for `x ≥ 1`, `r ≤ R − 1`. -/
theorem degRec {R x L r : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hr : r ≤ R - 1) :
    L + r * (2 * x * L) ≤ (2 * (R * x) - 1) * L := by
  have h0 : 0 ≤ 2 * x * L := mul_nonneg (by linarith) hL
  have h1 : r * (2 * x * L) ≤ (R - 1) * (2 * x * L) := mul_le_mul_of_nonneg_right hr h0
  have h2 : L ≤ x * L := by nlinarith
  nlinarith

/-- `2J ≤ 30Δ (5/3)^N` for `N = ⌊2 log J + 3⌋₊`: that many halvings reach every size up to `2J`. -/
theorem cover {J Δ : ℝ} (hJ : 1 ≤ J) (hΔ : 1 ≤ 30 * Δ) :
    2 * J ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by
  set N := ⌊2 * Real.log J + 3⌋₊
  have hlog : 0 ≤ Real.log J := Real.log_nonneg hJ
  have hN : 2 * Real.log J + 2 ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one (2 * Real.log J + 3); linarith
  have hhalf : Real.exp (1 / 2) ≤ 5 / 3 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [hsq]; linarith
  have h1 : Real.exp ((N : ℝ) * (1 / 2)) ≤ (5 / 3) ^ N := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le hhalf N
  have h2 : 2 * J ≤ Real.exp (Real.log J + 1) := by
    rw [Real.exp_add, Real.exp_log (by linarith)]
    have : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  have h3 : Real.exp (Real.log J + 1) ≤ Real.exp ((N : ℝ) * (1 / 2)) := Real.exp_le_exp.2 (by linarith)
  have h4 : (1 : ℝ) ≤ (5 / 3) ^ N := one_le_pow₀ (by norm_num)
  have h5 : (5 / 3 : ℝ) ^ N ≤ 30 * Δ * (5 / 3) ^ N := le_mul_of_one_le_left (by positivity) hΔ
  linarith

/-! ## 2. The scale regime -/

/-- `κ = (1 + 3/√t)·lo(η, l)·windowMass(η)` with `η = t⁻²` lies in `[0, l]` once `t ≥ 16`:
`windowMass η = log((1+η/2)/(1−η/4)) ≤ η` and `1 + 3/√t ≤ 2`. -/
theorem kappa_bounds {t l : ℝ} (ht : 16 ≤ t) (hl : 0 ≤ l) :
    0 ≤ (1 + 3 / √t) * lo (t⁻¹ ^ 2) l * windowMass (t⁻¹ ^ 2) ∧
      (1 + 3 / √t) * lo (t⁻¹ ^ 2) l * windowMass (t⁻¹ ^ 2) ≤ l := by
  obtain ⟨η, hη⟩ : ∃ η, η = t⁻¹ ^ 2 := ⟨_, rfl⟩
  rw [← hη]
  have hti : t⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) ht
  have hti0 : 0 < t⁻¹ := by positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 256 := by
    rw [hη, sq]; nlinarith
  have hb : 0 < 1 - η / 4 := by linarith
  have hw0 : 0 ≤ windowMass η := by
    unfold windowMass
    exact Real.log_nonneg (by rw [le_div_iff₀ hb]; linarith)
  have hw1 : windowMass η ≤ η := by
    unfold windowMass
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hb)).trans ?_
    rw [div_sub_one hb.ne', div_le_iff₀ hb]
    nlinarith
  have hsq : 4 ≤ √t := Real.le_sqrt_of_sq_le (by linarith)
  have hc1 : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hc0 : 0 ≤ 1 + 3 / √t := by positivity
  have hlo0 : 0 ≤ lo η l := by unfold lo; exact mul_nonneg hl hb.le
  have hlo1 : lo η l ≤ l := by unfold lo; nlinarith
  refine ⟨by positivity, ?_⟩
  have h1 : (1 + 3 / √t) * lo η l ≤ 2 * l := mul_le_mul hc1 hlo1 hlo0 (by norm_num)
  have h2 : (1 + 3 / √t) * lo η l * windowMass η ≤ 2 * l * η := mul_le_mul h1 hw1 hw0 (by linarith)
  nlinarith


section Params

variable [K : subringInProof]

/-- The scale-regime inequalities used by the level induction. From `T ≤ t`, `t^al ≤ λ`, `λ^be ≤ J`,
`log J ≤ t` (the release's `SubringLamCondition`), with `T = 10⁶(m+1)³`, `n ≤ m`, `al ≥ 2`, `be ≥ 530`. Here
`Δ = log ⌈J^{10(n+4)+20}⌉` and `κ = (1 + 3/√t)·λ(1 − η/4)·log((1 + η/2)/(1 − η/4))`, `η = t⁻²`. -/
theorem params {n : ℕ} [hn : Arithmetic.ScaleRegime.Bd (n : ℝ)] {s : Sc}
    (hs : subringInProof.SubringLamCondition s) (hal : 2 ≤ K.al) :
    16 ≤ sumIffAeval s ∧ sumIffAeval s ≤ s.lam ∧ 1 ≤ s.logSubIff n 10 ∧ 0 ≤ valuationIdentity_5 s ∧
      valuationIdentity_5 s ≤ s.lam ∧ (n : ℝ) * (s.logSubIff n 10 + 1) ≤ s.lam ∧ (n : ℝ) ≤ s.lam ∧
      s.lam ^ 530 ≤ s.J := by
  obtain ⟨hT, htl, hlJ, hlog⟩ := hs
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have hnm : (n : ℝ) ≤ K.m := hn.le
  have hT' : subringInProof.T = 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3 := rfl
  set t := sumIffAeval s with ht_def
  have hm1 : (1 : ℝ) ≤ ((K.m : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have ht : 16 ≤ t := by rw [hT'] at hT; nlinarith
  have ht1 : 1 ≤ t := by linarith
  have htlam : t ≤ s.lam := (le_self_pow₀ ht1 (by omega)).trans htl
  have hlam1 : 1 ≤ s.lam := by linarith
  have hlamJ : s.lam ^ 530 ≤ s.J := (pow_le_pow_right₀ hlam1 K.hBeBound).trans hlJ
  have hlamlam : s.lam ≤ s.lam ^ 530 := le_self_pow₀ hlam1 (by norm_num)
  have hJ : 16 ≤ s.J := by linarith
  -- Δ
  set k : ℕ := (n + 4) * 10 + 20 with hk
  have hJk1 : s.J ≤ s.J ^ k := le_self_pow₀ (by linarith) (by omega)
  have hceil1 : s.J ^ k ≤ (⌈s.J ^ k⌉₊ : ℝ) := Nat.le_ceil _
  have hceil2 : (⌈s.J ^ k⌉₊ : ℝ) ≤ 2 * s.J ^ k := by
    have := Nat.ceil_lt_add_one (show 0 ≤ s.J ^ k by positivity); linarith
  have hΔdef : s.logSubIff n 10 = Real.log (⌈s.J ^ k⌉₊ : ℝ) := rfl
  have hΔ1 : 1 ≤ s.logSubIff n 10 := by
    rw [hΔdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hΔup : s.logSubIff n 10 ≤ 1 + k * t := by
    rw [hΔdef]
    have hpos : (0 : ℝ) < s.J ^ k := by positivity
    calc Real.log (⌈s.J ^ k⌉₊ : ℝ) ≤ Real.log (2 * s.J ^ k) := Real.log_le_log (by linarith) hceil2
      _ = Real.log 2 + k * Real.log s.J := by
          rw [Real.log_mul (by norm_num) hpos.ne', Real.log_pow]
      _ ≤ 1 + k * t := by
          have h2 : Real.log 2 ≤ 1 := by
            have := Real.log_two_lt_d9; linarith
          have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
          nlinarith
  have hkcast : (k : ℝ) = ((n : ℝ) + 4) * 10 + 20 := by rw [hk]; push_cast; ring
  have hnk : (n : ℝ) * (k + 2) ≤ t := by
    rw [hkcast, hT'] at *
    have h1 : (n : ℝ) * (((n : ℝ) + 4) * 10 + 20 + 2) ≤ 72 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : 72 * ((K.m : ℝ) + 1) ^ 2 ≤ 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3 := by
      have : ((K.m : ℝ) + 1) ^ 2 ≤ ((K.m : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [sq_nonneg ((K.m : ℝ) + 1)]
    linarith
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hnΔ : (n : ℝ) * (s.logSubIff n 10 + 1) ≤ s.lam := by
    have h1 : (n : ℝ) * (s.logSubIff n 10 + 1) ≤ n * (k + 2) * t := by
      have : s.logSubIff n 10 + 1 ≤ (k + 2) * t := by nlinarith
      calc (n : ℝ) * (s.logSubIff n 10 + 1) ≤ n * ((k + 2) * t) := mul_le_mul_of_nonneg_left this hn0
        _ = n * (k + 2) * t := by ring
    have h2 : (n : ℝ) * (k + 2) * t ≤ t * t := mul_le_mul_of_nonneg_right hnk (by linarith)
    have h3 : t * t ≤ s.lam := by
      calc t * t = t ^ 2 := by ring
        _ ≤ t ^ K.al := pow_le_pow_right₀ ht1 hal
        _ ≤ s.lam := htl
    linarith
  have hnl : (n : ℝ) ≤ s.lam := by nlinarith
  -- κ
  have hκ := kappa_bounds ht (show 0 ≤ s.lam by linarith)
  have hκdef : valuationIdentity_5 s = (1 + 3 / √t) * lo (t⁻¹ ^ 2) s.lam * windowMass (t⁻¹ ^ 2) := rfl
  rw [← hκdef] at hκ
  obtain ⟨hκ0, hκ1⟩ := hκ
  exact ⟨ht, htlam, hΔ1, hκ0, hκ1, hnΔ, hnl, hlamJ⟩

end Params

/-- The degree budget `κ·i·w + h ≤ J²/2` for `i ≤ n ≤ λ`, `w ≤ 2J`, `h ≤ λ^257`, `κ ≤ λ`, `λ^530 ≤ J`. -/
theorem degBudget {J lam σ n i w h : ℝ} (hl : 2 ≤ lam) (hJ : lam ^ 530 ≤ J) (hσ0 : 0 ≤ σ) (hσ : σ ≤ lam)
    (hn : n ≤ lam) (hi₀ : 0 ≤ i) (hi : i ≤ n) (hw₀ : 0 ≤ w) (hw : w ≤ 2 * J) (hh : h ≤ lam ^ 257) :
    σ * i * w + h ≤ J ^ 2 / 2 := by
  have hl1 : 1 ≤ lam := by linarith
  have h258 : 8 * lam ^ 258 ≤ J := by
    have : (8 : ℝ) ≤ lam ^ 272 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ lam ^ 3 := pow_le_pow_left₀ (by norm_num) hl 3
        _ ≤ lam ^ 272 := pow_le_pow_right₀ hl1 (by norm_num)
    calc 8 * lam ^ 258 ≤ lam ^ 272 * lam ^ 258 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = lam ^ 530 := by ring
      _ ≤ J := hJ
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) ≤ lam ^ 258 := one_le_pow₀ hl1
    linarith
  have h2 : lam ^ 2 ≤ lam ^ 258 := pow_le_pow_right₀ hl1 (by norm_num)
  have h257 : lam ^ 257 ≤ lam ^ 258 := pow_le_pow_right₀ hl1 (by norm_num)
  have h1 : σ * i * w ≤ lam * lam * (2 * J) := by
    have : σ * i ≤ lam * lam := mul_le_mul hσ (hi.trans hn) hi₀ (by linarith)
    exact mul_le_mul this hw hw₀ (by positivity)
  have hsq : lam * lam = lam ^ 2 := by ring
  rw [hsq] at h1
  have h3 : lam ^ 2 * (2 * J) ≤ J * J / 4 := by nlinarith
  have h4 : lam ^ 257 ≤ J * J / 4 := by nlinarith
  nlinarith

/-! ## 3. Monotonicity and the level induction (sub-lemma (e)) -/

section Induction

variable [K : subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n C₀ : ℕ}

/-- "There are lifts at size `z` with error `ε` and degree `D`" is monotone in `ε` and `D`. -/
theorem isRatVal_mono {s : Sc} {𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s}
    {x : ∀ p : submoduleInProof_12 C₀ s.J, (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F}
    {z ε ε' D D' : ℝ} (h : Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 x z ε D)
    (hε : ε ≤ ε') (hD : D ≤ D') : Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 x z ε' D' := by
  intro L hL
  obtain ⟨y, hy, S, hS, hQ⟩ := h L hL
  refine ⟨y, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hD⟩, S, ?_, fun p hp E hE => (hQ p hp E hE).trans hε⟩
  exact hS.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))

end Induction

/-- The level-0 lift (imported leaf): at every size, the zero filtration lifts the level-0 tower filtration
`G₀` (which is the bottom filtration), with error `t⁻⁶` and degree `λ⁰ = 1`. Release: `arithmeticInProof_30`. -/
def LevelZeroLift : Prop :=
  ∀ [K : subringInProof] {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C : ℝ} (n : ℕ),
    d.NumberFieldAlgebraMapCondition C → Arithmetic.ScaleRegime.SubIffFamCondition_4 d n 10 2 0 6 0

set_option maxHeartbeats 1000000 in
/-- **Sub-lemma (e): induction on the level `j`.** From the level-0 lift, the base case on `[Δ, 30Δ]` at every
level (`SubringArithmeticCondition_12`) and the radius-doubling step (`SubringArithmeticCondition_10`): level `j`
lifts at every size `z ∈ [10Δ, 2J]` with error `(5R^j − 4)u` and degree `κ j z + (2R^j − 1)L`, where
`R = 2 log J + 4`, `u = t^{-11/2}`, `L = λ^256`. The release's statement `ArithmeticCondition_76`. -/
theorem levelInduction (levelZero : LevelZeroLift) : ArithmeticCondition_76 := by
  intro least doubling K A d C n s _ _ _ 𝒮 hA adm hF hRn
  have hs := adm.ok
  have hal : 2 ≤ K.al := by have := adm.exponent; omega
  obtain ⟨ht, htl, hΔ1, κ0, κl, hnΔ, hnl, hJl⟩ := params (n := n) hs hal
  have wide : SubringOrderExponentTestData n s := ⟨adm.order, by have := adm.exponent; omega, hs⟩
  have h0 : ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s) (z : ℝ), 10 * s.logSubIff n 10 ≤ z → z ≤ 2 * s.J →
      Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G 0) z (erImpl s 6)
        (valuationIdentity_5 s * ((0 : ℕ) : ℝ) * z + s.lam ^ 0) :=
    Filter.eventually_principal.1 (levelZero d n hA) s hs
  -- names for the parameters
  set t := sumIffAeval s with htdef
  set Δ := s.logSubIff n 10 with hΔdef
  set κ := valuationIdentity_5 s with hκdef
  set L := s.lam ^ 256 with hLdef
  set R := 2 * Real.log s.J + 4 with hRdef
  set u := arithmeticInProof_22 t with hudef
  have hl2 : 2 ≤ s.lam := by linarith
  have hl1 : 1 ≤ s.lam := by linarith
  have hJ1 : 1 ≤ s.J := le_trans (one_le_pow₀ hl1) hJl
  have hL1 : 1 ≤ L := one_le_pow₀ hl1
  have hL0 : 0 ≤ L := by linarith
  have hR1 : 1 ≤ R := by have := Real.log_nonneg hJ1; linarith
  set N := ⌊2 * Real.log s.J + 3⌋₊ with hNdef
  have hNR : (N : ℝ) ≤ R - 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.log s.J + 3 by have := Real.log_nonneg hJ1; linarith)
    linarith
  -- u = t^{-5}/√t, e₅ = √t·u, 2e₆ ≤ u
  have hv4 : 4 ≤ √t := Real.le_sqrt_of_sq_le (by linarith)
  have hvv : √t * √t = t := Real.mul_self_sqrt (by linarith)
  have hu0 : 0 ≤ u := by rw [hudef]; show 0 ≤ t⁻¹ ^ 5 / √t; positivity
  have he5 : erImpl s 5 = √t * u := by
    rw [hudef]
    show t⁻¹ ^ 5 = √t * (t⁻¹ ^ 5 / √t)
    have hv0 : 0 < √t := by linarith
    field_simp
  have he6 : 2 * erImpl s 6 ≤ u := by
    have e6 : erImpl s 6 = erImpl s 5 * t⁻¹ := by show t⁻¹ ^ 6 = t⁻¹ ^ 5 * t⁻¹; ring
    rw [e6, he5]
    have : 2 * t⁻¹ * √t ≤ 1 := by
      have hv0 : 0 < √t := by linarith
      have e : 2 * t⁻¹ * √t = 2 / √t := by
        rw [show t⁻¹ = (√t * √t)⁻¹ by rw [hvv]]; field_simp
      rw [e, div_le_one hv0]; linarith
    nlinarith [mul_le_mul_of_nonneg_right this hu0]
  have he60 : 0 ≤ erImpl s 6 := by show 0 ≤ t⁻¹ ^ 6; positivity
  have hpow : ∀ i ≤ n, 5 * R ^ i * u ≤ erImpl s 5 := fun i hi => by
    rw [he5]
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    nlinarith [mul_le_mul_of_nonneg_right h₁ hu0]
  have hpowL : ∀ i ≤ n, 2 * R ^ i * L ≤ s.lam ^ 257 := fun i hi => by
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₃ : √t ≤ t := by nlinarith
    have : 2 * R ^ i ≤ s.lam := by linarith
    calc 2 * R ^ i * L ≤ s.lam * L := mul_le_mul_of_nonneg_right this hL0
      _ = s.lam ^ 257 := by rw [hLdef]; ring
  have hbudget : ∀ (i w h : ℝ), 0 ≤ i → i ≤ n → 0 ≤ w → w ≤ 2 * s.J → h ≤ s.lam ^ 257 →
      κ * i * w + h ≤ s.J ^ 2 / 2 := fun i w h hi₀ hi hw₀ hw hh =>
    degBudget hl2 hJl κ0 κl hnl hi₀ hi hw₀ hw hh
  have hextra : κ * (n * (Δ + 1)) + s.lam ^ 219 ≤ L := by
    have h1 : κ * (n * (Δ + 1)) ≤ s.lam * s.lam := mul_le_mul κl hnΔ (by positivity) (by linarith)
    have h2 : s.lam * s.lam ≤ s.lam ^ 219 := by
      rw [← pow_two]; exact pow_le_pow_right₀ hl1 (by norm_num)
    have h3 : 2 * s.lam ^ 219 ≤ L := by
      calc 2 * s.lam ^ 219 ≤ s.lam ^ 37 * s.lam ^ 219 := by
            have : (2 : ℝ) ≤ s.lam ^ 37 := hl2.trans (le_self_pow₀ hl1 (by norm_num))
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = L := by rw [hLdef]; ring
    linarith
  have hcov : 2 * s.J ≤ 30 * Δ * (5 / 3) ^ N := cover hJ1 (by linarith)
  -- the induction on j
  intro j
  induction j with
  | zero =>
    intro _ z hz₁ hz₂
    refine isRatVal_mono (h0 𝒮 z hz₁ hz₂) ?_ ?_
    · simp only [pow_zero]; linarith
    · simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]; linarith
  | succ j ih =>
    intro hj z hz₁ hz₂
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hx : 1 ≤ R ^ j := one_le_pow₀ hR1
    have hE : ∀ r : ℕ, r ≤ N → 2 * erImpl s 6 + r * (5 * R ^ j * u) ≤ (5 * R ^ (j + 1) - 4) * u := fun r hr => by
      rw [pow_succ, mul_comm _ R]
      exact errRec hx hu0 (by linarith) ((Nat.cast_le.2 hr).trans hNR)
    have hH : ∀ r : ℕ, r ≤ N → L + r * (2 * R ^ j * L) ≤ (2 * R ^ (j + 1) - 1) * L := fun r hr => by
      rw [pow_succ, mul_comm _ R]
      exact degRec hx hL0 ((Nat.cast_le.2 hr).trans hNR)
    have base : ∀ (r : ℕ) (w : ℝ), 10 * Δ ≤ w → w ≤ 30 * Δ →
        Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) w
          (2 * erImpl s 6 + (r : ℝ) * (5 * R ^ j * u)) (κ * ((j : ℝ) + 1) * w + L + (r : ℝ) * (2 * R ^ j * L)) := fun r w h₁ h₂ => by
      refine isRatVal_mono (least 𝒮 hA adm hF (j + 1) hj w (by linarith) h₂) ?_ ?_
      · have : 0 ≤ (r : ℝ) * (5 * R ^ j * u) := mul_nonneg r.cast_nonneg (by positivity)
        linarith
      · have : 0 ≤ (r : ℝ) * (2 * R ^ j * L) := mul_nonneg r.cast_nonneg (by positivity)
        have : 0 ≤ κ * ((j : ℝ) + 1) * w := mul_nonneg (by positivity) (by linarith)
        linarith
    have step : ∀ r < N, ∀ w, 30 * Δ ≤ w → w ≤ 2 * s.J →
        Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) (w / 2 + Δ)
          (2 * erImpl s 6 + (r : ℝ) * (5 * R ^ j * u)) (κ * ((j : ℝ) + 1) * (w / 2 + Δ) + L + (r : ℝ) * (2 * R ^ j * L)) →
        Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) w
          (2 * erImpl s 6 + (((r + 1 : ℕ)) : ℝ) * (5 * R ^ j * u)) (κ * ((j : ℝ) + 1) * w + L + (((r + 1 : ℕ)) : ℝ) * (2 * R ^ j * L)) := by
      intro r hr w h₁ h₂ H
      obtain ⟨-, q₁, q₂⟩ := floorExpHalf (show 0 ≤ w by linarith)
      set q := Real.log (expSubIff w) with hq
      have hq0 : 0 ≤ q := by
        have := (floorExpHalf (show 0 ≤ w by linarith)).1
        exact Real.log_nonneg (by exact_mod_cast this)
      have H₂ := ih (by omega) (w - q) (by linarith) (by linarith)
      have e₁ := hE r hr.le
      have d₁ := hH r hr.le
      have p₁ := hpow (j + 1) hj
      have p₀ := hpow j (by omega)
      have g₁ := hpowL (j + 1) hj
      have g₀ := hpowL j (by omega)
      have hε₁ : 2 * erImpl s 6 + r * (5 * R ^ j * u) ≤ erImpl s 5 := by linarith
      have hε₂ : (5 * R ^ j - 4) * u ≤ erImpl s 5 := by nlinarith
      have hD₁ : κ * ((j : ℝ) + 1) * (w / 2 + Δ) + L + r * (2 * R ^ j * L) ≤ s.J ^ 2 / 2 := by
        have := hbudget ((j : ℝ) + 1) (w / 2 + Δ) (L + r * (2 * R ^ j * L)) (by positivity) hjn
          (by linarith) (by linarith) (by linarith)
        linarith
      have hD₂ : κ * (j : ℝ) * (w - q) + (2 * R ^ j - 1) * L ≤ s.J ^ 2 / 2 :=
        hbudget j (w - q) ((2 * R ^ j - 1) * L) j.cast_nonneg (by linarith) (by linarith) (by linarith)
          (by nlinarith)
      have D := doubling (j := j) 𝒮 w (2 * erImpl s 6 + r * (5 * R ^ j * u)) ((5 * R ^ j - 4) * u)
        (κ * ((j : ℝ) + 1) * (w / 2 + Δ) + L + r * (2 * R ^ j * L)) (κ * (j : ℝ) * (w - q) + (2 * R ^ j - 1) * L)
        hA wide hF (by omega) h₁ h₂ hε₁ hε₂ hD₁ hD₂ H H₂
      simp only [← htdef, ← hudef, ← hκdef, ← hq] at D
      refine isRatVal_mono D (le_of_eq (by push_cast; ring)) ?_
      -- the degree: (j+1)(w/2+Δ) + j(w−q) + q ≤ (j+1)w + n(Δ+1)
      have hsizes : ((j : ℝ) + 1) * (w / 2 + Δ) + j * (w - q) + q ≤ ((j : ℝ) + 1) * w + n * (Δ + 1) := by
        have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
        have a1 : (j : ℝ) * (w / 2 - 1) ≤ j * q := mul_le_mul_of_nonneg_left q₁ hj0
        have a2 : ((j : ℝ) + 1) * Δ ≤ n * Δ := mul_le_mul_of_nonneg_right hjn (by linarith)
        nlinarith
      have hκs := mul_le_mul_of_nonneg_left hsizes κ0
      push_cast
      linarith [hκs, hextra]
    have HP := dyadic (P := fun (r : ℕ) (w : ℝ) => Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) w
          (2 * erImpl s 6 + (r : ℝ) * (5 * R ^ j * u)) (κ * ((j : ℝ) + 1) * w + L + (r : ℝ) * (2 * R ^ j * L))) (Δ := Δ) (Z := 2 * s.J) (N := N) (by linarith) base step N le_rfl z hz₁ hz₂
      (hz₂.trans hcov)
    refine isRatVal_mono HP (hE N le_rfl) ?_
    push_cast
    linarith [hH N le_rfl]

/-! ## 4. The assembly of the lift family -/

/-- **The lift family, assembled.** `MaxLogCondition` from the named inputs, along the dependency graph:
local model geometry (a) → unipotent averaging (b) → line fibres and the radius-doubling step (c);
dense-geometry base case (d); our level induction (e); conclusion over all window primes. -/
theorem liftFamily_of
    -- (d) dense-geometry base case: numerology, the column induction's start and step, small sizes
    (num : Arithmetic.E.DenseGeometryEstimates.SubringSubmoduleCondition) (zero : Arithmetic.E.DenseGeometryEstimates.SubringArithmeticCondition)
    (succ : Arithmetic.E.DenseGeometryEstimates.SubringArithmeticCondition_3) (small : Arithmetic.E.DenseGeometryEstimates.SubringArithmeticCondition_2)
    (baseCase : ArithmeticCondition_91)
    -- (a), (b): local geometry in one residue model and unipotent averaging
    (halfDist : PrimeNeZeroCondition_55) (test : PrimeNeZeroCondition_14) (two : PrimeNeZeroCondition_56)
    (lines : PrimeNeZeroCondition) (cons : PrimeNeZeroCondition_48)
    (pairing : ArithmeticCondition_77) (radiusLoss : ArithmeticCondition_90) (averaging : ArithmeticCondition_101)
    -- (c): globalisation along line fibres and the radius-doubling step
    (budget : SumIdentityCondition) (window : SubringSubmoduleCondition_6) (onePoint : SubringArithmeticCondition_7)
    (red : SubringSupportMonomialCondition) (fibreSum : ArithmeticCondition_98) (fibre : ArithmeticCondition_97)
    (doublingStep : ArithmeticCondition_89)
    -- (e) level zero, and the conclusion over window primes
    (levelZero : LevelZeroLift) (conclude : ArithmeticCondition_72) : MaxLogCondition := by
  have local38 : PrimeNeZeroCondition_38 := pairing cons
  have avg71 : PrimeNeZeroCondition_71 := radiusLoss test halfDist
  have avg59 : PrimeNeZeroCondition_59 := averaging test halfDist two lines local38
  have fibre13 : SubringArithmeticCondition_13 := fibreSum window onePoint red lines avg71 budget
  have fibre11 : SubringArithmeticCondition_11 := fibre window fibre13 avg59
  have doubling : SubringArithmeticCondition_10 := doublingStep fibre11
  have base : SubringArithmeticCondition_12 := baseCase num zero succ small
  have allLevels : SubringArithmeticCondition_9 := levelInduction levelZero base doubling
  intro A d
  exact conclude allLevels d

/-! ## 5. Root-prime data from the lift family -/

open Arithmetic.AbcPolynomialMethod in
/-- The parameter package at `b = maxInProof_5 n`, `C = 530 b`, `c₀ = 2000` (ours). -/
theorem logScaleData_of {n : ℕ} {J t : ℝ} (hn : 0 < n)
    (hT : 10 ^ 6 * ((ExplicitBounds.maxInProof_18 2000 n : ℝ) + 1) ^ 3 ≤ t)
    (hJ : t ^ (maxInProof_5 n * 530) ≤ J) (hR : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    ExplicitBounds.LogBoundLogScaleData n (maxInProof_5 n) (maxInProof_5 n * 530) 2000 J t := by
  set M := ExplicitBounds.maxInProof_18 2000 n with hM
  have hnM : n ≤ M := by rw [hM, ExplicitBounds.maxInProof_18]; omega
  have h2000 : 2000 ≤ M := by rw [hM, ExplicitBounds.maxInProof_18]; omega
  have hb : maxInProof_5 n = 84 * n + 94 + M := rfl
  have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have hM1 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hM3 : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hlin : 10 ^ 6 * ((M : ℝ) + 1) ≤ t := by nlinarith
  have hMr : (2000 : ℝ) ≤ M := by exact_mod_cast h2000
  have hnr : (n : ℝ) ≤ M := by exact_mod_cast hnM
  have ht1 : 1 ≤ t := by nlinarith
  have hJpow : ∀ k ≤ maxInProof_5 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ ht1 hk).trans hJ
  have htJ : t ≤ J := by simpa using hJpow 1 (by rw [hb]; omega)
  have hlogJ : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hlog : Real.log J ≤ t := by
    have h1 : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
    have h2 : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    linarith
  refine ⟨hlog, by nlinarith, by rw [hb]; omega, ⟨?_, by nlinarith, by nlinarith⟩, hJ, hJpow _ (by rw [hb]; omega)⟩
  rw [hb]; push_cast; nlinarith

section RootPrime
open ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
  Arithmetic.E Arithmetic.E.LeFloorIffPrimesTheory

/-- The per-prime residue data from the lifts (imported leaf, release `primesRes`), specialised as used:
`θ = 1/2`, window primes `[J¹⁰, 2J¹⁰]`, scales `cardFactorialLinearIndependent (1/2) η (t^b)`. -/
def PrimesResidueData : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {C : ℕ} {J t : ℝ} {b : ℕ},
    3 ≤ b → 3 ≤ t → 3 * Arithmetic.E.LeFloorIffPrimesTheory.subringMembership t < 1 - 1 / 2 → t ^ b ≤ J → 2 ≤ J →
    Arithmetic.ScaleRegime.resLog d (fun p _ _ _ 𝒥 => PrimePowerModules.LamSubmoduleCondition (p := p) 𝒥) n 10 2 b C J t →
    ∃ ζ ζ' : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n,
      Arithmetic.E.LeFloorIffPrimesTheory.PrimesResLargeErrData d b C J t
        (cardFactorialLinearIndependent (1 / 2) (Arithmetic.E.LeFloorIffPrimesTheory.subringMembership t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrimePowerModules.SideWindowsTheory.PrimeNeZeroLamSideData (Arithmetic.E.LeFloorIffPrimesTheory.subringMembership t)
          (cardFactorialLinearIndependent (1 / 2) (Arithmetic.E.LeFloorIffPrimesTheory.subringMembership t) (t ^ b))
          (Arithmetic.E.LeFloorIffPrimesTheory.leCeilPrimes b t) (ζ' P) (ζ P)

open Arithmetic.AbcPolynomialMethod in
/-- **Root-prime data with prescribed sizes, from the lift family.** -/
theorem rootPrimeData_of (hRes : PrimesResidueData) (hSizes : Arithmetic.E.LeFloorIffPrimesTheory.CardSizesCondition)
    (hL : MaxLogCondition) : LogCardCondition_4 := by
  intro A d hc n J t 𝔖 hn hT hJ hR h𝔖 card
  have hB := logScaleData_of hn hT hJ hR
  have hb20 : (20 : ℝ) ≤ maxInProof_5 n := by exact_mod_cast hB.hBBound_2
  have ht20 : (20 : ℝ) ≤ t := by linarith [hB.hPowBound_14.2.1, Nat.cast_nonneg (α := ℝ) n]
  have small : 3 * Arithmetic.E.LeFloorIffPrimesTheory.subringMembership t < 1 - 1 / 2 := by
    show 3 * t⁻¹ ^ 2 < 1 - 1 / 2
    have hti : t⁻¹ ≤ 1 / 20 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) ht20
    have hti0 : 0 ≤ t⁻¹ := by positivity
    nlinarith
  have hbJ : t ^ maxInProof_5 n ≤ J :=
    (pow_le_pow_right₀ (by linarith) (by omega)).trans hJ
  have lifts := hL d hc n J t hn hT hJ hR
  unfold PrimesResidueData at hRes
  obtain ⟨ζ, ζ', h₁, h₂⟩ := hRes (by have := hB.hBBound_2; omega) (by linarith) small hbJ
    (by linarith [hB.hJBound]) lifts
  obtain ⟨S, hS, sizes, e, -⟩ := hSizes ⟨maxInProof_5 n, maxInProof_5 n * 530, 2000, J, t, hc, hB, ζ, ζ', h₁, h₂⟩ 𝔖 h𝔖 card
  exact ⟨S, hS, by rw [e]; exact hB, sizes⟩

end RootPrime

/-! ## 6. Applying our theorems to the release's imported inputs -/

theorem levelZero_imported : LevelZeroLift := fun d _ n hA =>
  Arithmetic.ScaleRegime.arithmeticInProof_30 (n := n) hA le_rfl 2 6

section Imported
open Arithmetic.E.DenseGeometryEstimates

/-! The four dense-geometry inputs of (d), built exactly as in the release's `arithmeticInProof_60`
(each is itself a release assembly of named conditions). -/

theorem dense_num : SubringSubmoduleCondition := hbaseOrder

theorem dense_zero : SubringArithmeticCondition := by
  have nameInProof_2 : PrimeNeZeroCondition_6 := spanIdentityNotMemErase
  have uXYInProof : SubmoduleIndepCondition_2 := dependsOnInProof_7
  have rpowNonneg_2 : SubringBMembershipCondition := orderPowBound
  have meanInProof_5 : PrimeNeZeroCondition_9 := boxBox (hunifAckMembership nameInProof_2 hcInjective hGStep) topIdentity_10
  have stepsInProof : SubringArithmeticCondition_5 := arithmeticLeRfl neZeroSupportMonomial hbaseOrder rpowNonneg_2 meanInProof_5
  have hRootInProof_6 : SubringArithmeticCondition_6 := arithmeticLeRfl_2 hbaseOrder rpowNonneg_2 namesSubmoduleSize stepsInProof
  have nameInProof : SubringArithmeticCondition_4 := arithmeticLeRfl_3 hbaseOrder rpowNonneg_2 uXYInProof (locHat uXYInProof)
  exact @powZeroOneMul hbaseOrder rpowNonneg_2 hRootInProof_6 (insertNameValuePos nameInProof_2) zModLoc nameInProof
    zModLoc_3 zModLoc_2 submoduleZMod_54

theorem dense_succ : SubringArithmeticCondition_3 := by
  have uXYInProof : SubmoduleIndepCondition_2 := dependsOnInProof_7
  have rpowNonneg_2 : SubringBMembershipCondition := orderPowBound
  have preInProof_5 : PrimeNeZeroCondition_8 := preHx hxShiftZMod
  have nameInProof : SubringArithmeticCondition_4 := arithmeticLeRfl_3 hbaseOrder rpowNonneg_2 uXYInProof (locHat uXYInProof)
  have schemeCondition_5 : PrimeNeZeroCondition_10 :=
    succPre toNNRealToNNRealCoe preInProof_5 (casesZero_2 hxShiftZMod preInProof_5) hEInd
  exact @lamBound_25 hbaseOrder rpowNonneg_2 (accAdm hbaseOrder rpowNonneg_2 uXYInProof submoduleLam) nameInProof
    hyZMod hyZMod_2 hGStep_2 schemeCondition_5 zModAbel (valuationIdentitySize uXYInProof) zModLoc zModLoc_2 locLoc_2

theorem dense_small : SubringArithmeticCondition_2 := admRound hbaseOrder orderPowBound tEqSupport

end Imported

/-- The release's inputs plugged into our assembly. -/
theorem liftFamily_imported : MaxLogCondition := by
  intro A d
  exact liftFamily_of dense_num dense_zero dense_succ dense_small numSucc distInProof_4 logBoundUnfold
    algebraicClosureZMod_3 evalIdentity_9 submoduleHj unfoldCons htposFactorialBound submoduleEvalIff logBoundLtOfLtOfLe
    arithmeticLeRfl_5 arithmeticLeRfl_4 haveILeRfl logBoundRed logBoundPlaceForm fibreWide levelZero_imported sizesResPrimes d

open Arithmetic.E.LeFloorIffPrimesTheory in
theorem primesRes_imported : PrimesResidueData := fun hb ht small range hJ lifts =>
  primesRes le_rfl (by norm_num) hb ht small range hJ lifts

open Arithmetic.AbcPolynomialMethod Arithmetic.E.LeFloorIffPrimesTheory in
theorem cardSizes_imported : CardSizesCondition :=
  PairMemDomUpperData.castNonnegLog (ExplicitBounds.leTransPrimes ExplicitBounds.oneLePowLeTrans_2)
    (PairMemDomUpperData.hzErr PairMemDomUpperData.hzCastNonneg) (PairMemDomUpperData.logPowBound ExplicitBounds.partsDep_2)
    PairMemDomUpperData.powBoundLog PairMemDomUpperData.ZetaCarrier.logTpos

open Arithmetic.AbcPolynomialMethod in
theorem rootPrimeData_imported : LogCardCondition_4 := by
  intro A d
  exact rootPrimeData_of primesRes_imported cardSizes_imported liftFamily_imported d

end OwnAbc.S07Lifts


/-! ## The direct audit

`#audit_ours` counts every repository theorem in the closure, including those reached through the *definitions* that
make up a statement's vocabulary (the metric, cone and measure structure on filtrations is defined with release
theorems inside it, e.g. `CompleteRankLattice.isLUBGt`). For statements about `dist` on filtrations this count is
therefore never zero. `#audit_direct c` walks the same closure but treats every repository *definition, structure,
instance or projection* as an opaque leaf: it lists only the repository theorems that the proof of `c` (or of one of
our own lemmas it uses) cites directly. For our theorems this list must be empty; for an `..._imported` theorem it is
exactly the list of imported leaves. -/

open Lean Meta Elab Command in
elab "#audit_direct " id:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[c]
  let mut thms : Array Name := #[]
  let mut vocab : Nat := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let isRepo : Bool := match env.getModuleIdxFor? n with
      | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
      | none => false
    if isRepo then
      match env.find? n with
      | some (.thmInfo _) =>
        let last := match n with | .str _ s => s | _ => ""
        if env.isProjectionFn n || n.isInternal || (n.toString.splitOn "_eq_").length > 1 ||
            n.toString.endsWith ".eq_def" || last.startsWith "eq_" || Lean.Meta.isInstanceCore env n then
          vocab := vocab + 1
        else
          thms := thms.push n
      | _ => vocab := vocab + 1
      continue
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
  -- also: repository theorems in the full closure of `c` that are not in the closure of its statement
  let some ci := env.find? c | return
  let mut stmt : NameSet := {}
  for d in ci.type.getUsedConstants do
    for x in OwnAbc.Audit.closure env d do
      stmt := stmt.insert x
  let full := OwnAbc.Audit.closure env c
  let mut extra : Nat := 0
  let mut full_thms : Nat := 0
  for n in full do
    let some idx := env.getModuleIdxFor? n | continue
    unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do continue
    if let some (.thmInfo _) := env.find? n then
      if !(n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def") then
        full_thms := full_thms + 1
        unless stmt.contains n do extra := extra + 1
  logInfo m!"{c}: direct: repository vocabulary leaves {vocab}; repository theorems cited {thms.size}: {thms.qsort (·.toString < ·.toString) |>.toList}; full-closure repository theorems {full_thms}, of which outside the statement's own closure {extra}"

/-! ## Check: audits and axioms -/

section Check
open OwnAbc.S07Lifts

-- ours (must report 0 repository theorems)
#audit_ours OwnAbc.S07Lifts.dyadic
#audit_ours OwnAbc.S07Lifts.floorExpHalf
#audit_ours OwnAbc.S07Lifts.errRec
#audit_ours OwnAbc.S07Lifts.degRec
#audit_ours OwnAbc.S07Lifts.cover
#audit_ours OwnAbc.S07Lifts.kappa_bounds
#audit_ours OwnAbc.S07Lifts.params
#audit_ours OwnAbc.S07Lifts.degBudget
#audit_ours OwnAbc.S07Lifts.isRatVal_mono
#audit_ours OwnAbc.S07Lifts.levelInduction
#audit_ours OwnAbc.S07Lifts.liftFamily_of
#audit_ours OwnAbc.S07Lifts.logScaleData_of
#audit_ours OwnAbc.S07Lifts.rootPrimeData_of

-- direct audits (ours: must cite 0 repository theorems)
#audit_direct OwnAbc.S07Lifts.params
#audit_direct OwnAbc.S07Lifts.isRatVal_mono
#audit_direct OwnAbc.S07Lifts.levelInduction
#audit_direct OwnAbc.S07Lifts.liftFamily_of
#audit_direct OwnAbc.S07Lifts.logScaleData_of
#audit_direct OwnAbc.S07Lifts.rootPrimeData_of
-- direct audits of the imported applications: the list of imported leaves
#audit_direct OwnAbc.S07Lifts.liftFamily_imported
#audit_direct OwnAbc.S07Lifts.rootPrimeData_imported
-- the vocabulary alone: the statements' closure (for comparison with #audit_ours of our theorems)
#audit_ours OwnAbc.S07Lifts.LevelZeroLift
#audit_ours Arithmetic.E.WidthExponentTheory.ArithmeticCondition_76
#audit_ours Arithmetic.E.WidthExponentTheory.MaxLogCondition
#audit_ours Arithmetic.AbcPolynomialMethod.LogCardCondition_4

-- imported totals
#audit_ours OwnAbc.S07Lifts.liftFamily_imported
#audit_ours OwnAbc.S07Lifts.rootPrimeData_imported
#audit_ours OwnAbc.S07Lifts.primesRes_imported
#audit_ours OwnAbc.S07Lifts.cardSizes_imported

-- per-leaf audits: see LeafAudit.lean (same folder)

#print axioms OwnAbc.S07Lifts.levelInduction
#print axioms OwnAbc.S07Lifts.liftFamily_of
#print axioms OwnAbc.S07Lifts.rootPrimeData_of
#print axioms OwnAbc.S07Lifts.liftFamily_imported
#print axioms OwnAbc.S07Lifts.rootPrimeData_imported

end Check
