import OwnAbc.S04Factor
import OwnAbc.S04BezoutW
import OwnAbc.S05Stage1

/-!
# Step 4: the null-space map, stage by stage

Status: **ours** (Mathlib + release *definitions*). §4.4–4.5 of `step4-math.md`. Helpers first: shifting the
`H`-budget is multiplication by a power of `t₀`, and `grpOver` of a variable is a `p^(n−1)`-th power of its first
digit, of weight `1`.
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial WittVector Finset OwnAbc.WittTaylor OwnAbc.WittWeight OwnAbc.Encoding
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Raising the budget multiplies by a power of `v₀`.** -/
theorem H_shift {σ K : Type*} [Field K] (wt : σ → ℕ) (v₀ : σ) {N : ℕ} (F : MvPolynomial σ K)
    (hF : ∀ a ∈ F.support, Finsupp.weight wt a ≤ N) (e : ℕ) :
    H wt v₀ (N + e) F = X v₀ ^ e * H wt v₀ N F := by
  rw [H, H, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [X_pow_eq_monomial, monomial_mul, one_mul]
  congr 1
  rw [show N + e - Finsupp.weight wt a = (N - Finsupp.weight wt a) + e by have := hF a ha; omega,
    Finsupp.single_add]
  abel

section
variable (K : Type) [Field K] [CharP K p] {ι' : Type} [Fintype ι'] [DecidableEq ι'] (n : ℕ) (hn : 0 < n)

theorem gr_X (l : ι') :
    grpOver p (fun _ : ι' => n) K (X l) = X (⟨(l, 0), hn⟩ : elimInr (fun _ : ι' => n)) ^ p ^ (n - 1) := by
  rw [grpOver_def, aeval_X, aevalIdentity_coeff, dif_pos hn]; rfl

include hn in
theorem gr_X_mem (l : ι') :
    grpOver p (fun _ : ι' => n) K (X l) ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) 1 := by
  rw [gr_X K n hn]
  refine (polyFil _ K _).mono (le_of_eq ?_) ((polyFil _ K _).pow_mem (X_mem_polyF _ _) _)
  simp only [wW, one_mul]
  erw [natDegreeBound_eq]
  push_cast
  rw [pow_zero, mul_one, mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hn]
  have : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  field_simp

include hn in
/-- `grpOver` of an integer polynomial has weight at most its total degree. -/
theorem gr_mem_deg (P : MvPolynomial ι' ℤ) :
    grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) P) ∈
      polyF (wW p (fun _ : ι' => n) (fun _ => 1)) P.totalDegree := by
  rw [grpOver_def, ← algebraMap_int_eq, aeval_map_algebraMap]
  have h := aeval_mem (polyFil _ K (wW p (fun _ : ι' => n) (fun _ => 1)))
    (fun r => by rw [eq_intCast, ← map_intCast (C : K →+* idealMvPowerSeries K (fun _ : ι' => n))]
                 exact C_mem_polyF _ _)
    (fun _ : ι' => (1 : ℝ)) P.totalDegree 1 zero_le_one P
    ((mem_polyF _ _ _).2 fun s hs => by
      have := le_totalDegree hs
      rw [wt, Finsupp.sum]; simp only [mul_one]
      rw [Finsupp.sum] at this
      exact_mod_cast this)
    (fun l => (aevalIdentity p (fun _ : ι' => n) K l).coeff 0 ^ p ^ (n - 1)) (fun l => by
      rw [mul_one]
      have := gr_X_mem K n hn l
      rwa [grpOver_def, aeval_X] at this)
  rwa [one_mul] at h

end

theorem wt_mono {σ : Type*} {w₁ w₂ : σ → ℝ} (h : ∀ v, w₁ v ≤ w₂ v) (s : σ →₀ ℕ) : wt w₁ s ≤ wt w₂ s :=
  Finsupp.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Nat.cast_nonneg _)

/-- A weight dominated by a combination of two weights. -/
theorem polyF_comb {σ R : Type*} [CommRing R] {w w₁ w₂ : σ → ℝ} {A B γ₁ γ₂ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ v, w v ≤ A * w₁ v + B * w₂ v) {P : MvPolynomial σ R} (h₁ : P ∈ polyF w₁ γ₁) (h₂ : P ∈ polyF w₂ γ₂) :
    P ∈ polyF w (A * γ₁ + B * γ₂) := by
  refine (mem_polyF _ _ _).2 fun s hs => ?_
  refine (wt_mono h s).trans ?_
  rw [Stage1.wt_lin]
  exact add_le_add (mul_le_mul_of_nonneg_left ((mem_polyF _ _ _).1 h₁ s hs) hA)
    (mul_le_mul_of_nonneg_left ((mem_polyF _ _ _).1 h₂ s hs) hB)

theorem wW_comb {ι : Type} (dep : ι → ℕ) {ω ω₁ ω₂ : ι → ℝ} {A B : ℝ} (h : ∀ l, ω l ≤ A * ω₁ l + B * ω₂ l)
    (v : elimInr dep) : wW p dep ω v ≤ A * wW p dep ω₁ v + B * wW p dep ω₂ v := by
  simp only [wW]
  have := natDegreeBound_nonneg p dep v
  nlinarith [h v.1.1]

section PhiW
variable (K : Type) [Field K] [CharP K p] {ι ι' : Type} (n : ℕ) (hn : 0 < n) (emb : ι → ι') (tv : ι')
  (d : ι → ℕ) (w' : ι' → ℕ)

include hn in
theorem Φ_W1 {k : ℝ} {P : idealMvPowerSeries K (fun _ : ι => n)}
    (hP : P ∈ polyF (wW p (fun _ : ι => n) (fun _ => 1)) k) :
    Φ (p := p) K n emb tv d P ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) (n * k) := by
  refine Φ_mem K n emb tv d (fun _ => 1) (fun _ => zero_le_one) ?_
  have h := polyF_comb (w := wW p (fun _ : ι => n) (fun _ : ι => (1 : ℝ) + ((n - 1 : ℕ) : ℝ) * 1))
    (A := n) (B := 0) (Nat.cast_nonneg _) le_rfl
    (wW_comb (fun _ : ι => n) (fun _ => by
      simp only [mul_one, zero_mul, add_zero]; rw [Nat.cast_sub hn, Nat.cast_one]; linarith)) hP hP
  rwa [zero_mul, add_zero] at h

theorem Φ_dwc (hwe : ∀ l, w' (emb l) = d l) (hwt : w' tv = 1) {dmax : ℝ} (hd : ∀ l, (d l : ℝ) ≤ dmax) {k : ℝ}
    {P : idealMvPowerSeries K (fun _ : ι => n)} (hP : P ∈ polyF (wW p (fun _ : ι => n) (fun _ => 1)) k)
    (hk : 0 ≤ dmax + ((n - 1 : ℕ) : ℝ)) :
    Φ (p := p) K n emb tv d P ∈ polyF (wEc (p := p) n w') ((dmax + ((n - 1 : ℕ) : ℝ)) * k) := by
  refine Φ_mem K n emb tv d _ (fun _ => Nat.cast_nonneg _) ?_
  have h := polyF_comb (A := dmax + ((n - 1 : ℕ) : ℝ)) (B := 0) hk le_rfl
    (wW_comb (ω := fun l => ((w' (emb l) : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (w' tv : ℝ)) (fun _ : ι => n)
      (fun l => by simp only [hwe, hwt, Nat.cast_one, mul_one, zero_mul, add_zero]; linarith [hd l])) hP hP
  rwa [zero_mul, add_zero] at h

include hn in
theorem Φ_dw_tau (hwe : ∀ l, w' (emb l) = d l) (hwt : w' tv = 1) (τ : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hdc : ∀ l, (d l : ℝ) ≤ c * τ l + 1) {k γ : ℝ} {P : idealMvPowerSeries K (fun _ : ι => n)}
    (hP : P ∈ polyF (wW p (fun _ : ι => n) (fun _ => 1)) k) (hPτ : P ∈ polyF (wW p (fun _ : ι => n) τ) γ) :
    Φ (p := p) K n emb tv d P ∈ polyF (wEc (p := p) n w') (c * γ + n * k) := by
  refine Φ_mem K n emb tv d _ (fun _ => Nat.cast_nonneg _) ?_
  refine polyF_comb hc (Nat.cast_nonneg n)
    (wW_comb (ω := fun l => ((w' (emb l) : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (w' tv : ℝ)) (fun _ : ι => n)
      (fun l => ?_)) hPτ hP
  rw [hwe, hwt, Nat.cast_one, mul_one, mul_one, Nat.cast_sub hn, Nat.cast_one]
  linarith [hdc l]

theorem Φ_zero_on (ω₂ : ι' → ℝ) (hω₂ : ∀ v, 0 ≤ ω₂ v) (h0 : ∀ l, ω₂ (emb l) = 0) (ht : ω₂ tv = 0)
    (P : idealMvPowerSeries K (fun _ : ι => n)) :
    Φ (p := p) K n emb tv d P ∈ polyF (wW p (fun _ : ι' => n) ω₂) 0 := by
  refine Φ_mem K n emb tv d ω₂ hω₂ ((mem_polyF _ _ _).2 fun s _ => le_of_eq ?_)
  simp only [wt, wW, h0, ht, mul_zero, add_zero, zero_mul]
  exact Finset.sum_const_zero

/-- **The `τ'`-weight after re-homogenization**, when `τ'` is `β` times the `H`-weight on the variables used. -/
theorem H_tau (τ' : ι' → ℝ) {β : ℝ} (hβ : 0 ≤ β) (hτt : τ' tv = β) (N : ℕ)
    {X : idealMvPowerSeries K (fun _ : ι' => n)}
    (hX : ∀ a ∈ X.support, wt (wW p (fun _ : ι' => n) τ') a ≤ β * wt (wEc (p := p) n w') a)
    (hN : X ∈ polyF (wEc (p := p) n w') (N * ((p : ℝ) / (p : ℝ) ^ n))) :
    H (dw (p := p) n w') (t0 n hn tv) N X ∈ polyF (wW p (fun _ : ι' => n) τ') (β * (N * ((p : ℝ) / (p : ℝ) ^ n))) := by
  refine AddSubgroup.sum_mem _ fun a ha => ?_
  refine (polyFil _ K _).mono ?_ (monomial_mem_polyF _ _ _)
  rw [wt_add]; erw [wt_single]
  have h2 : wW p (fun _ : ι' => n) τ' (t0 n hn tv) = β * ((p : ℝ) / (p : ℝ) ^ n) := by
    simp only [wW, t0]; rw [hτt]; congr 1; erw [natDegreeBound_eq]; simp
  erw [h2]
  have h1 := hX a ha
  rw [wt_wW_cast] at h1
  have hle := dw_le_of_mem K n w' hN a ha
  rw [Nat.cast_sub hle]
  have hpos : 0 ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  nlinarith

end PhiW

end OwnAbc.Step4
