import OwnAbc.S05AUnit
import OwnAbc.S05ATri

/-!
# Step 5a: from the chart bound to divisibility (`_126`)

Status: **ours** (Mathlib + our `WittWeight`, `WittTaylor`, `S05AWitt`, `S05AUnit`, `S05ATri` + the release's
*definitions*). `step5a-math.md`, §3. Proves the release's statement `PrimeCharPCondition_126`.

Variables of the target ring: `s = z_0`, `t = z_1`, `u = z_2` (Witt vectors of length `m+1`). `F = Q(t^e u, s)`.

* **Monomial substitution** `φ : t_j ↦ t_0^(p^j) t_j`, `u_j ↦ u_0^(p^j) u_j` (`j ≥ 1`). On exponents it is the
  injective additive map `S`; so a monomial `c` of `F` gives the monomial `S c` of `φ F` with the same coefficient.
  `φ` sends `t` to `[t_0]·τ` and `u` to `[u_0]·υ` (`τ = (1, t_1, …)`, `υ = (1, u_1, …)`).
* **Roots of 1-units.** `e f ≡ 1 (mod p^m)` gives `υ ≡ (υ^f)^e` on the digits `≤ m` (`S05AUnit`), so
  `φ F = ψ (chart_e Q)` with `ψ : x_0 ↦ t_0^e u_0`, `x_j ↦ ρ_j`, `y ↦ s`, `ρ = τ υ^f`.
* **Weights.** With `W(t_0) = −1`, `W(t_j) = p^j`, `W = 0` elsewhere, `ρ_j` sits at `p^j`; the chart bound says
  every monomial of `chart_e Q` has `mdeg_x − (e+1)·(x_0-exponent) ≤ −g`. So `φ F` sits at `W ≤ −g`, and
  `W(S c) = −c(t_0)`: every monomial of `F` has `t_0`-exponent `≥ g`.
-/

noncomputable section

namespace OwnAbc.Step5A
open MvPolynomial OwnAbc.WittWeight
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.ChartVanishingPolynomial

/-! ## Generic facts -/

theorem X_pow_dvd_of {σ R : Type*} [CommRing R] (v : σ) (g : ℕ) (F : MvPolynomial σ R)
    (h : ∀ c ∈ F.support, g ≤ c v) : X v ^ g ∣ F := by
  classical
  have : F ∈ Ideal.span ((fun s => monomial s (1 : R)) '' {Finsupp.single v g}) :=
    mem_ideal_span_monomial_image.2 fun c hc => ⟨_, rfl, Finsupp.single_le_iff.2 (h c hc)⟩
  rw [Set.image_singleton, Ideal.mem_span_singleton, ← X_pow_eq_monomial] at this
  exact this

theorem wt_indicator {σ : Type*} [DecidableEq σ] (v : σ) (a : σ →₀ ℕ) :
    wt (fun t => if t = v then (1 : ℝ) else 0) a = a v := by
  rw [wt, Finsupp.sum, Finset.sum_eq_single v]
  · simp
  · intro t _ ht; simp [ht]
  · intro h; rw [Finsupp.notMem_support_iff.1 h]; simp

theorem weight_congr {σ : Type*} (w : σ → ℕ) {c c' : σ →₀ ℕ} (h : ∀ v, w v ≠ 0 → c v = c' v) :
    Finsupp.weight w c = Finsupp.weight w c' := by
  classical
  rw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_of_support_subset c (Finset.subset_union_left (s₂ := c'.support)) (fun i c => c • w i)
      (fun _ _ => zero_smul _ _),
    Finsupp.sum_of_support_subset c' (Finset.subset_union_right (s₁ := c.support)) (fun i c => c • w i)
      (fun _ _ => zero_smul _ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : w v = 0
  · simp [hv]
  · simp only [h v hv]

variable {p : ℕ} [hp : Fact p.Prime]

theorem ev_congr {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    {z z' : Pt p ι S} (h : ∀ l, Agree (dep l) (z l) (z' l)) (Q : idealMvPowerSeries K dep) :
    ev K dep z Q = ev K dep z' Q := by
  rw [OwnAbc.WittTaylor.ev_def p dep K z, OwnAbc.WittTaylor.ev_def p dep K z']
  have : (fun v : elimInr dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [this]

theorem map_ev {ι : Type} {dep : ι → ℕ} {K S T : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing T]
    [Algebra K T] (ψ : S →ₐ[K] T) (z : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    ψ (ev K dep z Q) = ev K dep (fun l => WittVector.map (ψ : S →+* T) (z l)) Q := by
  rw [OwnAbc.WittTaylor.ev_def p dep K z, OwnAbc.WittTaylor.ev_def p dep K, ← AlgHom.comp_apply, comp_aeval]
  rfl

/-! ## The three-variable ring and the substitution -/

section Setup
variable (p) (K : Type) [Field K] (m : ℕ)

local notation "σ3" => elimInr (depInProof 3 (m + 1))
local notation "R3" => idealMvPowerSeries K (depInProof 3 (m + 1))
local notation "σ2" => elimInr (depInProof 2 (m + 1))
local notation "R2" => idealMvPowerSeries K (depInProof 2 (m + 1))

/-- The base variable `z_(l,0)`. -/
def bv (m : ℕ) (l : Fin 3) : elimInr (depInProof 3 (m + 1)) := ⟨(l, 0), Nat.succ_pos m⟩

/-- `p^j` on the variables `z_(l,j)`, `j ≥ 1`. -/
def wtL (p m : ℕ) (l : Fin 3) (v : elimInr (depInProof 3 (m + 1))) : ℕ := if v.1.1 = l ∧ 0 < v.1.2 then p ^ v.1.2 else 0

/-- The exponent map of the substitution. -/
def shiftE (p m : ℕ) : (elimInr (depInProof 3 (m + 1)) →₀ ℕ) →+ (elimInr (depInProof 3 (m + 1)) →₀ ℕ) :=
  AddMonoidHom.id _ + (Finsupp.singleAddHom (bv m 1)).comp (Finsupp.weight (wtL p m 1)) +
    (Finsupp.singleAddHom (bv m 2)).comp (Finsupp.weight (wtL p m 2))

variable {p m}

theorem shiftE_apply (c : σ3 →₀ ℕ) : shiftE p m c =
    c + Finsupp.single (bv m 1) (Finsupp.weight (wtL p m 1) c) + Finsupp.single (bv m 2) (Finsupp.weight (wtL p m 2) c) :=
  rfl

theorem bv_ne : bv m 1 ≠ bv m 2 := fun h => by
  have := congrArg (fun v : σ3 => v.1.1) h; simp [bv] at this

theorem wtL_bv (l l' : Fin 3) : wtL p m l (bv m l') = 0 := by simp [wtL, bv]

theorem ne_bv_of_wtL {l l' : Fin 3} {v : σ3} (h : wtL p m l v ≠ 0) : v ≠ bv m l' := by
  rintro rfl; exact h (wtL_bv l l')

theorem shiftE_injective : Function.Injective (shiftE p m) := by
  intro c c' h
  have hv : ∀ v, v ≠ bv m 1 → v ≠ bv m 2 → c v = c' v := fun v h1 h2 => by
    have := DFunLike.congr_fun h v
    simpa [shiftE_apply, Finsupp.single_apply, Ne.symm h1, Ne.symm h2] using this
  have hw : ∀ l : Fin 3, Finsupp.weight (wtL p m l) c = Finsupp.weight (wtL p m l) c' := fun l =>
    weight_congr _ fun v hv' => hv v (ne_bv_of_wtL hv') (ne_bv_of_wtL hv')
  ext v
  by_cases h1 : v = bv m 1
  · have := DFunLike.congr_fun h (bv m 1)
    simp only [shiftE_apply, Finsupp.add_apply, Finsupp.single_apply, if_true, if_neg (bv_ne (m := m)).symm,
      hw 1] at this
    subst h1; omega
  · by_cases h2 : v = bv m 2
    · have := DFunLike.congr_fun h (bv m 2)
      simp only [shiftE_apply, Finsupp.add_apply, Finsupp.single_apply, if_true, if_neg (bv_ne (m := m)),
        hw 2] at this
      subst h2; omega
    · exact hv v h1 h2

/-- The substitution `t_j ↦ t_0^(p^j) t_j`, `u_j ↦ u_0^(p^j) u_j`. -/
def phiS : R3 →ₐ[K] R3 := AddMonoidAlgebra.mapDomainAlgHom K K (shiftE p m)

theorem phiS_coeff (F : R3) (c : σ3 →₀ ℕ) : (phiS (p := p) (m := m) K F).coeff (shiftE p m c) = F.coeff c :=
  Finsupp.mapDomain_apply_of_injective shiftE_injective F.coeff c

theorem phiS_X (v : σ3) : phiS (p := p) (m := m) K (X v) =
    monomial (Finsupp.single v 1 + Finsupp.single (bv m 1) (wtL p m 1 v) + Finsupp.single (bv m 2) (wtL p m 2 v)) 1 := by
  show AddMonoidAlgebra.mapDomain (shiftE p m) (monomial (Finsupp.single v 1) (1 : K)) = _
  erw [AddMonoidAlgebra.mapDomain_single]
  rw [shiftE_apply, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
  rfl

/-- The variable `z_(l,j)`. -/
def vx3 (m : ℕ) (l : Fin 3) (j : ℕ) (h : j < m + 1) : elimInr (depInProof 3 (m + 1)) := ⟨(l, j), h⟩

/-- The identity Witt vectors of the target ring. -/
abbrev id3 (l : Fin 3) : WittVector p R3 := aevalIdentity p (depInProof 3 (m + 1)) K l

/-- `(1, z_(l,1), …, z_(l,m))`. -/
abbrev tau (l : Fin 3) : WittVector p R3 := WittVectorDegrees.wittVector_7 p (id3 (p := p) (m := m) K l).coeff

theorem tau_coeff (l : Fin 3) (j : ℕ) :
    (tau (p := p) (m := m) K l).coeff j = if j = 0 then 1 else (id3 (p := p) (m := m) K l).coeff j := rfl

theorem phiS_id3_coeff (l : Fin 3) (j : ℕ) :
    (WittVector.map (phiS (p := p) (m := m) K : R3 →+* R3) (id3 (p := p) (m := m) K l)).coeff j =
      if h : j < m + 1 then monomial (Finsupp.single (vx3 m l j h) 1 +
        Finsupp.single (bv m 1) (wtL p m 1 (vx3 m l j h)) + Finsupp.single (bv m 2) (wtL p m 2 (vx3 m l j h))) (1 : K)
      else 0 := by
  rw [WittVector.map_coeff, OwnAbc.WittTaylor.aevalIdentity_coeff]
  split_ifs with h
  · exact phiS_X K _
  · exact map_zero _

variable [CharP K p]

theorem phiS_id3 (l : Fin 3) (hl : l = 1 ∨ l = 2) :
    WittVector.map (phiS (p := p) (m := m) K : R3 →+* R3) (id3 (p := p) (m := m) K l) =
      WittVector.teichmuller p (X (bv m l)) * tau (p := p) (m := m) K l := by
  refine WittVector.ext fun j => ?_
  rw [phiS_id3_coeff, teich_mul_coeff, tau_coeff, OwnAbc.WittTaylor.aevalIdentity_coeff]
  by_cases hj0 : j = 0
  · subst hj0
    rw [dif_pos (Nat.succ_pos m), if_pos rfl, pow_zero, pow_one, mul_one]
    have h1 : wtL p m 1 (vx3 m l 0 (Nat.succ_pos m)) = 0 := by simp [wtL, vx3]
    have h2 : wtL p m 2 (vx3 m l 0 (Nat.succ_pos m)) = 0 := by simp [wtL, vx3]
    rw [h1, h2, Finsupp.single_zero, Finsupp.single_zero, add_zero, add_zero]
    rfl
  · rw [if_neg hj0]
    split_ifs with h
    · have h0 : 0 < j := Nat.pos_of_ne_zero hj0
      rw [X_pow_eq_monomial]
      show _ = monomial _ 1 * monomial (Finsupp.single (vx3 m l j h) 1) (1 : K)
      rw [monomial_mul, mul_one]
      congr 1
      rcases hl with rfl | rfl
      · have h1 : wtL p m 1 (vx3 m 1 j h) = p ^ j := by simp [wtL, vx3, h0]
        have h2 : wtL p m 2 (vx3 m 1 j h) = 0 := by simp [wtL, vx3]
        rw [h1, h2, Finsupp.single_zero, add_zero]; exact congrArg monomial (add_comm _ _)
      · have h1 : wtL p m 1 (vx3 m 2 j h) = 0 := by simp [wtL, vx3]
        have h2 : wtL p m 2 (vx3 m 2 j h) = p ^ j := by simp [wtL, vx3, h0]
        rw [h1, h2, Finsupp.single_zero, add_zero]; exact congrArg monomial (add_comm _ _)
    · rw [mul_zero]

theorem phiS_id3_zero : WittVector.map (phiS (p := p) (m := m) K : R3 →+* R3) (id3 (p := p) (m := m) K 0) =
    id3 (p := p) (m := m) K 0 := by
  refine WittVector.ext fun j => ?_
  rw [phiS_id3_coeff, OwnAbc.WittTaylor.aevalIdentity_coeff]
  split_ifs with h
  · have h1 : wtL p m 1 (vx3 m 0 j h) = 0 := by simp [wtL, vx3]
    have h2 : wtL p m 2 (vx3 m 0 j h) = 0 := by simp [wtL, vx3]
    rw [h1, h2, Finsupp.single_zero, Finsupp.single_zero, add_zero, add_zero]
    rfl
  · rfl

/-! ## The evaluation `ψ` -/

/-- `ρ = τ υ^f`. -/
abbrev rho (f : ℕ) : WittVector p R3 := tau (p := p) (m := m) K 1 * tau (p := p) (m := m) K 2 ^ f

/-- The point `x_0 ↦ t_0^e u_0`, `x_j ↦ ρ_j`, `y ↦ s`. -/
def psiPt (e f : ℕ) : Pt p (Fin 2) R3 :=
  ![WittVector.mk p fun j => if j = 0 then X (bv m 1) ^ e * X (bv m 2) else (rho (p := p) (m := m) K f).coeff j,
    id3 (p := p) (m := m) K 0]

theorem psi_X (e f : ℕ) (v : σ2) :
    ev K (depInProof 2 (m + 1)) (psiPt (p := p) (m := m) K e f) (X v) = (psiPt (p := p) (m := m) K e f v.1.1).coeff v.1.2 := by
  rw [OwnAbc.WittTaylor.ev_def, aeval_X]

theorem tau_coeff_zero (l : Fin 3) : (tau (p := p) (m := m) K l).coeff 0 = 1 := rfl

theorem rho_coeff_zero (f : ℕ) : (rho (p := p) (m := m) K f).coeff 0 = 1 := by
  show WittVector.constantCoeff (rho (p := p) (m := m) K f) = 1
  rw [map_mul, map_pow]
  show (tau (p := p) (m := m) K 1).coeff 0 * (tau (p := p) (m := m) K 2).coeff 0 ^ f = 1
  rw [tau_coeff_zero, tau_coeff_zero, one_pow, one_mul]

/-- **The substitution of `F` is the chart, evaluated at `ψ`.** -/
theorem phiS_eq (e f k : ℕ) (hef : e * f = 1 + k * p ^ m) (Q : R2) :
    phiS (p := p) (m := m) K (ev K _ (supportMatrix p K m e) Q) =
      ev K (depInProof 2 (m + 1)) (psiPt (p := p) (m := m) K e f) (chartImpl p K m e Q) := by
  rw [map_ev, chartImpl_eq, map_ev]
  refine ev_congr (fun l => ?_) Q
  rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl
  · show Agree (m + 1) (WittVector.map _ (id3 (p := p) (m := m) K 1 ^ e * id3 (p := p) (m := m) K 2))
      (WittVector.map _ (WittVector.teichmuller p ((aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff 0) *
        WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff ^ e))
    rw [map_mul, map_pow, phiS_id3 K 1 (Or.inl rfl), phiS_id3 K 2 (Or.inr rfl), map_mul, map_pow,
      WittVector.map_teichmuller]
    have hT : (ev K (depInProof 2 (m + 1)) (psiPt (p := p) (m := m) K e f) : R2 →ₐ[K] R3).toRingHom
        ((aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff 0) = X (bv m 1) ^ e * X (bv m 2) := by
      rw [OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos (Nat.succ_pos m)]
      exact psi_X K e f _
    have hA : Agree (m + 1) (rho (p := p) (m := m) K f) (WittVector.map
        ((ev K (depInProof 2 (m + 1)) (psiPt (p := p) (m := m) K e f) : R2 →ₐ[K] R3) : R2 →+* R3)
        (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff)) := by
      intro j hj
      rw [WittVector.map_coeff]
      rw [show (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff).coeff j =
        if j = 0 then 1 else (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff j from rfl]
      split_ifs with hj0
      · rw [hj0, rho_coeff_zero, map_one]
      · rw [OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos hj]
        refine Eq.trans ?_ (psi_X K e f ⟨(0, j), hj⟩).symm
        show _ = (WittVector.mk p fun j => if j = 0 then X (bv m 1) ^ e * X (bv m 2)
          else (rho (p := p) (m := m) K f).coeff j).coeff j
        rw [WittVector.coeff_mk, if_neg hj0]
    have hU := unit_root (p := p) (tau_coeff_zero (p := p) (m := m) K 2) m e f k hef
    have e1 : (WittVector.teichmuller p (X (bv m 1)) * tau (p := p) (m := m) K 1) ^ e *
        (WittVector.teichmuller p (X (bv m 2)) * tau (p := p) (m := m) K 2) =
        WittVector.teichmuller p (X (bv m 1) ^ e * X (bv m 2)) *
          (tau (p := p) (m := m) K 1 ^ e * tau (p := p) (m := m) K 2) := by
      rw [map_mul, map_pow]; ring
    rw [e1, ← hT]
    refine (Agree.refl _ _).mul ?_
    have e2 : tau (p := p) (m := m) K 1 ^ e * (tau (p := p) (m := m) K 2 ^ f) ^ e = rho (p := p) (m := m) K f ^ e :=
      (mul_pow _ _ e).symm
    refine ((Agree.refl _ _).mul hU.symm).trans ?_
    rw [e2]
    exact hA.pow e
  · show Agree (m + 1) (WittVector.map _ (id3 (p := p) (m := m) K 0))
      (WittVector.map _ (aevalIdentity p (depInProof 2 (m + 1)) K 1))
    rw [phiS_id3_zero]
    intro j hj
    rw [WittVector.map_coeff, OwnAbc.WittTaylor.aevalIdentity_coeff p _ K 1, dif_pos hj]
    refine Eq.trans ?_ (psi_X K e f ⟨(1, j), hj⟩).symm
    show _ = (id3 (p := p) (m := m) K 0).coeff j
    rfl

/-! ## Weights -/

/-- `W(t_0) = −1`, `W(t_j) = p^j` (`j ≥ 1`), `W = 0` on `s` and `u`. -/
def wW3 (p m : ℕ) (v : elimInr (depInProof 3 (m + 1))) : ℝ :=
  (wtL p m 1 v : ℝ) - 1 * (if v = bv m 1 then 1 else 0)

/-- The chart weight `mdeg_x − (e+1)·(x_0-exponent)`. -/
def wV2 (p m e : ℕ) (t : elimInr (depInProof 2 (m + 1))) : ℝ := wDegL p m 0 t - ((e : ℝ) + 1) * wX0 m t

omit [CharP K p] in
theorem wW3_bv1 : wW3 p m (bv m 1) = -1 := by simp [wW3, wtL_bv]

omit [CharP K p] in
theorem wW3_bv2 : wW3 p m (bv m 2) = 0 := by simp [wW3, wtL_bv, (bv_ne (m := m)).symm]

omit [CharP K p] in
theorem wW3_shift (c : σ3 →₀ ℕ) : wt (wW3 p m) (shiftE p m c) = -(c (bv m 1) : ℝ) := by
  classical
  have h1 : ∀ x : σ3 →₀ ℕ, wt (wW3 p m) x = (Finsupp.weight (wtL p m 1) x : ℝ) - x (bv m 1) := fun x => by
    have e : wW3 p m = fun v => (wtL p m 1 v : ℝ) - 1 * (if v = bv m 1 then 1 else 0) := rfl
    rw [e, wt_lin, natWeight_cast, wt_indicator, one_mul]
  rw [h1, shiftE_apply, map_add, map_add, Finsupp.weight_single, Finsupp.weight_single, wtL_bv, wtL_bv,
    smul_zero, smul_zero, add_zero, add_zero]
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_true, if_neg (bv_ne (m := m)).symm, add_zero]
  push_cast; ring

/-- `ρ` has digit `j` at `W`-level `p^j`. -/
theorem rho_at (f : ℕ) : DigitsAt (polyFil σ3 K (wW3 p m)) (lev p fun _ => 1) (rho (p := p) (m := m) K f) := by
  have hτ : DigitsAt (polyFil σ3 K (wW3 p m)) (lev p fun _ => 1) (tau (p := p) (m := m) K 1) := fun j => by
    rw [tau_coeff]
    split_ifs with hj0
    · subst hj0; exact (polyFil σ3 K (wW3 p m)).mono (by simp [lev]) (polyFil σ3 K (wW3 p m)).one_mem
    · rw [OwnAbc.WittTaylor.aevalIdentity_coeff]
      split_ifs with hj
      · refine (polyFil σ3 K (wW3 p m)).mono (le_of_eq ?_) (X_mem_polyF _ _)
        simp [wW3, wtL, lev, Nat.pos_of_ne_zero hj0]
        exact fun h => hj0 (congrArg (fun v : σ3 => v.1.2) h)
      · exact zero_mem _
  have hυ : DigitsAt (polyFil σ3 K (wW3 p m)) (lev p fun _ => 0) (tau (p := p) (m := m) K 2) := fun j => by
    rw [tau_coeff]
    split_ifs with hj0
    · subst hj0; exact (polyFil σ3 K (wW3 p m)).mono (by simp [lev]) (polyFil σ3 K (wW3 p m)).one_mem
    · rw [OwnAbc.WittTaylor.aevalIdentity_coeff]
      split_ifs with hj
      · refine (polyFil σ3 K (wW3 p m)).mono (le_of_eq ?_) (X_mem_polyF _ _)
        simp [wW3, wtL, lev]
        exact fun h => by have := congrArg (fun v : σ3 => v.1.1) h; simp [bv] at this
      · exact zero_mem _
  have hυf := pow_at (polyFil σ3 K (wW3 p m)) (ratioOK_lev (p := p) (monotone_const (c := (0 : ℝ))))
    (by simp [lev]) (mul_lev (fun _ _ => by simp)) hυ f
  exact mul_at (polyFil σ3 K (wW3 p m)) (ratioOK_lev (p := p) (monotone_const (c := (1 : ℝ))))
    (mul_lev (fun _ _ => by simp)) hτ hυf

/-- The digits of `ψ`'s point sit at the chart weight. -/
theorem psiPt_at (e f : ℕ) (t : σ2) :
    (psiPt (p := p) (m := m) K e f t.1.1).coeff t.1.2 ∈ polyF (wW3 p m) (wV2 p m e t) := by
  obtain ⟨⟨l, j⟩, hj⟩ := t
  rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl
  · show (WittVector.mk p fun j => if j = 0 then X (bv m 1) ^ e * X (bv m 2)
      else (rho (p := p) (m := m) K f).coeff j).coeff j ∈ _
    rw [WittVector.coeff_mk]
    split_ifs with hj0
    · subst hj0
      have h1 := (polyFil σ3 K (wW3 p m)).mul_mem ((polyFil σ3 K (wW3 p m)).pow_mem
        (X_mem_polyF (R := K) (wW3 p m) (bv m 1)) e) (X_mem_polyF (R := K) (wW3 p m) (bv m 2))
      refine (polyFil σ3 K (wW3 p m)).mono (le_of_eq ?_) h1
      rw [wW3_bv1, wW3_bv2]
      simp [wV2, wDegL, wX0]
    · refine (polyFil σ3 K (wW3 p m)).mono (le_of_eq ?_) (rho_at K f j)
      simp [wV2, wDegL, wX0, lev, hj0]
  · show (id3 (p := p) (m := m) K 0).coeff j ∈ _
    rw [OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos hj]
    refine (polyFil σ3 K (wW3 p m)).mono (le_of_eq ?_) (X_mem_polyF _ _)
    simp [wW3, wV2, wDegL, wX0, wtL]
    exact fun h => by have := congrArg (fun v : σ3 => v.1.1) h; simp [bv] at this

/-- The chart bound as a weight bound. -/
theorem chart_wV2 {e g : ℕ} {Q : R2} (hQ : ChartSupportCondition p K m e g Q) :
    chartImpl p K m e Q ∈ polyF (wV2 p m e) (-(g : ℝ)) := by
  refine (mem_polyF _ _ _).2 fun b hb => ?_
  have h := hQ b hb
  have h' : (g : ℝ) + (mapDomainEqDegree p b 0 : ℝ) ≤ ((e : ℝ) + 1) * (b (x0v m) : ℝ) := by exact_mod_cast h
  show wt (fun t => wDegL p m 0 t - ((e : ℝ) + 1) * wX0 m t) b ≤ _
  rw [wt_lin, ← mapDomainEqDegree_cast, ← x0_cast]
  linarith

end Setup

/-! ## The release's `_126` -/

theorem exists_inverse {p : ℕ} [Fact p.Prime] {e : ℕ} (he : ¬ p ∣ e) (m : ℕ) :
    ∃ f k : ℕ, e * f = 1 + k * p ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, e - 1, ?_⟩
    have : e ≠ 0 := fun h => he (h ▸ dvd_zero p)
    simp only [pow_zero, mul_one]; omega
  · have hcop : Nat.Coprime e (p ^ m) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 he)))
    have h1 : 1 < p ^ m := Nat.one_lt_pow hm.ne' (Fact.out : p.Prime).one_lt
    obtain ⟨f, hf⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
    refine ⟨f, e * f / p ^ m, ?_⟩
    have := Nat.div_add_mod (e * f) (p ^ m)
    rw [hf.2] at this
    linarith [mul_comm (p ^ m) (e * f / p ^ m)]

/-- **Chart bound ⇒ divisibility** (release `PrimeCharPCondition_126`). -/
theorem chartDiv_own : PrimeCharPCondition_126 := by
  intro p _ K _ _ m e g Q hpe hQ
  obtain ⟨f, k, hef⟩ := exists_inverse hpe m
  show X (bv m 1) ^ g ∣ _
  refine X_pow_dvd_of _ _ _ fun c hc => ?_
  have h1 : (phiS (p := p) (m := m) K (ev K _ (supportMatrix p K m e) Q)).coeff (shiftE p m c) ≠ 0 := by
    rw [phiS_coeff]; exact mem_support_iff.1 hc
  have h2 : phiS (p := p) (m := m) K (ev K _ (supportMatrix p K m e) Q) ∈ polyF (wW3 p m) (-(g : ℝ)) := by
    rw [phiS_eq K e f k hef]
    exact ev_mem p K (polyFil _ K (wW3 p m)) (fun r => C_mem_polyF _ r) (wV2 p m e) _ (psiPt_at K e f) (chart_wV2 K hQ)
  have h3 := (mem_polyF _ _ _).1 h2 _ (mem_support_iff.2 h1)
  rw [wW3_shift] at h3
  exact_mod_cast (neg_le_neg_iff.1 h3)

end OwnAbc.Step5A
