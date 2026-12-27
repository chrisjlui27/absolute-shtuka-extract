import OwnAbc.S05AMono
import OwnAbc.S05ASiegel

/-!
# Step 5a: existence of the auxiliary form (the release's `PrimeCharPCondition_141`)

Status: **ours**. `step5a-math.md`, §1 and §1'.

Unknowns: the coefficients of `P` on the monomials of degree `N p^m`, indexed by `(c₀, α, β)` with
`c₀ + ht α + ht β ≤ N p^m` (the `y_0`-exponent is then fixed). Conditions, for each of the `q` matrices `B'_v`:
* **point:** the coefficient of `B'_v·P` on each monomial `(c₀, α, β)` with `c₀ + ht α < (D+i) p^m`;
* **chart:** for `e ≥ 2`, the coefficient of `chart_e(B'_v·P)` on the monomial with `x_0`-exponent `(D+i)p^m + s`,
  tails `α, β`, whenever `D p^m + e(i p^m + s) < ht α`.
All are triangular for the index weight (`S05ATri`), and the weighted count is `count_lt` (`S05ACount`), so the
weighted Siegel lemma (`S05ASiegel`) gives `P ≠ 0`. Then: a point-bad monomial of `B'_v·P` *is* one of the point
conditions (its `y_0`-exponent is fixed by homogeneity), so none survives; so every monomial of `B'_v·P` has
`x`-degree `≥ (D+i)p^m`, every monomial of `chart_e(B'_v·P)` has `x_0`-exponent `≥ (D+i)p^m`, and a chart-bad one
*is* one of the chart conditions. For `e = 1` the chart bound is automatic.
-/

noncomputable section

namespace OwnAbc.Step5A
open MvPolynomial OwnAbc.WittWeight
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.ChartVanishingPolynomial
open scoped ENNReal

section Helpers
variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ}

local notation "σ2" => elimInr (depInProof 2 (m + 1))

theorem asIdeal_mul (ω : Fin 2 → ℝ) (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    asIdealEqP p ω a * (p : ℝ) ^ m = WittWeight.wt (fun v : σ2 => ω v.1.1 * (p : ℝ) ^ v.1.2) a := by
  rw [OwnAbc.WittTaylor.asIdealEqP_eq, WittWeight.wt, WittWeight.wt, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  show (a v : ℝ) * (ω v.1.1 * natDegreeBound p v) * (p : ℝ) ^ m = _
  rw [OwnAbc.WittTaylor.natDegreeBound_eq]
  show (a v : ℝ) * (ω v.1.1 * ((p : ℝ) / (p : ℝ) ^ (m + 1) * (p : ℝ) ^ v.1.2)) * (p : ℝ) ^ m = _
  field_simp
  ring

theorem tsum_sub_ite {β : Type*} (P : β → Prop) [DecidablePred P] (f : β → ℝ≥0∞) :
    ∑' x : {x // P x}, f x = ∑' x, if P x then f x else 0 := by
  rw [show (∑' x : {x // P x}, f x) = ∑' x : ({x | P x} : Set β), f x from rfl, tsum_subtype]
  exact tsum_congr fun x => by simp [Set.indicator_apply]

theorem wt_add_fun {σ : Type*} (f g : σ → ℝ) (a : σ →₀ ℕ) :
    WittWeight.wt (fun t => f t + g t) a = WittWeight.wt f a + WittWeight.wt g a := by
  simp only [WittWeight.wt, Finsupp.sum, mul_add, Finset.sum_add_distrib]

/-- The parts of a monomial, in weights. -/
theorem parts_wt (b : σ2 →₀ ℕ) :
    WittWeight.wt (wDegL p m 0) b = ((b (x0v m) + ht p (tailOf 0 b) : ℕ) : ℝ) ∧
    WittWeight.wt (wDegL p m 1) b = ((b (vx 1 0 (Nat.succ_pos m)) + ht p (tailOf 1 b) : ℕ) : ℝ) ∧
    WittWeight.wt (wIdx p m) b = ((Step5A.wt p (tailOf 0 b) + Step5A.wt p (tailOf 1 b) : ℕ) : ℝ) := by
  have h := mk_parts b
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← h]
    exact wtDeg0_mk p _ _ _ _
  · conv_lhs => rw [← h]
    exact wtDeg1_mk p _ _ _ _
  · conv_lhs => rw [← h]
    exact wtIdx_mk p _ _ _ _

end Helpers

section Exist
variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [CharP K p] (m q D i N : ℕ)

local notation "σ2" => elimInr (depInProof 2 (m + 1))
local notation "R2" => idealMvPowerSeries K (depInProof 2 (m + 1))

/-- Unknowns. -/
abbrev UP := {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + ht p x.2.1 + ht p x.2.2 ≤ N * p ^ m}
/-- Point conditions. -/
abbrev CP := {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + ht p x.2.1 < (D + i) * p ^ m}
/-- Chart conditions (`e = x.1.1 + 2`, `x_0`-exponent `(D+i)p^m + x.1.2`). -/
abbrev CC := {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < ht p x.2.1}

variable {p m D i N}

def encU (x : UP p m N) : σ2 →₀ ℕ := mk x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - ht p x.1.2.1 - ht p x.1.2.2) x.1.2.2
def encP (N : ℕ) (x : CP p m D i) : σ2 →₀ ℕ := mk x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - ht p x.1.2.1 - ht p x.1.2.2) x.1.2.2
def encC (N : ℕ) (x : CC p m D i) : σ2 →₀ ℕ :=
  mk ((D + i) * p ^ m + x.1.1.2) x.1.2.1 (N * p ^ m - ((D + i) * p ^ m + x.1.1.2) - ht p x.1.2.2) x.1.2.2

theorem encU_injective : Function.Injective (encU (p := p) (m := m) (N := N)) := by
  intro x y h
  have h0 := congrArg (fun b => b (x0v m)) h
  have h1 := congrArg (tailOf 0) h
  have h2 := congrArg (tailOf 1) h
  simp only [encU, mk_x0, tailOf_mk, if_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false] at h0 h1 h2
  exact Subtype.ext (Prod.ext h0 (Prod.ext h1 (by simpa using h2)))

/-- The form with coefficients `f`. -/
def Pmap : (UP p m N →₀ K) →ₗ[K] R2 := Finsupp.linearCombination K fun u => monomial (encU u) (1 : K)

variable (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))

variable (N) in
/-- The conditions. -/
def cond : Fin q × (CP p m D i ⊕ CC p m D i) → (UP p m N →₀ K) →ₗ[K] K
  | (v, .inl x) => lcoeff K (encP N x) ∘ₗ (arithmeticActionAevalIdentity p K m (B' v)).toLinearMap ∘ₗ Pmap K
  | (v, .inr x) => lcoeff K (encC N x) ∘ₗ (chartImpl p K m (x.1.1.1 + 2)).toLinearMap ∘ₗ
      (arithmeticActionAevalIdentity p K m (B' v)).toLinearMap ∘ₗ Pmap K

theorem cond_inl (v : Fin q) (x : CP p m D i) (f : UP p m N →₀ K) :
    cond K q N B' (v, .inl x) f = (arithmeticActionAevalIdentity p K m (B' v) (Pmap K f)).coeff (encP N x) := rfl

theorem cond_inr (v : Fin q) (x : CC p m D i) (f : UP p m N →₀ K) :
    cond K q N B' (v, .inr x) f =
      (chartImpl p K m (x.1.1.1 + 2) (arithmeticActionAevalIdentity p K m (B' v) (Pmap K f))).coeff (encC N x) := rfl

/-- Weights. -/
def wUP (x : UP p m N) : ℕ := Step5A.wt p x.1.2.1 + Step5A.wt p x.1.2.2
def wCond : Fin q × (CP p m D i ⊕ CC p m D i) → ℕ
  | (_, .inl x) => Step5A.wt p x.1.2.1 + Step5A.wt p x.1.2.2
  | (_, .inr x) => Step5A.wt p x.1.2.1 + Step5A.wt p x.1.2.2

theorem Pmap_single (u : UP p m N) : Pmap K (Finsupp.single u 1) = monomial (encU u) (1 : K) := by
  rw [Pmap, Finsupp.linearCombination_single, one_smul]

theorem cond_tri (c : Fin q × (CP p m D i ⊕ CC p m D i)) (u : UP p m N)
    (h : cond K q N B' c (Finsupp.single u 1) ≠ 0) : wCond q c ≤ wUP u := by
  have hu : monomial (encU u) (1 : K) ∈ polyF (wIdx p m) (((wUP u : ℕ) : ℝ)) := by
    have := monomial_mem (K := K) (wIdx p m) (encU u) 1
    rwa [encU, wtIdx_mk p] at this
  obtain ⟨v, x | x⟩ := c
  · rw [cond_inl, Pmap_single] at h
    have := le_of_mem (action_idx (p := p) (K := K) (m := m) (B' v) hu) (mem_support_iff.2 h)
    rw [encP, wtIdx_mk p] at this
    exact_mod_cast this
  · rw [cond_inr, Pmap_single] at h
    have := le_of_mem (chart_idx (p := p) (K := K) (m := m) (x.1.1.1 + 2) (action_idx (p := p) (K := K) (m := m) (B' v) hu)) (mem_support_iff.2 h)
    rw [encC, wtIdx_mk p] at this
    exact_mod_cast this

theorem Pmap_coeff (f : UP p m N →₀ K) (u : UP p m N) : (Pmap K f).coeff (encU u) = f u := by
  classical
  rw [Pmap, Finsupp.linearCombination_apply, Finsupp.sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single u (fun u' _ hu' => if_neg (fun h => hu' (encU_injective h)))
    (fun hu => by rw [Finsupp.notMem_support_iff.1 hu]; simp), if_pos rfl]

theorem Pmap_mem (f : UP p m N →₀ K) (w : σ2 → ℝ) (γ : ℝ) (h : ∀ u : UP p m N, WittWeight.wt w (encU u) ≤ γ) :
    Pmap K f ∈ polyF w γ := by
  rw [Pmap, Finsupp.linearCombination_apply, Finsupp.sum]
  refine sum_mem fun u _ => ?_
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  exact (polyFil σ2 K w).mono (h u) (monomial_mem w _ _)

theorem encU_deg (u : UP p m N) : WittWeight.wt (wDeg p m) (encU u) = ((N * p ^ m : ℕ) : ℝ) := by
  rw [wDeg_eq, encU, wtDeg0_mk, wtDeg1_mk]
  have := u.2
  norm_cast
  omega

end Exist

/-- **Existence** (the release's `PrimeCharPCondition_141`). -/
theorem existence_own : PrimeCharPCondition_141 := by
  intro p _ K _ _ m q D i N T B' hq hT _ hi hpar
  classical
  set M := (D + i) * p ^ m with hM
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- the count
  have hx : xT p m T < 1 := by
    rw [xT, ENNReal.ofReal_lt_one, ← Real.exp_zero]
    refine Real.exp_lt_exp.2 ?_
    have : (0 : ℝ) < T * p ^ m := by
      have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      positivity
    rw [neg_div]; exact neg_lt_zero.2 (by positivity)
  have hcount : ∑' c, xT p m T ^ wCond (p := p) (m := m) (D := D) (i := i) q c < ∑' u : UP p m N, xT p m T ^ wUP u := by
    have h := count_lt (m := m) (T := T) (q := q) (D := D) (i := i) (N := N) hq hp2 hT hi hpar
    rw [ENNReal.tsum_prod', tsum_fintype]
    have hs : ∀ v : Fin q, ∑' s : CP p m D i ⊕ CC p m D i, xT p m T ^ wCond (p := p) (m := m) (D := D) (i := i) q (v, s) =
        ∑' x : ℕ × (Fin m → ℕ) × (Fin m → ℕ),
          (if x.1 + ht p x.2.1 < (D + i) * p ^ m then xT p m T ^ (Step5A.wt p x.2.1 + Step5A.wt p x.2.2) else 0) +
        ∑' x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ),
          (if D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < ht p x.2.1 then
            xT p m T ^ (Step5A.wt p x.2.1 + Step5A.wt p x.2.2) else 0) := fun v => by
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
      rw [← tsum_sub_ite, ← tsum_sub_ite]
      rfl
    rw [Finset.sum_congr rfl fun v _ => hs v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    convert h using 1
    rw [← tsum_sub_ite]; rfl
  obtain ⟨f, hf0, hf⟩ := siegel' wUP (wCond (p := p) (m := m) (D := D) (i := i) q) (cond K q N B') (cond_tri K q B') hx hcount
  set P := Pmap K f with hPdef
  -- degree of `P`
  have hPdeg : P ∈ polyF (wDeg p m) ((N * p ^ m : ℕ) : ℝ) := Pmap_mem K f _ _ fun u => (encU_deg u).le
  have hPdeg' : P ∈ polyF (fun v => -wDeg p m v) (-((N * p ^ m : ℕ) : ℝ)) :=
    Pmap_mem K f _ _ fun u => by rw [neg_wt, encU_deg]
  -- point conditions
  have hpt : ∀ v : Fin q, ∀ b ∈ (arithmeticActionAevalIdentity p K m (B' v) P).support,
      ((M : ℕ) : ℝ) ≤ WittWeight.wt (wDegL p m 0) b := by
    intro v b hb
    by_contra hlt
    push Not at hlt
    obtain ⟨h0, h1, -⟩ := parts_wt (p := p) b
    have hup := le_of_mem (action_deg (B' v) hPdeg) hb
    have hdn := le_of_mem (action_deg_neg (B' v) hPdeg') hb
    rw [neg_wt] at hdn
    rw [wDeg_eq, h0, h1] at hup hdn
    rw [h0] at hlt
    have hlt' : b (x0v m) + ht p (tailOf 0 b) < M := by exact_mod_cast hlt
    have htot : b (x0v m) + ht p (tailOf 0 b) + (b (vx 1 0 (Nat.succ_pos m)) + ht p (tailOf 1 b)) = N * p ^ m := by
      have : ((b (x0v m) + ht p (tailOf 0 b) + (b (vx 1 0 (Nat.succ_pos m)) + ht p (tailOf 1 b)) : ℕ) : ℝ) =
          ((N * p ^ m : ℕ) : ℝ) := by push_cast at hup hdn ⊢; linarith
      exact_mod_cast this
    let x : CP p m D i := ⟨(b (x0v m), tailOf 0 b, tailOf 1 b), hlt'⟩
    have hx : encP N x = b := by
      rw [encP, ← mk_parts b]
      congr 1
      simp only [x]
      omega
    have := hf (v, .inl x)
    rw [cond_inl, hx] at this
    exact (mem_support_iff.1 hb) this
  refine ⟨P, fun h0 => hf0 ?_, ?_, fun v => ⟨?_, fun e he => ?_⟩⟩
  · -- `P ≠ 0`
    ext u
    rw [← Pmap_coeff, ← hPdef, h0]; rfl
  · -- homogeneity
    show P ∈ restrictSupport K {a | asIdealEqP p 1 a = N}
    rw [mem_restrictSupport_iff]
    intro a ha
    have hup := le_of_mem hPdeg ha
    have hdn := le_of_mem hPdeg' ha
    rw [neg_wt] at hdn
    have hm := asIdeal_mul (p := p) (m := m) 1 a
    have hw : WittWeight.wt (fun v : elimInr (depInProof 2 (m + 1)) => (1 : Fin 2 → ℝ) v.1.1 * (p : ℝ) ^ v.1.2) a =
        WittWeight.wt (wDeg p m) a := by congr 1; funext v; simp [wDeg]
    rw [hw] at hm
    have hpm : (0 : ℝ) < (p : ℝ) ^ m := by
      have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      positivity
    show asIdealEqP p 1 a = N
    push_cast at hup hdn
    have : asIdealEqP p 1 a * (p : ℝ) ^ m = N * (p : ℝ) ^ m := by linarith
    exact mul_right_cancel₀ hpm.ne' this
  · -- point conditions, in the release's form
    show _ ∈ restrictSupport K {b | (D : ℝ) + i ≤ asIdealEqP p (valuationLtOne_2 {0}) b}
    rw [mem_restrictSupport_iff]
    intro b hb
    have h := hpt v b hb
    have hm := asIdeal_mul (p := p) (m := m) (valuationLtOne_2 {0}) b
    have hw : WittWeight.wt (fun v : elimInr (depInProof 2 (m + 1)) => valuationLtOne_2 {0} v.1.1 * (p : ℝ) ^ v.1.2) b =
        WittWeight.wt (wDegL p m 0) b := by
      congr 1; funext v
      show (if v.1.1 ∈ ({0} : Finset (Fin 2)) then (1 : ℝ) else 0) * (p : ℝ) ^ v.1.2 = _
      simp [wDegL]
    rw [hw] at hm
    have hpm : (0 : ℝ) < (p : ℝ) ^ m := by
      have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      positivity
    show (D : ℝ) + i ≤ asIdealEqP p (valuationLtOne_2 {0}) b
    rw [hM] at h; push_cast at h ⊢
    rw [← mul_le_mul_iff_of_pos_right hpm, hm]; linarith
  · -- chart conditions
    set Q := arithmeticActionAevalIdentity p K m (B' v) P with hQ
    show ∀ b ∈ (chartImpl p K m e Q).support,
      (e - 1) * (D * p ^ m) + mapDomainEqDegree p b 0 ≤ (e + 1) * b ⟨(0, 0), Nat.succ_pos m⟩
    intro b hb
    rw [show b ⟨(0, 0), Nat.succ_pos m⟩ = b (x0v m) from rfl]
    have hmd : (mapDomainEqDegree p b 0 : ℝ) = WittWeight.wt (wDegL p m 0) b := mapDomainEqDegree_cast b 0
    obtain ⟨h0, h1, -⟩ := parts_wt (p := p) b
    have hx0 := x0_cast b
    have hmdN : mapDomainEqDegree p b 0 = b (x0v m) + ht p (tailOf 0 b) := by
      have : (mapDomainEqDegree p b 0 : ℝ) = ((b (x0v m) + ht p (tailOf 0 b) : ℕ) : ℝ) := by rw [hmd, h0]
      exact_mod_cast this
    rcases Nat.lt_or_ge e 2 with he2 | he2
    · obtain rfl : e = 1 := by omega
      have h := le_of_mem (chart_one (p := p) (K := K) (m := m) Q) hb
      rw [wt_lin, ← hmd, ← hx0] at h
      have : (mapDomainEqDegree p b 0 : ℝ) ≤ 2 * b (x0v m) := by linarith
      have : mapDomainEqDegree p b 0 ≤ 2 * b (x0v m) := by exact_mod_cast this
      simpa using this
    · by_contra hlt
      push Not at hlt
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
      have hQx : Q ∈ polyF (fun t => -wDegL p m 0 t) (-((M : ℕ) : ℝ)) :=
        (mem_polyF _ _ _).2 fun a ha => by rw [neg_wt]; linarith [hpt v a ha]
      have hlow := le_of_mem (chart_x0_lower (e' + 2) hQx) hb
      rw [neg_wt, ← hx0] at hlow
      have hup := le_of_mem (chart_tot (e' + 2) (action_deg (B' v) hPdeg)) hb
      have hdn := le_of_mem (chart_tot_neg (e' + 2) (action_deg_neg (B' v) hPdeg')) hb
      rw [wt_add_fun, ← hx0, h1] at hup
      rw [neg_wt (fun t => wX0 m t + wDegL p m 1 t), wt_add_fun, ← hx0, h1] at hdn
      have hb0M : M ≤ b (x0v m) := by exact_mod_cast (by linarith : ((M : ℕ) : ℝ) ≤ b (x0v m))
      have htot : b (x0v m) + (b (vx 1 0 (Nat.succ_pos m)) + ht p (tailOf 1 b)) = N * p ^ m := by
        have : ((b (x0v m) + (b (vx 1 0 (Nat.succ_pos m)) + ht p (tailOf 1 b)) : ℕ) : ℝ) = ((N * p ^ m : ℕ) : ℝ) := by
          push_cast at hup hdn ⊢; linarith
        exact_mod_cast this
      rw [hmdN] at hlt
      have hMs : M = D * p ^ m + i * p ^ m := by rw [hM, add_mul]
      set s := b (x0v m) - M with hs
      have hbs : b (x0v m) = D * p ^ m + i * p ^ m + s := by omega
      have hcond : D * p ^ m + (e' + 2) * (i * p ^ m + s) < ht p (tailOf 0 b) := by
        rw [hbs] at hlt
        rw [show e' + 2 - 1 = e' + 1 by omega] at hlt
        nlinarith [hlt]
      let x : CC p m D i := ⟨((e', s), tailOf 0 b, tailOf 1 b), hcond⟩
      have hxe : encC N x = b := by
        show mk ((D + i) * p ^ m + s) (tailOf 0 b) (N * p ^ m - ((D + i) * p ^ m + s) - ht p (tailOf 1 b))
          (tailOf 1 b) = b
        conv_rhs => rw [← mk_parts b]
        congr 1 <;> omega
      have := hf (v, .inr x)
      rw [cond_inr, hxe] at this
      exact (mem_support_iff.1 hb) this

end OwnAbc.Step5A
