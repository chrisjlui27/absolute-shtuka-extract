import OwnAbc.S03Iter
import OwnAbc.S03I17
import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition

/-!
# Step 3, E1: the Taylor map in the kept digits

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, §4'.

Fix a set `S` of digits, closed downwards in each variable. The Taylor map `τ` sends `Q` to `Q(x + y)` with the
digits of `y` in `S` set to zero: a polynomial in the kept digits `y_v`, `v ∉ S`, whose coefficient at `y^β` is the
Taylor coefficient `D_β Q`. Three facts about it:

* **base**: a removed digit `x_v` (`v ∈ S`) is fixed, because every kept digit of the same variable sits above it
  and every other variable's digits do not see it (weights, one variable at a time);
* **lead**: `τ(x_v) = x_v + y_v + (terms of weight < p^level v)` for kept `v`;
* **total**: `τ` respects the digit weight `p^level`: `wt a + wt β ≤ y` for each `x^a y^β` in `τ Q` when `Q` has
  weight `≤ y`.

All three come from one fact: `D_β Q` has weight at most `wt Q − wt β` (`WittTaylor.D_mem`), here for the
natural weights `c_l · p^i` of the digit `x_{l,i}`, together with "the constant term of `D_β Q` is the coefficient
of `x^β` in `Q`" (`constantCoeff_D`).
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing

section Tau
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [Field K]

/-- **Constant term of a Taylor coefficient**: `D_I Q` at `x = 0` is the coefficient of `x^I` in `Q`. -/
theorem constantCoeff_D (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    constantCoeff (D p K I Q) = Q.coeff I := by
  classical
  let g : idealMvPowerSeries K dep →ₐ[K] K := aeval fun _ => (0 : K)
  have hg : ∀ a : idealMvPowerSeries K dep, g a = constantCoeff a := fun a => by
    show aeval (fun _ => (0 : K)) a = _
    rw [← Pi.zero_def, MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply]
  let F : MvPolynomial (elimInr dep) (idealMvPowerSeries K dep) →ₐ[K] MvPolynomial (elimInr dep) K := mapAlgHom g
  have hF : ∀ P : MvPolynomial (elimInr dep) (idealMvPowerSeries K dep), F P = map (g : idealMvPowerSeries K dep →+* K) P := fun _ => rfl
  have hz : Pt.map (F : MvPolynomial (elimInr dep) (idealMvPowerSeries K dep) →+* MvPolynomial (elimInr dep) K)
      (Pt.map (C : idealMvPowerSeries K dep →+* MvPolynomial (elimInr dep) (idealMvPowerSeries K dep)) (aevalIdentity p dep K) + aevalIdentity p dep (idealMvPowerSeries K dep)) =
      aevalIdentity p dep K := by
    funext l
    simp only [Pt.map, Pi.add_apply, map_add]
    have h1 : WittVector.map (F : MvPolynomial (elimInr dep) (idealMvPowerSeries K dep) →+* MvPolynomial (elimInr dep) K)
        (WittVector.map (C : idealMvPowerSeries K dep →+* MvPolynomial (elimInr dep) (idealMvPowerSeries K dep)) (aevalIdentity p dep K l)) = 0 := by
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.zero_coeff]
      erw [hF]
      rw [map_C, aevalIdentity_coeff]
      split_ifs
      · erw [hg, constantCoeff_X]; rw [C_0]
      · rw [map_zero, C_0]
    have h2 : WittVector.map (F : MvPolynomial (elimInr dep) (idealMvPowerSeries K dep) →+* MvPolynomial (elimInr dep) K)
        (aevalIdentity p dep (idealMvPowerSeries K dep) l) = aevalIdentity p dep K l := by
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      erw [hF]
      rw [aevalIdentity_coeff, aevalIdentity_coeff]
      split_ifs
      · erw [map_X]
      · rw [map_zero]
    rw [h1, h2, zero_add]
  have hdef : ∀ P, isRelPrimeBind p dep K P = ev K dep (Pt.map (C : idealMvPowerSeries K dep →+* MvPolynomial (elimInr dep) (idealMvPowerSeries K dep))
      (aevalIdentity p dep K) + aevalIdentity p dep (idealMvPowerSeries K dep)) P := fun _ => rfl
  have key : F (isRelPrimeBind p dep K Q) = Q := by
    rw [hdef, ← Encoding.ev_map, hz, ev_aevalIdentity, Algebra.algebraMap_self, MvPolynomial.map_id]
  have := congrArg (fun P => P.coeff I) key
  rw [hF, coeff_map] at this
  rw [D_apply, ← hg]
  exact this

/-- The natural digit weight `c_l · p^i` of `x_{l,i}`. -/
def wN (c : ι → ℕ) : elimInr dep → ℕ := fun v => c v.1.1 * p ^ v.1.2

theorem wW_eq (c : ι → ℕ) (v : elimInr dep) :
    wW p dep (fun l => (c l : ℝ) * (p : ℝ) ^ dep l / p) v = (wN (p := p) c v : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hpd : (p : ℝ) ^ dep v.1.1 ≠ 0 := pow_ne_zero _ hp0
  simp only [wW, natDegreeBound, wN]
  push_cast
  rw [pow_succ]
  field_simp

theorem wt_eq (c : ι → ℕ) (a : ProjectiveVarietiesCondition dep) :
    wt (wW p dep (fun l => (c l : ℝ) * (p : ℝ) ^ dep l / p)) a = (Finsupp.weight (wN (p := p) c) a : ℝ) := by
  unfold wt
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [wW_eq, smul_eq_mul]; push_cast; ring

/-- **Weights of Taylor coefficients**, natural version. -/
theorem D_weight (c : ι → ℕ) {Q : idealMvPowerSeries K dep} {y : ℕ}
    (hQ : ∀ a ∈ Q.support, Finsupp.weight (wN (p := p) c) a ≤ y) (β : ProjectiveVarietiesCondition dep)
    {a : ProjectiveVarietiesCondition dep} (ha : a ∈ (D p K β Q).support) :
    Finsupp.weight (wN (p := p) c) a + Finsupp.weight (wN (p := p) c) β ≤ y := by
  set ω : ι → ℝ := fun l => (c l : ℝ) * (p : ℝ) ^ dep l / p
  have hω : ∀ l, 0 ≤ ω l := fun l => by positivity
  have hQ' : Q ∈ polyF (wW p dep ω) y := by
    rw [mem_polyF]
    intro s hs
    rw [wt_eq]; exact_mod_cast hQ s hs
  have := (mem_polyF _ _ _).1 (D_mem p dep K ω hω y Q hQ' β) a ha
  rw [wt_eq, wt_eq] at this
  have h : ((Finsupp.weight (wN (p := p) c) a + Finsupp.weight (wN (p := p) c) β : ℕ) : ℝ) ≤ y := by
    push_cast; linarith
  exact_mod_cast h

/-- Coefficients of `killCompl` (pure Mathlib fact, our proof). -/
theorem coeff_killCompl {R σ τ' : Type} [CommRing R] {f : σ → τ'} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ' R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s r =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← Finsupp.mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp only [(Finsupp.mapDomain_injective hf).eq_iff]
    · rw [killCompl_monomial_eq_zero_of_not_subset hf r hs, coeff_monomial, if_neg]
      · rfl
      rintro rfl
      refine hs fun x hx => ?_
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
      exact ⟨y, rfl⟩
  | add G H hG hH => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hG, hH]

theorem weight_mapDomain {σ τ' : Type} (g : σ → τ') (w : τ' → ℕ) (β : σ →₀ ℕ) :
    Finsupp.weight w (β.mapDomain g) = Finsupp.weight (w ∘ g) β := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

variable (p) in
/-- **The Taylor map**: `Q ↦ Q(x + y)`, keeping only the digits `y_v` with `v ∉ S`. -/
def tau (S : Set (elimInr dep)) :
    idealMvPowerSeries K dep →ₐ[K] MvPolynomial {v // v ∉ S} (idealMvPowerSeries K dep) :=
  ((killCompl (R := idealMvPowerSeries K dep) Subtype.val_injective).restrictScalars K).comp (isRelPrimeBind p dep K)

theorem coeff_tau (S : Set (elimInr dep)) (Q : idealMvPowerSeries K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (tau p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  coeff_killCompl _ _ _

/-- The digit `x_u` has weight `c_l p^i` in every natural weight. -/
theorem X_weight (c : ι → ℕ) (u : elimInr dep) :
    ∀ a ∈ (X u : idealMvPowerSeries K dep).support, Finsupp.weight (wN (p := p) c) a ≤ wN (p := p) c u := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  rw [ha, Finsupp.weight_single, smul_eq_mul, one_mul]

/-- Finitely many digits, by our own injection (`finite_elimInr`), not the release's instance. -/
instance (priority := high) fintype_elimInr (r n : ℕ) : Fintype (elimInr (depInProof r n)) := Fintype.ofFinite _

/-- **E1, the Taylor map** (`PrimeMvPolynomialCondition_13`). -/
theorem tau_own : PrimeMvPolynomialCondition_13 := by
  intro p _ K _ r n S hS
  classical
  have hp1 := (Fact.out : p.Prime).one_lt
  have w1 : wN (p := p) (fun _ : Fin r => 1) = fun v : elimInr (depInProof r n) => p ^ v.1.2 := by
    funext v; simp [wN]
  refine ⟨tau p K S, ⟨fun v hv => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, coeff_tau K S⟩
  · -- base: a removed digit is fixed
    have hvS : v ∈ S := by
      by_contra h
      exact hv ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeff_tau, coeff_C]
    split_ifs with h0
    · subst h0
      rw [Finsupp.mapDomain_zero, D_zero]
    · by_contra hne
      obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.1 hne
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      set c : Fin r → ℕ := fun l => if l = u.1.1.1 then 1 else 0
      have hw := D_weight K c (X_weight K c v) _ (MvPolynomial.mem_support_iff.2 ha)
      have hu' : (β.mapDomain Subtype.val) u.1 ≠ 0 := by
        rwa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective β u]
      have h1 := Finsupp.le_weight_of_ne_zero' (wN (p := p) c) hu'
      have hcu : wN (p := p) c u.1 = p ^ u.1.1.2 := by simp [wN, c]
      have hcv : wN (p := p) c v < p ^ u.1.1.2 := by
        simp only [wN, c]
        split_ifs with ht
        · rw [one_mul]
          refine Nat.pow_lt_pow_right hp1 ?_
          by_contra hle
          exact u.2 (hS v hvS u.1 ht.symm (not_lt.1 hle))
        · rw [zero_mul]; exact Nat.pow_pos (by omega)
      omega
  · -- lead: `τ(x_v) − y_v` has only terms of lower weight
    simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_tau] at hβ
    rw [← weight_mapDomain, ← w1]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [Finsupp.mapDomain_single, D_X_self, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (idealMvPowerSeries K (depInProof r n))).coeff β = 0 := by
        rw [coeff_X', if_neg (Ne.symm hb)]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← Finsupp.mapDomain_single]
        exact fun h => hb (Finsupp.mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.1 hβ
      have hw := D_weight K (fun _ => 1) (X_weight K _ v.1) _ (MvPolynomial.mem_support_iff.2 ha)
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constantCoeff_D, coeff_X', if_neg (Ne.symm hI)] at ha
        exact ha rfl
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := Finsupp.le_weight_of_ne_zero' (wN (p := p) (fun _ : Fin r => 1)) (Finsupp.mem_support_iff.1 hu)
      have : 0 < wN (p := p) (fun _ : Fin r => 1) u := by
        simp only [wN, one_mul]; exact Nat.pow_pos (by omega)
      have hv1 : wN (p := p) (fun _ : Fin r => 1) v.1 = p ^ v.1.1.2 := by simp [wN]
      omega
  · -- total: `τ` respects the digit weight
    simp only [Function.Embedding.coe_subtype]
    rw [coeff_tau] at ha
    rw [← weight_mapDomain, ← w1]
    exact D_weight K (fun _ => 1) (by rw [w1]; exact hQ) _ ha

end Tau

end OwnAbc.Step3
