import OwnAbc.S03Xi
import OwnAbc.S03Iter

/-!
# Step 3b: homogeneous extraction (`PrimeCharPCondition_26`)

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, §4'' step 4.

On polynomials in the level-0 digits, `D_I` is the Hasse derivative, because digit 0 of a Witt sum is the sum of the
digits 0. Write each exponent as `a = p^m q + β` with `0 ≤ β < p^m`, and take a residue `b` of largest size among
those that occur. `D_b` kills `p^m`-th powers to first order, sends `x^β` to 0 unless `β ≥ b`, hence unless `β = b`,
and sends `x^b` to 1. So `D_b G = h(x^(p^m))`, `h` homogeneous because `G` is isobaric.
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing

section Level0
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [Field K]

/-- `isRelPrimeBind` unfolded (by `rfl`). -/
theorem isRelPrimeBind_def : isRelPrimeBind p dep K = ev K dep (Pt.map (C : idealMvPowerSeries K dep →+* _)
    (aevalIdentity p dep K) + aevalIdentity p dep (idealMvPowerSeries K dep)) := rfl

/-- A level-0 digit moves by plain addition. -/
theorem isRelPrimeBind_X0 {v : elimInr dep} (hv : v.1.2 = 0) :
    isRelPrimeBind p dep K (X v) = C (X v) + X v := by
  rw [isRelPrimeBind_def, ev_def, aeval_X, Pi.add_apply, hv, WittVector.add_coeff_zero, pt_map_apply,
    WittVector.map_coeff, aevalIdentity_coeff, aevalIdentity_coeff]
  have h0 : 0 < dep v.1.1 := by have := v.2; omega
  rw [dif_pos h0, dif_pos h0]
  have hv' : (⟨(v.1.1, 0), h0⟩ : elimInr dep) = v := Subtype.ext (Prod.ext rfl hv.symm)
  rw [hv']

/-- `D_J` of a level-0 digit. -/
theorem D_X0 [DecidableEq (elimInr dep)] {v : elimInr dep} (hv : v.1.2 = 0) (J : ProjectiveVarietiesCondition dep) :
    D p K J (X v) = (if J = 0 then X v else 0) + (if J = Finsupp.single v 1 then 1 else 0) := by
  rw [D_apply, isRelPrimeBind_X0 K hv, MvPolynomial.coeff_add, coeff_C, coeff_X']
  congr 1
  · split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  · split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

theorem D_one [DecidableEq (elimInr dep)] (b : ProjectiveVarietiesCondition dep) :
    D p K b (1 : idealMvPowerSeries K dep) = if b = 0 then 1 else 0 := by
  rw [D_apply, map_one, coeff_one]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

/-- On level-0 monomials: `D_b x^β = 0` unless `b ≤ β`, and `D_β x^β = 1`. -/
theorem D_monomial0 [DecidableEq (elimInr dep)] (n : ℕ) : ∀ β : ProjectiveVarietiesCondition dep,
    β.degree = n → (∀ v ∈ β.support, v.1.2 = 0) →
      (∀ b, ¬ b ≤ β → D p K b (monomial β (1 : K)) = 0) ∧ D p K β (monomial β (1 : K)) = 1 := by
  induction n with
  | zero =>
    intro β hβ _
    rw [Finsupp.degree_eq_zero_iff] at hβ
    subst hβ
    rw [monomial_zero', C_1]
    refine ⟨fun b hb => ?_, ?_⟩
    · rw [D_one, if_neg]; intro h; exact hb (h ▸ le_refl _)
    · rw [D_one, if_pos rfl]
  | succ n ih =>
    intro β hβ h0
    obtain ⟨v, hv⟩ : ∃ v, v ∈ β.support := by
      by_contra h; push Not at h
      have : β = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h)
      rw [this, map_zero] at hβ; omega
    have hv1 : 1 ≤ β v := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)
    set β' := β - Finsupp.single v 1 with hβ'
    have hsplit : β = β' + Finsupp.single v 1 := by
      ext u; rw [hβ', Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hu : u = v
      · subst hu; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_apply, if_neg (Ne.symm hu)]; omega
    have hdeg : β'.degree = n := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single, hβ] at this; omega
    have h0' : ∀ u ∈ β'.support, u.1.2 = 0 := by
      intro u hu
      refine h0 u ?_
      rw [Finsupp.mem_support_iff] at hu ⊢
      rw [hsplit, Finsupp.add_apply]; omega
    have hv0 := h0 v hv
    obtain ⟨ihn, ihe⟩ := ih β' hdeg h0'
    have hmul : (monomial β (1 : K) : idealMvPowerSeries K dep) = monomial β' 1 * X v := by
      rw [X, monomial_mul_monomial, mul_one, ← hsplit]
    -- `D_b (x^β' x_v) = D_b(x^β') x_v + [e_v ≤ b] D_{b - e_v}(x^β')`
    have hD : ∀ b, D p K b (monomial β (1 : K)) = D p K b (monomial β' 1) * X v +
        (if Finsupp.single v 1 ≤ b then D p K (b - Finsupp.single v 1) (monomial β' 1) else 0) := by
      intro b
      rw [hmul, D_mul]
      simp only [D_X0 K hv0, mul_add, mul_ite, mul_zero, mul_one, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (b, 0)]
        · rw [if_pos rfl]
        · intro x hx hne
          rw [if_neg]; intro h2
          apply hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [h2, add_zero] at hx
          exact Prod.ext hx h2
        · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero b)) h
      · split_ifs with hle
        · rw [Finset.sum_eq_single (b - Finsupp.single v 1, Finsupp.single v 1)]
          · rw [if_pos rfl]
          · intro x hx hne
            rw [if_neg]; intro h2
            apply hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
            refine Prod.ext ?_ h2
            rw [← hx, h2, add_tsub_cancel_right]
          · intro h
            exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (tsub_add_cancel_of_le hle)) h
        · refine Finset.sum_eq_zero fun x hx => ?_
          rw [if_neg]; intro h2
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          exact hle (h2 ▸ hx ▸ le_add_self)
    refine ⟨fun b hb => ?_, ?_⟩
    · rw [hD, ihn b (fun h => hb (h.trans (hsplit ▸ le_self_add))), zero_mul, zero_add]
      split_ifs with hle
      · refine ihn _ fun h => hb ?_
        rw [hsplit]
        calc b = (b - Finsupp.single v 1) + Finsupp.single v 1 := (tsub_add_cancel_of_le hle).symm
          _ ≤ β' + Finsupp.single v 1 := add_le_add_left h _
      · rfl
    · rw [hD, ihn β (fun h => ?_), zero_mul, zero_add, if_pos, hsplit, add_tsub_cancel_right, ihe]
      · rw [hsplit]; exact le_add_self
      · have := h v
        rw [hsplit, Finsupp.add_apply, Finsupp.single_eq_same] at this; omega

/-- In characteristic `p`, the monomials of a `p^m`-th power are `p^m`-multiples. -/
theorem coeff_pow_char {σ R : Type*} [CommRing R] [CharP R p] (F : MvPolynomial σ R) (m : ℕ) {J : σ →₀ ℕ}
    (hJ : J ≠ 0) (hlt : ∀ v, J v < p ^ m) : (F ^ (p ^ m)).coeff J = 0 := by
  classical
  rw [F.as_sum, sum_pow_char_pow, coeff_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [monomial_pow, coeff_monomial, if_neg]
  intro h
  apply hJ
  ext v
  have h1 := hlt v
  rw [← h, Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
  have : s v = 0 := by
    by_contra h2
    have : p ^ m ≤ p ^ m * s v := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2)
    omega
  rw [this, mul_zero, Finsupp.zero_apply]

/-- `D_b` treats `p^m`-th powers as constants when every `b_v < p^m`. -/
theorem D_mul_pow [CharP K p] [DecidableEq (elimInr dep)] (m : ℕ) (F H : idealMvPowerSeries K dep)
    {b : ProjectiveVarietiesCondition dep} (hb : ∀ v, b v < p ^ m) :
    D p K b (F * H ^ (p ^ m)) = D p K b F * H ^ (p ^ m) := by
  rw [D_mul, Finset.sum_eq_single (b, 0)]
  · rw [D_zero]
  · intro x hx hne
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have hx2 : x.2 ≠ 0 := by
      intro h; apply hne; rw [h, add_zero] at hx'; exact Prod.ext hx' h
    rw [D_apply (p := p) (K := K) (I := x.2), map_pow, coeff_pow_char _ m hx2 (fun v => ?_), mul_zero]
    have := hb v
    rw [← hx', Finsupp.add_apply] at this; omega
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero b)) h

end Level0

section Extract
variable {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] {r m : ℕ}

local notation "V" => elimInr (depInProof r (m + 1))

/-- The level-0 digit of the variable `l`. -/
def emb0 (l : Fin r) : V := ⟨(l, 0), Nat.succ_pos m⟩

theorem emb0_injective : Function.Injective (emb0 (r := r) (m := m)) := by
  intro l l' h
  have := congrArg (fun v : V => v.1.1) h
  exact this

theorem grpOver_eq (f : MvPolynomial (Fin r) K) :
    grpOver p (depInProof r (m + 1)) K f = rename emb0 (expand (p ^ m) f) := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro l
  rw [AlgHom.comp_apply, expand_X, map_pow, rename_X]
  show (aeval fun l => (aevalIdentity p (depInProof r (m + 1)) K l).coeff 0 ^ p ^ (depInProof r (m + 1) l - 1)) (X l) = _
  rw [aeval_X, aevalIdentity_coeff, dif_pos (Nat.succ_pos m), Nat.add_sub_cancel]
  rfl

/-- Residue and quotient of an exponent mod `p^m`. -/
def resid (P : ℕ) (a : V →₀ ℕ) : V →₀ ℕ := a.mapRange (· % P) (Nat.zero_mod P)
def quot (P : ℕ) (a : V →₀ ℕ) : V →₀ ℕ := a.mapRange (· / P) (Nat.zero_div P)

theorem resid_add_quot (P : ℕ) (a : V →₀ ℕ) : P • quot P a + resid P a = a := by
  ext v; simp only [quot, resid, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  exact Nat.div_add_mod (a v) P

theorem resid_lt {P : ℕ} (hP : 0 < P) (a : V →₀ ℕ) (v : V) : resid P a v < P := by
  rw [resid, Finsupp.mapRange_apply]; exact Nat.mod_lt _ hP

theorem resid_le (P : ℕ) (a : V →₀ ℕ) : resid P a ≤ a := fun v => by
  rw [resid, Finsupp.mapRange_apply]; exact Nat.mod_le _ _

theorem quot_le (P : ℕ) (a : V →₀ ℕ) : quot P a ≤ a := fun v => by
  rw [quot, Finsupp.mapRange_apply]; exact Nat.div_le_self _ _

theorem monomial_split (P : ℕ) (a : V →₀ ℕ) (c : K) :
    (monomial a c : idealMvPowerSeries K (depInProof r (m + 1))) =
      C c * (monomial (resid P a) 1 * (monomial (quot P a) 1) ^ P) := by
  rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
  rw [add_comm (resid P a) (P • quot P a), resid_add_quot]

/-- The weight of a level-0 monomial is its degree over `p^m`. -/
theorem wt_level0 (a : V →₀ ℕ) (ha : ∀ v ∈ a.support, v.1.2 = 0) :
    asIdealEqP p 1 a = (a.degree : ℝ) / (p : ℝ) ^ m := by
  rw [asIdealEqP_eq, wt]
  show _ = ((∑ i ∈ a.support, a i : ℕ) : ℝ) / _
  rw [Nat.cast_sum, Finset.sum_div, Finsupp.sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [wW, Pi.one_apply, one_mul, natDegreeBound_eq, ha v hv]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  show (a v : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1) * (p : ℝ) ^ 0) = (a v : ℝ) / (p : ℝ) ^ m
  rw [pow_zero, mul_one, pow_succ]; field_simp

/-- **Homogeneous extraction** (the release's `PrimeCharPCondition_26`). -/
theorem extract : PrimeCharPCondition_26 := by
  intro p _ K _ _ r m G γ hG0 hGl hGw
  classical
  set P := p ^ m with hP
  have hP0 : 0 < P := pow_pos (Fact.out : p.Prime).pos m
  have hlev : ∀ a ∈ G.support, ∀ v ∈ a.support, v.1.2 = 0 := fun a ha v hv =>
    (mem_supported.1 hGl) ((mem_vars_iff_mem_support v).2 ⟨a, ha, hv⟩)
  have hGw' : G ∈ restrictSupport K {a | asIdealEqP p 1 a = γ} := hGw
  have hwt : ∀ a ∈ G.support, asIdealEqP p 1 a = γ := fun a ha => (mem_restrictSupport_iff K).1 hGw' ha
  have hdeg : ∀ a ∈ G.support, (a.degree : ℝ) = γ * (p : ℝ) ^ m := by
    intro a ha
    have := hwt a ha
    rw [wt_level0 a (hlev a ha)] at this
    have hpm : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rw [← this]; field_simp
  obtain ⟨a1, ha1⟩ := MvPolynomial.ne_zero_iff.1 hG0
  obtain ⟨a0, ha0, hmax⟩ := G.support.exists_max_image (fun a => (resid P a).degree)
    ⟨a1, mem_support_iff.2 ha1⟩
  set b := resid P a0 with hb
  have hblt : ∀ v, b v < P := resid_lt hP0 a0
  have hrlev : ∀ a ∈ G.support, ∀ v ∈ (resid P a).support, v.1.2 = 0 := fun a ha v hv =>
    hlev a ha v (Finsupp.support_mono (resid_le P a) hv)
  have hkey : ∀ a ∈ G.support, resid P a ≠ b → ¬ b ≤ resid P a := by
    intro a ha hne hle
    have h1 : (resid P a).degree ≤ b.degree := hmax a ha
    have h2 : (resid P a).degree = b.degree + (resid P a - b).degree := by
      rw [← map_add, add_tsub_cancel_of_le hle]
    have h3 : resid P a - b ≠ 0 := by
      intro h; apply hne; exact le_antisymm (tsub_eq_zero_iff_le.1 h) hle
    have h4 : 0 < (resid P a - b).degree := by
      rw [Nat.pos_iff_ne_zero]; intro h; exact h3 ((Finsupp.degree_eq_zero_iff _).1 h)
    omega
  -- `D_b` on each monomial of `G`
  have hDa : ∀ a ∈ G.support, D p K b (monomial a (G.coeff a)) =
      if resid P a = b then monomial (P • quot P a) (G.coeff a) else 0 := by
    intro a ha
    rw [monomial_split K P a, ← smul_eq_C_mul, map_smul, D_mul_pow K m _ _ hblt]
    split_ifs with h
    · rw [← h, (D_monomial0 K _ (resid P a) rfl (hrlev a ha)).2, one_mul, monomial_pow, one_pow, smul_monomial,
        smul_eq_mul, mul_one]
    · rw [(D_monomial0 K _ (resid P a) rfl (hrlev a ha)).1 b (hkey a ha h), zero_mul, smul_zero]
  have hDG : D p K b G = ∑ a ∈ G.support.filter (fun a => resid P a = b), monomial (P • quot P a) (G.coeff a) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl hDa
  -- `h`
  have hqrange : ∀ a ∈ G.support, ↑(quot P a).support ⊆ Set.range (emb0 (r := r) (m := m)) := by
    intro a ha v hv
    have h0 := hlev a ha v (Finsupp.support_mono (quot_le P a) hv)
    exact ⟨v.1.1, Subtype.ext (Prod.ext rfl h0.symm)⟩
  set q' : (elimInr (depInProof r (m + 1)) →₀ ℕ) → (Fin r →₀ ℕ) := fun a =>
    Finsupp.comapDomain emb0 (quot P a) (emb0_injective.injOn) with hq'
  have hmq : ∀ a ∈ G.support, Finsupp.mapDomain emb0 (q' a) = quot P a := fun a ha =>
    Finsupp.mapDomain_comapDomain emb0 emb0_injective _ (hqrange a ha)
  set h : MvPolynomial (Fin r) K := ∑ a ∈ G.support.filter (fun a => resid P a = b), monomial (q' a) (G.coeff a)
    with hh
  have hgrp : grpOver p (depInProof r (m + 1)) K h = D p K b G := by
    rw [hDG, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [grpOver_eq, expand_monomial, rename_monomial, Finsupp.mapDomain_smul, hmq a (Finset.mem_filter.1 ha).1]
  -- degrees
  have hdegq : ∀ a ∈ G.support, resid P a = b → (quot P a).degree = (quot P a0).degree := by
    intro a ha hab
    have e1 := congrArg Finsupp.degree (resid_add_quot P a)
    have e2 := congrArg Finsupp.degree (resid_add_quot P a0)
    rw [map_add, map_nsmul, hab] at e1
    rw [map_add, map_nsmul] at e2
    have e3 : a.degree = a0.degree := by
      have := (hdeg a ha).trans (hdeg a0 ha0).symm
      exact_mod_cast this
    rw [smul_eq_mul] at e1 e2
    have hbd : (resid P a0).degree = b.degree := rfl
    have : P * (quot P a).degree = P * (quot P a0).degree := by omega
    exact Nat.eq_of_mul_eq_mul_left hP0 this
  refine ⟨b, h, (quot P a0).degree, ?_, ?_, ?_, ?_, hgrp⟩
  · -- `wt b ≤ r`
    rw [wt_level0 b (hrlev a0 ha0)]
    have hcard : b.support.card ≤ r := by
      have hsub : b.support ⊆ Finset.univ.image (emb0 (r := r) (m := m)) := by
        intro v hv
        rw [Finset.mem_image]
        exact ⟨v.1.1, Finset.mem_univ _, Subtype.ext (Prod.ext rfl (hrlev a0 ha0 v hv).symm)⟩
      calc b.support.card ≤ (Finset.univ.image (emb0 (r := r) (m := m))).card := Finset.card_le_card hsub
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = r := by rw [Finset.card_univ, Fintype.card_fin]
    have hbd : b.degree ≤ r * P := by
      show ∑ i ∈ b.support, b i ≤ r * P
      calc ∑ i ∈ b.support, b i ≤ ∑ _i ∈ b.support, P := Finset.sum_le_sum fun i _ => (hblt i).le
        _ = b.support.card * P := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ r * P := Nat.mul_le_mul_right _ hcard
    have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    rw [div_le_iff₀ hpm]
    have : (b.degree : ℝ) ≤ (r : ℝ) * (P : ℝ) := by exact_mod_cast hbd
    rw [hP, Nat.cast_pow] at this; exact this
  · -- `h ≠ 0`
    intro h0
    have := congrArg (fun F : MvPolynomial (Fin r) K => F.coeff (q' a0)) h0
    change h.coeff (q' a0) = 0 at this
    rw [hh, coeff_sum, Finset.sum_eq_single a0] at this
    · rw [coeff_monomial, if_pos rfl] at this; exact (mem_support_iff.1 ha0) this
    · intro a ha hne
      rw [coeff_monomial, if_neg]
      intro hqa
      apply hne
      obtain ⟨ha', hab⟩ := Finset.mem_filter.1 ha
      have hq : quot P a = quot P a0 := by rw [← hmq a ha', ← hmq a0 ha0, hqa]
      rw [← resid_add_quot P a, ← resid_add_quot P a0, hq, hab]
    · intro h; exact absurd (Finset.mem_filter.2 ⟨ha0, show resid P a0 = b from rfl⟩) h
  · -- homogeneous
    refine IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ ?_
    obtain ⟨ha', hab⟩ := Finset.mem_filter.1 ha
    rw [← Finsupp.degree_mapDomain emb0, hmq a ha', hdegq a ha' hab]
  · -- `δ ≤ γ`
    have e2 := congrArg Finsupp.degree (resid_add_quot P a0)
    rw [map_add, map_nsmul, smul_eq_mul] at e2
    have h1 : ((P * (quot P a0).degree : ℕ) : ℝ) ≤ γ * (p : ℝ) ^ m := by
      rw [← hdeg a0 ha0]; exact_mod_cast (by omega : P * (quot P a0).degree ≤ a0.degree)
    have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    rw [Nat.cast_mul, hP, Nat.cast_pow, mul_comm] at h1
    exact le_of_mul_le_mul_right h1 hpm

end Extract

end OwnAbc.Step3
