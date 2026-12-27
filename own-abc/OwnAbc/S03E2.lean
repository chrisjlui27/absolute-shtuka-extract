import OwnAbc.S03E2Resultant

/-!
# Step 3, E2: remove one digit (`PrimeIsAlgClosedCondition_5`)

Status: **ours** given E1 and input 17 (taken as hypotheses here). `step3-math.md`, §3 (E2).

Suppose `idealDep(c + 2δ, Q)` has no nonzero element on `S ∖ {y}`.
1. A prime `q ⊇ idealDep(c + 2δ, Q)` misses the nonzero elements of `K[S ∖ y]` (they form a multiplicative set).
2. E1 gives `R ≠ 0` on `S` with `R ∈ idealDep(c + δ, Q)^ρ` and `wt R ≤ γ t! e^t ρ ≤ p ρ δ`; by T5, `D_I R ∈ q` for
   `wt I ≤ ρ δ`.
3. Some irreducible factor `F` of `R` has `D_I F ∈ q` for `wt I ≤ wt(a)/p`, `a` any monomial of `F` (`lowFactor`).
   `F` is on `S`, and `F = D_0 F ∈ q`, so `F` uses `y`.
4. Input 17 gives a level-0 digit `v` with `G = D_v F ≠ 0`. Its weight `p^(-m)` is at most `wt(a)/p` for a monomial
   `a` of `F` using `y` (a higher digit), so `G ∈ q`; `G` is on `S`; and `F ∤ G` because `G`'s weights are below
   `F`'s top weight (extreme weights add).
5. The resultant in `y` gives `H ≠ 0` in `(F, G) ⊆ q` on `S ∖ y`: a contradiction.
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing

theorem single_le_wt {σ : Type*} {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s) (a : σ →₀ ℕ) (v : σ) :
    (a v : ℝ) * w v ≤ wt w a := by
  classical
  by_cases hv : v ∈ a.support
  · unfold wt
    rw [Finsupp.sum]
    exact Finset.single_le_sum (f := fun t => (a t : ℝ) * w t) (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hw t)) hv
  · rw [Finsupp.notMem_support_iff.1 hv, Nat.cast_zero, zero_mul]
    unfold wt
    exact Finsupp.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (hw t)

/-- **E2**, from E1 and input 17. -/
theorem e2_of (hE1 : PrimeInfiniteCondition_4) (h17 : PrimeIsAlgClosedCondition_4) : PrimeIsAlgClosedCondition_5 := by
  intro p _ K _ _ _ r m S y Q c γ δ e hS hy Qγ hδ hδγ hγe hp hc
  classical
  set w1 := wW p (depInProof r (m + 1)) 1
  have hw1 : ∀ v, 0 ≤ w1 v := fun v => by
    simp only [w1, wW, Pi.one_apply, one_mul]; exact natDegreeBound_nonneg p _ v
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  by_contra hno
  -- 1. the prime
  let M : Submonoid (idealMvPowerSeries K (depInProof r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (SetLike.coe (idealDep p (c + 2 * δ) Q)) (SetLike.coe M) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨hxS, hx0⟩
    exact hno ⟨x, hx, hx0, hxS⟩
  obtain ⟨q, hq, hJq, hqM⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hqS : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := by
    intro x hxq hxS
    by_contra h0
    exact Set.disjoint_left.1 hqM hxq ⟨hxS, h0⟩
  -- 2. E1 and T5
  obtain ⟨ρ, R, hρ, hR0, hRS, hRJ, hRw⟩ := hE1 p K r m S Q c γ δ e hS Qγ hδ hδγ hγe hc
  set t := Sᶜ.ncard
  have hRq : ArithmeticCondition_40 p q (ρ * δ) R := by
    refine t5 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ hRJ
    rw [show c + δ + δ = c + 2 * δ by ring]; exact hJq
  have hRpw : R ∈ submoduleDep p _ K 1 (p * (ρ * δ)) := by
    rw [mem_submoduleDep_iff, mem_polyF] at hRw ⊢
    intro a ha
    refine (hRw a ha).trans ?_
    have h1 : (γ : ℝ) + 1 ≤ e * δ := by exact_mod_cast hγe
    have h2 : ((t.factorial * e ^ (t + 1) : ℕ) : ℝ) ≤ p := by exact_mod_cast hp
    push_cast at h2 ⊢
    have hf : (0 : ℝ) ≤ t.factorial * e ^ t * ρ := by positivity
    calc (γ : ℝ) * t.factorial * e ^ t * ρ = γ * (t.factorial * e ^ t * ρ) := by ring
      _ ≤ (e * δ) * (t.factorial * e ^ t * ρ) := mul_le_mul_of_nonneg_right (by linarith) hf
      _ = (t.factorial * e ^ (t + 1)) * (ρ * δ) := by ring
      _ ≤ p * (ρ * δ) := mul_le_mul_of_nonneg_right h2 (by positivity)
  -- 3. the factor
  obtain ⟨F, hF, hFR, hFq⟩ := lowFactor extreme p K r (m + 1) q R (ρ * δ) hq hR0 hRpw hRq
  have hF0 : F ≠ 0 := hF.ne_zero
  have hFS : F ∈ supported K S := dvd_supported _ K S F R hR0 hRS hFR
  obtain ⟨a₀, ha₀⟩ := ne_zero_iff.1 hF0
  have hFinq : F ∈ q := by
    have := hFq a₀ (mem_support_iff.2 ha₀) 0 (by
      rw [asIdealEqP_eq, wt_zero, asIdealEqP_eq]
      exact div_nonneg (wt_wW_nonneg (p := p) a₀) hp0.le)
    rwa [D_zero] at this
  have hyF : y ∈ F.vars := by
    by_contra hy'
    apply hF0
    refine hqS F hFinq ?_
    rw [mem_supported] at hFS ⊢
    intro v hv
    exact ⟨hFS hv, fun h => hy' (by rw [Set.mem_singleton_iff] at h; rwa [← h])⟩
  obtain ⟨ay, hay, hayy⟩ := (mem_vars_iff_mem_support y).1 hyF
  -- 4. input 17
  obtain ⟨v, hv0, hG0⟩ := h17 p K r (m + 1) F hF
  set G := D p K (Finsupp.single v 1) F
  have hwv : asIdealEqP p 1 (Finsupp.single v 1) = w1 v := by
    rw [asIdealEqP_eq, wt_single, Nat.cast_one, one_mul]
  have hw1v : w1 v = (p : ℝ) / (p : ℝ) ^ (m + 1) := by
    simp only [w1, wW, Pi.one_apply, one_mul]
    rw [natDegreeBound_eq, hv0, pow_zero, mul_one]
  have hw1y : (p : ℝ) * w1 v ≤ w1 y := by
    simp only [w1, wW, Pi.one_apply, one_mul]
    rw [natDegreeBound_eq, natDegreeBound_eq, hv0, pow_zero, mul_one]
    have : (1 : ℝ) ≤ (p : ℝ) ^ y.1.2 / p := by
      obtain ⟨j, hj⟩ : ∃ j, y.1.2 = j + 1 := ⟨y.1.2 - 1, by omega⟩
      rw [hj, pow_succ, mul_div_assoc, div_self hp0.ne', mul_one]
      exact one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    show (p : ℝ) * ((p : ℝ) / (p : ℝ) ^ depInProof r (m + 1) y.1.1) ≤
      (p : ℝ) / (p : ℝ) ^ depInProof r (m + 1) y.1.1 * (p : ℝ) ^ y.1.2
    have hpos : 0 ≤ (p : ℝ) / (p : ℝ) ^ depInProof r (m + 1) y.1.1 := by positivity
    calc (p : ℝ) * ((p : ℝ) / (p : ℝ) ^ depInProof r (m + 1) y.1.1)
        = (p : ℝ) / (p : ℝ) ^ depInProof r (m + 1) y.1.1 * ((p : ℝ) ^ y.1.2 / ((p : ℝ) ^ y.1.2 / p)) := by
          field_simp
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hpos
          rw [div_le_iff₀ (by positivity)]
          nlinarith [pow_pos hp0 y.1.2]
  have hGq : G ∈ q := by
    refine hFq ay hay _ ?_
    rw [hwv, asIdealEqP_eq, le_div_iff₀ hp0]
    have h1 := single_le_wt hw1 ay y
    have h2 : (1 : ℝ) ≤ ay y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hayy)
    nlinarith [hw1 y]
  have hGS : G ∈ supported K S := D_supported K S hS _ hFS
  have hndvd : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    have hH0 : H ≠ 0 := by rintro rfl; rw [mul_zero] at hH; exact hG0 hH
    obtain ⟨a', ha', hmax⟩ := F.support.exists_max_image (Finsupp.weight w1) ⟨ay, hay⟩
    obtain ⟨b, hb⟩ := ne_zero_iff.1 hH0
    obtain ⟨c', hc', hge⟩ := exists_top w1 F H ha' (mem_support_iff.2 hb)
    rw [← hH] at hc'
    have hFw : F ∈ polyF w1 (Finsupp.weight w1 a') := by
      rw [mem_polyF]; intro a ha; rw [← weight_eq_wt]; exact hmax a ha
    have hGw := D_mem p (depInProof r (m + 1)) K 1 (fun _ => zero_le_one) _ F hFw (Finsupp.single v 1)
    have h1 := (mem_polyF _ _ _).1 hGw c' hc'
    rw [wt_single, Nat.cast_one, one_mul, ← weight_eq_wt] at h1
    have h2 : 0 ≤ Finsupp.weight w1 b := by rw [weight_eq_wt]; exact wt_wW_nonneg (p := p) b
    have h3 : 0 < w1 v := by rw [hw1v]; positivity
    linarith
  -- 5. the resultant
  obtain ⟨H, hH, hH0, hHS⟩ := resultant_step' S y F G hF hFS hGS hndvd
  have hHq : H ∈ q := by
    refine (Ideal.span_le.2 ?_) hH
    intro x hx
    rcases hx with rfl | hx
    · exact hFinq
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hGq
  exact hH0 (hqS H hHq hHS)

end OwnAbc.Step3
