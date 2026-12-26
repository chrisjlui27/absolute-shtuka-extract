import AbsoluteShtuka.LFunctions.ModularDegree

/-!
# The converse direction: degree bound ⇒ Szpiro, given the `L(Sym² E, 1)` lower bound

`ModularDegree.lean` gives abc ⇒ deg φ ≤ C·M^(2+δ). The converse is the classical half of the Frey
triangle: a degree bound plus a lower bound for the Petersson norm (equivalently, by Rankin–Selberg,
`L(Sym² E, 1) ≫ N^(−δ)`; Goldfeld–Hoffstein–Lieman give `≫ 1/log N` for non-CM `E`) bounds
`max(|c₄|³, c₆²)`, which is the modified Szpiro conjecture.

The Petersson lower bound is the one input neither edition has, so it is a named hypothesis
(`PeterssonLowerBound`). Everything else is release code: the degree formula `icoIci_6`
(`D·area = 4π²c²‖f‖²`), the area identity `corollariesInProof_500`, and the area upper bound
`addIdentityLinearCombination` (`area ≤ C₀·H^(−1/6)·(1 + log(H/|Δ|))`).

This is the one place where an automorphic L-value is an *input* toward an abc-type bound. It does
not prove abc: the degree bound it consumes is equivalent to abc.
-/

namespace AbsoluteShtuka.LFunctions
open Corollaries Real CongruenceSubgroup
open scoped MatrixGroups ModularForm

/-- Petersson-norm lower bound, the `L(Sym² E,1)` input in disguise (not in either edition). -/
def PeterssonLowerBound (δ : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    IsGloballyMinimalCastRingHom W L f → κ * (M : ℝ) ^ (1 - δ) ≤ modularGroupOut f

/-- The degree bound at one `δ` and one constant, in the release's form. -/
def DegreeBoundAt (δ C : ℝ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    IsGloballyMinimalCastRingHom W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ PeriodicQParamLatticeCondition (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        mulActionOrbitRel (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧ (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ)

lemma maxInProof_4_gt_norm_disc (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    ‖W.Δ‖ < maxInProof_4 W := by
  have hrel : W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := W.c_relation.symm
  have h1 : 1728 * ‖W.Δ‖ ≤ ‖W.c₄‖ ^ 3 + ‖W.c₆‖ ^ 2 := by
    have := norm_sub_le (W.c₄ ^ 3) (W.c₆ ^ 2)
    rw [hrel, norm_mul, norm_pow, norm_pow] at this
    simpa using this
  have hpos : 0 < ‖W.Δ‖ := norm_pos_iff.2 hΔ
  unfold maxInProof_4
  have := le_max_left (‖W.c₄‖ ^ 3) (‖W.c₆‖ ^ 2)
  have := le_max_right (‖W.c₄‖ ^ 3) (‖W.c₆‖ ^ 2)
  nlinarith

/-- **Degree bound + Petersson lower bound ⇒ modified Szpiro (up to a log).**
`max(|c₄|³, c₆²)^(1/6) ≤ K·M^(1+2δ)·(1 + log max(|c₄|³, c₆²))`. -/
theorem szpiro_of_degree {δ C : ℝ} (hdeg : DegreeBoundAt δ C) (hP : PeterssonLowerBound δ) :
    ∃ K : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
      IsGloballyMinimalCastRingHom W L f →
        maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ) ≤
          K * (M : ℝ) ^ (1 + 2 * δ) * (1 + log (maxInProof_4 (W.map (Int.castRingHom ℂ)))) := by
  obtain ⟨κ, hκ, hPet⟩ := hP
  obtain ⟨C₀, hC₀⟩ := addIdentityLinearCombination
  refine ⟨C * C₀ / (4 * π ^ 2 * κ), fun W L M f h => ?_⟩
  have h' := h
  obtain ⟨hΔ, hmin, hL, hM, hq⟩ := h'
  obtain ⟨c, D, hc, hlat, hD, hDle⟩ := hdeg W L M f h
  set Wc := W.map (Int.castRingHom ℂ) with hWc
  set H := maxInProof_4 Wc with hH
  have hΔc : Wc.Δ ≠ 0 := by
    rw [hWc, WeierstrassCurve.map_Δ]; simpa using hΔ
  have hΔ1 : 1 ≤ ‖Wc.Δ‖ := by
    rw [hWc, WeierstrassCurve.map_Δ]
    simp only [eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hΔ
  have hHΔ := maxInProof_4_gt_norm_disc Wc hΔc
  have hHpos : 0 < H := lt_trans (by linarith) hHΔ
  have ha1 : (W.baseChange ℚ).LFunction 1 ≠ 0 := by
    rw [(baseChangeLFunction W hΔ hmin).2.1]; exact one_ne_zero
  -- degree formula and area
  have hform := icoIci_6 M f _ c D L hM hc ha1 hq hlat hD
  have harea : curveArea Wc = starRingEndInProof L := corollariesInProof_500 Wc L hL
  have hAup := hC₀ Wc hΔc
  rw [harea] at hAup
  have hP0 := hPet W L M f h
  set A := starRingEndInProof L
  set P := modularGroupOut f
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hA0 : 0 ≤ A := abs_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  -- log(H/|Δ|) ≤ log H and it is positive
  have hlogle : log (H / ‖Wc.Δ‖) ≤ log H :=
    log_le_log (div_pos hHpos (by linarith)) (div_le_self hHpos.le hΔ1)
  have hlogpos : 0 ≤ log (H / ‖Wc.Δ‖) :=
    log_nonneg ((one_le_div (by linarith)).2 hHΔ.le)
  -- 4π²κ M^(1−δ) ≤ D·A
  have hlow : 4 * π ^ 2 * (κ * (M : ℝ) ^ (1 - δ)) ≤ D * A := by
    rw [hform]
    have hP' : 0 ≤ P := le_trans (by positivity) hP0
    have hc2 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := one_le_pow₀ hc1
    have h1 : P ≤ (c : ℝ) ^ 2 * P := le_mul_of_one_le_left hP' hc2
    have h2 : κ * (M : ℝ) ^ (1 - δ) ≤ (c : ℝ) ^ 2 * P := le_trans hP0 h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * π ^ 2)
    calc 4 * π ^ 2 * (κ * (M : ℝ) ^ (1 - δ)) ≤ 4 * π ^ 2 * ((c : ℝ) ^ 2 * P) := h3
      _ = 4 * π ^ 2 * (c : ℝ) ^ 2 * P := by ring
  -- H^(1/6)·A ≤ C₀(1 + log H)
  have hHA : H ^ (1 / 6 : ℝ) * A ≤ C₀ * (1 + log H) := by
    have hcancel : H ^ (1 / 6 : ℝ) * H ^ (-(1 / 6) : ℝ) = 1 := by
      rw [← rpow_add hHpos]; norm_num
    have hC₀nn : 0 ≤ C₀ := by
      by_contra hneg
      push_neg at hneg
      have : C₀ * H ^ (-(1 / 6 : ℝ)) * (1 + log (H / ‖Wc.Δ‖)) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (rpow_pos_of_pos hHpos _)) (by linarith)
      have hApos : 0 < A := by
        have := hform; have hP' : 0 < P := lt_of_lt_of_le (by positivity) hP0
        by_contra hA; push_neg at hA
        have hAz : A = 0 := le_antisymm hA hA0
        rw [hAz, mul_zero] at this
        have : (0 : ℝ) < 4 * π ^ 2 * (c : ℝ) ^ 2 * P := by positivity
        linarith
      linarith
    calc H ^ (1 / 6 : ℝ) * A
        ≤ H ^ (1 / 6 : ℝ) * (C₀ * H ^ (-(1 / 6) : ℝ) * (1 + log (H / ‖Wc.Δ‖))) :=
          mul_le_mul_of_nonneg_left hAup (rpow_nonneg hHpos.le _)
      _ = C₀ * (1 + log (H / ‖Wc.Δ‖)) * (H ^ (1 / 6 : ℝ) * H ^ (-(1 / 6) : ℝ)) := by ring
      _ = C₀ * (1 + log (H / ‖Wc.Δ‖)) := by rw [hcancel, mul_one]
      _ ≤ C₀ * (1 + log H) := mul_le_mul_of_nonneg_left (by linarith) hC₀nn
  -- assemble
  have hMd : (M : ℝ) ^ (1 - δ) * (M : ℝ) ^ (1 + 2 * δ) = (M : ℝ) ^ (2 + δ) := by
    rw [← rpow_add hMpos]; ring_nf
  have hMdpos : 0 < (M : ℝ) ^ (1 - δ) := rpow_pos_of_pos hMpos _
  have hH6 : 0 ≤ H ^ (1 / 6 : ℝ) := rpow_nonneg hHpos.le _
  have hlogH : 0 ≤ 1 + log H := by
    have := log_nonneg (show (1 : ℝ) ≤ H by linarith); linarith
  have key : 4 * π ^ 2 * κ * (M : ℝ) ^ (1 - δ) * H ^ (1 / 6 : ℝ) ≤
      C * C₀ * (M : ℝ) ^ (2 + δ) * (1 + log H) := by
    have h1 : 4 * π ^ 2 * (κ * (M : ℝ) ^ (1 - δ)) * H ^ (1 / 6 : ℝ) ≤ D * A * H ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_right hlow hH6
    have h2 : (D : ℝ) * (A * H ^ (1 / 6 : ℝ)) ≤ C * (M : ℝ) ^ (2 + δ) * (C₀ * (1 + log H)) := by
      apply mul_le_mul hDle (by linarith [hHA, mul_comm A (H ^ (1 / 6 : ℝ))]) (by positivity)
      exact le_trans hD0 hDle
    nlinarith [h1, h2]
  have hden : 0 < 4 * π ^ 2 * κ := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden]
  have := mul_le_mul_of_nonneg_right key (le_of_lt (rpow_pos_of_pos hMpos (1 + 2 * δ)))
  rw [← hMd] at key
  nlinarith [key, hMdpos, hH6, hlogH, rpow_pos_of_pos hMpos (1 + 2 * δ)]

end AbsoluteShtuka.LFunctions
