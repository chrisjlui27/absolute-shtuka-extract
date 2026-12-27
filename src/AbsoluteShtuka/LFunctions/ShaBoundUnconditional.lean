import AbsoluteShtuka.LFunctions.ShaBound
import AbsoluteShtuka.LFunctions.Unconditional

/-!
# The BSD leading-term bound with modularity discharged and the level pinned to `N′`

`ShaBound.lean` took modularity as a cusp form `f` on `Γ₀(M)`. The sibling file
`Unconditional.lean` (PR 97) proves that from OpenAI's compiled modularity and applies the
release's proof of `CuspFormPrimeCondition`, giving `modularDegree_le_conductor_unconditional`,
whose second half (`WeierstrassCurveIsGloballyMinimal_27`) is the L-value bound with **no
cusp-form, period-lattice or level hypothesis**:

  `‖G^{(r)}(1)‖/r! · |tors|² ≤ C · N′^(1/2+θ+δ) · Ω · Reg(P)`, `θ = 1/4`, or `θ = 0` under RH.

Here we feed it OpenAI's elliptic RH (θ = 0) and rank theorem, still as verbatim hypotheses
(their closures are not in this build). Result: for `r = rank E(ℚ) = ord_{s=1} L`,

  `L^{(r)}(E,1)·|tors|² / (r!·Ω·Reg(P)) ≤ C(r,δ) · N′^(1/2+δ)`,

the analytic `|Ш|·∏c_p ≪ N^(1/2+ε)` of Goldfeld–Szpiro; and `≪ N′^(3/4+δ)` with no RH
(`leadingTerm_le_convex_unconditional`, nothing assumed but the rank statement for the order).
-/

namespace AbsoluteShtuka.LFunctions.ShaBound

open Corollaries AbcStatement OAIStatements

/-- Convexity, fully unconditional (abc compiled, modularity compiled): every derivative. -/
theorem derivative_le_convex_unconditional :
    ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ,
      ∀ (W : WeierstrassCurve ℤ) (G : ℂ → ℂ), W.Δ ≠ 0 → IsGloballyMinimal W →
        DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G →
        ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
          ‖iteratedDeriv r G 1‖ / r.factorial * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
            C * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + 1 / 4 + δ) *
              twoCubicInProof (W.map (Int.castRingHom ℝ)) *
              canonicalHeightsPoly (W.baseChange ℚ) P := by
  intro r k δ hδ
  obtain ⟨C, hC⟩ := Unconditional.modularDegree_le_conductor_unconditional.2 r k δ hδ
  exact ⟨C, fun W G hΔ hmin hG P hP => hC W G (1 / 4) hΔ hmin hG (Or.inl rfl) P hP⟩

/-- **abc + modularity (compiled) + elliptic RH ⇒ Lindelöf-strength bound, level `N′`.** -/
theorem derivative_le_of_rh_unconditional :
    ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ,
      ∀ (W : WeierstrassCurve ℤ) (L Λ : ℂ → ℂ), W.Δ ≠ 0 → IsGloballyMinimal W →
        IsCompletion (W.baseChange ℚ) L Λ → EllipticRH (W.baseChange ℚ) →
        (∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) →
        ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
          ‖iteratedDeriv r L 1‖ / r.factorial * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
            C * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + 0 + δ) *
              twoCubicInProof (W.map (Int.castRingHom ℝ)) *
              canonicalHeightsPoly (W.baseChange ℚ) P := by
  intro r k δ hδ
  obtain ⟨C, hC⟩ := Unconditional.modularDegree_le_conductor_unconditional.2 r k δ hδ
  refine ⟨C, fun W L Λ hΔ hmin hc hrh hbridge P hP => ?_⟩
  refine hC W L 0 hΔ hmin ⟨hc.1.1, fun s hs => hbridge s (by linarith)⟩
    (Or.inr ⟨rfl, fun _ hs => ne_zero_of_rh hc hrh hs⟩) P hP

/-- **Analytic `|Ш|·∏c_p ≪ N′^(1/2+δ)` at `r = rank`**, modularity no longer assumed.
Hypotheses left: OpenAI's completion, elliptic RH, rank = analytic rank, and the private
L-series bridge, each a compiled OpenAI theorem not joined into this build. -/
theorem analyticShaTam_le_unconditional (hmain : MainStatement) :
    ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ,
      ∀ (W : WeierstrassCurve ℤ) (L Λ : ℂ → ℂ), W.Δ ≠ 0 → IsGloballyMinimal W →
        IsCompletion (W.baseChange ℚ) L Λ → EllipticRH (W.baseChange ℚ) →
        (∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) →
        pointRank (W.baseChange ℚ) = (r : Cardinal) →
          analyticOrderAt L 1 = (r : ℕ∞) ∧
          ∀ P : Fin r → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
            analyticShaTam W L r P ≤ max C 0 * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + 0 + δ) := by
  intro r δ hδ
  obtain ⟨C, hC⟩ := derivative_le_of_rh_unconditional r r δ hδ
  refine ⟨C, fun W L Λ hΔ hmin hc hrh hbridge hrank => ⟨?_, fun P hP => ?_⟩⟩
  · have := isElliptic_baseChange hΔ
    obtain ⟨a, ha, hra⟩ := (hmain _ this).2 L hc.1
    have har : a = r := by exact_mod_cast hra.symm.trans hrank
    rw [ha, har]
  · have hb := hC W L Λ hΔ hmin hc hrh hbridge P hP
    have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
    set D := twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P
    set A := ‖iteratedDeriv r L 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2
    set B := max C 0 * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + 0 + δ)
    have hB : 0 ≤ B := by positivity
    have hA : 0 ≤ A / r.factorial := by positivity
    have h1 : ‖iteratedDeriv r L 1‖ / r.factorial * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 =
        A / r.factorial := by simp only [A]; ring
    have h2 : C * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + 0 + δ) *
        twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P =
        C * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + 0 + δ) * D := by simp only [D]; ring
    rw [h1, h2] at hb
    have : analyticShaTam W L r P = A / r.factorial / D := by
      unfold analyticShaTam; simp only [A, D]; rw [div_div]
    rw [this]
    rcases lt_or_ge 0 D with hD | hD
    · rw [div_le_iff₀ hD]
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hD.le)
    · exact (div_nonpos_of_nonneg_of_nonpos hA hD).trans hB

end AbsoluteShtuka.LFunctions.ShaBound
