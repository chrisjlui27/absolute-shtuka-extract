import AbsoluteShtuka.LFunctions.ModularDegree
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# abc's bound on the BSD leading term, joined with OpenAI's rank theorem and elliptic RH

The release's orphan theorem `Corollaries.hCoeffIcoIci` (project 10, compiled here as
`AbsoluteShtuka.LFunctions.lValue_bounds` from our `Chain.abc`) bounds, for an elliptic curve
`E/ℚ` carried by a weight-2 cusp form `f` on `Γ₀(M)`,

  `‖G^{(r)}(1)‖ · |E(ℚ)_tors|² ≤ C · N′^(1/2+δ) · M^(θ+δ) · Ω · Reg(P)`

for every `r`, every `k` independent points `P` and every entire continuation `G` of `L(E,s)`.
`θ` is chosen by a disjunction (`NatAbsMinCondition`):

* `θ = 1/4` if `f` is a Fricke eigenform (functional equation at level `M`): convexity;
* `θ = 0`  if `G` has no zero with `Re s > 1` — in the classical normalisation (centre `s = 1`)
  this is the **Riemann hypothesis for `E`**, i.e. Lindelöf strength.

OpenAI's BSD release (openai/math @ 25d68c07) proves in Lean, for every `E/ℚ`:
* `RankCircuits.Arithmetic` ∋ `EllipticRH E`: every zero of the completed `Λ` has `Re s = 1`;
* `BSD.MainStatement`: the entire `L` has `analyticOrderAt L 1 = a` and `rank E(ℚ) = a`;
* `RankCircuits.CompletionExistence` (from its modularity atlas).

Here those three statements are copied **verbatim** (namespace `OAIStatements`) and taken as
hypotheses; the release's own L-function bridge `OAI.NumberTheory.BSD.lSeries_eq` is private,
so it is the hypothesis `hbridge` below. Both trees use Mathlib's `WeierstrassCurve.LFunction`
at the same Mathlib commit `d13f23b`, so nothing else needs translating.

What comes out (`leadingTerm_le`, `analyticShaTam_le`): for `r = rank E(ℚ) = ord_{s=1} L`,
for every `r` independent points `P`,

  `L^{(r)}(E,1) · |E(ℚ)_tors|² / (Ω · Reg(P)) ≤ C(r,δ) · N′^(1/2+δ) · M^δ`.

Read through the (unformalised) BSD leading-term formula
`L^{(r)}(E,1)/r! = |Ш| · Ω · Reg · ∏ c_p / |E(ℚ)_tors|²`, this is
`|Ш| · ∏ c_p ≤ C · N′^(1/2+δ) · M^δ`, Goldfeld–Szpiro's `Ш ≪ N^(1/2+ε)`, for curves of any
fixed rank (the constant depends on `r`). `sha_le_of_bsdFormula` records exactly that reading,
with the BSD formula as an explicit hypothesis: no Lean anywhere proves it over ℚ.
-/

namespace AbsoluteShtuka.LFunctions.ShaBound

open Corollaries AbcStatement CongruenceSubgroup

/-! ## Verbatim OpenAI statements (`OAI.NumberTheory.RankCircuits.HW`, `OAI.NumberTheory.BSD`) -/

namespace OAIStatements

variable (E : WeierstrassCurve ℚ)

/-- `HW.pointRank`, verbatim. -/
noncomputable def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

/-- `HW.localFactor`, verbatim. -/
noncomputable def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

/-- `HW.Euler`, verbatim. -/
def Euler (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)

/-- `HW.IsLFunction` (= `EllipticRank.IsLFunction`), verbatim. -/
def IsLFunction (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ Euler E L

/-- `HW.IsCompletion`, verbatim. -/
def IsCompletion (L Λ : ℂ → ℂ) : Prop :=
  IsLFunction E L ∧
  Differentiable ℂ Λ ∧
  (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
    Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
  (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)

/-- `HW.EllipticRH`, verbatim: every zero of the completed function is on `Re s = 1`. -/
def EllipticRH : Prop :=
  ∀ L Λ : ℂ → ℂ, IsCompletion E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1

/-- `BSD.MainStatement`, verbatim (rank = analytic rank, for every `E/ℚ`). -/
def MainStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, IsLFunction E L →
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E = (a : Cardinal)

/-- `RankCircuits.CompletionExistence`, verbatim. -/
def CompletionExistence : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ L Λ : ℂ → ℂ, IsCompletion E L Λ

/-- The content of the release's private `OAI.NumberTheory.BSD.lSeries_eq`. -/
def LSeriesBridge : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsLFunction E L →
    ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

end OAIStatements

open OAIStatements

/-! ## RH gives the release's `θ = 0` hypothesis -/

/-- Under elliptic RH, an L-function that has a completion does not vanish on `Re s > 1`. -/
theorem ne_zero_of_rh {E : WeierstrassCurve ℚ} {L Λ : ℂ → ℂ} (hc : IsCompletion E L Λ)
    (hrh : EllipticRH E) {s : ℂ} (hs : 1 < s.re) : L s ≠ 0 := by
  intro hL
  obtain ⟨N, -, hN⟩ := hc.2.2.1
  have hΛ : Λ s = 0 := by rw [hN s (by linarith), hL, mul_zero]
  have := hrh L Λ hc s hΛ
  linarith

/-- The release's analytic hypotheses at `θ = 0`, from a completion, RH and the bridge. -/
theorem lseries_conditions {W : WeierstrassCurve ℤ} {M : ℕ} (f : CuspForm (Gamma0 M) 2)
    {L Λ : ℂ → ℂ} (hc : IsCompletion (W.baseChange ℚ) L Λ) (hrh : EllipticRH (W.baseChange ℚ))
    (hbridge : ∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) :
    DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction L ∧ NatAbsMinCondition f L 0 :=
  ⟨⟨hc.1.1, fun s hs => hbridge s (by linarith)⟩,
    Or.inl ⟨rfl, fun _ hs => ne_zero_of_rh hc hrh hs⟩⟩

/-- `W.Δ ≠ 0` makes `W/ℚ` elliptic. -/
theorem isElliptic_baseChange {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
    (W.baseChange ℚ).IsElliptic := by
  refine ⟨?_⟩
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, isUnit_iff_ne_zero]
  simpa using hΔ

/-! ## The joined bound -/

/-- **abc + elliptic RH ⇒ Lindelöf-strength bound on every derivative of `L(E,s)` at `1`,
normalised by `Ω · Reg`.** `N′ = corollariesInProof_3 W` is the conductor-type product
`∏_{p ∣ Δ} (p² if p ∣ c₄ else p)`; `Ω = twoCubicInProof` is the real period `∫_{E(ℝ)} |ω|`;
`canonicalHeightsPoly` is the Néron–Tate regulator of `P`. Modularity enters as the cusp form
`f` (inside `IsGloballyMinimalCastRingHom`); with `θ = 0` no Fricke condition on `f` is used. -/
theorem derivative_le_of_rh :
    ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (W : WeierstrassCurve ℤ) (Lat : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
        (L Λ : ℂ → ℂ), IsGloballyMinimalCastRingHom W Lat f →
        IsCompletion (W.baseChange ℚ) L Λ → EllipticRH (W.baseChange ℚ) →
        (∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) →
        ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
          ‖iteratedDeriv r L 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
            C * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ ((0 : ℝ) + δ) *
              twoCubicInProof (W.map (Int.castRingHom ℝ)) *
              canonicalHeightsPoly (W.baseChange ℚ) P := by
  intro r k δ hδ
  obtain ⟨C, hC1, hC⟩ := lValue_bounds.1 r k δ hδ
  refine ⟨C, hC1, ?_⟩
  intro W Lat M f L Λ hmin hc hrh hbridge P hP
  obtain ⟨hdiff, hnat⟩ := lseries_conditions f hc hrh hbridge
  exact (hC W Lat M f L 0 _ hmin hdiff hnat rfl).1 P hP

/-- **The BSD leading term at `r = rank`.** Given OpenAI's three statements for `E` (a
completion, RH, and rank = analytic rank), the order of vanishing `r` equals the rank and, for
every `r` independent points `P`,
`‖L^{(r)}(E,1)‖ · |tors|² ≤ C · N′^(1/2+δ) · M^δ · Ω · Reg(P)`.
`C` depends on the rank `r` and `δ` only. -/
theorem leadingTerm_le (hmain : MainStatement) :
    ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (W : WeierstrassCurve ℤ) (Lat : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
        (L Λ : ℂ → ℂ), IsGloballyMinimalCastRingHom W Lat f →
        IsCompletion (W.baseChange ℚ) L Λ → EllipticRH (W.baseChange ℚ) →
        (∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) →
        pointRank (W.baseChange ℚ) = (r : Cardinal) →
          analyticOrderAt L 1 = (r : ℕ∞) ∧
          ∀ P : Fin r → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
            ‖iteratedDeriv r L 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
              C * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ ((0 : ℝ) + δ) *
                twoCubicInProof (W.map (Int.castRingHom ℝ)) *
                canonicalHeightsPoly (W.baseChange ℚ) P := by
  intro r δ hδ
  obtain ⟨C, hC1, hC⟩ := derivative_le_of_rh r r δ hδ
  refine ⟨C, hC1, ?_⟩
  intro W Lat M f L Λ hmin hc hrh hbridge hrank
  refine ⟨?_, hC W Lat M f L Λ hmin hc hrh hbridge⟩
  have := isElliptic_baseChange hmin.1
  obtain ⟨a, ha, hra⟩ := (hmain _ this).2 L hc.1
  have : (a : Cardinal) = r := hra.symm.trans hrank
  have har : a = r := by exact_mod_cast this
  rw [ha, har]

/-- The analytic order of `Ш` times the Tamagawa product, as BSD predicts it from the
leading term: `L^{(r)}(E,1)·|tors|² / (r!·Ω·Reg(P))`. -/
noncomputable def analyticShaTam (W : WeierstrassCurve ℤ) (L : ℂ → ℂ) (r : ℕ)
    (P : Fin r → (W.baseChange ℚ).toAffine.Point) : ℝ :=
  ‖iteratedDeriv r L 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 /
    (r.factorial * (twoCubicInProof (W.map (Int.castRingHom ℝ)) *
      canonicalHeightsPoly (W.baseChange ℚ) P))

private theorem div_le_of_le_mul {a B D : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ≤ B * D) :
    a / D ≤ B := by
  rcases lt_or_ge 0 D with hD | hD
  · rw [div_le_iff₀ hD]; exact h
  · exact (div_nonpos_of_nonneg_of_nonpos ha hD).trans hB

/-- **Analytic `|Ш|·∏c_p ≤ C·N′^(1/2+δ)·M^δ` at rank `r`** (abc + OpenAI's RH and rank). -/
theorem analyticShaTam_le (hmain : MainStatement) :
    ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (W : WeierstrassCurve ℤ) (Lat : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
        (L Λ : ℂ → ℂ), IsGloballyMinimalCastRingHom W Lat f →
        IsCompletion (W.baseChange ℚ) L Λ → EllipticRH (W.baseChange ℚ) →
        (∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) →
        pointRank (W.baseChange ℚ) = (r : Cardinal) →
          analyticOrderAt L 1 = (r : ℕ∞) ∧
          ∀ P : Fin r → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
            analyticShaTam W L r P ≤
              C * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ ((0 : ℝ) + δ) /
                r.factorial := by
  intro r δ hδ
  obtain ⟨C, hC1, hC⟩ := leadingTerm_le hmain r δ hδ
  refine ⟨C, hC1, ?_⟩
  intro W Lat M f L Λ hmin hc hrh hbridge hrank
  obtain ⟨hord, hb⟩ := hC W Lat M f L Λ hmin hc hrh hbridge hrank
  refine ⟨hord, fun P hP => ?_⟩
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have hB : 0 ≤ C * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ ((0 : ℝ) + δ) := by
    have h0 : (0 : ℝ) ≤ C := by linarith
    positivity
  unfold analyticShaTam
  rw [mul_comm (r.factorial : ℝ), ← div_div]
  refine div_le_div_of_nonneg_right ?_ hfac.le
  refine div_le_of_le_mul (by positivity) hB ?_
  simpa [mul_assoc] using hb P hP

/-- **Reading through the BSD formula.** If the BSD leading-term formula holds for `E` with
`P` a basis — `|Ш|·∏c_p = analyticShaTam` — and `∏ c_p ≥ 1`, then
`|Ш| ≤ C·N′^(1/2+δ)·M^δ/r!`. The formula itself is a hypothesis: no Lean proves it over ℚ. -/
theorem sha_le_of_bsdFormula (hmain : MainStatement) :
    ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (W : WeierstrassCurve ℤ) (Lat : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
        (L Λ : ℂ → ℂ) (P : Fin r → (W.baseChange ℚ).toAffine.Point) (sha tam : ℕ),
        IsGloballyMinimalCastRingHom W Lat f →
        IsCompletion (W.baseChange ℚ) L Λ → EllipticRH (W.baseChange ℚ) →
        (∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) →
        pointRank (W.baseChange ℚ) = (r : Cardinal) → LinearIndependent ℤ P →
        1 ≤ tam → ((sha * tam : ℕ) : ℝ) = analyticShaTam W L r P →
          (sha : ℝ) ≤ C * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ ((0 : ℝ) + δ) /
            r.factorial := by
  intro r δ hδ
  obtain ⟨C, hC1, hC⟩ := analyticShaTam_le hmain r δ hδ
  refine ⟨C, hC1, ?_⟩
  intro W Lat M f L Λ P sha tam hmin hc hrh hbridge hrank hP htam hbsd
  have h := (hC W Lat M f L Λ hmin hc hrh hbridge hrank).2 P hP
  rw [← hbsd] at h
  refine le_trans ?_ h
  have : (sha : ℝ) ≤ (sha * tam : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_right sha htam
  exact this

/-- Convexity companion, no RH: with `f` a Fricke eigenform the exponent of `M` is `1/4 + δ`.
This is `lValue_bounds` at `θ = 1/4`, restated with a completion-free hypothesis set. -/
theorem derivative_le_convex :
    ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (W : WeierstrassCurve ℤ) (Lat : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
        (G : ℂ → ℂ), IsGloballyMinimalCastRingHom W Lat f →
        DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → CorollariesCondition_16 f →
        ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
          ‖iteratedDeriv r G 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
            C * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ ((1 / 4 : ℝ) + δ) *
              twoCubicInProof (W.map (Int.castRingHom ℝ)) *
              canonicalHeightsPoly (W.baseChange ℚ) P := by
  intro r k δ hδ
  obtain ⟨C, hC1, hC⟩ := lValue_bounds.1 r k δ hδ
  refine ⟨C, hC1, ?_⟩
  intro W Lat M f G hmin hdiff hF P hP
  exact (hC W Lat M f G (1 / 4) _ hmin hdiff (Or.inr ⟨rfl, hF⟩) rfl).1 P hP

end AbsoluteShtuka.LFunctions.ShaBound
