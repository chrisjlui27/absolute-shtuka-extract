import OwnAbc.S05Contradiction
import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb

/-!
# Step 5. Assembly: a criterion budget gives the radical bound at every level

Status: **ours**, given the imported inputs named in the hypotheses. Human proof §5 and §9 ("constants and the
order of quantifiers").

For a level `j ≥ 2` fix the parameters the proof uses: `r = 600j` grouping classes, Witt depth `m = 2^h` with
`h = 4j − ⌊j/11⌋ − 2`, `t = 40(m+1)²`, `D = 10t(2h+5)`, `N = 2D + 77t`, eliminant degree `κ = κ(2, m, N)` and degree
budget `k = minSize r N κ`. The cutoff is `B = F(3r+5, 2, m+1, k) + 2`. Then:
* the Siegel count fits at these parameters (imported arithmetic, `CardConditionLogCondition_2`), so the count plus
  the Witt elimination (imported, `CardConditionFactorialCondition`) give a nonzero homogeneous `h` of degree
  `≤ κ` in the stage spaces (`SpacePtsConditionCondition`);
* the budget `F` gives the criterion at the encoding's shape: `|EncodingVar r| = 3r + 5`, `|Place r| = 3r + 2`,
  Witt length `m + 1`, two stages; raising the thresholds to `B` only weakens it (our `criterion_mono`);
* the contradiction (step 5d) turns these into the radical bound above `B`.

The parameter facts themselves (`IsFirstStageAdmissible`, `1000 ≤ t`, `3r + 5 ≤ k`, `m + 1 ≤ k`) are imported
arithmetic (`DepthSizeDepthCondition`).
-/

open Arithmetic Arithmetic.RationalAbc

namespace OwnAbc

/-- Raising the thresholds `J₀ ≤ J₀'` and `Q ≤ Q'` weakens the prime-vanishing criterion. -/
theorem criterion_mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₀' Q' : ℕ}
    (hJ : J₀ ≤ J₀') (hQ : Q ≤ Q') (h : IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q) :
    IntegerPrimeVanishingCriterion ι κ φ n s k J₀' Q' := by
  have hcz : ∀ {σ : Type} (F : MvPolynomial σ ℤ) (J : ℝ), CharZeroCondition k Q' J F → CharZeroCondition k Q J F :=
    fun F J hF => ⟨hF.1, fun a => le_trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (Real.log_nonneg (le_max_left _ _))) (hF.2 a)⟩
  intro J z ρ u g τ γ M hJ₀ hz hρ hu hM hMh
  exact h J z ρ u g τ γ M (le_trans (by exact_mod_cast hJ) hJ₀) hz (fun i => ⟨hcz _ _ (hρ i).1, (hρ i).2⟩)
    (fun j hj => ⟨fun f => ⟨hcz _ _ ((hu j hj).1 f).1, ((hu j hj).1 f).2⟩, (hu j hj).2⟩) hM hMh

lemma card_encodingVar (r : ℕ) : Fintype.card (EncodingVar r) = 3 * r + 5 := by
  simp [EncodingVar]; try ring

lemma card_place (r : ℕ) : Fintype.card (Place r) = 3 * r + 2 := by
  simp [Place]; try ring

/-- **Step 5.** A criterion budget `F` gives, for every `j ≥ 2`, the radical bound above `B_j(F)`. -/
theorem radicalBound_of_budget
    (hCount : CardConditionLogCondition_2) (hParam : DepthSizeDepthCondition)
    (hStage : CardConditionFactorialCondition) (h62 : ArithmeticCondition_62)
    (hCert : PrimePlaceCarrierCondition_3)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) (hF : UniformCriterionBudget IntegerPrimeVanishingCriterion F) :
    ∀ j, 2 ≤ j → LogRadicalBoundAbove j (logRadicalCutoff F j) := by
  intro j hj
  obtain ⟨hadm, h1000, hsz, hdep⟩ := hParam j hj
  -- the stage spaces are nonzero at these parameters (count + elimination)
  have hSpace : SpacePtsConditionCondition (injOnDistinct j) (depth j) (depthSizeSize j) (sizeDepth j)
      (WittCoordinateVanishing.factorialInProof_5 2 (depth j) (sizeDepth j)) := by
    have hdata := hCount (depthSize j) (mvPolynomialIdentity j) h1000
    have hT : (0 : ℝ) < 20 * (mvPolynomialIdentity j : ℝ) / Real.log 2 := by
      have : (1000 : ℝ) ≤ mvPolynomialIdentity j := by exact_mod_cast h1000
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      positivity
    exact hStage (injOnDistinct j) (2 ^ depthSize j) (10 * mvPolynomialIdentity j * (2 * depthSize j + 5))
      (5 * mvPolynomialIdentity j) (2 * (10 * mvPolynomialIdentity j * (2 * depthSize j + 5)) + 77 * mvPolynomialIdentity j)
      _ hT Nat.one_le_two_pow (by omega) (by omega) hdata
  -- the criterion at the encoding's shape, from the budget
  have hcrit := hF (EncodingVar (injOnDistinct j)) (Fin 3) (Place (injOnDistinct j)) (depth j + 1) 2
    (3 * injOnDistinct j + 5) (size j) (by rw [card_encodingVar]) (by simp only [Fintype.card_fin]; omega) (by rw [card_place]; omega)
    (by omega) hsz (by omega) hdep (by unfold size RationalAbc.minSize; omega)
  apply contradiction h62 hCert j (injOnDistinct j) (depth j) (depthSizeSize j) (sizeDepth j)
    (WittCoordinateVanishing.factorialInProof_5 2 (depth j) (sizeDepth j)) (size j) (logRadicalCutoff F j)
    (by omega) (by unfold injOnDistinct; omega) Nat.one_le_two_pow
    (by unfold sizeDepth; omega) hadm le_rfl (by unfold logRadicalCutoff; omega) hSpace
  exact criterion_mono (by unfold logRadicalCutoff; omega) (by unfold logRadicalCutoff; omega) hcrit

end OwnAbc
