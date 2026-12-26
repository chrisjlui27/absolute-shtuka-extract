import OwnAbc.EncodingDefs

/-!
# Step 5f (part). The level-`j` parameters are admissible

Status: **ours** (Mathlib only). Human proof §9, "constants and the order of quantifiers".

At level `j ≥ 2`: `r = 600j`, `h = 4j − ⌊j/11⌋ − 2`, Witt depth `m = 2^h`, `t = 40(m+1)²`, `D = 10t(2h+5)`,
`N = 2D + 77t`, and `k = minSize r N κ` for the eliminant degree `κ`. We check the four facts the assembly needs:
first-stage admissibility, `1000 ≤ t`, `3r + 5 ≤ k`, `m + 1 ≤ k`.

The one that carries content is admissibility. After cancelling `2D·jr` from both sides and dividing by `j`, it says
`j(3092(m+1)² + 1) ≤ 396(m+1)²(2h + 5)`. Since `2h + 5 = 8j − 2⌊j/11⌋ + 1 ≥ 8j − 2j/11 + 1`, the right side is
at least `(3096j + 396)(m+1)²`, which beats `3093j(m+1)²`. This is where the depth exponent `4j − ⌊j/11⌋` comes from:
the stage-0 gain `D/j` must beat the grouping loss `6D/r` plus the Witt loss `12(m+1)²`, with `D ∝ (2h+5)`.

The eliminant degree `κ` is left abstract (`κf`), so the lemma does not depend on its formula.
-/

namespace OwnAbc.Params

def injOnDistinct (j : ℕ) : ℕ := 600 * j
def depthSize (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ depthSize j
def mvPolynomialIdentity (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def depthSizeSize (j : ℕ) : ℕ := 10 * mvPolynomialIdentity j * (2 * depthSize j + 5)
def sizeDepth (j : ℕ) : ℕ := 2 * depthSizeSize j + 77 * mvPolynomialIdentity j
def size (κf : ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  minSize (injOnDistinct j) (sizeDepth j) (κf 2 (depth j) (sizeDepth j))

/-- The release's `DepthSizeDepthCondition`, with the eliminant degree abstracted. -/
def ParametersAdmissible (κf : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ j : ℕ, 2 ≤ j →
  IsFirstStageAdmissible j (injOnDistinct j) (depth j) (depthSizeSize j) (sizeDepth j) ∧
  1000 ≤ mvPolynomialIdentity j ∧ 3 * injOnDistinct j + 5 ≤ size κf j ∧ depth j + 1 ≤ size κf j

theorem parametersAdmissible (κf : ℕ → ℕ → ℕ → ℕ) : ParametersAdmissible κf := by
  intro j hj
  -- abbreviations
  set h := depthSize j with hh
  set m := depth j with hm
  set M := (m + 1) ^ 2 with hM
  have hh2 : 2 ≤ h := by simp only [hh, depthSize]; omega
  have hm4 : 4 ≤ m := by
    simp only [hm, depth]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh2
  have hM1 : 1 ≤ M := by simp only [hM]; nlinarith
  have hkey : 11 * (j / 11) ≤ j := Nat.mul_div_le j 11
  have h2h : 2 * h + 5 + 2 * (j / 11) = 8 * j + 1 := by simp only [hh, depthSize]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsFirstStageAdmissible injOnDistinct sizeDepth depthSizeSize mvPolynomialIdentity
    rw [← hm, ← hh, ← hM]
    -- `j (3092 M + 1) ≤ 396 M (2h + 5)`, then multiply back
    have core : j * (3092 * M + 1) ≤ 396 * M * (2 * h + 5) := by
      have : 396 * M * (2 * h + 5) + 792 * M * (j / 11) = 396 * M * (8 * j + 1) := by
        rw [← h2h]; ring
      have h72 : 792 * M * (j / 11) ≤ 72 * M * j := by nlinarith
      nlinarith
    nlinarith
  · simp only [mvPolynomialIdentity]; rw [← hm]; nlinarith
  · unfold size minSize injOnDistinct
    have h3 : 3 * (600 * j + 2) ≤ (600 * j + 2) ^ 3 := by
      have : 3 ≤ (600 * j + 2) ^ 2 := by nlinarith
      calc 3 * (600 * j + 2) ≤ (600 * j + 2) ^ 2 * (600 * j + 2) := Nat.mul_le_mul_right _ this
        _ = (600 * j + 2) ^ 3 := by ring
    have : (600 * j + 2) ^ 3 ≤ (600 * j + 2) ^ 3 * (sizeDepth j + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · unfold size minSize sizeDepth mvPolynomialIdentity
    rw [← hm]
    have : 1 ≤ (injOnDistinct j + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith

end OwnAbc.Params
