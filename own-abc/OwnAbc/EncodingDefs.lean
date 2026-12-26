import OwnAbc.Statement

/-!
# The encoding's vocabulary (Mathlib only)

Status: **ours** as text; each definition is checked to be the release's by `rfl` in `OwnAbc.Bridge`.

A triple is encoded as an integer point on `EncodingVar r = Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r`:
`(a, b)`, then for each of `a, b, c` a leftover `w_v` and the grouping factors `u_(v,e)`. The *factorization
relations* say `x_v = w_v ∏ u_(v,e)^(e+1)` where `x = (a, b, a + b)`. Two *stages* of factors: stage 0 is the `u_(v,e)`
with multiplicity `eD − 4(m+1)²(e+1)`, stage 1 is `b` and `a + b` with multiplicity `3κ + 2`.
-/

open MvPolynomial

namespace OwnAbc

/-- The integer logarithmic height `log max(1, |x|)`. -/
noncomputable def intLogHeight (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

abbrev EncodingVar (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev Place (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

noncomputable def abcForm (r : ℕ) : Fin 3 → MvPolynomial (EncodingVar r) ℤ :=
  ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
noncomputable def factorizationRelation (r : ℕ) (v : Fin 3) : MvPolynomial (EncodingVar r) ℤ :=
  abcForm r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
noncomputable def stageFactor (r : ℕ) : ℕ → Place r → MvPolynomial (EncodingVar r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => abcForm r i.succ
  | _, _ => 1
def stageMultiplicity (r m D κ : ℕ) : ℕ → Place r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
noncomputable def stageDegreeBound {r : ℕ} (D N κ : ℕ) (τ : EncodingVar r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def minSize (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

def IsFirstStageAdmissible (j r m D N : ℕ) : Prop :=
  (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

/-- The encoding statement (release `SmallRadicalEncoding`, verbatim up to names). -/
def SmallRadicalEncoding : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N →
  IsFirstStageAdmissible j r m D N → minSize r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (rad (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : EncodingVar r → ℤ) (τ : EncodingVar r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ intLogHeight (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧
    (∀ v, eval z (factorizationRelation r v) = 0) ∧
    ∀ s < 2, (∀ f, stageMultiplicity r m D κ s f ≤ k ∧ 0 < eval z (stageFactor r s f) ∧
        intLogHeight (eval z (stageFactor r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (stageFactor r s f)) (eval z (stageFactor r s f'))) ∧
      0 ≤ stageDegreeBound D N κ τ s ∧
      stageDegreeBound D N κ τ s + 1 / k ≤
        ∑ f, stageMultiplicity r m D κ s f * (intLogHeight (eval z (stageFactor r s f)) / (4 * Real.log c))

end OwnAbc
