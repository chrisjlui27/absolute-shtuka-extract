import Compression.ReleaseCompressed
import DualNumber3.Endgame

/-!
# `dualNumber_3`, unconditionally: release compression + Mathlib-only parity

`DualNumber3.dualNumber3_of_compression` (PR #10) proved `dualNumber_3` from one hypothesis, the
compression half:

  `H1 → H2 → ∃ n h r s R Δ, 64r·2^n ≤ 2^s ∧ R(h+r+n+9) < 2^Δ ∧ HalfIdentityCompressed n h r s R Δ`.

Here that hypothesis is discharged for the release's actual `H1 = PermCondition_2` (cheap crossing)
and `H2 = SubmoduleSpanCondition_8` (cheap Cayley routing):

* `ArithmeticProofFramework.DyadicCycleBound.compressionRelease` (in `Compression.ReleaseCompressed`)
  is the release's own proof of `dualNumber_3`, cut off before the parity step `accAcc`;
* `halfIdentityCompressed_of_release` below translates its output (a matrix over `ℚ` on an arbitrary
  finite type of size `2^n`) into `DualNumber3.HalfIdentityCompressed` (a matrix over `ℝ` on
  `Fin (2^n)`); the only real content is that rank does not grow under `ℚ → ℝ`;
* `compression` is the discharged hypothesis, and `dualNumber_3` follows from
  `dualNumber3_of_compression`.

The release's parity lemmas (`accAcc`, `cardLeRank_2`) are not in the proof of `dualNumber_3` here:
see `Check.lean`.
-/

open Matrix

namespace Compression

open ArithmeticProofFramework.DyadicCycleBound

/-- Rank does not grow under a ring map between fields. (Proof: factor `A = B * C` through a basis of
its column space, and map both factors.) -/
theorem rank_map_le {K L m n : Type*} [Field K] [Field L] [Fintype m] [Fintype n]
    (f : K →+* L) (A : Matrix m n K) : (A.map f).rank ≤ A.rank := by
  classical
  set S := Submodule.span K (Set.range A.col)
  let b := Module.finBasis K S
  have hmem : ∀ j, A.col j ∈ S := fun j => Submodule.subset_span ⟨j, rfl⟩
  let B : Matrix m (Fin (Module.finrank K S)) K := Matrix.of fun x i => (b i : m → K) x
  let C : Matrix (Fin (Module.finrank K S)) n K :=
    Matrix.of fun i j => b.repr ⟨A.col j, hmem j⟩ i
  have hBC : A = B * C := by
    ext x j
    have h := congrArg (fun v : S => (v : m → K) x) (b.sum_repr ⟨A.col j, hmem j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    simp only [B, C, Matrix.mul_apply, Matrix.of_apply]
    rw [show A x j = A.col j x from rfl, ← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc (A.map f).rank = (B.map f * C.map f).rank := by rw [hBC, Matrix.map_mul]
    _ ≤ Fintype.card (Fin (Module.finrank K S)) := rank_mul_le_left _ _ |>.trans (rank_le_card_width _)
    _ = A.rank := by rw [Fintype.card_fin, rank_eq_finrank_span_cols]

/-- The release's compression output gives the proposition assumed in PR #10. -/
theorem halfIdentityCompressed_of_release (hR : ReleaseCompressed) :
    ∃ n h r s R Δ : ℕ, 64 * r * 2 ^ n ≤ 2 ^ s ∧ R * (h + r + n + 9) < 2 ^ Δ ∧
      DualNumber3.HalfIdentityCompressed n h r s R Δ := by
  classical
  obtain ⟨X, _, _, s, h, r, n, R, Δ, A, hX, hA, ha, hc, acc, gap⟩ := hR
  let e : X ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq hX
  let B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ := (A.map (Rat.castHom ℝ)).submatrix e.symm e.symm
  refine ⟨n, h, r, s, R, Δ, acc, gap, B, ?_, ?_, ?_⟩
  · have h1 : B.rank = (A.map (Rat.castHom ℝ)).rank := rank_submatrix _ _ _
    have h2 : ((A.map (Rat.castHom ℝ)).rank : ℝ) ≤ A.rank := by
      exact_mod_cast rank_map_le (Rat.castHom ℝ) A
    rw [h1]
    refine h2.trans (hA.trans_eq ?_)
    rw [hX]; push_cast; ring
  · intro x y
    have := ha (e.symm x) (e.symm y)
    simp only [B, submatrix_apply, map_apply, Rat.coe_castHom]
    exact_mod_cast this
  · intro x y
    obtain ⟨z, hz⟩ := hc (e.symm x) (e.symm y)
    refine ⟨-z, ?_⟩
    simp only [B, submatrix_apply, map_apply, Rat.coe_castHom]
    have key : |(A (e.symm x) (e.symm y) : ℝ) - ((if x = y then 1 else 0) / 2 + ((-z : ℤ) : ℝ))| =
        ((|adjoinEqTop (e.symm x = e.symm y) / 2 - A (e.symm x) (e.symm y) - z| : ℚ) : ℝ) := by
      rw [← abs_neg]
      by_cases hxy : x = y
      · simp [hxy, adjoinEqTop]; ring_nf
      · have : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
        simp [hxy, this, adjoinEqTop]; ring_nf
    rw [key]
    calc _ ≤ ((2 * r / 2 ^ s : ℚ) : ℝ) := Rat.cast_le.2 hz
      _ = 2 * r / 2 ^ s := by push_cast; ring

/-- **The compression hypothesis of PR #10, discharged** for the release's crossing and routing
hypotheses. -/
theorem compression (h₁ : PermCondition_2) (h₂ : SubmoduleSpanCondition_8) :
    ∃ n h r s R Δ : ℕ, 64 * r * 2 ^ n ≤ 2 ^ s ∧ R * (h + r + n + 9) < 2 ^ Δ ∧
      DualNumber3.HalfIdentityCompressed n h r s R Δ :=
  halfIdentityCompressed_of_release (compressionRelease h₁ h₂)

/-- **`dualNumber_3`, unconditionally.** Cheap crossing and cheap Cayley routing are incompatible.
Combinatorics from the release (`compressionRelease`), arithmetic from `DualNumber3`
(`dualNumber3_of_compression`, Mathlib only). -/
theorem dualNumber_3 (h₁ : PermCondition_2) (h₂ : SubmoduleSpanCondition_8) : False :=
  DualNumber3.dualNumber3_of_compression compression h₁ h₂

end Compression
