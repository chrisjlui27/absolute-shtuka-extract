/-
Statement audit for the weak-BSD comparator target (Formal Conjectures `BSD.lean`, as used by
github.com/openai/math @ 25d68c07, `ComparatorChallenges/BSD.lean`).

The challenge's two definitions are copied verbatim into namespace `BSDSquare.Challenge`
(the release defines them in `OAI.NumberTheory.BSD.WeakBSD`, whose import closure is the whole
14,694-module proof).
-/
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import OAI.NumberTheory.BSD.Statement

namespace BSDSquare.Challenge

variable {K : Type*} [Field K] [NumberField K]

/-- Verbatim from the challenge (`HasseWeil.HasMeromorphicContinuation`). -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- Verbatim from the challenge (`WeierstrassCurve.Affine.NumberField.WeakBSD`). -/
def WeakBSD [DecidableEq K] (E : WeierstrassCurve.Affine K) : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

end BSDSquare.Challenge

namespace BSDSquare.Fidelity

open Filter Topology BSDSquare.Challenge

/-! ### 1. The order at `s = 1` does not depend on which continuation is chosen

`∃ L` in the challenge could in principle be exploited by a badly chosen `L`. It cannot:
two meromorphic functions on `ℂ` that agree on the open half-plane `Re s > 3/2` agree on a
punctured neighbourhood of every point, so they have the same `meromorphicOrderAt`. -/

theorem meromorphicOrderAt_eq_of_eqOn_halfPlane {L₁ L₂ : ℂ → ℂ}
    (h₁ : Meromorphic L₁) (h₂ : Meromorphic L₂)
    (h : ∀ s : ℂ, 3 / 2 < s.re → L₁ s = L₂ s) (z : ℂ) :
    meromorphicOrderAt L₁ z = meromorphicOrderAt L₂ z := by
  set D : ℂ → ℂ := L₁ - L₂
  have hD : MeromorphicOn D Set.univ := fun x _ => (h₁ x).sub (h₂ x)
  -- `D` vanishes near `2`.
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by norm_num
  have hD2 : meromorphicOrderAt D 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h2)] with s hs
    simp [D, h s hs]
  have hDz : meromorphicOrderAt D z = ⊤ :=
    hD.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ _) (Set.mem_univ _) hD2
  rw [meromorphicOrderAt_eq_top_iff] at hDz
  apply meromorphicOrderAt_congr
  filter_upwards [hDz] with s hs
  simpa [D, sub_eq_zero] using hs

/-- Hence `WeakBSD E` is equivalent to the same equation for *every* continuation. -/
theorem weakBSD_iff_forall {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) {L₀ : ℂ → ℂ} (h₀ : HasMeromorphicContinuation E L₀) :
    WeakBSD E ↔ ∀ L, HasMeromorphicContinuation E L →
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
  constructor
  · rintro ⟨L', hL', hord⟩ L hL
    rw [← hord]
    exact meromorphicOrderAt_eq_of_eqOn_halfPlane hL.1 hL'.1
      (fun s hs => (hL.2 s hs).trans (hL'.2 s hs).symm) 1
  · intro h
    exact ⟨L₀, h₀, h L₀ h₀⟩

/-! ### 2. `⊤` is excluded

`meromorphicOrderAt` lives in `WithTop ℤ`; the right side is a natural number cast, so the
challenge forbids `L ≡ 0` near `1` (order `⊤`). -/

theorem order_ne_top_of_weakBSD {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {E : WeierstrassCurve.Affine K} {L : ℂ → ℂ}
    (h : meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) :
    meromorphicOrderAt L 1 ≠ ⊤ := by
  rw [h]; exact WithTop.natCast_ne_top _

/-! ### 3. `finrank` junk value

`Module.finrank ℤ M = 0` whenever `M` has infinite rank. Mordell–Weil is not assumed anywhere in
the challenge, so on its own the challenge would be satisfied by a curve with infinitely
generated `E(ℚ)` and `L(1) ≠ 0`. The release proves the stronger cardinal statement
`MainStatement`, which forces the rank to be finite; this closes the gap. -/

theorem finrank_eq_zero_of_infinite_rank {M : Type} [AddCommGroup M]
    (h : Cardinal.aleph0 ≤ Module.rank ℤ M) : Module.finrank ℤ M = 0 :=
  Cardinal.toNat_apply_of_aleph0_le h

/-- The release's internal statement forces `E(ℚ)` to have finite rank. -/
theorem rank_lt_aleph0_of_main (h : OAI.NumberTheory.BSD.MainStatement)
    (E : WeierstrassCurve ℚ) [hE : E.IsElliptic] :
    Module.rank ℤ E.toAffine.Point < Cardinal.aleph0 := by
  obtain ⟨⟨L, hL, -⟩, hrank⟩ := h E hE
  obtain ⟨a, -, hr⟩ := hrank L hL
  change Module.rank ℤ E.toAffine.Point = (a : Cardinal) at hr
  rw [hr]; exact Cardinal.natCast_lt_aleph0

/-! ### 4. From the internal statement to the challenge

The release's internal L-function predicate `EllipticRank.IsLFunction` is "entire, and equal to the
Euler product of Mathlib's local polynomials over `ℤ_p` on `Re s > 3/2`". Mathlib's `E.LSeries` is
the Dirichlet series of the Euler product over the height-one primes of `𝓞 ℚ`. The release
identifies the two (`OAI.NumberTheory.BSD.lSeries_eq`, private, via the modularity atlas
`RankCircuits.LT.modularity`). We take that identification as the hypothesis `bridge` and replay
the release's last step: -/

theorem weakBSD_of_main (h : OAI.NumberTheory.BSD.MainStatement)
    (bridge : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ),
      OAI.NumberTheory.EllipticRank.IsLFunction E L → ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : WeakBSD E := by
  obtain ⟨⟨L, hL, -⟩, hrank⟩ := h E inferInstance
  obtain ⟨a, ha, hr⟩ := hrank L hL
  refine ⟨L, ⟨fun z => (hL.1.analyticAt z).meromorphicAt, bridge E L hL⟩, ?_⟩
  change Module.rank ℤ E.Point = (a : Cardinal) at hr
  have hf := Module.finrank_eq_of_rank_eq hr
  rw [(hL.1.analyticAt 1).meromorphicOrderAt_eq, ha, ENat.map_natCast, hf]
  rfl

end BSDSquare.Fidelity
