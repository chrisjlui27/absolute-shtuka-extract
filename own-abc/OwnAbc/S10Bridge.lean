import P.Framework.TensorValuations.LiouvilleFlats.DistBound2
import OwnAbc.S10Rigid

/-!
# Step 10: the release's geodesic valuation spaces are `GeoSpace`s

Status: **bridge**. This file is the only place where the release's metric theorems enter step 10's rigidity
lemma. They are CN (`distBound_5`), the quadrilateral inequality (`distBound_4`), Busemann convexity (`addBound_94`,
`mulIdentity_52`) and the metric basics. Everything downstream (`S10Geo`, `S10Rigid`) is ours, and the release's
`distBound_156` is re-derived here from `OwnAbc.Step10.rigidity`. So step 10's rigidity lemma is now ours **modulo
CN for valuation metrics** (and the other axioms of `GeoSpace`), as `step10-rigidity-math.md` §6 says.
-/

namespace OwnAbc.Step10

open ArithmeticProofFramework

/-- A release geodesic valuation space as a `GeoSpace`. -/
noncomputable def GeoSpace.ofIcc {P : Type} (G : IccMaxData P) : GeoSpace P where
  d := G.d
  m := G.aMemIntermediateField
  d_nonneg := G.valueNonneg_14
  d_self := G.valueEqZero_35
  d_comm := G.orCommEq
  d_tri := G.addBound_12
  m_left := fun p q r hr => (G.hIccEqMul p q r hr).1
  m_right := fun p q r hr => (G.hIccEqMul p q r hr).2
  cn_m := fun x v r hr z => G.distBound_5 hr (G.hIccEqMul x v r hr).1 (G.hIccEqMul x v r hr).2 z
  quad := G.distBound_4
  busemann := fun p q p' q' _ hr => G.addBound_94 p q p' q' hr
  geo := fun p q _ hr _ hs => G.mulIdentity_52 p q hr hs

/-- The release's `distBound_156`, from our `rigidity`. -/
theorem distBound_156_ours {Λ : Type} [Fintype Λ] (pos : Λ → EuclideanPlane) (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    (c : Bool → Bool → Λ) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
    (hΛ : ∀ p i, |pos p i| ≤ R) :
    ∃ γ > 0, ∀ {P : Type} (G : IccMaxData P) (ι : Λ → P),
      (∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)) →
      4 * √2 * R - γ ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)) →
      ∃ Φ : EuclideanPlane → P, (∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ R) → (∀ i, |a' i| ≤ R) →
          G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) ∧
        ∀ a : EuclideanPlane, (∀ i, |a i| ≤ R) → ∀ p : Λ, |G.d (Φ a) (ι p) - dist a (pos p)| ≤ κ := by
  obtain ⟨γ, hγ, h⟩ := rigidity pos R κ hR hκ c hc hΛ
  exact ⟨γ, hγ, fun G ι hs hd => h (GeoSpace.ofIcc G) ι hs hd⟩

end OwnAbc.Step10
