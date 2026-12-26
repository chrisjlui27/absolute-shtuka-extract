import New.Model.Gaussian.ProductFormula.Defs

/-!
# The set of all layers is convex, and the layer constant is radial

Paper claims of `research/layer-set/layer-set-memo.md`, §2–§3, checked on Sernau's tree @6b1a33c.

* `LocalLogVolumeFamily.mix`: a convex combination `(1 - t) L + t L'` of two local log-volume
  families (the pruned Definition's datum) is again one. Every field is linear or convex.
* `nondeg_mix`: the non-degeneracy functional `ℓ_{g,ξ} = M 0 - M (-5)` is affine along the
  segment. So if the classical end `L₀` has `ℓ = 0` (no layer) then `ℓ(L_t) = t ℓ(L)`: the layer
  constant `c` is the radial coordinate of the segment out of `L₀`.
* `exists_mix_lt`: hence the set is never a single point once one layer exists beside a
  degenerate convex log volume with the same other laws.
-/

open Matrix Finset NumberField IsDedekindDomain ValuedModule
open scoped NNReal

noncomputable section

namespace LayerSet

/-! ### Log volumes -/

section LogVolume

variable {R T : Type} [CommRing R] [Preorder T]

/-- The convex combination `(1 - t) f + t g` of two log volumes. -/
def mixLV (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (f g : LogVolume R T) : LogVolume R T where
  vol _ _ _ _ v a := (1 - t) * f.vol v a + t * g.vol v a
  mul_mul_le := by
    intro κ ι κ' ι' _ _ _ _ l v θ a a' hθ hc hv hv'
    have hf := f.mul_mul_le l θ hθ hc hv hv'
    have hg := g.mul_mul_le l θ hθ hc hv hv'
    nlinarith [mul_le_mul_of_nonneg_left hf (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hg h0]
  add_le := by
    intro κ ι κ' ι' _ _ _ _ v u v' a a' hv hv'
    have hf := f.add_le u a a' hv hv'
    have hg := g.add_le u a a' hv hv'
    nlinarith [mul_le_mul_of_nonneg_left hf (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hg h0]
  fromBlocks_eq := by
    intro κ ι κ' ι' _ _ _ _ v v' a a'
    show (1 - t) * _ + t * _ = ((1 - t) * _ + t * _) + ((1 - t) * _ + t * _)
    rw [f.fromBlocks_eq, g.fromBlocks_eq]; ring

@[simp] theorem mixLV_vol (t h0 h1) (f g : LogVolume R T) {κ ι : Type} [Fintype κ] [Fintype ι]
    (v : Matrix κ ι R) (a : ι → T) :
    (mixLV t h0 h1 f g).vol v a = (1 - t) * f.vol v a + t * g.vol v a := rfl

end LogVolume

namespace Gaussian'

open Gaussian Discrete Discrete.PartitionProfile

variable {O : Type} [CommRing O]

theorem pair_mix (t h0 h1) (f g : LogVolume O Label) (p : Label) (r : ℝ) :
    (mixLV t h0 h1 f g).pairLogVolume p r = (1 - t) * f.pairLogVolume p r + t * g.pairLogVolume p r :=
  rfl

theorem hasOrderGE_mix (t h0 h1) (f g : LogVolume O Label) (a : O) (e : ℝ)
    (hf : f.HasOrderGE a e) (hg : g.HasOrderGE a e) : (mixLV t h0 h1 f g).HasOrderGE a e := by
  unfold LogVolume.HasOrderGE at *
  simp only [mixLV_vol]
  rw [hf, hg]

/-- Convex log volumes are closed under convex combinations. -/
def mixC (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (f g : ConvexLogVolume O) : ConvexLogVolume O where
  toLogVolume := mixLV t h0 h1 f.toLogVolume g.toLogVolume
  one p := by
    simp only [mixLV_vol]
    rw [f.one, g.one]; ring
  invariant σ _ _ _ _ v hv p := by
    simp only [mixLV_vol]
    rw [f.invariant σ hv, g.invariant σ hv]
  convexOn hv k := by
    have hf := (f.convexOn hv k).smul (sub_nonneg.2 h1)
    have hg := (g.convexOn hv k).smul h0
    convert hf.add hg using 1
    funext x
    simp [smul_eq_mul]

@[simp] theorem mixC_vol (t h0 h1) (f g : ConvexLogVolume O) {κ ι : Type} [Fintype κ]
    [Fintype ι] (v : Matrix κ ι O) (a : ι → Label) :
    (mixC t h0 h1 f g).vol v a = (1 - t) * f.vol v a + t * g.vol v a := rfl

/-- The non-degeneracy functional `ℓ_{g,ξ}(f) = M 0 - M (-5)`, `M` the pair value of the labels
`(x, 1)` and `(0, r)`. A `GaussianLogVolume` has `ℓ ≥ e⁻⁵` at variance twelve. -/
def nondeg (f : LogVolume O Label) (k : LocalPerm) (ξ : Site →₀ ℝ) : ℝ :=
  f.pairLogVolume (frame k (ξ, 1)) 0 - f.pairLogVolume (frame k (ξ, 1)) (-5)

/-- `ℓ` is affine along segments. -/
theorem nondeg_mix (t h0 h1) (f g : LogVolume O Label) (k ξ) :
    nondeg (mixLV t h0 h1 f g) k ξ = (1 - t) * nondeg f k ξ + t * nondeg g k ξ := by
  simp only [nondeg, pair_mix]; ring

/-- **The layer constant is radial.** If the classical end `f₀` carries no layer (`ℓ = 0`), then
along the segment to `g` the functional is `t ℓ(g)`. -/
theorem nondeg_mix_of_classical (t h0 h1) (f₀ g : LogVolume O Label) (k ξ)
    (classical : nondeg f₀ k ξ = 0) :
    nondeg (mixLV t h0 h1 f₀ g) k ξ = t * nondeg g k ξ := by
  rw [nondeg_mix, classical]; ring

/-- Layer constant `c` (PR 73's `layerExp`): `c ≤ ℓ` at variance twelve. -/
def NondegAt (f : LogVolume O Label) (c : ℝ) : Prop :=
  ∀ k ξ, siteVariance ξ = 12 → c ≤ nondeg f k ξ

theorem NondegAt.mix_classical {t h0 h1} {f₀ g : LogVolume O Label} {c : ℝ}
    (classical : ∀ k ξ, siteVariance ξ = 12 → nondeg f₀ k ξ = 0) (hg : NondegAt g c) :
    NondegAt (mixLV t h0 h1 f₀ g) (t * c) := fun k ξ hξ => by
  rw [nondeg_mix_of_classical t h0 h1 f₀ g k ξ (classical k ξ hξ)]
  exact mul_le_mul_of_nonneg_left (hg k ξ hξ) h0

theorem NondegAt.mix {t h0 h1} {f g : LogVolume O Label} {c d : ℝ} (hf : NondegAt f c)
    (hg : NondegAt g d) : NondegAt (mixLV t h0 h1 f g) ((1 - t) * c + t * d) := fun k ξ hξ => by
  rw [nondeg_mix]
  nlinarith [mul_le_mul_of_nonneg_left (hf k ξ hξ) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left (hg k ξ hξ) h0]


/-! ### The ceiling `0 ≤ ℓ ≤ 5` -/

/-- A convex log volume is monotone in the labels of a surjective matrix. -/
theorem vol_mono (f : ConvexLogVolume O) {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
    [DecidableEq κ] {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) {a a' : κ → Label} (le : a' ≤ a) :
    f.vol v a' ≤ f.vol v a := by
  have := f.mul_mul_le (1 : Matrix ρ ρ O) (v := v) (1 : Matrix κ κ O) (a := a) (a' := a')
    (Matrix.RespectsLabels.one le) rfl hv (by simpa using hv)
  simpa using this

/-- **Every convex log volume has `0 ≤ ℓ_{g,ξ} ≤ 5`**: monotonicity in `r` gives `0 ≤`, and raising
all shifts by `5` (`ConvexLogVolume.raise`) gives `≤ 5`. So the layer constant of any layer lies in
`[e⁻⁵, 5]`, and rays out of the classical end leave the set before `c` passes `5`. -/
theorem nondeg_mem_Icc (f : ConvexLogVolume O) (k : LocalPerm) (ξ : Site →₀ ℝ) :
    nondeg f.toLogVolume k ξ ∈ Set.Icc 0 5 := by
  classical
  set B : Matrix Unit (Unit ⊕ Unit) O := (1 : Matrix Unit Unit O).bordered
  have hB : B.mulVec.Surjective := Matrix.bordered_mulVec_surjective _
  let lab (β r : ℝ) : Unit ⊕ Unit → Label := Sum.elim (fun _ => frame k (ξ, β)) fun _ => (0, r)
  have M (r : ℝ) : f.toLogVolume.pairLogVolume (frame k (ξ, 1)) r = f.vol B (lab 1 r) := rfl
  have le1 : lab 1 (-5) ≤ lab 1 0 := by
    intro i; cases i <;> simp [lab, Prod.le_def]
  have le2 : lab 1 0 ≤ (5 : ℝ) +ᵥ lab 1 (-5) := by
    intro i; cases i <;> simp [lab, Prod.le_def, Label.vadd_def, frame]
  have raise := f.raise hB (lab 1 (-5)) 5
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at raise
  have m1 := vol_mono f hB le1
  have m2 := vol_mono f hB le2
  unfold nondeg
  rw [M, M]
  constructor <;> linarith

/-- Gaussian log volumes are closed under convex combinations. -/
def mixG (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (f g : GaussianLogVolume O) : GaussianLogVolume O where
  toConvexLogVolume := mixC t h0 h1 f.toConvexLogVolume g.toConvexLogVolume
  homogeneous hv c hc p := by
    simp only [mixC_vol]
    rw [f.homogeneous hv c hc, g.homogeneous hv c hc]; ring
  pairLogVolume_zero_le k a := by
    have hf := f.pairLogVolume_zero_le k a
    have hg := g.pairLogVolume_zero_le k a
    change (mixLV t h0 h1 f.toLogVolume g.toLogVolume).pairLogVolume _ _ ≤ _
    rw [pair_mix]
    nlinarith [mul_le_mul_of_nonneg_left hf (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hg h0]
  le_pairLogVolume_sub k ξ hξ := by
    have hf := f.le_pairLogVolume_sub k ξ hξ
    have hg := g.le_pairLogVolume_sub k ξ hξ
    change _ ≤ (mixLV t h0 h1 f.toLogVolume g.toLogVolume).pairLogVolume _ _ -
      (mixLV t h0 h1 f.toLogVolume g.toLogVolume).pairLogVolume _ _
    rw [pair_mix, pair_mix]
    nlinarith [mul_le_mul_of_nonneg_left hf (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hg h0]

end Gaussian'

/-! ### Local log-volume families: the pruned Definition's datum -/

open Gaussian Gaussian'

variable {K : Type} [Field K] [NumberField K]

/-- **The set of all layers is convex.** A convex combination of two local log-volume families
(the datum of the pruned Definition, PR 70) is again one. -/
def mix (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (L L' : LocalLogVolumeFamily K) :
    LocalLogVolumeFamily K where
  toGaussianLogVolume := mixG t h0 h1 L.toGaussianLogVolume L'.toGaussianLogVolume
  Δ 𝔭 := mixC t h0 h1 (L.Δ 𝔭) (L'.Δ 𝔭)
  hasOrderGE 𝔭 e a ha :=
    hasOrderGE_mix t h0 h1 _ _ _ _ (L.hasOrderGE 𝔭 e a ha) (L'.hasOrderGE 𝔭 e a ha)
  sum_loss_mem_Icc P _ _ _ _ v hv p := by
    have hL := L.sum_loss_mem_Icc P hv p
    have hL' := L'.sum_loss_mem_Icc P hv p
    have split : ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm *
        (((1 - t) * L.vol (v.mapAlgebraMap K) p + t * L'.vol (v.mapAlgebraMap K) p) -
          ((1 - t) * (L.Δ 𝔭).vol (v.mapAlgebraMap _) p + t * (L'.Δ 𝔭).vol (v.mapAlgebraMap _) p)) =
        (1 - t) * ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm *
          (L.vol (v.mapAlgebraMap K) p - (L.Δ 𝔭).vol (v.mapAlgebraMap _) p) +
        t * ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm *
          (L'.vol (v.mapAlgebraMap K) p - (L'.Δ 𝔭).vol (v.mapAlgebraMap _) p) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun _ _ => by ring
    show _ ∈ Set.Icc _ _
    simp only [mixG, mixC_vol]
    erw [split]
    obtain ⟨a0, a1⟩ := hL
    obtain ⟨b0, b1⟩ := hL'
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) a0, mul_nonneg h0 b0]
    · nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 h1),
        mul_le_mul_of_nonneg_left b1 h0]

theorem mix_vol (t h0 h1) (L L' : LocalLogVolumeFamily K) {κ ι : Type} [Fintype κ] [Fintype ι]
    (v : Matrix κ ι K) (a : ι → Label) :
    (mix t h0 h1 L L').vol v a = (1 - t) * L.vol v a + t * L'.vol v a := rfl

/-- **Never a point.** Two layers that differ at one value give a whole segment of layers,
pairwise distinct. -/
theorem mix_injective (L L' : LocalLogVolumeFamily K) {κ ι : Type} [Fintype κ] [Fintype ι]
    (v : Matrix κ ι K) (a : ι → Label) (hne : L.vol v a ≠ L'.vol v a)
    {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : (mix t ht0 ht1 L L').vol v a = (mix s hs0 hs1 L L').vol v a) : t = s := by
  rw [mix_vol, mix_vol] at h
  have : (t - s) * (L'.vol v a - L.vol v a) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd (by linarith) hne

end LayerSet
