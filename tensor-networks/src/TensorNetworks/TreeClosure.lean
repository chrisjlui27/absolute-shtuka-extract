import TensorNetworks.Imports

/-!
# Limits, rescalings and star-interpolations of tree-like wire metrics stay tree-like

The wire metric of a spectral point on `k` placed legs is `d i j = log_N` (price of an `N × N` unit
matrix between legs `i` and `j`). A point is *tree-like* when `d` satisfies the four-point condition.
Gromov `δ`-hyperbolicity is the four-point condition up to `2δ`.

Facts used in the memo (`research/tensor-network-holography/`):

* `isClosed_fourPoint`: the set of `(d, δ)` satisfying the `δ`-four-point condition is closed. Since
  the spectrum carries the topology of pointwise convergence and wire prices are evaluations, the
  tree-like points form a closed set: **no pointwise limit of tree-like points is curved**
  (`fourPoint_of_tendsto`), whatever "continuum limit" produces the sequence.
* `fourPoint_smul`: rescaling a `δ`-hyperbolic metric by `c` gives `cδ`. A hyperbolic (AdS-type) bulk
  with fixed `δ`, viewed at scale `M → ∞` (`c = 1/M`), becomes tree-like in the limit.
* `fourPoint_add_star`: adding a star metric (`s i + s j`) preserves the condition. This is the wire
  metric of a Vrana–Zuiddam interpolation `f^(1-t) · R_i^t` towards a singleton flattening rank, so
  their paths starting at tree-like points stay tree-like.
* `square_not_fourPoint`: the Euclidean unit square violates it (`2√2 > 2`), so the planar crossing
  point is not reachable by any of these operations from tree-like points.
-/

namespace TensorNetworks

variable {ι : Type*}

/-- The `δ`-four-point condition (`δ = 0`: tree metric; `δ > 0`: Gromov hyperbolic). -/
def FourPoint (d : ι → ι → ℝ) (δ : ℝ) : Prop :=
  ∀ i j k l, d i j + d k l ≤ max (d i k + d j l) (d i l + d j k) + 2 * δ

theorem isClosed_fourPoint :
    IsClosed {p : (ι → ι → ℝ) × ℝ | FourPoint p.1 p.2} := by
  have : {p : (ι → ι → ℝ) × ℝ | FourPoint p.1 p.2} =
      ⋂ i, ⋂ j, ⋂ k, ⋂ l, {p : (ι → ι → ℝ) × ℝ |
        p.1 i j + p.1 k l ≤ max (p.1 i k + p.1 j l) (p.1 i l + p.1 j k) + 2 * p.2} := by
    ext p; simp [FourPoint]
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_iInter fun l => isClosed_le ?_ ?_
  · fun_prop
  · fun_prop

/-- Pointwise limits of `δₙ`-hyperbolic metrics with `δₙ → δ` are `δ`-hyperbolic; with `δ = 0`,
limits of tree metrics (or of ever less hyperbolic ones) are tree metrics. -/
theorem fourPoint_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {d : α → ι → ι → ℝ} {δ : α → ℝ} {d₀ : ι → ι → ℝ} {δ₀ : ℝ}
    (hd : Filter.Tendsto d l (nhds d₀)) (hδ : Filter.Tendsto δ l (nhds δ₀))
    (h : ∀ᶠ a in l, FourPoint (d a) (δ a)) : FourPoint d₀ δ₀ :=
  isClosed_fourPoint.mem_of_tendsto (hd.prodMk_nhds hδ) (h.mono fun _ ha => ha)

theorem fourPoint_smul {d : ι → ι → ℝ} {δ c : ℝ} (hc : 0 ≤ c) (h : FourPoint d δ) :
    FourPoint (fun i j => c * d i j) (c * δ) := by
  intro i j k l
  have := mul_le_mul_of_nonneg_left (h i j k l) hc
  calc c * d i j + c * d k l = c * (d i j + d k l) := by ring
    _ ≤ c * (max (d i k + d j l) (d i l + d j k) + 2 * δ) := this
    _ = max (c * d i k + c * d j l) (c * d i l + c * d j k) + 2 * (c * δ) := by
        rw [mul_add, mul_max_of_nonneg _ _ hc]; ring_nf

theorem fourPoint_add_star {d : ι → ι → ℝ} {δ : ℝ} (s : ι → ℝ) (h : FourPoint d δ) :
    FourPoint (fun i j => d i j + s i + s j) δ := by
  intro i j k l
  have := h i j k l
  have e : max (d i k + s i + s k + (d j l + s j + s l)) (d i l + s i + s l + (d j k + s j + s k)) =
      max (d i k + d j l) (d i l + d j k) + (s i + s j + s k + s l) := by
    rw [← max_add_add_right]; ring_nf
  rw [e]; linarith

/-- A convex combination of two tree metrics need not be a tree metric: this is why averaging
tree-like points is the only way to reach the square, and why it must fail (see `CrossingMean`). -/
theorem square_not_fourPoint :
    ¬ FourPoint (fun i j : Fin 4 =>
        ![![0, 1, Real.sqrt 2, 1], ![1, 0, 1, Real.sqrt 2],
          ![Real.sqrt 2, 1, 0, 1], ![1, Real.sqrt 2, 1, 0]] i j) 0 := by
  intro h
  have := h 0 2 1 3
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  norm_num at this
  nlinarith [this, hs, Real.sqrt_nonneg 2]

end TensorNetworks
