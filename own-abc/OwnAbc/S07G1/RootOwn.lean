import OwnAbc.S07G1.Assemble14

/-!
# Gaussian groundwork G10a: the √N bound of the averaging lemma (ours)

Leaf `RootN` (release `mulBoundInProof_63`): disjoint renamed copies `σ_i x` of a polar vector `x` fixed off `I` have
`radius (σ_0 x ⊞ … ⊞ σ_{N-1} x) ≤ radius x · √N`.

The release proves it through the CAT(0) law of large numbers for projections onto fixed-vector cones, with the
projection identity `projIdentity_10` (closure of a directed union). Ours:

1. **Polar vectors pair nonpositively with vectors fixed off a disjoint block** (`star`). Let `y` be polar and fixed
   off `A`. Exhaust the complement of `A` by finite blocks `E k` and project `y` onto the cones `K k` of vectors fixed
   off `E k`. The projections form a Cauchy sequence (Pythagoras for nested convex sets); call the limit `q`. For any
   renaming `g`, swap `E k` with a fresh copy away from `A` and `g`'s block: the swapped projection is fixed by `g`, is
   as close to `y`, and lies in a later cone, so it converges to `q` as well. Hence `q` is renaming-invariant, polarity
   gives `⟨y, q⟩ ≤ 0`, Pythagoras against `0` gives `q = 0`, and Pythagoras against `u` gives `⟨y, u⟩ ≤ 0`.
2. **The bound** (`rootN_own`): `|a ⊞ b|² ≤ |a|² + |b|² + 2⟨a, b⟩` in any CAT(0) cone (CN inequality at `0`), and each
   new copy pairs `≤ 0` with the sum of the earlier ones by (1).

Only base CAT(0) facts are read (the CN inequality for geodesic points, the nearest-point projection, the two axioms
of the radial action), through the leaf class `CatBase`; all of them lie inside the spectral base.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Filter Topology
open scoped NNReal

noncomputable section
namespace OwnAbc.S07G1.RootOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open OwnAbc.S07G1.PathOwn OwnAbc.S07G1.PPathOwn

/-- Base CAT(0) facts read by this file (all inside the spectral base). -/
class CatBase : Prop where
  cn : type_of% @IsCompleteCAT0.dist_sq_geodesicPoint_le.{0}
  pl : type_of% @IsCompleteCAT0.projLeDist.{0}
  zs : type_of% @RadialMetricAction.zero_smul'.{0}
  dsm : type_of% @RadialMetricAction.dist_smul_eq_mul.{0}

section Cat
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [CatBase]

theorem geo_bounds (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist x (geodesicPoint x y t) ≤ t * dist x y ∧ dist (geodesicPoint x y t) y ≤ (1 - t) * dist x y := by
  have h1 := CatBase.cn x y x ht
  have h2 := CatBase.cn x y y ht
  rw [dist_self] at h1 h2
  rw [dist_comm y x] at h2
  have t0 := ht.1
  have t1 : 0 ≤ 1 - t := by linarith [ht.2]
  refine ⟨?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg t0 dist_nonneg) two_ne_zero).1 ?_
    nlinarith [dist_comm x y]
  · rw [dist_comm]
    refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg t1 dist_nonneg) two_ne_zero).1 ?_
    nlinarith [dist_comm x y]

theorem geo_unique {x y z : X} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h1 : dist x z ≤ t * dist x y)
    (h2 : dist z y ≤ (1 - t) * dist x y) : z = geodesicPoint x y t := by
  have c := CatBase.cn x y z ht
  have t0 := ht.1
  have t1 : 0 ≤ 1 - t := by linarith [ht.2]
  have a1 : dist z x ^ 2 ≤ (t * dist x y) ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg h1 2
  have a2 : dist z y ^ 2 ≤ ((1 - t) * dist x y) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  have : dist z (geodesicPoint x y t) ^ 2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left a1 t1, mul_le_mul_of_nonneg_left a2 t0]
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := z) (y := geodesicPoint x y t)])

theorem smul_zero' (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← CatBase.zs (0 : X), ← mul_smul, mul_zero]

theorem radius_smul (a : ℝ≥0) (x : X) : radius (a • x) = a * radius x := by
  show dist (a • x) 0 = a * dist x 0
  rw [← CatBase.dsm a x 0, smul_zero']

/-- `|a ⊞ b|² ≤ |a|² + |b|² + 2⟨a, b⟩` (CN inequality at `0`). -/
theorem box_sq (a b : X) : radius (a ⊞₂ b) ^ 2 ≤ radius a ^ 2 + radius b ^ 2 + 2 * conePairing a b := by
  have c := CatBase.cn a b (0 : X) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e : radius (a ⊞₂ b) = 2 * dist (0 : X) (geodesicPoint a b (1 / 2)) := by
    show radius ((2 : ℝ≥0) • geodesicPoint a b (1 / 2)) = _
    rw [radius_smul]
    show ((2 : ℝ≥0) : ℝ) * dist (geodesicPoint a b (1 / 2)) 0 = _
    rw [dist_comm]; rfl
  rw [e]
  show _ ≤ dist a 0 ^ 2 + dist b 0 ^ 2 + 2 * ((dist a 0 ^ 2 + dist b 0 ^ 2 - dist a b ^ 2) / 2)
  rw [dist_comm a 0, dist_comm b 0]
  generalize geodesicPoint a b (1 / 2) = γ at c ⊢
  nlinarith

end Cat

/-! ## Renamings act by isometries fixing `0` and commuting with the cone operations -/

section Act
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [CatBase]
  [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X] [SMulCommClass mixedRenamingGroup ℝ≥0 X]

theorem g_geo (g : mixedRenamingGroup) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g • geodesicPoint x y t = geodesicPoint (g • x) (g • y) t := by
  obtain ⟨b1, b2⟩ := geo_bounds x y ht
  refine geo_unique ht ?_ ?_
  · rw [dist_smul, dist_smul]; exact b1
  · rw [dist_smul, dist_smul]; exact b2

theorem g_zero (g : mixedRenamingGroup) : g • (0 : X) = 0 := by
  calc g • (0 : X) = g • ((0 : ℝ≥0) • (0 : X)) := congrArg (g • ·) (CatBase.zs (0 : X)).symm
    _ = (0 : ℝ≥0) • (g • (0 : X)) := smul_comm _ _ _
    _ = 0 := CatBase.zs _

theorem g_box (g : mixedRenamingGroup) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  show g • ((2 : ℝ≥0) • geodesicPoint x y (1 / 2)) = (2 : ℝ≥0) • geodesicPoint (g • x) (g • y) (1 / 2)
  rw [smul_comm, g_geo g x y ⟨by norm_num, by norm_num⟩]

theorem g_radius (g : mixedRenamingGroup) (x : X) : radius (g • x) = radius x := by
  show dist (g • x) 0 = dist x 0
  calc dist (g • x) 0 = dist (g • x) (g • (0 : X)) := by rw [g_zero]
    _ = dist x 0 := dist_smul g x 0

theorem g_pair (g : mixedRenamingGroup) (x y : X) : conePairing (g • x) (g • y) = conePairing x y := by
  show (radius (g • x) ^ 2 + radius (g • y) ^ 2 - dist (g • x) (g • y) ^ 2) / 2 =
    (radius x ^ 2 + radius y ^ 2 - dist x y ^ 2) / 2
  rw [g_radius, g_radius, dist_smul]

/-- The cone of vectors fixed off `J`. -/
def K (X : Type) [MulAction mixedRenamingGroup X] (J : Finset MixedAlphabetIndex) : Set X :=
  {y | RenamingDisjointCondition J y}

theorem K_mono {J J' : Finset MixedAlphabetIndex} (h : J ⊆ J') : K X J ⊆ K X J' :=
  fun _ hy g I' hg hd => hy g I' hg (hd.mono_left h)

theorem K_zero (J : Finset MixedAlphabetIndex) : (0 : X) ∈ K X J := fun g _ _ _ => g_zero g

theorem K_box {J : Finset MixedAlphabetIndex} {x y : X} (hx : x ∈ K X J) (hy : y ∈ K X J) : x ⊞₂ y ∈ K X J :=
  fun g I' hg hd => by rw [g_box, hx g I' hg hd, hy g I' hg hd]

theorem K_cc (J : Finset MixedAlphabetIndex) : IsClosedConvexNonempty (K X J) := by
  refine ⟨?_, fun x hx y hy t ht g I' hg hd => ?_, 0, K_zero J⟩
  · have e : K X J = ⋂ g : mixedRenamingGroup, ⋂ I' : Finset MixedAlphabetIndex, ⋂ (_ : Renaming g.1 I'),
        ⋂ (_ : Disjoint J I'), {y : X | g • y = y} := by
      ext y; simp only [K, RenamingDisjointCondition, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (isometry_smul X g).continuous continuous_id
  · rw [g_geo g x y ht, hx g I' hg hd, hy g I' hg hd]

/-- Conjugating a renaming by a coordinate permutation. -/
theorem conj_ren {P h : mixedRenamingGroup} {φ ψ : MixedAlphabetIndex → MixedAlphabetIndex}
    (hP : ∀ ω n, ((P.1 ω n : Fin _) : ℕ) = ω (φ n)) (hP' : ∀ ω n, ((P.1.symm ω n : Fin _) : ℕ) = ω (ψ n))
    (hφψ : ∀ n, φ (ψ n) = n) (hψφ : ∀ n, ψ (φ n) = n) {S : Finset MixedAlphabetIndex} (hh : Renaming h.1 S) :
    Renaming (P⁻¹ * h * P).1 (S.image φ) := by
  obtain ⟨h1, h2⟩ := hh
  refine ⟨fun ω => out_iff.2 fun n hn => ?_, fun ω ω' hw => coord_iff.2 fun n hn => ?_⟩
  · show ((P.1.symm (h.1 (P.1 ω)) n : Fin _) : ℕ) = ω n
    rw [hP']
    have hs : ψ n ∉ S := fun hs => hn (Finset.mem_image.2 ⟨ψ n, hs, hφψ n⟩)
    rw [out_iff.1 (h1 (P.1 ω)) (ψ n) hs, hP, hφψ]
  · show ((P.1.symm (h.1 (P.1 ω)) n : Fin _) : ℕ) = P.1.symm (h.1 (P.1 ω')) n
    rw [hP', hP']
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    rw [hψφ]
    refine coord_iff.1 (h2 _ _ (coord_iff.2 fun k hk => ?_)) _ hm
    rw [hP, hP]; exact coord_iff.1 hw _ (Finset.mem_image_of_mem _ hk)

end Act

/-! ## Projections onto an increasing sequence of fixed-vector cones -/

section Lim
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [CatBase]

/-- Projections onto an increasing sequence of closed convex sets converge, and the limit satisfies Pythagoras
against every point of every set. -/
theorem proj_lim (Kk : ℕ → Set X) (hK : ∀ k, IsClosedConvexNonempty (Kk k)) (hm : Monotone Kk) (y : X) :
    ∃ q, Tendsto (fun k => proj (Kk k) y) atTop (𝓝 q) ∧
      ∀ k, ∀ u ∈ Kk k, dist y q ^ 2 + dist q u ^ 2 ≤ dist y u ^ 2 := by
  let p : ℕ → X := fun k => proj (Kk k) y
  have pyth : ∀ k, ∀ u ∈ Kk k, dist y (p k) ^ 2 + dist (p k) u ^ 2 ≤ dist y u ^ 2 :=
    fun k u hu => (CatBase.pl (hK k) y).2 u hu
  have mem : ∀ k, p k ∈ Kk k := fun k => (CatBase.pl (hK k) y).1
  let a : ℕ → ℝ := fun k => dist y (p k) ^ 2
  have step : ∀ k l, k ≤ l → a l + dist (p l) (p k) ^ 2 ≤ a k := fun k l hkl => pyth l (p k) (hm hkl (mem k))
  have bdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  have cs : CauchySeq p := Metric.cauchySeq_iff'.2 fun ε hε => by
    have lt : ⨅ k, a k < (⨅ k, a k) + ε ^ 2 := by linarith [sq_pos_of_pos hε]
    obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt lt
    refine ⟨N, fun n hn => ?_⟩
    have h1 := step N n hn
    have h2 : ⨅ k, a k ≤ a n := ciInf_le bdd n
    have : dist (p n) (p N) ^ 2 < ε ^ 2 := by linarith
    exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 this
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨q, hq, fun k u hu => ?_⟩
  have ev : ∀ᶠ l in atTop, dist y (p l) ^ 2 + dist (p l) u ^ 2 ≤ dist y u ^ 2 :=
    eventually_atTop.2 ⟨k, fun l hl => pyth l u (hm hl hu)⟩
  have tl : Tendsto (fun l => dist y (p l) ^ 2 + dist (p l) u ^ 2) atTop (𝓝 (dist y q ^ 2 + dist q u ^ 2)) :=
    ((tendsto_const_nhds.dist hq).pow 2).add ((hq.dist tendsto_const_nhds).pow 2)
  exact le_of_tendsto tl ev

end Lim

/-! ## Exhausting the complement of a block -/

/-- The indices below `k` in both coordinates, off `A`. -/
def E (A : Finset MixedAlphabetIndex) (k : ℕ) : Finset MixedAlphabetIndex :=
  (show Finset MixedAlphabetIndex from Finset.range k ×ˢ Finset.range k).filter fun n => n ∉ A

theorem E_mono (A : Finset MixedAlphabetIndex) : Monotone (E A) := fun k l hkl n hn => by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
  obtain ⟨a, b⟩ := Finset.mem_product.1 h1
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 a) hkl),
    Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 b) hkl)⟩, h2⟩

theorem E_disj (A : Finset MixedAlphabetIndex) (k : ℕ) : Disjoint A (E A k) :=
  Finset.disjoint_right.2 fun _ hn => (Finset.mem_filter.1 hn).2

theorem E_sub {A S : Finset MixedAlphabetIndex} (hd : Disjoint A S) : ∃ k, S ⊆ E A k := by
  refine ⟨S.sup (fun n => c1 n + c2 n) + 1, fun n hn => Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩,
    fun hA => Finset.disjoint_left.1 hd hA hn⟩⟩
  · have := Finset.le_sup (f := fun n => c1 n + c2 n) hn
    exact Finset.mem_range.2 (show c1 n < _ from Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) this))
  · have := Finset.le_sup (f := fun n => c1 n + c2 n) hn
    exact Finset.mem_range.2 (show c2 n < _ from Nat.lt_succ_of_le (le_trans (Nat.le_add_left _ _) this))

/-! ## The limit projection is renaming-invariant, so polar vectors pair `≤ 0` off their block -/

section Star
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [CatBase]
  [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X] [SMulCommClass mixedRenamingGroup ℝ≥0 X]

theorem swp_mem' {I : Finset MixedAlphabetIndex} {L : ℕ} (hL : Disjoint I (I.image (sh L))) (n : MixedAlphabetIndex) :
    swp I L n ∈ I ↔ n ∈ I.image (sh L) := by
  rw [← swp_mem hL, swp_swp hL]

/-- A vector fixed off `E` moves, under the swap of `E` with its shift, to a vector fixed off the shift. -/
theorem swap_K {E : Finset MixedAlphabetIndex} {L : ℕ} (hL : Disjoint E (E.image (sh L))) {v : X} (hv : v ∈ K X E) :
    (⟨gs hL, ⟨_, gs_ren hL⟩⟩ : mixedRenamingGroup) • v ∈ K X (E.image (sh L)) := by
  intro h I'' hh hd
  let σ : mixedRenamingGroup := ⟨gs hL, ⟨_, gs_ren hL⟩⟩
  have cj := conj_ren (P := σ) (h := h) (φ := swp E L) (ψ := swp E L) (gs_val hL) (gs_symm_val hL) (swp_swp hL)
    (swp_swp hL) hh
  have dj : Disjoint E (I''.image (swp E L)) := Finset.disjoint_right.2 fun m hm hE => by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    exact Finset.disjoint_left.1 hd ((swp_mem' hL n).1 hE) hn
  have fix := hv _ _ cj dj
  calc h • σ • v = σ • ((σ⁻¹ * h * σ) • v) := by
        rw [← mul_smul, ← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = σ • v := by rw [fix]

theorem q_inv {A : Finset MixedAlphabetIndex} {y : X} (hy : RenamingDisjointCondition A y) {q : X}
    (hq : Tendsto (fun k => proj (K X (E A k)) y) atTop (𝓝 q))
    (hpy : ∀ k, ∀ u ∈ K X (E A k), dist y q ^ 2 + dist q u ^ 2 ≤ dist y u ^ 2) : IsRenamingInvariant q := by
  intro g
  obtain ⟨I', hg⟩ := g.2
  have key : ∀ k, ∃ u : X, g • u = u ∧ dist y u = dist y (proj (K X (E A k)) y) ∧ ∃ m, u ∈ K X (E A m) := by
    intro k
    let Ek := E A k
    let M := (A ∪ I' ∪ Ek).sup c2 + 1
    have big : ∀ n ∈ A ∪ I' ∪ Ek, c2 n < M := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := c2) hn)
    have hL : Disjoint Ek (Ek.image (sh M)) :=
      shift_disj Ek (fun n hn => big n (Finset.mem_union_right _ hn)) le_rfl
    have far : ∀ n ∈ Ek.image (sh M), M ≤ c2 n := fun n hn => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
      have e : c2 (sh M m) = c2 m + M := rfl
      omega
    have offA : Disjoint A (Ek.image (sh M)) := Finset.disjoint_left.2 fun n hA hn => by
      have := big n (Finset.mem_union_left _ (Finset.mem_union_left _ hA)); have := far n hn; omega
    have offI : Disjoint (Ek.image (sh M)) I' := Finset.disjoint_left.2 fun n hn hI => by
      have := big n (Finset.mem_union_left _ (Finset.mem_union_right _ hI)); have := far n hn; omega
    let σ : mixedRenamingGroup := ⟨gs hL, ⟨_, gs_ren hL⟩⟩
    have pk : proj (K X Ek) y ∈ K X Ek := (CatBase.pl (K_cc Ek) y).1
    have sy : σ • y = y := hy σ _ (gs_ren hL) (Finset.disjoint_union_right.2 ⟨E_disj A k, offA⟩)
    have mem := swap_K hL pk
    obtain ⟨m, hm⟩ := E_sub offA
    refine ⟨σ • proj (K X Ek) y, mem g I' hg offI, ?_, m, K_mono hm mem⟩
    calc dist y (σ • proj (K X Ek) y) = dist (σ • y) (σ • proj (K X Ek) y) := by rw [sy]
      _ = dist y (proj (K X (E A k)) y) := dist_smul σ y _
  choose u hu1 hu2 hu3 using key
  have tq : Tendsto (fun k => dist y (proj (K X (E A k)) y)) atTop (𝓝 (dist y q)) := tendsto_const_nhds.dist hq
  have bound : ∀ k, dist (u k) q ≤ Real.sqrt (dist y (proj (K X (E A k)) y) ^ 2 - dist y q ^ 2) := fun k => by
    obtain ⟨m, hm⟩ := hu3 k
    have := hpy m (u k) hm
    rw [hu2 k] at this
    rw [dist_comm]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have t0 : Tendsto (fun k => Real.sqrt (dist y (proj (K X (E A k)) y) ^ 2 - dist y q ^ 2)) atTop (𝓝 0) := by
    have := ((tq.pow 2).sub_const (dist y q ^ 2)).sqrt
    rwa [sub_self, Real.sqrt_zero] at this
  have tu : Tendsto u atTop (𝓝 q) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) bound t0)
  have tg : Tendsto (fun k => g • u k) atTop (𝓝 (g • q)) := ((isometry_smul X g).continuous.tendsto q).comp tu
  have e : (fun k => g • u k) = u := funext hu1
  rw [e] at tg
  exact tendsto_nhds_unique tg tu

/-- **A polar vector fixed off `A` pairs `≤ 0` with every vector fixed off a block disjoint from `A`** (ours). -/
theorem star_le {A L : Finset MixedAlphabetIndex} (hAL : Disjoint A L) {y u : X} (hy : RenamingDisjointCondition A y)
    (hpol : IsPolarToInvariants y) (hu : RenamingDisjointCondition L u) : conePairing y u ≤ 0 := by
  obtain ⟨q, hq, hpy⟩ := proj_lim (fun k => K X (E A k)) (fun k => K_cc _) (fun k l h => K_mono (E_mono A h)) y
  have inv := q_inv hy hq hpy
  have pol : conePairing y q ≤ 0 := hpol q inv
  have h0 := hpy 0 0 (K_zero _)
  have hq0 : q = 0 := by
    have pol' : (dist y 0 ^ 2 + dist q 0 ^ 2 - dist y q ^ 2) / 2 ≤ 0 := pol
    have : dist q 0 ^ 2 ≤ 0 := by nlinarith [dist_comm q (0 : X)]
    exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := q) (y := 0)])
  obtain ⟨m, hm⟩ := E_sub hAL
  have h1 := hpy m u (K_mono hm hu)
  rw [hq0] at h1
  show (dist y 0 ^ 2 + dist u 0 ^ 2 - dist y u ^ 2) / 2 ≤ 0
  rw [dist_comm u 0]
  linarith

end Star

/-! ## The √N bound -/

theorem pair_comm {X : Type} [MetricSpace X] [RadialMetricAction X] (a b : X) : conePairing a b = conePairing b a := by
  show (radius a ^ 2 + radius b ^ 2 - dist a b ^ 2) / 2 = (radius b ^ 2 + radius a ^ 2 - dist b a ^ 2) / 2
  rw [dist_comm]; ring

/-- Leaf: renamings act on the Gaussian model by isometries (release instance). -/
def IsoAct : Prop := ∀ {p : ℕ} [Fact p.Prime] (W : ResidueGaussianGeometry p), IsIsometricSMul mixedRenamingGroup W.M.F
/-- Leaf: renamings commute with cone scaling on the Gaussian model (release instance). -/
def CommAct : Prop := ∀ {p : ℕ} [Fact p.Prime] (W : ResidueGaussianGeometry p), SMulCommClass mixedRenamingGroup ℝ≥0 W.M.F

/-- **Disjoint renamed copies of a polar vector add like orthogonal vectors** (ours; release `mulBoundInProof_63`). -/
theorem rootN_of (CB : CatBase) (IA : IsoAct) (CA : CommAct) : OwnAbc.S07G1.AvgOwn.RootN := by
  intro p _ W I σ J hdep x hN hx N hpos
  haveI := IA W
  haveI := CA W
  obtain ⟨-, hperm, -, hdisj⟩ := hdep
  let z : ℕ → W.M.F := fun i => σ i • x
  have zpol : ∀ i, IsPolarToInvariants (z i) := fun i q hq => by
    show conePairing (σ i • x) q ≤ 0
    rw [← hq (σ i), g_pair]
    exact hN q hq
  have zren : ∀ i, z i ∈ K W.M.F (J i) := fun i h I'' hh hd => by
    obtain ⟨τ, e, -, im, -⟩ := hperm i
    let φ : MixedAlphabetIndex → MixedAlphabetIndex := fun n =>
      show ℕ × ℕ from (c1 n, (τ (c1 n)).symm (c2 n))
    let ψ : MixedAlphabetIndex → MixedAlphabetIndex := equivPerm_4 τ
    have hP : ∀ ω n, (((σ i).1 ω n : Fin _) : ℕ) = ω (φ n) := fun ω n => by rw [e]; rfl
    have hP' : ∀ ω n, (((σ i).1.symm ω n : Fin _) : ℕ) = ω (ψ n) := fun ω n => by rw [e]; rfl
    have hφψ : ∀ n, φ (ψ n) = n := fun n =>
      (Prod.ext rfl ((τ (c1 n)).symm_apply_apply (c2 n)) : @Eq (ℕ × ℕ) (φ (ψ n)) n)
    have hψφ : ∀ n, ψ (φ n) = n := fun n =>
      (Prod.ext rfl ((τ (c1 n)).apply_symm_apply (c2 n)) : @Eq (ℕ × ℕ) (ψ (φ n)) n)
    have cj := conj_ren (P := σ i) (h := h) hP hP' hφψ hψφ hh
    have dj : Disjoint I (I''.image φ) := Finset.disjoint_right.2 fun m hm hI => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
      have : n ∈ J i := by rw [← im, ← hψφ n]; exact Finset.mem_image_of_mem _ hI
      exact Finset.disjoint_left.1 hd this hn
    have fix := hx _ _ cj dj
    show h • σ i • x = σ i • x
    calc h • σ i • x = σ i • (((σ i)⁻¹ * h * σ i) • x) := by
          rw [← mul_smul, ← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      _ = σ i • x := by rw [fix]
  let Lb : ℕ → Finset MixedAlphabetIndex := fun n => (Finset.range n).biUnion J
  have S_mem : ∀ n, ResidueGeometry.succBoxMem z n ∈ K W.M.F (Lb n) := by
    intro n
    induction n with
    | zero => exact K_zero _
    | succ n ih =>
      show ResidueGeometry.succBoxMem z n ⊞₂ z n ∈ K W.M.F (Lb (n + 1))
      exact K_box (K_mono (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_subset_range.2 n.le_succ)) ih)
        (K_mono (Finset.subset_biUnion_of_mem J (Finset.self_mem_range_succ n)) (zren n))
  have sq : ∀ n : ℕ, radius (ResidueGeometry.succBoxMem z n) ^ 2 ≤ n * radius x ^ 2 := by
    intro n
    induction n with
    | zero =>
      show radius (0 : W.M.F) ^ 2 ≤ ((0 : ℕ) : ℝ) * radius x ^ 2
      rw [show radius (0 : W.M.F) = 0 from dist_self _]; simp
    | succ n ih =>
      show radius (ResidueGeometry.succBoxMem z n ⊞₂ z n) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * radius x ^ 2
      have b := box_sq (ResidueGeometry.succBoxMem z n) (z n)
      have dj : Disjoint (J n) (Lb n) := (Finset.disjoint_biUnion_right _ _ _).2 fun j hj =>
        hdisj (Finset.mem_range.1 hj).ne'
      have st := star_le dj (zren n) (zpol n) (S_mem n)
      rw [pair_comm] at b
      have rz : radius (z n) = radius x := g_radius (σ n) x
      rw [rz] at b
      push_cast
      linarith
  have h := sq N
  have r0 : 0 ≤ radius x := dist_nonneg
  refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg r0 (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  exact h.trans_eq (mul_comm _ _)

/-! ## Leaves discharged by the base (CAT(0) facts, cost 0 outside the spectral base) and release instances -/
section Imp
theorem catBase_imp : CatBase :=
  ⟨@IsCompleteCAT0.dist_sq_geodesicPoint_le, @IsCompleteCAT0.projLeDist, @RadialMetricAction.zero_smul',
    @RadialMetricAction.dist_smul_eq_mul⟩
theorem isoAct_imp : IsoAct := fun _ => inferInstance
theorem commAct_imp : CommAct := fun _ => inferInstance
theorem rootN_own : OwnAbc.S07G1.AvgOwn.RootN := rootN_of catBase_imp isoAct_imp commAct_imp
end Imp

end OwnAbc.S07G1.RootOwn

section Audit
open OwnAbc.S07G1.RootOwn
#g1_direct box_sq g_radius K_box g_pair K_zero g_box K_mono pair_comm swap_K E_sub geo_bounds smul_zero' radius_smul g_geo g_zero
#g1_proof rootN_of star_le
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; rootN_own OwnAbc.S07G1.AvgOwn.rootN_imp catBase_imp isoAct_imp commAct_imp
end Audit
