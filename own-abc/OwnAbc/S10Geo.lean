import Mathlib

/-!
# Step 10: geodesic spaces with the three metric inequalities, and the flat square

Status: **ours** (Mathlib only). `step10-rigidity-math.md`, §1–§3.

`GeoSpace P` packages what the rigidity lemma uses about a valuation metric: a (pseudo)metric with an interpolation
`m p q r`, CN (T1), the quadrilateral inequality (T2) and Busemann convexity (T3). The release's `IccMaxData` satisfies
it (`S10Bridge`). Here we prove that a square of side `L` with diagonals `√2 L` spans an isometric copy of the
Euclidean square under bilinear interpolation (`Sq.dist_S_eq`).
-/

namespace OwnAbc.Step10

open Set

/-- A geodesic space satisfying CN, the quadrilateral inequality and Busemann convexity. -/
structure GeoSpace (P : Type) where
  d : P → P → ℝ
  m : P → P → ℝ → P
  d_nonneg : ∀ x y, 0 ≤ d x y
  d_self : ∀ x, d x x = 0
  d_comm : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z
  m_left : ∀ p q, ∀ r ∈ Icc (0 : ℝ) 1, d p (m p q r) = r * d p q
  m_right : ∀ p q, ∀ r ∈ Icc (0 : ℝ) 1, d (m p q r) q = (1 - r) * d p q
  cn_m : ∀ x v, ∀ r ∈ Icc (0 : ℝ) 1, ∀ z,
    d (m x v r) z ^ 2 ≤ (1 - r) * d x z ^ 2 + r * d v z ^ 2 - r * (1 - r) * d x v ^ 2
  quad : ∀ a b c e, d a c ^ 2 + d b e ^ 2 ≤ d a b ^ 2 + d b c ^ 2 + d c e ^ 2 + d e a ^ 2
  busemann : ∀ p q p' q', ∀ r ∈ Icc (0 : ℝ) 1, d (m p q r) (m p' q' r) ≤ (1 - r) * d p p' + r * d q q'
  geo : ∀ p q, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, d (m p q r) (m p q s) = |r - s| * d p q

namespace GeoSpace

variable {P : Type} (G : GeoSpace P)

/-- CN for any point `c` at the right distances from `x` and `v`: such a `c` is at distance `0` from `m x v r`
(CN at `m` with `z = c`), so it inherits CN. -/
theorem cn {x v c : P} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (h₁ : G.d x c = r * G.d x v)
    (h₂ : G.d c v = (1 - r) * G.d x v) (z : P) :
    G.d c z ^ 2 ≤ (1 - r) * G.d x z ^ 2 + r * G.d v z ^ 2 - r * (1 - r) * G.d x v ^ 2 := by
  have hc := G.cn_m x v r hr c
  rw [h₁, G.d_comm v c, h₂] at hc
  have h0 : G.d (G.m x v r) c = 0 := by
    have : G.d (G.m x v r) c ^ 2 ≤ 0 := by nlinarith [hr.1, hr.2]
    nlinarith [G.d_nonneg (G.m x v r) c]
  have hz := G.cn_m x v r hr z
  have e : G.d c z = G.d (G.m x v r) z := by
    refine le_antisymm ?_ ?_
    · have := G.d_tri c (G.m x v r) z
      rw [G.d_comm c (G.m x v r), h0] at this; linarith
    · have := G.d_tri (G.m x v r) c z
      rw [h0] at this; linarith
  rw [e]; exact hz

/-- CN in Stewart form, for three points in order on a geodesic with gaps `p`, `q`. -/
theorem stewart {x c v : P} {p q : ℝ} (h₁ : G.d x c = p) (h₂ : G.d c v = q) (h : G.d x v = p + q) (z : P) :
    (p + q) * G.d c z ^ 2 ≤ q * G.d x z ^ 2 + p * G.d v z ^ 2 - p * q * (p + q) := by
  have hp : 0 ≤ p := h₁ ▸ G.d_nonneg _ _
  have hq : 0 ≤ q := h₂ ▸ G.d_nonneg _ _
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
  have key := G.cn (x := x) (v := v) (c := c) hr (by rw [h₁, h]; field_simp) (by rw [h₂, h]; field_simp; ring) z
  have := mul_le_mul_of_nonneg_left key h0.le
  refine this.trans_eq ?_
  rw [h]
  field_simp
  ring

/-- Bilinear interpolation of four points. -/
def S (A B C D : P) (x y : ℝ) : P := G.m (G.m A B x) (G.m D C x) y

theorem rung_le {A B C D : P} {L : ℝ} (hBC : G.d B C ≤ L) (hDA : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.m A B x) (G.m D C x) ≤ L := by
  have h := G.busemann A B D C x hx
  rw [G.d_comm A D] at h
  nlinarith [hx.1, hx.2]

/-- The bilinear square is `ℓ¹`-Lipschitz (needs only the sides `≤ L`). -/
theorem S_lip {A B C D : P} {L : ℝ} (hAB : G.d A B ≤ L) (hBC : G.d B C ≤ L) (hCD : G.d C D ≤ L) (hDA : G.d D A ≤ L)
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (G.S A B C D x y) (G.S A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  refine (G.d_tri _ (G.S A B C D x' y) _).trans (add_le_add ?_ ?_)
  · have h := G.busemann (G.m A B x) (G.m D C x) (G.m A B x') (G.m D C x') y hy
    rw [G.geo A B x hx x' hx', G.geo D C x hx x' hx', G.d_comm D C] at h
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAB (abs_nonneg (x - x'))) (sub_nonneg.2 hy.2)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCD (abs_nonneg (x - x'))) hy.1
    show G.d (G.m (G.m A B x) (G.m D C x) y) (G.m (G.m A B x') (G.m D C x') y) ≤ _
    linarith
  · show G.d (G.m (G.m A B x') (G.m D C x') y) (G.m (G.m A B x') (G.m D C x') y') ≤ _
    rw [G.geo _ _ y hy y' hy']
    exact mul_le_mul_of_nonneg_left (G.rung_le hBC hDA hx') (abs_nonneg _)

end GeoSpace

/-- A square of side `L`: four sides `L`, both diagonals `√2 L`. -/
structure Sq {P : Type} (G : GeoSpace P) (L : ℝ) (A B C D : P) : Prop where
  ab : G.d A B = L
  bc : G.d B C = L
  cd : G.d C D = L
  da : G.d D A = L
  ac : G.d A C ^ 2 = 2 * L ^ 2
  bd : G.d B D ^ 2 = 2 * L ^ 2

namespace GeoSpace
variable {P : Type} (G : GeoSpace P)

/-- **Lemma 1.** Sides `≤ L` and diagonal sum `≥ 2√2 L` force a square. -/
theorem sq_of_le {L : ℝ} {A B C D : P} (hAB : G.d A B ≤ L) (hBC : G.d B C ≤ L) (hCD : G.d C D ≤ L)
    (hDA : G.d D A ≤ L) (h : 2 * √2 * L ≤ G.d A C + G.d B D) : Sq G L A B C D := by
  have hq := G.quad A B C D
  have hs : 8 * L ^ 2 ≤ (G.d A C + G.d B D) ^ 2 := by
    have hL : 0 ≤ L := (G.d_nonneg _ _).trans hAB
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] at this
  have h1 := pow_le_pow_left₀ (G.d_nonneg _ _) hAB 2
  have h2 := pow_le_pow_left₀ (G.d_nonneg _ _) hBC 2
  have h3 := pow_le_pow_left₀ (G.d_nonneg _ _) hCD 2
  have h4 := pow_le_pow_left₀ (G.d_nonneg _ _) hDA 2
  have hd : (G.d A C - G.d B D) ^ 2 ≤ 0 := by nlinarith
  have he : G.d A C = G.d B D := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _)))
  rw [he] at hq hs
  have side : ∀ {s : ℝ}, 0 ≤ s → s ≤ L → L ^ 2 ≤ s ^ 2 → s = L := fun h0 h1 h2 =>
    le_antisymm h1 (le_of_sq_le_sq h2 h0)
  refine ⟨side (G.d_nonneg _ _) hAB ?_, side (G.d_nonneg _ _) hBC ?_, side (G.d_nonneg _ _) hCD ?_,
    side (G.d_nonneg _ _) hDA ?_, ?_, ?_⟩
  all_goals try rw [he]
  all_goals nlinarith

end GeoSpace

namespace Sq
variable {P : Type} {G : GeoSpace P} {L : ℝ} {A B C D : P}

theorem L_nonneg (h : Sq G L A B C D) : 0 ≤ L := h.ab ▸ G.d_nonneg _ _

/-- Turn the square a quarter. -/
theorem rot (h : Sq G L A B C D) : Sq G L B C D A :=
  ⟨h.bc, h.cd, h.da, h.ab, h.bd, G.d_comm A C ▸ h.ac⟩

/-- Reflect the square. -/
theorem refl (h : Sq G L A B C D) : Sq G L B A D C :=
  ⟨G.d_comm A B ▸ h.ab, G.d_comm D A ▸ h.da, G.d_comm C D ▸ h.cd, G.d_comm B C ▸ h.bc, h.bd, h.ac⟩

/-- §2a: the midpoint of a diagonal is at distance `≥ L/√2` from a side corner. -/
theorem mid_far (h : Sq G L A B C D) : L ^ 2 / 2 ≤ G.d (G.m A C (1 / 2)) B ^ 2 := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hD := G.cn hr (G.m_left A C _ hr) (G.m_right A C _ hr) D
  have ht := G.d_tri B (G.m A C (1 / 2)) D
  rw [G.d_comm A D, h.da, h.cd, h.ac] at hD
  rw [G.d_comm B (G.m A C (1 / 2))] at ht
  have := pow_le_pow_left₀ (G.d_nonneg _ _) ht 2
  rw [h.bd] at this
  nlinarith [sq_nonneg (G.d (G.m A C (1 / 2)) B - G.d (G.m A C (1 / 2)) D)]

/-- §2a: `d(m(A,C,t), B) ≥ (1 − t) L` for `t ≤ 1/2`. -/
theorem diag_far (h : Sq G L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.m A C t) B := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hL := h.L_nonneg
  rcases hL.eq_or_lt with rfl | hL'
  · simpa using G.d_nonneg _ _
  have he : 0 < G.d A C := by
    refine (G.d_nonneg _ _).lt_of_ne' fun h0 => ?_
    have := h.ac
    rw [h0] at this
    nlinarith
  have e₁ : G.d (G.m A C t) (G.m A C (1 / 2)) = (1 / 2 - t) * G.d A C := by
    rw [G.geo A C t ht _ hr, abs_of_nonpos (by linarith), neg_sub]
  have key := G.stewart e₁ (G.m_right A C _ hr) (by rw [G.m_right A C t ht]; ring) B
  rw [G.d_comm C B, h.bc] at key
  have hm := mul_le_mul_of_nonneg_left h.mid_far (show 0 ≤ 1 - t by linarith)
  have key' : (1 - t) * G.d (G.m A C (1 / 2)) B ^ 2 ≤ G.d (G.m A C t) B ^ 2 / 2 + (1 / 2 - t) * L ^ 2 -
      (1 / 2 - t) * (1 - t) * G.d A C ^ 2 / 2 := le_of_mul_le_mul_left (by nlinarith) he
  rw [h.ac] at key'
  refine le_of_sq_le_sq ?_ (G.d_nonneg _ _)
  nlinarith [sq_nonneg (t * L)]

/-- §2b: a point of side `AB` at fraction `r` is at distance `≥ L √((1−r)² + 1)` from `C`. -/
theorem side_far (h : Sq G L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r) (h₁ : G.d A u = r * L)
    (h₂ : G.d u B = (1 - r) * L) : L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.L_nonneg
  have key : ∀ t, 0 < t → t ≤ 1 / 2 → L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) :=
    fun t h0 h1 => by
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
      have hcn := G.cn ht (G.m_left A C t ht) (G.m_right A C t ht) u
      have htr := G.d_tri (G.m A C t) u B
      have hB := h.diag_far h0.le h1
      rw [h₁, h.ac, G.d_comm C u] at hcn
      have hu : (r - t) * L ≤ G.d (G.m A C t) u := by linarith
      have := mul_le_mul_of_nonneg_left hu (mul_nonneg hr hL)
      refine le_of_mul_le_mul_left ?_ h0
      nlinarith [sq_nonneg (G.d (G.m A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 2 * L ^ 2 + 1 := by positivity
  refine (key (min (1 / 2) (ε / (2 * L ^ 2 + 1))) (by positivity) (min_le_left ..)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith

/-- §2c, lower half: points at the same fraction of opposite sides are `≥ L` apart. -/
theorem opp_far (h : Sq G L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1) (z₁ : G.d A z = r * L)
    (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L) (u₂ : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have hz := h.refl.side_far (u := z) (r := 1 - r) (by linarith) (G.d_comm z B ▸ z₂)
    (by rw [G.d_comm, z₁]; ring)
  have hu := h.rot.rot.side_far (u := u) (r := 1 - r) (by linarith) (G.d_comm u C ▸ u₂)
    (by rw [G.d_comm, u₁]; ring)
  have hq := G.quad A z u D
  rw [z₁, G.d_comm u D, u₁, h.da, G.d_comm A u] at hq
  refine le_of_sq_le_sq ?_ (G.d_nonneg _ _)
  nlinarith

/-- §2c: every rung has length exactly `L`. -/
theorem rung (h : Sq G L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : G.d (G.m A B x) (G.m D C x) = L := by
  have hDC : G.d D C = L := G.d_comm C D ▸ h.cd
  refine le_antisymm (G.rung_le h.bc.le h.da.le hx) (h.opp_far hx.2 ?_ ?_ ?_ ?_)
  exacts [h.ab ▸ G.m_left A B x hx, h.ab ▸ G.m_right A B x hx, hDC ▸ G.m_left D C x hx, hDC ▸ G.m_right D C x hx]

end Sq

/-- `p` has **corner bounds at `(ξ, η)`**: it is no farther from each corner than the Euclidean point `(ξ, η)`. -/
structure CB {P : Type} (G : GeoSpace P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : G.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : G.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : G.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : G.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

namespace GeoSpace
variable {P : Type} (G : GeoSpace P)

/-- §3b, the one-step lemma. -/
theorem one_step {L : ℝ} {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h)) (hv : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.m u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have hcn := G.cn hr (G.m_left u v r hr) (G.m_right u v r hr) p
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hr.2)
  have h₂ := mul_le_mul_of_nonneg_left hv hr.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
  linarith

end GeoSpace

namespace Sq
variable {P : Type} {G : GeoSpace P} {L : ℝ} {A B C D : P}

/-- §3b: the upper bound. -/
theorem upper (h : Sq G L A B C D) {p : P} {ξ η x y : ℝ} (hp : CB G L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (G.S A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have h₁ := G.one_step h.L_nonneg h.ab.ge hx hp.a hp.b
  have h₂ := G.one_step h.L_nonneg (G.d_comm C D ▸ h.cd.ge) hx hp.d hp.c
  rw [add_comm] at h₁ h₂ ⊢
  exact G.one_step h.L_nonneg (h.rung hx).ge hy h₁ h₂

theorem cb_A (h : Sq G L A B C D) : CB G L A B C D A 0 0 :=
  ⟨by simp [G.d_self], by simp [G.d_comm B A, h.ab], by rw [G.d_comm, h.ac]; linarith, by simp [h.da]⟩

theorem cb_B (h : Sq G L A B C D) : CB G L A B C D B 1 0 :=
  ⟨by simp [h.ab], by simp [G.d_self], by simp [G.d_comm C B, h.bc], by rw [G.d_comm, h.bd]; linarith⟩

theorem cb_C (h : Sq G L A B C D) : CB G L A B C D C 1 1 :=
  ⟨by rw [h.ac]; linarith, by simp [h.bc], by simp [G.d_self], by simp [G.d_comm D C, h.cd]⟩

theorem cb_D (h : Sq G L A B C D) : CB G L A B C D D 0 1 :=
  ⟨by simp [G.d_comm A D, h.da], by rw [h.bd]; linarith, by simp [h.cd], by simp [G.d_self]⟩

/-- `S x y` has corner bounds at `(x, y)`. -/
theorem cb_S (h : Sq G L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    CB G L A B C D (G.S A B C D x y) x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [G.d_comm]
  · exact (h.upper h.cb_A hx hy).trans_eq (by ring)
  · exact (h.upper h.cb_B hx hy).trans_eq (by ring)
  · exact (h.upper h.cb_C hx hy).trans_eq (by ring)
  · exact (h.upper h.cb_D hx hy).trans_eq (by ring)

/-- §3c: the midline has length `≥ L`. -/
theorem midline (h : Sq G L A B C D) : L ≤ G.d (G.S A B C D 0 (1 / 2)) (G.S A B C D 1 (1 / 2)) := by
  have hL := h.L_nonneg
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := h.cb_S (left_mem_Icc.2 zero_le_one) hm
  have hr := h.cb_S (right_mem_Icc.2 zero_le_one) hm
  have half : ∀ {u v w : P}, G.d u v = L → G.d u w ^ 2 ≤ (L / 2) ^ 2 → G.d v w ^ 2 ≤ (L / 2) ^ 2 →
      G.d u w = 1 / 2 * L ∧ G.d w v = (1 - 1 / 2) * L := fun {u v w} huv hu hv => by
    have h₁ := le_of_sq_le_sq hu (by positivity)
    have h₂ := le_of_sq_le_sq hv (by positivity)
    have h₃ := G.d_tri u w v
    rw [G.d_comm v w] at h₂
    constructor <;> linarith
  obtain ⟨l₁, l₂⟩ := half h.da (hl.d.trans_eq (by ring)) (hl.a.trans_eq (by ring))
  obtain ⟨r₁, r₂⟩ := half (G.d_comm B C ▸ h.bc) (hr.c.trans_eq (by ring)) (hr.b.trans_eq (by ring))
  exact h.rot.rot.rot.opp_far (by norm_num) l₁ l₂ r₁ r₂

/-- §3c: along the midline, distances are at least Euclidean. -/
theorem midline_lower (h : Sq G L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (G.S A B C D x (1 / 2)) (G.S A B C D x' (1 / 2)) ^ 2 := by
  wlog hle : x ≤ x' generalizing x x'
  · rw [G.d_comm, ← neg_sub, neg_sq]
    exact this hx' hx (not_le.1 hle).le
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ := G.S_lip h.ab.le h.bc.le h.cd.le h.da.le (left_mem_Icc.2 zero_le_one) hm hx hm
  have h₁ := G.S_lip h.ab.le h.bc.le h.cd.le h.da.le hx' hm (right_mem_Icc.2 zero_le_one) hm
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.1])] at h₀
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx'.2])] at h₁
  have t₁ := G.d_tri (G.S A B C D 0 (1 / 2)) (G.S A B C D x (1 / 2)) (G.S A B C D 1 (1 / 2))
  have t₂ := G.d_tri (G.S A B C D x (1 / 2)) (G.S A B C D x' (1 / 2)) (G.S A B C D 1 (1 / 2))
  have := pow_le_pow_left₀ (mul_nonneg h.L_nonneg (sub_nonneg.2 hle))
    (show L * (x' - x) ≤ G.d (G.S A B C D x (1 / 2)) (G.S A B C D x' (1 / 2)) by linarith [h.midline]) 2
  linarith

/-- §3d: from the midline to the whole column. -/
theorem column (h : Sq G L A B C D) {p : P} {ξ η x y : ℝ} (hp : CB G L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (G.S A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (G.S A B C D x y) p ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have col : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      G.d (G.S A B C D x s) (G.S A B C D x t) = |s - t| * L := fun hs ht => by
    show G.d (G.m (G.m A B x) (G.m D C x) _) (G.m (G.m A B x) (G.m D C x) _) = _
    rw [G.geo _ _ _ hs _ ht, h.rung hx]
  rcases h.L_nonneg.eq_or_lt with rfl | hL
  · simpa using sq_nonneg _
  obtain ⟨e, he, s, hs, h₁, h₂, h₃, hid⟩ : ∃ e ∈ Icc (0 : ℝ) 1, ∃ s ≥ 0, |y - 1 / 2| = s ∧ |1 / 2 - e| = 1 / 2 ∧
      |y - e| = s + 1 / 2 ∧
      (s + 1 / 2) * (1 / 2 - η) ^ 2 = (y - η) ^ 2 / 2 + s * (e - η) ^ 2 - s * (s + 1 / 2) / 2 := by
    rcases le_total y (1 / 2) with hle | hle
    · refine ⟨1, right_mem_Icc.2 zero_le_one, 1 / 2 - y, by linarith, ?_, by norm_num, ?_, by ring⟩
      · rw [abs_of_nonpos (by linarith), neg_sub]
      · rw [abs_of_nonpos (by linarith [hy.2])]; ring
    · refine ⟨0, left_mem_Icc.2 zero_le_one, y - 1 / 2, by linarith, abs_of_nonneg (by linarith), by norm_num, ?_,
        by ring⟩
      rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have key := G.stewart (col hy hm) (col hm he) (by rw [col hy he, h₁, h₂, h₃]; ring) p
  rw [h₁, h₂] at key
  have key' : (s + 1 / 2) * G.d (G.S A B C D x (1 / 2)) p ^ 2 ≤ G.d (G.S A B C D x y) p ^ 2 / 2 +
      s * G.d (G.S A B C D x e) p ^ 2 - s * (s + 1 / 2) * L ^ 2 / 2 := le_of_mul_le_mul_left (by nlinarith) hL
  have h₄ := mul_le_mul_of_nonneg_left (h.upper hp hx he) hs
  have h₅ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ s + 1 / 2 by linarith)
  have h₆ := congrArg (L ^ 2 * ·) hid
  beta_reduce at h₆
  linarith

/-- §3e: the bilinear square is at least Euclidean. -/
theorem lower (h : Sq G L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤ G.d (G.S A B C D x y) (G.S A B C D x' y') ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.column (h.cb_S hx' hy') hx hy ?_
  have := h.column (h.cb_S hx hm) hx' hy' (by simpa using h.midline_lower hx' hx)
  rw [G.d_comm]
  linarith

/-- **Proposition 3.** A point with corner bounds at `(ξ, η)` is, metrically, `S ξ η`: its distance to every
`S x y` is exactly Euclidean. -/
theorem dist_S_eq (h : Sq G L A B C D) {p : P} {ξ η x y : ℝ} (hp : CB G L A B C D p ξ η)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (G.S A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.upper hp hx hy) ((h.lower hx hy hξ hη).trans (pow_le_pow_left₀ (G.d_nonneg _ _) ?_ 2))
  have h0 : G.d (G.S A B C D ξ η) p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h.upper hp hξ hη) (sq_nonneg _))
  have := G.d_tri (G.S A B C D x y) p (G.S A B C D ξ η)
  rwa [G.d_comm p, h0, add_zero] at this

end Sq
end OwnAbc.Step10
