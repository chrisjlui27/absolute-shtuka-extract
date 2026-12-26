import Mathlib
import AdelesModPrimes.AffineLayer

/-!
# Cone layers (round 3, slug `cone-layer`)

Round 2 (`AffineLayer`) killed every *Hilbert* layer (norm `= c·H`, Theorem B, chain) at every
level `m ≥ 3`.  Here the points live in a Euclidean cone `C(T)` over a metric space `T`; the
pairing is the comparison pairing `⟪v,w⟫ = |v||w| cos (min (d_T) π)`.  Then `c` cancels and only
the angles `θ = min d π` matter:

* chain  (`X` a function of `Y`)  ⇔  `θ(X,Y) ≤ arccos √(H X / H Y)`;
* Theorem B                       ⇔  `θ(X,Y) ≥ arccos (I(X;Y) / √(H X · H Y))`.

Results formalised here:

1. `two_step_join` : the two-step path `X → X ∨ Y → Y` through the join always satisfies
   Theorem B; the needed inequality is exactly subadditivity `H(X∨Y) ≤ H X + H Y` (`I ≥ 0`).
   With `a = b = H(point indicator)`, `j = log 3` this is the certificate that the cone over a
   tripod is a layer on uniform `ℤ/3` (the tripod model; the rest of that verification is by hand).
2. `zmod4_tree_no_go` : **no tree cone layer on uniform `ℤ/4`**: if the angles come from a
   tree metric (Gromov four-point condition), then `c = 0`.  Witness: `b = ⌊n/2⌋`,
   `W = {01|2|3}`, `W' = {0|1|23}`, `D = id`.
-/

open Real Finset

namespace AdelesModPrimes.ConeLayer
open AdelesModPrimes.CommutativeNoGo AdelesModPrimes.AffineLayer

/-! ### 1. The two-step (join) path always respects Theorem B -/

/-- Normalised form: `x = a/j`, `y = b/j ∈ (0,1]`, `x + y ≥ 1` (subadditivity). -/
lemma two_step_core (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    (hsub : 1 ≤ x + y) :
    √x * √y - √(1 - x) * √(1 - y) ≤ (x + y - 1) / √(x * y) := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hs : 0 < √(x * y) := Real.sqrt_pos.mpr hxy
  rw [le_div_iff₀ hs]
  have e1 : √x * √y = √(x * y) := (Real.sqrt_mul hx.le y).symm
  have e2 : √(1 - x) * √(1 - y) = √((1 - x) * (1 - y)) :=
    (Real.sqrt_mul (by linarith) (1 - y)).symm
  rw [e1, e2]
  have hq : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
  have hsq : √(x * y) * √(x * y) = x * y := Real.mul_self_sqrt hxy.le
  -- q ≤ √(xy q) because q ≤ xy
  have key : (1 - x) * (1 - y) ≤ √((1 - x) * (1 - y)) * √(x * y) := by
    rw [← Real.sqrt_mul hq]
    apply Real.le_sqrt_of_sq_le
    have : (1 - x) * (1 - y) ≤ x * y := by nlinarith
    nlinarith
  nlinarith

/-- **Join path lemma.**  `0 < a, b ≤ j ≤ a + b` (think `a = H X`, `b = H Y`, `j = H (X ∨ Y)`):
the angle of the path `X → X∨Y → Y` (each leg the forced chain angle `arccos √(H/H_J)`)
has cosine at most `I/√(ab)`, `I = a + b - j`.  So it never violates Theorem B; equality iff
`I = 0` or a variable equals the join. -/
theorem two_step_join (a b j : ℝ) (ha : 0 < a) (hb : 0 < b) (haj : a ≤ j) (hbj : b ≤ j)
    (hsub : j ≤ a + b) :
    cos (arccos (√(a / j)) + arccos (√(b / j))) ≤ (a + b - j) / √(a * b) := by
  have hj : 0 < j := lt_of_lt_of_le ha haj
  set x := a / j with hxdef
  set y := b / j with hydef
  have hx : 0 < x := div_pos ha hj
  have hy : 0 < y := div_pos hb hj
  have hx1 : x ≤ 1 := (div_le_one hj).mpr haj
  have hy1 : y ≤ 1 := (div_le_one hj).mpr hbj
  have hsub' : 1 ≤ x + y := by
    rw [hxdef, hydef, ← add_div, le_div_iff₀ hj]; linarith
  have sx1 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have sy1 : √y ≤ 1 := Real.sqrt_le_one.mpr hy1
  have sx0 : -1 ≤ √x := by linarith [Real.sqrt_nonneg x]
  have sy0 : -1 ≤ √y := by linarith [Real.sqrt_nonneg y]
  rw [cos_add, cos_arccos sx0 sx1, cos_arccos sy0 sy1, sin_arccos, sin_arccos,
    Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  have hc := two_step_core x y hx hy hx1 hy1 hsub'
  -- rescale: (x + y - 1)/√(xy) = (a + b - j)/√(ab)
  have hrhs : (x + y - 1) / √(x * y) = (a + b - j) / √(a * b) := by
    have hxy : x * y = (a * b) / (j * j) := by rw [hxdef, hydef]; field_simp
    rw [hxy, Real.sqrt_div' _ (mul_self_nonneg j), Real.sqrt_mul_self hj.le]
    have hab : 0 < √(a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
    rw [hxdef, hydef]; field_simp
  linarith [hc, hrhs.le, hrhs.ge]

/-- **ℤ/3 tripod certificate.**  For the point indicators of uniform `ℤ/3`
(`h = H(pt) = log 3 - (2/3) log 2`, join `= id`, `H id = log 3`), the tripod angle
`2·arccos √(h / log 3)` respects Theorem B; the only input is `2h ≥ log 3`. -/
theorem zmod3_tripod (h : ℝ) (h0 : 0 < h) (hle : h ≤ Real.log 3) (hsub : Real.log 3 ≤ h + h) :
    cos (2 * arccos (√(h / Real.log 3))) ≤ (h + h - Real.log 3) / √(h * h) := by
  rw [two_mul]; exact two_step_join h h _ h0 h0 hle hle hsub

/-! ### 2. Tree cones on ℤ/4: no layer -/

variable {Ω : Type*} [Fintype Ω]

/-- A layer in the Euclidean cone over an `ℝ`-tree (or any metric space whose metric satisfies
Gromov's four-point condition).  `d X Y` is the tree distance of the images of `X, Y`; the
pairing is `c √(H X H Y) cos (min (d X Y) π)`.  (Norm `= c·H` is built in.) -/
structure TreeConeLayer (P : FinProb Ω) (c : ℝ) where
  d : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
    (Ω → α) → (Ω → β) → ℝ
  d_nonneg : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β), 0 ≤ d X Y
  symm : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β), d X Y = d Y X
  four_point : ∀ {α β γ δ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (W : Ω → δ),
    d X Y + d Z W ≤ max (d X Z + d Y W) (d X W + d Y Z)
  c_nonneg : 0 ≤ c
  thmB : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β),
    c * √(P.entropy X * P.entropy Y) * cos (min (d X Y) π) ≤ c * mi P X Y
  chain : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β) (g : β → α), (∀ ω, X ω = g (Y ω)) →
    c * P.entropy X ≤ c * √(P.entropy X * P.entropy Y) * cos (min (d X Y) π)

lemma min_pi_mem (t : ℝ) (ht : 0 ≤ t) : 0 ≤ min t π ∧ min t π ≤ π :=
  ⟨le_min ht pi_pos.le, min_le_right _ _⟩

/-- `cos θ ≥ s` with `θ ∈ [0,π]` gives `θ ≤ arccos s`. -/
lemma le_arccos_of_cos {t s : ℝ} (h0 : 0 ≤ t) (hπ : t ≤ π) (h : s ≤ cos t) : t ≤ arccos s := by
  have := arccos_le_arccos h; rwa [arccos_cos h0 hπ] at this

/-- `cos θ ≤ s` with `θ ∈ [0,π]` gives `arccos s ≤ θ`. -/
lemma arccos_le_of_cos {t s : ℝ} (h0 : 0 ≤ t) (hπ : t ≤ π) (h : cos t ≤ s) : arccos s ≤ t := by
  have := arccos_le_arccos h; rwa [arccos_cos h0 hπ] at this

/-- From the chain inequality (with `c > 0`, entropies positive) to an angle upper bound. -/
lemma angle_le_of_chain {c hX hY t : ℝ} (hc : 0 < c) (hX0 : 0 < hX) (hY0 : 0 < hY)
    (h0 : 0 ≤ t) (hπ : t ≤ π) (h : c * hX ≤ c * √(hX * hY) * cos t) :
    t ≤ arccos (hX / √(hX * hY)) := by
  apply le_arccos_of_cos h0 hπ
  have hs : 0 < √(hX * hY) := Real.sqrt_pos.mpr (mul_pos hX0 hY0)
  rw [div_le_iff₀ hs]
  have : hX ≤ √(hX * hY) * cos t := by nlinarith
  linarith

/-- From Theorem B (with `c > 0`) to an angle lower bound. -/
lemma angle_ge_of_B {c hX hY i t : ℝ} (hc : 0 < c) (hX0 : 0 < hX) (hY0 : 0 < hY)
    (h0 : 0 ≤ t) (hπ : t ≤ π) (h : c * √(hX * hY) * cos t ≤ c * i) :
    arccos (i / √(hX * hY)) ≤ t := by
  apply arccos_le_of_cos h0 hπ
  have hs : 0 < √(hX * hY) := Real.sqrt_pos.mpr (mul_pos hX0 hY0)
  rw [le_div_iff₀ hs]
  have : √(hX * hY) * cos t ≤ i := by nlinarith
  linarith

section zmod4

/-- `p L / √(p L · q L) = √(p/q)` -/
lemma ratio (p q L : ℝ) (hp : 0 < p) (hq : 0 < q) (hL : 0 < L) :
    p * L / √(p * L * (q * L)) = √(p / q) := by
  have h1 : p * L * (q * L) = (p * q) * L ^ 2 := by ring
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le, Real.sqrt_mul hp.le,
    Real.sqrt_div hp.le]
  have hp' : √p * √p = p := Real.mul_self_sqrt hp.le
  have hsp : 0 < √p := Real.sqrt_pos.mpr hp
  have hsq : 0 < √q := Real.sqrt_pos.mpr hq
  rw [div_eq_div_iff (by positivity) hsq.ne']
  nth_rewrite 1 [← hp']; ring

/-- `W = {01|2|3}` on ℤ/4 -/
def W01 : ZMod 4 → Fin 3 := ![0, 0, 1, 2]
/-- `W' = {0|1|23}` on ℤ/4 -/
def W23 : ZMod 4 → Fin 3 := ![0, 1, 2, 2]

lemma nml_half : Real.negMulLog (1 / 2) = Real.log 2 / 2 := by
  simp [Real.negMulLog, Real.log_inv]; ring

lemma entropy_W (X : ZMod 4 → Fin 3) (h : X = W01 ∨ X = W23) :
    (U4).entropy X = 3 / 2 * Real.log 2 := by
  unfold FinProb.entropy
  rw [Fin.sum_univ_three]
  rcases h with rfl | rfl <;>
  · simp only [FinProb.law, sum_zmod4, w4, W01, W23]
    simp (config := {decide := true})
    norm_num [nml_half, negMulLog_quarter]
    ring

lemma entropy_b : (U4).entropy digit1 = Real.log 2 :=
  entropy4_coin digit1 (Or.inr (Or.inl rfl))

lemma mi_b_id : mi U4 digit1 (id : ZMod 4 → ZMod 4) = Real.log 2 := by
  unfold mi
  rw [entropy_b, entropy4_id]
  have : (U4).entropy (fun ω => (digit1 ω, (id : ZMod 4 → ZMod 4) ω)) = 2 * Real.log 2 := by
    unfold FinProb.entropy
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [FinProb.law, Prod.mk.injEq, id, sum_zmod4, w4, digit1]
    simp (config := {decide := true})
    norm_num [negMulLog_quarter]
    ring
  rw [this]; ring

lemma mi_W01_W23 : mi U4 W01 W23 = Real.log 2 := by
  unfold mi
  rw [entropy_W W01 (Or.inl rfl), entropy_W W23 (Or.inr rfl)]
  have : (U4).entropy (fun ω => (W01 ω, W23 ω)) = 2 * Real.log 2 := by
    unfold FinProb.entropy
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, FinProb.law, Prod.mk.injEq, sum_zmod4, w4]
    simp (config := {decide := true}) [W01, W23]
    norm_num [negMulLog_quarter]
    ring
  rw [this]; ring

/-- **No tree-cone layer on uniform ℤ/4.**  Any layer in a cone over a tree (four-point
condition) with norm `c·H`, Theorem B and chain has `c = 0`.  No invariance assumed.
The tripod of `(D, b, W)` and `(D, b, W')` forces both `W, W'` to branch off the geodesic
`[D, b]` at the same point, so `d(W,W') ≤ d(D,W) + d(b,W) - d(D,b) < arccos √(2/3)`,
while Theorem B needs `d(W,W') ≥ arccos (2/3)`. -/
lemma b_of_W01 : ∀ ω, digit1 ω = (![false, true, true] : Fin 3 → Bool) (W01 ω) := by
  intro ω; fin_cases ω <;> decide

lemma b_of_W23 : ∀ ω, digit1 ω = (![false, false, true] : Fin 3 → Bool) (W23 ω) := by
  intro ω; fin_cases ω <;> decide

theorem zmod4_tree_no_go {c : ℝ} (T : TreeConeLayer U4 c) : c = 0 := by
  by_contra hc0
  have hc : 0 < c := lt_of_le_of_ne T.c_nonneg (Ne.symm hc0)
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D : ZMod 4 → ZMod 4 := id
  have HD : (U4).entropy D = 2 * Real.log 2 := entropy4_id
  have Hb : (U4).entropy digit1 = Real.log 2 := entropy_b
  have HW : (U4).entropy W01 = 3 / 2 * Real.log 2 := entropy_W W01 (Or.inl rfl)
  have HW' : (U4).entropy W23 = 3 / 2 * Real.log 2 := entropy_W W23 (Or.inr rfl)
  -- the five forced angles, the free one
  obtain ⟨a0, aπ⟩ := min_pi_mem _ (T.d_nonneg W01 D)
  obtain ⟨b0, bπ⟩ := min_pi_mem _ (T.d_nonneg W23 D)
  obtain ⟨e0, eπ⟩ := min_pi_mem _ (T.d_nonneg digit1 W01)
  obtain ⟨f0, fπ⟩ := min_pi_mem _ (T.d_nonneg digit1 W23)
  obtain ⟨g0, gπ⟩ := min_pi_mem _ (T.d_nonneg digit1 D)
  obtain ⟨k0, kπ⟩ := min_pi_mem _ (T.d_nonneg W01 W23)
  -- chain: W ≤ D, W' ≤ D, b ≤ W, b ≤ W'
  have cWD := T.chain W01 D W01 (fun _ => rfl)
  have cW'D := T.chain W23 D W23 (fun _ => rfl)
  have cbW := T.chain digit1 W01 _ b_of_W01
  have cbW' := T.chain digit1 W23 _ b_of_W23
  have BbD := T.thmB digit1 D
  have BWW := T.thmB W01 W23
  rw [HW, HD] at cWD; rw [HW', HD] at cW'D; rw [Hb, HW] at cbW; rw [Hb, HW'] at cbW'
  rw [Hb, HD, mi_b_id] at BbD; rw [HW, HW', mi_W01_W23] at BWW
  have hW0 : 0 < 3 / 2 * Real.log 2 := by positivity
  have hD0 : 0 < 2 * Real.log 2 := by positivity
  have uWD := angle_le_of_chain hc hW0 hD0 a0 aπ cWD
  have uW'D := angle_le_of_chain hc hW0 hD0 b0 bπ cW'D
  have ubW := angle_le_of_chain hc hL hW0 e0 eπ cbW
  have ubW' := angle_le_of_chain hc hL hW0 f0 fπ cbW'
  have lbD := angle_ge_of_B hc hL hD0 g0 gπ BbD
  have lWW := angle_ge_of_B hc hW0 hW0 k0 kπ BWW
  -- evaluate the ratios
  have r1 : 3 / 2 * Real.log 2 / √(3 / 2 * Real.log 2 * (2 * Real.log 2)) = √(3 / 4) := by
    rw [ratio _ _ _ (by norm_num) (by norm_num) hL]; norm_num
  have r2 : Real.log 2 / √(Real.log 2 * (3 / 2 * Real.log 2)) = √(2 / 3) := by
    have := ratio 1 (3 / 2) (Real.log 2) (by norm_num) (by norm_num) hL
    simp only [one_mul] at this; rw [this]; norm_num
  have r3 : Real.log 2 / √(Real.log 2 * (2 * Real.log 2)) = √(1 / 2) := by
    have := ratio 1 2 (Real.log 2) (by norm_num) (by norm_num) hL
    simp only [one_mul] at this; rw [this]
  have r4 : Real.log 2 / √(3 / 2 * Real.log 2 * (3 / 2 * Real.log 2)) = 2 / 3 := by
    rw [Real.sqrt_mul_self hW0.le]; field_simp
  rw [r1] at uWD uW'D; rw [r2] at ubW ubW'; rw [r3] at lbD; rw [r4] at lWW
  -- the distances themselves are below π (so `min` is the distance)
  have hlt : ∀ t : ℝ, 0 ≤ t → min t π ≤ arccos √(3 / 4) ∨ min t π ≤ arccos √(2 / 3) →
      min t π = t := by
    intro t _ h
    have h1 : arccos √(3 / 4) < π := by
      have := arccos_lt_arccos (x := -1) (y := √(3 / 4)) le_rfl
        (by linarith [Real.sqrt_nonneg (3 / 4 : ℝ)]) (by
        rw [Real.sqrt_le_one]; norm_num)
      simpa using this
    have h2 : arccos √(2 / 3) < π := by
      have := arccos_lt_arccos (x := -1) (y := √(2 / 3)) le_rfl
        (by linarith [Real.sqrt_nonneg (2 / 3 : ℝ)]) (by
        rw [Real.sqrt_le_one]; norm_num)
      simpa using this
    rcases min_cases t π with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact hm
    · rcases h with h | h <;> linarith
  rw [hlt _ (T.d_nonneg _ _) (Or.inl uWD)] at uWD
  rw [hlt _ (T.d_nonneg _ _) (Or.inl uW'D)] at uW'D
  rw [hlt _ (T.d_nonneg _ _) (Or.inr ubW)] at ubW
  rw [hlt _ (T.d_nonneg _ _) (Or.inr ubW')] at ubW'
  have lbD' : arccos √(1 / 2) ≤ T.d digit1 D := le_trans lbD (min_le_left _ _)
  have lWW' : arccos (2 / 3) ≤ T.d W01 W23 := le_trans lWW (min_le_left _ _)
  -- four-point condition on (W, W', D, b)
  have fp := T.four_point W01 W23 D digit1
  rw [T.symm D digit1, T.symm W23 digit1, T.symm W01 digit1] at fp
  -- strict inequalities between the arccos values
  have s1 : arccos √(3 / 4) < arccos √(1 / 2) := by
    apply arccos_lt_arccos (by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)])
    · exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [Real.sqrt_le_one]; norm_num
  have s2 : arccos √(2 / 3) < arccos (2 / 3) := by
    apply arccos_lt_arccos (by norm_num)
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_le_one]; norm_num
  have hmax : max (T.d W01 D + T.d digit1 W23) (T.d digit1 W01 + T.d W23 D) ≤
      arccos √(3 / 4) + arccos √(2 / 3) := max_le (by linarith) (by linarith)
  linarith

end zmod4

end AdelesModPrimes.ConeLayer

#print axioms AdelesModPrimes.ConeLayer.two_step_join
#print axioms AdelesModPrimes.ConeLayer.zmod3_tripod
#print axioms AdelesModPrimes.ConeLayer.zmod4_tree_no_go
