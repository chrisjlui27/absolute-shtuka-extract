import Mathlib
import AdelesModPrimes.ConeLayer

/-!
# Prime-level cones (round 4, slug `prime-level-cone`)

Question: is the information layer "tree-like" (a cone over a metric tree) exactly at prime
levels `ℤ/p`, with curvature forced only at composite levels?  Answer: **no**.

1. `tree_no_go_square` : abstract criterion.  If `X` is a common function of `W, W'`, both
   functions of `Z`, with `0 < H X < H W, H W'` and `I(W;W') = H X` (a *conditionally*
   independent square), there is no tree-cone layer (`c = 0`).
2. `tree_no_go_four_atoms` : any finite probability space with four disjoint events of positive
   mass carries such a square (`{01|23|R} ≤ {01|2|3|R}, {0|1|23|R} ≤ {0|1|2|3|R}`).
3. `zmod_tree_no_go` : uniform `ℤ/m`, **every** `m ≥ 4` (prime or composite); `zmod5_tree_no_go`.
   (`m = 3` has the tripod layer, round 3.)  Generalises round 3's `zmod4_tree_no_go`.
4. `chain4_tree_no_go` : a functional chain with entropies `h, 2h, 3h, 4h` is not tree-like
   (instance: coset chain of `ℤ/p⁴`).
5. `pair_law` : in any metric-cone layer, `X ⊥ Y`, `H J = H X + H Y` force `d(X,Y) = π/2`,
   `d(X,J) + d(J,Y) = π/2` and `v_J` has flat coordinates `(√(cH X), √(cH Y))`, i.e. `v_X ∔ v_Y`.
6. `prime_no_indep` : at prime `p` no two non-constant variables on uniform `ℤ/p` are independent
   (so the pair law has no instances there) — but conditional independence (item 1) survives.
-/

open Real Finset

namespace AdelesModPrimes.PrimeLevelCone
open AdelesModPrimes.CommutativeNoGo AdelesModPrimes.AffineLayer AdelesModPrimes.ConeLayer

variable {Ω : Type*} [Fintype Ω]

/-! ### 0. Entropy toolkit -/

section toolkit
variable (P : FinProb Ω)

lemma law_comp {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : β → α) (Z : Ω → β) (a : α) :
    P.law (fun ω => f (Z ω)) a = ∑ b, if f b = a then P.law Z b else 0 := by
  unfold FinProb.law
  have : ∀ b, (if f b = a then ∑ ω, (if Z ω = b then P.w ω else 0) else 0) =
      ∑ ω, if Z ω = b then (if f b = a then P.w ω else 0) else 0 := by
    intro b; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_ite_eq]; simp

lemma sum_law {β : Type*} [Fintype β] [DecidableEq β] (Z : Ω → β) : ∑ b, P.law Z b = 1 := by
  unfold FinProb.law
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq]; simp [P.sum_one]

lemma law_nonneg' {β : Type*} [DecidableEq β] (Z : Ω → β) (b : β) : 0 ≤ P.law Z b := by
  unfold FinProb.law
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [P.nonneg ω]

lemma entropy_comp_inj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : β → α) (hf : Function.Injective f) (Z : Ω → β) :
    P.entropy (fun ω => f (Z ω)) = P.entropy Z := by
  unfold FinProb.entropy
  simp_rw [law_comp]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
  · rw [Finset.sum_image (fun x _ y _ h => hf h)]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp_rw [hf.eq_iff]; rw [Finset.sum_ite_eq']; simp
  · intro a _ ha
    have : ∀ b, f b ≠ a := fun b hb => ha (by simp [← hb])
    simp [this]

/-- `I(X;Z) = H(X)` when `X` is a function of `Z`. -/
lemma mi_of_fun {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X : Ω → α) (Z : Ω → β) (g : β → α) (h : ∀ ω, X ω = g (Z ω)) :
    mi P X Z = P.entropy X := by
  unfold mi
  have e : (fun ω => (X ω, Z ω)) = fun ω => (fun b => (g b, b)) (Z ω) := by
    funext ω; simp [h ω]
  have hinj : Function.Injective (fun b : β => (g b, b)) := fun x y hxy => by
    simpa using congrArg Prod.snd hxy
  rw [e, entropy_comp_inj P (fun b : β => (g b, b)) hinj Z]
  ring

end toolkit

lemma nml_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < Real.negMulLog x := by
  unfold Real.negMulLog
  have := Real.log_neg h0 h1; nlinarith

lemma nml_subadd {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.negMulLog (x + y) < Real.negMulLog x + Real.negMulLog y := by
  unfold Real.negMulLog
  have h1 : Real.log x < Real.log (x + y) := Real.log_lt_log hx (by linarith)
  have h2 : Real.log y < Real.log (x + y) := Real.log_lt_log hy (by linarith)
  nlinarith

/-! ### 1. The conditionally-independent-square criterion for tree cones -/

/-- `arccos t < π` for `t > -1`. -/
lemma arccos_lt_pi' {t : ℝ} (ht : -1 < t) (ht1 : t ≤ 1) : arccos t < π := by
  have := arccos_lt_arccos (x := -1) (y := t) le_rfl ht ht1
  simpa using this

lemma arccos_lt_pi'' {t : ℝ} (ht : -1 < t) : arccos t < π := by
  rcases le_or_gt t 1 with h1 | h1
  · exact arccos_lt_pi' ht h1
  · rw [Real.arccos_of_one_le h1.le]; exact pi_pos

/-- `p / √(p q) = √(p / q)`. -/
lemma div_sqrt_mul {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : p / √(p * q) = √(p / q) := by
  rw [Real.sqrt_mul hp.le, Real.sqrt_div hp.le]
  have hp' : √p * √p = p := Real.mul_self_sqrt hp.le
  have hsp : 0 < √p := Real.sqrt_pos.mpr hp
  have hsq : 0 < √q := Real.sqrt_pos.mpr hq
  rw [div_eq_div_iff (by positivity) hsq.ne']
  nth_rewrite 1 [← hp']; ring

/-- `a / √(b b') < √(a / b)` when `0 < a < b'`, `0 < b`. -/
lemma B_beats_chain {a b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hab' : a < b') :
    a / √(b * b') < √(a / b) := by
  have hb' : 0 < b' := lt_trans ha hab'
  rw [Real.lt_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity),
    div_lt_div_iff₀ (by positivity) hb]
  have := mul_pos (mul_pos ha hb) (by linarith : 0 < b' - a)
  nlinarith

/-- **Tree no-go criterion (conditionally independent square).**
Let `X` be a common function of `W` and `W'`, and `W, W'` functions of `Z`, with
`0 < H X < H W, H W'` and `I(W;W') = H X` (e.g. `W ⊥ W' | X`).  Then every layer in a cone over
a tree (Gromov four-point condition) with norm `c·H`, Theorem B and chain has `c = 0`.
Proof: in a tree, `d(W,W') ≤ max(α + β', α' + β) - γ ≤ max(α, α')` (with `α = U(X,W)`,
`β = U(W,Z)`, `γ = U(X,Z) ≥ β, β'`), while Theorem B forces `d(W,W') ≥ arccos (H X/√(H W H W'))
> max(α, α')`.  No symmetry, no uniformity, no arithmetic of the level. -/
theorem tree_no_go_square {P : FinProb Ω} {c : ℝ} (T : TreeConeLayer P c)
    {α β β' γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype β'] [DecidableEq β'] [Fintype γ] [DecidableEq γ]
    (X : Ω → α) (W : Ω → β) (W' : Ω → β') (Z : Ω → γ)
    (g : β → α) (g' : β' → α) (h : γ → β) (h' : γ → β')
    (hg : ∀ ω, X ω = g (W ω)) (hg' : ∀ ω, X ω = g' (W' ω))
    (hh : ∀ ω, W ω = h (Z ω)) (hh' : ∀ ω, W' ω = h' (Z ω))
    (hX0 : 0 < P.entropy X) (hXW : P.entropy X < P.entropy W)
    (hXW' : P.entropy X < P.entropy W') (hZ : 0 < P.entropy Z)
    (hI : mi P W W' = P.entropy X) : c = 0 := by
  by_contra hc0
  have hc : 0 < c := lt_of_le_of_ne T.c_nonneg (Ne.symm hc0)
  set a := P.entropy X with ha_def
  set b := P.entropy W
  set b' := P.entropy W'
  set z := P.entropy Z
  have hb : 0 < b := lt_trans hX0 hXW
  have hb' : 0 < b' := lt_trans hX0 hXW'
  have hXZ : ∀ ω, X ω = g (h (Z ω)) := fun ω => by rw [hg, hh]
  have miXZ : mi P X Z = a := mi_of_fun P X Z (fun z => g (h z)) hXZ
  -- chain upper bounds
  obtain ⟨t1, t1π⟩ := min_pi_mem _ (T.d_nonneg X W)
  obtain ⟨t2, t2π⟩ := min_pi_mem _ (T.d_nonneg X W')
  obtain ⟨t3, t3π⟩ := min_pi_mem _ (T.d_nonneg W Z)
  obtain ⟨t4, t4π⟩ := min_pi_mem _ (T.d_nonneg W' Z)
  obtain ⟨t5, t5π⟩ := min_pi_mem _ (T.d_nonneg X Z)
  obtain ⟨t6, t6π⟩ := min_pi_mem _ (T.d_nonneg W W')
  have u1 := angle_le_of_chain hc hX0 hb t1 t1π (T.chain X W g hg)
  have u2 := angle_le_of_chain hc hX0 hb' t2 t2π (T.chain X W' g' hg')
  have u3 := angle_le_of_chain hc hb hZ t3 t3π (T.chain W Z h hh)
  have u4 := angle_le_of_chain hc hb' hZ t4 t4π (T.chain W' Z h' hh')
  have l5 := angle_ge_of_B hc hX0 hZ t5 t5π (T.thmB X Z)
  have l6 := angle_ge_of_B hc hb hb' t6 t6π (T.thmB W W')
  rw [miXZ] at l5; rw [hI] at l6
  rw [div_sqrt_mul hX0 hb] at u1; rw [div_sqrt_mul hX0 hb'] at u2
  rw [div_sqrt_mul hb hZ] at u3; rw [div_sqrt_mul hb' hZ] at u4
  rw [div_sqrt_mul hX0 hZ] at l5
  -- remove the `min _ π`
  have unmin : ∀ (t s : ℝ), 0 < s → min t π ≤ arccos √s → min t π = t := by
    intro t s hs hle
    have : arccos √s < π := arccos_lt_pi'' (by linarith [Real.sqrt_pos.mpr hs])
    rcases min_cases t π with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact hm
    · linarith
  rw [unmin _ _ (div_pos hX0 hb) u1] at u1
  rw [unmin _ _ (div_pos hX0 hb') u2] at u2
  rw [unmin _ _ (div_pos hb hZ) u3] at u3
  rw [unmin _ _ (div_pos hb' hZ) u4] at u4
  have l5' := le_trans l5 (min_le_left _ _)
  have l6' := le_trans l6 (min_le_left _ _)
  -- γ ≥ β, β'
  have g1 : arccos √(b / z) ≤ arccos √(a / z) :=
    arccos_le_arccos (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hXW.le hZ.le))
  have g2 : arccos √(b' / z) ≤ arccos √(a / z) :=
    arccos_le_arccos (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hXW'.le hZ.le))
  -- Theorem B beats both chain angles
  have hpos : 0 < a / √(b * b') := div_pos hX0 (Real.sqrt_pos.mpr (mul_pos hb hb'))
  have k1 : arccos √(a / b) < arccos (a / √(b * b')) :=
    arccos_lt_arccos (by linarith) (B_beats_chain hX0 hb hXW')
      (Real.sqrt_le_one.mpr ((div_le_one hb).mpr hXW.le))
  have k2 : arccos √(a / b') < arccos (a / √(b * b')) := by
    rw [mul_comm b b']
    exact arccos_lt_arccos (by linarith [div_pos hX0 (Real.sqrt_pos.mpr (mul_pos hb' hb))])
      (B_beats_chain hX0 hb' hXW) (Real.sqrt_le_one.mpr ((div_le_one hb').mpr hXW'.le))
  -- four-point condition on (W, W', X, Z)
  have fp := T.four_point W W' X Z
  rw [T.symm W X, T.symm W' X] at fp
  have hmax : max (T.d X W + T.d W' Z) (T.d W Z + T.d X W') <
      T.d W W' + T.d X Z := by
    apply max_lt <;> linarith
  linarith

/-! ### 2. Every space with four atoms of positive mass: no tree cone layer -/

/-- The square on five blocks `{0,1,2,3,R}`: `X = {01|23|R}`, `W = {01|2|3|R}`,
`W' = {0|1|23|R}`, `Z = {0|1|2|3|R}`. -/
def fX : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]
def fW : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]
def fW' : Fin 5 → Fin 4 := ![0, 1, 2, 2, 3]
def gW : Fin 4 → Fin 3 := ![0, 1, 1, 2]
def gW' : Fin 4 → Fin 3 := ![0, 0, 1, 2]

lemma fX_gW : ∀ b, fX b = gW (fW b) := by decide
lemma fX_gW' : ∀ b, fX b = gW' (fW' b) := by decide
lemma pair_inj : Function.Injective (fun b : Fin 5 => (fW b, fW' b)) := by decide

section four_atoms
variable (P : FinProb Ω) (κ : Ω → Fin 5)

lemma entropy_X : P.entropy (fun ω => fX (κ ω)) =
    Real.negMulLog (P.law κ 0 + P.law κ 1) + Real.negMulLog (P.law κ 2 + P.law κ 3) +
      Real.negMulLog (P.law κ 4) := by
  unfold FinProb.entropy; simp_rw [law_comp]
  simp [Fin.sum_univ_five, Fin.sum_univ_three, fX]

lemma entropy_W : P.entropy (fun ω => fW (κ ω)) =
    Real.negMulLog (P.law κ 0 + P.law κ 1) + Real.negMulLog (P.law κ 2) +
      Real.negMulLog (P.law κ 3) + Real.negMulLog (P.law κ 4) := by
  unfold FinProb.entropy; simp_rw [law_comp]
  simp [Fin.sum_univ_five, Fin.sum_univ_four, fW]

lemma entropy_W' : P.entropy (fun ω => fW' (κ ω)) =
    Real.negMulLog (P.law κ 0) + Real.negMulLog (P.law κ 1) +
      Real.negMulLog (P.law κ 2 + P.law κ 3) + Real.negMulLog (P.law κ 4) := by
  unfold FinProb.entropy; simp_rw [law_comp]
  simp [Fin.sum_univ_five, Fin.sum_univ_four, fW']

lemma entropy_κ : P.entropy κ = Real.negMulLog (P.law κ 0) + Real.negMulLog (P.law κ 1) +
    Real.negMulLog (P.law κ 2) + Real.negMulLog (P.law κ 3) + Real.negMulLog (P.law κ 4) := by
  unfold FinProb.entropy; simp [Fin.sum_univ_five]

lemma mi_WW' : mi P (fun ω => fW (κ ω)) (fun ω => fW' (κ ω)) = P.entropy (fun ω => fX (κ ω)) := by
  unfold mi
  rw [entropy_comp_inj P (fun b : Fin 5 => (fW b, fW' b)) pair_inj κ, entropy_W, entropy_W',
    entropy_κ, entropy_X]
  ring

/-- **No tree-cone layer on any finite probability space with four disjoint events of positive
probability** (here: the first four fibres of `κ : Ω → Fin 5`). -/
theorem tree_no_go_four_atoms {c : ℝ} (T : TreeConeLayer P c)
    (h0 : 0 < P.law κ 0) (h1 : 0 < P.law κ 1) (h2 : 0 < P.law κ 2) (h3 : 0 < P.law κ 3) :
    c = 0 := by
  have hs := sum_law P κ
  simp only [Fin.sum_univ_five] at hs
  have h4 := law_nonneg' P κ 4
  have nn : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ Real.negMulLog x := fun x a b => Real.negMulLog_nonneg a b
  have HX0 : 0 < P.entropy (fun ω => fX (κ ω)) := by
    rw [entropy_X]
    have := nml_pos (x := P.law κ 0 + P.law κ 1) (by linarith) (by linarith)
    have := nn (P.law κ 2 + P.law κ 3) (by linarith) (by linarith)
    have := nn (P.law κ 4) h4 (by linarith)
    linarith
  apply tree_no_go_square T (fun ω => fX (κ ω)) (fun ω => fW (κ ω)) (fun ω => fW' (κ ω)) κ
    gW gW' fW fW' (fun ω => fX_gW _) (fun ω => fX_gW' _) (fun _ => rfl) (fun _ => rfl) HX0
  · rw [entropy_X, entropy_W]
    have := nml_subadd h2 h3; linarith
  · rw [entropy_X, entropy_W']
    have := nml_subadd h0 h1; linarith
  · rw [entropy_κ]
    have := nml_pos h0 (by linarith)
    have := nn _ h1.le (by linarith); have := nn _ h2.le (by linarith)
    have := nn _ h3.le (by linarith); have := nn _ h4 (by linarith)
    linarith
  · exact mi_WW' P κ

end four_atoms

/-! ### 3. Uniform `ℤ/m`, every `m ≥ 4` (prime or composite) -/

/-- The block code `n ↦ n` for `n < 4`, `n ↦ R` otherwise. -/
def blk (m : ℕ) (n : ZMod m) : Fin 5 := if h : n.val < 4 then ⟨n.val, by omega⟩ else 4

lemma law_blk_pos (m : ℕ) [NeZero m] (hm : 4 ≤ m) (i : Fin 5) (hi : i.val < 4) :
    0 < (FinProb.uniform (ZMod m)).law (blk m) i := by
  unfold FinProb.law
  have hval : ((i.val : ℕ) : ZMod m).val = i.val := by
    rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  have hk : blk m ((i.val : ℕ) : ZMod m) = i := by
    unfold blk; simp only [hval, hi, dite_true]
  have hw : ∀ ω, 0 ≤ (if blk m ω = i then (FinProb.uniform (ZMod m)).w ω else 0) := fun ω => by
    split_ifs <;> simp [(FinProb.uniform (ZMod m)).nonneg ω]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun ω _ => hw ω)
    (Finset.mem_univ ((i.val : ℕ) : ZMod m)))
  simp only [hk, ite_true]
  simp only [FinProb.uniform, ZMod.card]
  have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  positivity

/-- **No tree-cone layer on uniform `ℤ/m` for any `m ≥ 4`**, prime or composite.
(At `m = 3` the tripod cone is a layer: `ConeLayer.zmod3_tripod`.) -/
theorem zmod_tree_no_go (m : ℕ) [NeZero m] (hm : 4 ≤ m) {c : ℝ}
    (T : TreeConeLayer (FinProb.uniform (ZMod m)) c) : c = 0 := tree_no_go_four_atoms _ (blk m) T (law_blk_pos m hm 0 (by decide))
    (law_blk_pos m hm 1 (by decide)) (law_blk_pos m hm 2 (by decide))
    (law_blk_pos m hm 3 (by decide))

/-- The five-point instance: the prime level `ℤ/5` has no tree-cone layer. -/
theorem zmod5_tree_no_go {c : ℝ} (T : TreeConeLayer (FinProb.uniform (ZMod 5)) c) : c = 0 :=
  zmod_tree_no_go 5 (by norm_num) T

/-! ### 4. Forced angles; chains of four with entropies `h, 2h, 3h, 4h` are not tree-like -/

/-- On a comparable pair the angle is forced: `d X Y = arccos √(H X / H Y)`. -/
lemma tree_forced {P : FinProb Ω} {c : ℝ} (T : TreeConeLayer P c) (hc : 0 < c)
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β) (g : β → α) (hg : ∀ ω, X ω = g (Y ω))
    (hX : 0 < P.entropy X) (hY : 0 < P.entropy Y) :
    T.d X Y = arccos √(P.entropy X / P.entropy Y) := by
  obtain ⟨t0, tπ⟩ := min_pi_mem _ (T.d_nonneg X Y)
  have u := angle_le_of_chain hc hX hY t0 tπ (T.chain X Y g hg)
  have l := angle_ge_of_B hc hX hY t0 tπ (T.thmB X Y)
  rw [mi_of_fun P X Y g hg] at l
  rw [div_sqrt_mul hX hY] at u l
  have hlt : arccos √(P.entropy X / P.entropy Y) < π :=
    arccos_lt_pi'' (by linarith [Real.sqrt_nonneg (P.entropy X / P.entropy Y)])
  have hm : min (T.d X Y) π = T.d X Y := by
    rcases min_cases (T.d X Y) π with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact hm
    · linarith
  rw [hm] at u l; linarith

lemma arccos_half' : arccos (1 / 2) = π / 3 := by
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [pi_pos])]
lemma arccos_s3 : arccos (√3 / 2) = π / 6 := by
  rw [← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [pi_pos])]
lemma arccos_s2 : arccos (√2 / 2) = π / 4 := by
  rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [pi_pos])]

lemma arccos_sqrt_third : arccos √(1 / 3) = π / 2 - arccos √(2 / 3) := by
  rw [Real.arccos_eq_arcsin (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
    Real.arcsin_eq_pi_div_two_sub_arccos]; norm_num

lemma theta_lt : arccos √(2 / 3) < 5 * π / 24 := by
  set θ := arccos √(2 / 3) with hθ
  have hs0 : 0 ≤ √(2 / 3 : ℝ) := Real.sqrt_nonneg _
  have hs1 : √(2 / 3 : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθ2 : θ ≤ π / 2 := Real.arccos_le_pi_div_two.mpr hs0
  have hc2 : cos (2 * θ) = 1 / 3 := by
    rw [Real.cos_two_mul, hθ, Real.cos_arccos (by linarith) hs1, Real.sq_sqrt (by norm_num)]
    norm_num
  by_contra hge
  push Not at hge
  have hcos : cos (2 * θ) ≤ cos (5 * π / 12) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have h512 : cos (5 * π / 12) = sin (π / 12) := by
    rw [← Real.cos_pi_div_two_sub]; ring_nf
  have hsin : sin (π / 12) < π / 12 := Real.sin_lt (by positivity)
  have := Real.pi_lt_d2
  linarith

/-- **Four-step chains are not tree-like.**  If `X₁ ← X₂ ← X₃ ← X₄` (each a function of the
next) have entropies `h, 2h, 3h, 4h`, `h > 0`, no tree-cone layer exists.  (Instance: the coset
chain `ℤ/p⁴ → ℤ/p³ → ℤ/p² → ℤ/p`, entropies `j log p`.)  The forced distances are
`π/4, arccos √(1/3), π/3, arccos √(2/3), π/4, π/6`, and `d₁₃ + d₂₄` is the strict maximum. -/
theorem chain4_tree_no_go {P : FinProb Ω} {c : ℝ} (T : TreeConeLayer P c)
    {α₁ α₂ α₃ α₄ : Type} [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    [Fintype α₃] [DecidableEq α₃] [Fintype α₄] [DecidableEq α₄]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (X₃ : Ω → α₃) (X₄ : Ω → α₄)
    (f₁ : α₂ → α₁) (f₂ : α₃ → α₂) (f₃ : α₄ → α₃)
    (h₁ : ∀ ω, X₁ ω = f₁ (X₂ ω)) (h₂ : ∀ ω, X₂ ω = f₂ (X₃ ω)) (h₃ : ∀ ω, X₃ ω = f₃ (X₄ ω))
    {h : ℝ} (hh : 0 < h) (e₁ : P.entropy X₁ = h) (e₂ : P.entropy X₂ = 2 * h)
    (e₃ : P.entropy X₃ = 3 * h) (e₄ : P.entropy X₄ = 4 * h) : c = 0 := by
  by_contra hc0
  have hc : 0 < c := lt_of_le_of_ne T.c_nonneg (Ne.symm hc0)
  have p1 : 0 < P.entropy X₁ := by rw [e₁]; exact hh
  have p2 : 0 < P.entropy X₂ := by rw [e₂]; positivity
  have p3 : 0 < P.entropy X₃ := by rw [e₃]; positivity
  have p4 : 0 < P.entropy X₄ := by rw [e₄]; positivity
  have d12 := tree_forced T hc X₁ X₂ f₁ h₁ p1 p2
  have d13 := tree_forced T hc X₁ X₃ (fun z => f₁ (f₂ z)) (fun ω => by rw [h₁, h₂]) p1 p3
  have d14 := tree_forced T hc X₁ X₄ (fun z => f₁ (f₂ (f₃ z))) (fun ω => by rw [h₁, h₂, h₃]) p1 p4
  have d23 := tree_forced T hc X₂ X₃ f₂ h₂ p2 p3
  have d24 := tree_forced T hc X₂ X₄ (fun z => f₂ (f₃ z)) (fun ω => by rw [h₂, h₃]) p2 p4
  have d34 := tree_forced T hc X₃ X₄ f₃ h₃ p3 p4
  rw [e₁, e₂] at d12; rw [e₁, e₃] at d13; rw [e₁, e₄] at d14
  rw [e₂, e₃] at d23; rw [e₂, e₄] at d24; rw [e₃, e₄] at d34
  have hne : h ≠ 0 := hh.ne'
  have r12 : h / (2 * h) = 1 / 2 := by field_simp
  have r13 : h / (3 * h) = 1 / 3 := by field_simp
  have r14 : h / (4 * h) = 1 / 4 := by field_simp
  have r23 : 2 * h / (3 * h) = 2 / 3 := by field_simp
  have r24 : 2 * h / (4 * h) = 1 / 2 := by field_simp; ring
  have r34 : 3 * h / (4 * h) = 3 / 4 := by field_simp
  rw [r12] at d12; rw [r13] at d13; rw [r14] at d14; rw [r23] at d23; rw [r24] at d24
  rw [r34] at d34
  have q4 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have q34 : √(3 / 4 : ℝ) = √3 / 2 := by
    rw [show (3 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have q2 : √(1 / 2 : ℝ) = √2 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [q4, arccos_half'] at d14
  rw [q34, arccos_s3] at d34
  rw [q2, arccos_s2] at d12 d24
  rw [arccos_sqrt_third] at d13
  have hθ := theta_lt
  have hθ0 : 0 ≤ arccos √(2 / 3) := Real.arccos_nonneg _
  have hθ2 : arccos √(2 / 3) < π / 3 := by
    have : arccos √(2 / 3) ≤ π / 2 := Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)
    have := Real.pi_pos
    linarith
  have fp := T.four_point X₁ X₃ X₂ X₄
  rw [T.symm X₃ X₂] at fp
  have hm : max (T.d X₁ X₂ + T.d X₃ X₄) (T.d X₁ X₄ + T.d X₂ X₃) < T.d X₁ X₃ + T.d X₂ X₄ := by
    apply max_lt <;> nlinarith [Real.pi_pos]
  linarith

/-! ### 5. The pair law in an abstract metric-cone layer -/

/-- A layer in the Euclidean cone over a metric space (only the triangle inequality is used):
pairing `c √(H H') cos (min d π)`, norm `c·H`, Theorem B, chain. -/
structure MetricConeLayer (P : FinProb Ω) (c : ℝ) where
  d : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
    (Ω → α) → (Ω → β) → ℝ
  d_nonneg : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β), 0 ≤ d X Y
  symm : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β), d X Y = d Y X
  triangle : ∀ {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ),
    d X Z ≤ d X Y + d Y Z
  c_nonneg : 0 ≤ c
  thmB : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β),
    c * √(P.entropy X * P.entropy Y) * cos (min (d X Y) π) ≤ c * mi P X Y
  chain : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β) (g : β → α), (∀ ω, X ω = g (Y ω)) →
    c * P.entropy X ≤ c * √(P.entropy X * P.entropy Y) * cos (min (d X Y) π)

lemma metric_forced {P : FinProb Ω} {c : ℝ} (M : MetricConeLayer P c) (hc : 0 < c)
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β) (g : β → α) (hg : ∀ ω, X ω = g (Y ω))
    (hX : 0 < P.entropy X) (hY : 0 < P.entropy Y) :
    M.d X Y = arccos √(P.entropy X / P.entropy Y) := by
  obtain ⟨t0, tπ⟩ := min_pi_mem _ (M.d_nonneg X Y)
  have u := angle_le_of_chain hc hX hY t0 tπ (M.chain X Y g hg)
  have l := angle_ge_of_B hc hX hY t0 tπ (M.thmB X Y)
  rw [mi_of_fun P X Y g hg] at l
  rw [div_sqrt_mul hX hY] at u l
  have hlt : arccos √(P.entropy X / P.entropy Y) < π :=
    arccos_lt_pi'' (by linarith [Real.sqrt_nonneg (P.entropy X / P.entropy Y)])
  have hm : min (M.d X Y) π = M.d X Y := by
    rcases min_cases (M.d X Y) π with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact hm
    · linarith
  rw [hm] at u l; linarith

/-- `arccos √(a/(a+b)) + arccos √(b/(a+b)) = π/2`. -/
lemma arccos_pair (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    arccos √(a / (a + b)) + arccos √(b / (a + b)) = π / 2 := by
  have hab : 0 < a + b := by linarith
  rw [Real.arccos_eq_arcsin (Real.sqrt_nonneg (b / (a + b))), Real.sq_sqrt (by positivity),
    Real.arcsin_eq_pi_div_two_sub_arccos]
  have : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
  rw [this]; ring

/-- **Pair law (angle form).**  Let `X ⊥ Y` (`I(X;Y) = 0`), both functions of `J` with
`H J = H X + H Y` (e.g. `J = (X,Y)`).  In any metric-cone layer with `c > 0`:
`d(X,J) = arctan-angle`, `d(J,Y)` likewise, `d(X,Y) = π/2 = d(X,J) + d(J,Y)` (so `J` lies on a
geodesic from `X` to `Y`), and in the flat quarter-plane spanned by `v_X, v_Y` the point at
angle `d(X,J)` and norm `√(c H J)` has coordinates `(√(c H X), √(c H Y))`, i.e. it is
`v_X + v_Y`.  In a CAT(0) cone (geodesics of length `< π` unique, sectors over them flat) this
is `v_{X∨Y} = v_X ∔ v_Y`. -/
theorem pair_law {P : FinProb Ω} {c : ℝ} (M : MetricConeLayer P c) (hc : 0 < c)
    {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (X : Ω → α) (Y : Ω → β) (J : Ω → γ) (gX : γ → α) (gY : γ → β)
    (hX : ∀ ω, X ω = gX (J ω)) (hY : ∀ ω, Y ω = gY (J ω))
    (hX0 : 0 < P.entropy X) (hY0 : 0 < P.entropy Y)
    (hJ : P.entropy J = P.entropy X + P.entropy Y) (hI : mi P X Y = 0) :
    min (M.d X Y) π = π / 2 ∧ M.d X J + M.d J Y = π / 2 ∧
    √(c * P.entropy J) * cos (M.d X J) = √(c * P.entropy X) ∧
    √(c * P.entropy J) * sin (M.d X J) = √(c * P.entropy Y) := by
  have hJ0 : 0 < P.entropy J := by rw [hJ]; linarith
  have dXJ := metric_forced M hc X J gX hX hX0 hJ0
  have dYJ := metric_forced M hc Y J gY hY hY0 hJ0
  rw [M.symm Y J] at dYJ
  have hsum : M.d X J + M.d J Y = π / 2 := by
    rw [dXJ, dYJ, hJ]; exact arccos_pair _ _ hX0 hY0
  obtain ⟨t0, tπ⟩ := min_pi_mem _ (M.d_nonneg X Y)
  have l := angle_ge_of_B hc hX0 hY0 t0 tπ (M.thmB X Y)
  rw [hI, zero_div, Real.arccos_zero] at l
  have tri := M.triangle X J Y
  refine ⟨le_antisymm (by linarith [min_le_left (M.d X Y) π]) l, hsum, ?_, ?_⟩
  · have hq : 0 ≤ √(P.entropy X / P.entropy J) := Real.sqrt_nonneg _
    have hq1 : √(P.entropy X / P.entropy J) ≤ 1 :=
      Real.sqrt_le_one.mpr ((div_le_one hJ0).mpr (by rw [hJ]; linarith))
    rw [dXJ, Real.cos_arccos (by linarith) hq1, ← Real.sqrt_mul (by positivity),
      show c * P.entropy J * (P.entropy X / P.entropy J) = c * P.entropy X by field_simp]
  · rw [dXJ, Real.sin_arccos, Real.sq_sqrt (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [hJ]; field_simp; ring

/-! ### 6. Prime levels: no independent pair of non-trivial variables -/

lemma law_uniform_card (p : ℕ) [NeZero p] {α : Type*} [DecidableEq α] (X : ZMod p → α) (a : α) :
    (FinProb.uniform (ZMod p)).law X a =
      ((Finset.univ.filter fun ω => X ω = a).card : ℝ) / p := by
  unfold FinProb.law
  simp only [FinProb.uniform, ZMod.card]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- At a prime level `p` two non-constant variables on uniform `ℤ/p` are never independent:
`p · |A ∩ B| = |A| · |B|` is impossible for proper non-empty blocks.  So the pair law (and the
branching it forces at `D`) has no instance at prime levels. -/
theorem prime_no_indep (p : ℕ) [hp : Fact p.Prime] {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : ZMod p → α) (Y : ZMod p → β) (x₁ x₂ y₁ y₂ : ZMod p)
    (hX : X x₁ ≠ X x₂) (hY : Y y₁ ≠ Y y₂) :
    ¬ (FinProb.uniform (ZMod p)).Indep X Y := by
  intro hind
  -- choose blocks A ∋ ω₀, B ∋ ω₀ through a common point
  have key : ∀ ω₀ : ZMod p, ∃ x y : ZMod p, X x ≠ X ω₀ ∧ Y y ≠ Y ω₀ := by
    intro ω₀
    refine ⟨if X x₁ = X ω₀ then x₂ else x₁, if Y y₁ = Y ω₀ then y₂ else y₁, ?_, ?_⟩
    · split_ifs with h
      · intro h'; exact hX (h.trans h'.symm)
      · exact h
    · split_ifs with h
      · intro h'; exact hY (h.trans h'.symm)
      · exact h
  obtain ⟨x, y, hx, hy⟩ := key 0
  set a := X 0; set b := Y 0
  have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hi := hind a b
  rw [law_uniform_card, law_uniform_card] at hi
  have hjoint : (∑ ω, if X ω = a ∧ Y ω = b then (FinProb.uniform (ZMod p)).w ω else 0) =
      ((Finset.univ.filter fun ω => X ω = a ∧ Y ω = b).card : ℝ) / p := by
    simp only [FinProb.uniform, ZMod.card]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hjoint] at hi
  set A := (Finset.univ.filter fun ω => X ω = a).card
  set B := (Finset.univ.filter fun ω => Y ω = b).card
  set C := (Finset.univ.filter fun ω => X ω = a ∧ Y ω = b).card
  have hnat : p * C = A * B := by
    have : (p : ℝ) * C = A * B := by field_simp at hi; linarith
    exact_mod_cast this
  have hdvd : p ∣ A * B := ⟨C, hnat.symm⟩
  have hA : 0 < A ∧ A < p := by
    constructor
    · exact Finset.card_pos.mpr ⟨0, by simp [a]⟩
    · have : (Finset.univ.filter fun ω => X ω = a) ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
          have : x ∈ (Finset.univ.filter fun ω => X ω = a) := by rw [h]; simp
          simp at this; exact hx this⟩
      have := Finset.card_lt_card this
      simpa [ZMod.card] using this
  have hB : 0 < B ∧ B < p := by
    constructor
    · exact Finset.card_pos.mpr ⟨0, by simp [b]⟩
    · have : (Finset.univ.filter fun ω => Y ω = b) ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
          have : y ∈ (Finset.univ.filter fun ω => Y ω = b) := by rw [h]; simp
          simp at this; exact hy this⟩
      have := Finset.card_lt_card this
      simpa [ZMod.card] using this
  rcases (Nat.Prime.dvd_mul hp.out).mp hdvd with h | h
  · exact absurd (Nat.le_of_dvd hA.1 h) (by omega)
  · exact absurd (Nat.le_of_dvd hB.1 h) (by omega)

end AdelesModPrimes.PrimeLevelCone

#print axioms AdelesModPrimes.PrimeLevelCone.tree_no_go_square
#print axioms AdelesModPrimes.PrimeLevelCone.tree_no_go_four_atoms
#print axioms AdelesModPrimes.PrimeLevelCone.zmod_tree_no_go
#print axioms AdelesModPrimes.PrimeLevelCone.zmod5_tree_no_go
#print axioms AdelesModPrimes.PrimeLevelCone.chain4_tree_no_go
#print axioms AdelesModPrimes.PrimeLevelCone.pair_law
#print axioms AdelesModPrimes.PrimeLevelCone.prime_no_indep
