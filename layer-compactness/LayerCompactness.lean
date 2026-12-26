/-
Lead 1 (Dec 26): compactness in place of the generalised limit (Banach mean / Hahn–Banach extension).

Abstract setting of Sernau's `Filter.exists_isGeneralizedLimit_nonneg_invariant`, as used in
`New.Model.Gaussian.ProductFormula.InvariantMean`: a filter `l` on an index set `I` (rank families at
small scale `t → 0`), observables `F k : I → ℝ` bounded along `l` (slopes), and an additive monoid `C` of
functions each frequently at least `b` (functions dominating Hadamard slacks).

Result: values `x k` for the observables that are limit points of *finite averages of actual
observations*, supported eventually along `l`, which (i) respect every linear relation the observables
satisfy eventually (in particular every relation that holds in the limit `t → 0`), and (ii) make every
bounded member of `C` that is an affine combination of observables nonnegative. No linear functional on
all functions, no Hahn–Banach extension; the tools are a finite-dimensional separation (minimax) and
Tychonoff.
-/
import Mathlib

open Filter Set Finset

noncomputable section

namespace LayerCompactness

variable {I : Type*}

/-- A finitely supported probability on a set `E`: finitely many points of `E` with weights. -/
structure FinProb (E : Set I) where
  n : ℕ
  p : Fin n → I
  w : Fin n → ℝ
  nonneg : ∀ j, 0 ≤ w j
  sum_one : ∑ j, w j = 1
  mem : ∀ j, p j ∈ E

namespace FinProb
variable {E E' : Set I}

/-- The average of a function. -/
def avg (ν : FinProb E) (f : I → ℝ) : ℝ := ∑ j, ν.w j * f (ν.p j)

/-- Shrink the support claim to a larger set. -/
def mono (ν : FinProb E) (h : E ⊆ E') : FinProb E' := ⟨ν.n, ν.p, ν.w, ν.nonneg, ν.sum_one, fun j => h (ν.mem j)⟩

@[simp] theorem avg_mono (ν : FinProb E) (h : E ⊆ E') (f : I → ℝ) : (ν.mono h).avg f = ν.avg f := rfl

theorem avg_const (ν : FinProb E) (a : ℝ) : ν.avg (fun _ => a) = a := by
  simp [avg, ← Finset.sum_mul, ν.sum_one]

theorem avg_add (ν : FinProb E) (f g : I → ℝ) : ν.avg (f + g) = ν.avg f + ν.avg g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

theorem avg_smul (ν : FinProb E) (a : ℝ) (f : I → ℝ) : ν.avg (a • f) = a * ν.avg f := by
  simp only [avg, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem avg_sum {κ : Type*} (ν : FinProb E) (s : Finset κ) (f : κ → I → ℝ) :
    ν.avg (fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, ν.avg (f k) := by
  simp only [avg, Finset.mul_sum]; exact Finset.sum_comm

theorem avg_le (ν : FinProb E) {f : I → ℝ} {a : ℝ} (h : ∀ i ∈ E, f i ≤ a) : ν.avg f ≤ a := by
  calc ν.avg f ≤ ∑ j, ν.w j * a := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _ (ν.mem j)) (ν.nonneg j)
    _ = a := by rw [← Finset.sum_mul, ν.sum_one, one_mul]

theorem le_avg (ν : FinProb E) {f : I → ℝ} {a : ℝ} (h : ∀ i ∈ E, a ≤ f i) : a ≤ ν.avg f := by
  calc a = ∑ j, ν.w j * a := by rw [← Finset.sum_mul, ν.sum_one, one_mul]
    _ ≤ ν.avg f := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _ (ν.mem j)) (ν.nonneg j)

theorem avg_congr (ν : FinProb E) {f g : I → ℝ} (h : ∀ i ∈ E, f i = g i) : ν.avg f = ν.avg g :=
  Finset.sum_congr rfl fun j _ => by rw [h _ (ν.mem j)]

theorem abs_avg_le (ν : FinProb E) {f : I → ℝ} {B : ℝ} (h : ∀ i ∈ E, |f i| ≤ B) : |ν.avg f| ≤ B :=
  abs_le.2 ⟨ν.le_avg fun i hi => (abs_le.1 (h i hi)).1, ν.avg_le fun i hi => (abs_le.1 (h i hi)).2⟩

end FinProb

variable {l : Filter I}

/-- **Minimax step.** Finitely many members of an additive monoid `C` whose members are all frequently
at least `b`, bounded on a set `E ∈ l`, have a common finite average on `E` that is at least `-ε`. -/
theorem exists_finProb_le_avg (C : AddSubmonoid (I → ℝ)) {b : ℝ} (hC : ∀ c ∈ C, ∃ᶠ i in l, b ≤ c i)
    {J : Type*} [Fintype J] [DecidableEq J] (c : J → I → ℝ) (hcC : ∀ j, c j ∈ C) {B : ℝ} {E : Set I} (hE : E ∈ l)
    (hB : ∀ i ∈ E, ∀ j, |c j i| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : FinProb E, ∀ j, -ε ≤ ν.avg (c j) := by
  classical
  by_contra hno
  simp only [not_exists, not_forall, not_le] at hno
  -- `E` is nonempty: `0 ∈ C` is frequently at least `b`
  obtain ⟨i₀, -, hi₀⟩ := ((hC 0 (zero_mem C)).and_eventually hE).exists
  let φ : I → (J → ℝ) := fun i j => c j i
  let O : Set (J → ℝ) := {y | ∀ j, -ε < y j}
  have convO : Convex ℝ O := fun y hy z hz a b' ha hb hab j => by
    have h1 := hy j; have h2 := hz j
    show -ε < a * y j + b' * z j
    rcases ha.eq_or_lt with h | h
    · subst h; simp at hab; subst hab; simpa using h2
    · nlinarith [mul_pos h (show 0 < y j + ε by linarith), mul_nonneg hb (show 0 ≤ z j + ε by linarith)]
  have openO : IsOpen O := by
    have : O = ⋂ j, {y : J → ℝ | -ε < y j} := by ext y; simp [O]
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have disj : Disjoint O (convexHull ℝ (φ '' E)) := by
    refine Set.disjoint_left.2 fun y hyO hyK => ?_
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hyK
    choose q hqE hq using fun i => (hz i)
    let e := Fintype.equivFin ι
    let ν : FinProb E := ⟨Fintype.card ι, fun k => q (e.symm k), fun k => w (e.symm k), fun k => hw0 _,
      by rw [Equiv.sum_comp e.symm w]; exact hw1, fun k => hqE _⟩
    obtain ⟨j, hj⟩ := hno ν
    have : ν.avg (c j) = y j := by
      rw [← hsum]
      simp only [FinProb.avg, ν, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Equiv.sum_comp e.symm (fun i => w i * c j (q i))]
      exact Finset.sum_congr rfl fun i _ => by rw [← hq i]
    linarith [hyO j]
  obtain ⟨f, u, hfO, hfK⟩ := geometric_hahn_banach_open convO openO (convex_convexHull ℝ _) disj
  let w : J → ℝ := fun j => f (fun k => if j = k then 1 else 0)
  have hf : ∀ y, f y = ∑ j, y j * w j := fun y => by
    have := LinearMap.pi_apply_eq_sum_univ (f : (J → ℝ) →ₗ[ℝ] ℝ) y
    simpa [w, smul_eq_mul] using this
  have hu : 0 < u := by
    have := hfO 0 (fun j => by simp [hε]); simpa [hf] using this
  have hwK : ∀ i ∈ E, u ≤ ∑ j, c j i * w j := fun i hi => by
    have := hfK (φ i) (subset_convexHull ℝ _ ⟨i, hi, rfl⟩); simpa [hf, φ] using this
  have hw_nonpos : ∀ j, w j ≤ 0 := fun j => by
    by_contra hpos; push_neg at hpos
    set s : ℝ := (|u| + 1) / w j
    have hs : 0 ≤ s := div_nonneg (by positivity) hpos.le
    have hy : (fun k => if j = k then s else 0) ∈ O := fun k => by
      by_cases h : j = k <;> simp [h] <;> linarith
    have := hfO _ hy
    rw [hf] at this
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    have : s * w j = |u| + 1 := by simp only [s]; field_simp
    linarith [le_abs_self u]
  set W := ∑ j, -w j with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => neg_nonneg.2 (hw_nonpos j)
  have hWpos : 0 < W := by
    rcases hW0.lt_or_eq with h | h
    · exact h
    exfalso
    have hz : ∀ j, w j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => neg_nonneg.2 (hw_nonpos j))).1 h.symm j (mem_univ _)
      linarith
    have := hwK i₀ hi₀; simp [hz] at this; linarith
  have hεW : ε * W ≤ u := by
    refine le_of_forall_pos_lt_add fun η hη => ?_
    have hy : (fun _ => -ε + η / W) ∈ O := fun k => by have : 0 < η / W := div_pos hη hWpos; linarith
    have := hfO _ hy
    rw [hf] at this
    have e1 : ∑ j : J, (-ε + η / W) * w j = -((-ε + η / W) * W) := by
      rw [hW, Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1] at this
    have : (η / W) * W = η := div_mul_cancel₀ η hWpos.ne'
    nlinarith
  -- normalised weights `v`: on `E`, `∑ v_j c_j ≤ -ε`
  let v : J → ℝ := fun j => -w j / W
  have hv0 : ∀ j, 0 ≤ v j := fun j => div_nonneg (neg_nonneg.2 (hw_nonpos j)) hW0
  have hvE : ∀ i ∈ E, ∑ j, v j * c j i ≤ -ε := fun i hi => by
    have h1 := hwK i hi
    have e1 : ∑ j, v j * c j i = -(∑ j, c j i * w j) / W := by
      simp only [v, Finset.sum_div, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, div_le_iff₀ hWpos]; nlinarith
  -- integer weights by rounding up
  obtain ⟨N, hN⟩ := exists_nat_gt ((Fintype.card J * B + 1) / ε)
  have hNε : (Fintype.card J : ℝ) * B + 1 < N * ε := by rwa [div_lt_iff₀ hε] at hN
  let n : J → ℕ := fun j => ⌈(N : ℝ) * v j⌉₊
  let g : I → ℝ := ∑ j, n j • c j
  have hgC : g ∈ C := sum_mem fun j _ => nsmul_mem (hcC j) _
  have hgE : ∀ i ∈ E, g i < -1 := fun i hi => by
    have hg : g i = ∑ j, ((N : ℝ) * v j + ((n j : ℝ) - N * v j)) * c j i := by
      simp [g, Finset.sum_apply, nsmul_eq_mul]
    have hr : ∀ j, ((n j : ℝ) - N * v j) * c j i ≤ B := fun j => by
      have h0 : 0 ≤ (n j : ℝ) - N * v j := sub_nonneg.2 (Nat.le_ceil _)
      have h1 : (n j : ℝ) - N * v j ≤ 1 := by
        have := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg N) (hv0 j)); linarith
      calc ((n j : ℝ) - N * v j) * c j i ≤ ((n j : ℝ) - N * v j) * |c j i| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) h0
        _ ≤ 1 * |c j i| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ B := by rw [one_mul]; exact hB i hi j
    have hsplit : ∑ j, ((N : ℝ) * v j + ((n j : ℝ) - N * v j)) * c j i =
        N * ∑ j, v j * c j i + ∑ j, ((n j : ℝ) - N * v j) * c j i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hsum : ∑ j, ((n j : ℝ) - N * v j) * c j i ≤ Fintype.card J * B := by
      calc _ ≤ ∑ _j : J, B := Finset.sum_le_sum fun j _ => hr j
        _ = Fintype.card J * B := by simp [Finset.sum_const, Finset.card_univ]
    have := hvE i hi
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [hg, hsplit]; nlinarith
  -- `k • g ∈ C` is frequently at least `b`, but eventually below `-k < b`
  set k : ℕ := ⌈|b|⌉₊ + 1
  have hk : |b| < k := by
    have := Nat.le_ceil |b|; simp only [k, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨i, hbi, hiE⟩ := ((hC _ (nsmul_mem hgC k)).and_eventually hE).exists
  have hgi := hgE i hiE
  have : (k • g) i = k * g i := by simp [nsmul_eq_mul]
  rw [this] at hbi
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (abs_nonneg b) hk
  nlinarith [neg_abs_le b]

/-! ### Compactness: limit points of finite averages -/

variable {Kx : Type*} (F : Kx → I → ℝ) (Bd : Kx → ℝ) (C : AddSubmonoid (I → ℝ))

variable (l) in
/-- One finite batch of requirements: a set of the filter, finitely many observables to pin, a
tolerance, and finitely many members of `C` (bounded along `l`) whose averages must be `≥ -ε`. -/
structure Datum where
  E : Set I
  hE : E ∈ l
  s : Finset Kx
  ε : ℝ
  hε : 0 < ε
  m : ℕ
  c : Fin m → I → ℝ
  hc : ∀ j, c j ∈ C
  Bc : ℝ
  hBc : ∀ᶠ i in l, ∀ j, |c j i| ≤ Bc

namespace Datum
variable {F Bd C}

/-- Where a datum's averages may be taken: inside `E`, where the pinned observables and the
constraints are bounded. -/
def good (d : Datum l (Kx := Kx) C) : Set I :=
  d.E ∩ {i | ∀ k ∈ d.s, |F k i| ≤ Bd k} ∩ {i | ∀ j, |d.c j i| ≤ d.Bc}

theorem good_mem (hF : ∀ k, ∀ᶠ i in l, |F k i| ≤ Bd k) (d : Datum l (Kx := Kx) C) :
    d.good (F := F) (Bd := Bd) ∈ l :=
  inter_mem (inter_mem d.hE ((Filter.eventually_all_finset d.s).2 fun k _ => hF k)) d.hBc

/-- The value vectors realised by a finite average meeting the datum. -/
def A (d : Datum l (Kx := Kx) C) : Set (Kx → ℝ) :=
  {x | ∃ ν : FinProb (d.good (F := F) (Bd := Bd)), (∀ k ∈ d.s, x k = ν.avg (F k)) ∧ ∀ j, -d.ε ≤ ν.avg (d.c j)}

end Datum

/-- **Compactness replaces the generalised limit.** There is a value vector `x`, with `|x k| ≤ |B k|`,
that lies in the closure of the averages meeting *every* datum. -/
theorem exists_values {b : ℝ} (hC : ∀ c ∈ C, ∃ᶠ i in l, b ≤ c i)
    (hF : ∀ k, ∀ᶠ i in l, |F k i| ≤ Bd k) :
    ∃ x : Kx → ℝ, (∀ k, |x k| ≤ |Bd k|) ∧ ∀ d : Datum l (Kx := Kx) C, x ∈ closure (d.A (F := F) (Bd := Bd)) := by
  classical
  let X : Set (Kx → ℝ) := Set.univ.pi fun k => Icc (-|Bd k|) (|Bd k|)
  have hX : IsCompact X := isCompact_univ_pi fun k => isCompact_Icc
  have hfin : ∀ u : Finset (Datum l (Kx := Kx) C),
      (X ∩ ⋂ d ∈ u, closure (d.A (F := F) (Bd := Bd))).Nonempty := by
    intro u
    -- one finite average meets finitely many data at once
    let E : Set I := ⋂ d ∈ u, d.good (F := F) (Bd := Bd)
    have hE : E ∈ l := (Filter.biInter_finset_mem u).2 fun d _ => d.good_mem hF
    let S : Finset Kx := u.biUnion fun d => d.s
    let ε : ℝ := 1 / (1 + ∑ d ∈ u, 1 / d.ε)
    have hsum0 : 0 ≤ ∑ d ∈ u, 1 / d.ε := Finset.sum_nonneg fun d _ => (one_div_pos.2 d.hε).le
    have hε : 0 < ε := one_div_pos.2 (by linarith)
    have hεd : ∀ d ∈ u, ε ≤ d.ε := fun d hd => by
      have h1 : 1 / d.ε ≤ ∑ d ∈ u, 1 / d.ε := Finset.single_le_sum (f := fun d : Datum l (Kx := Kx) C => 1 / d.ε)
        (fun d _ => (one_div_pos.2 d.hε).le) hd
      have : 1 / d.ε ≤ 1 + ∑ d ∈ u, 1 / d.ε := by linarith
      calc ε = 1 / (1 + ∑ d ∈ u, 1 / d.ε) := rfl
        _ ≤ 1 / (1 / d.ε) := one_div_le_one_div_of_le (one_div_pos.2 d.hε) this
        _ = d.ε := one_div_one_div _
    let J := Σ d : u, Fin d.1.m
    let c : J → I → ℝ := fun q => q.1.1.c q.2
    have hcC : ∀ q, c q ∈ C := fun q => q.1.1.hc q.2
    let B : ℝ := ∑ d ∈ u, |d.Bc|
    have hB : ∀ i ∈ E, ∀ q, |c q i| ≤ B := fun i hi q => by
      have hg := Set.mem_iInter₂.1 hi q.1.1 q.1.2
      calc |c q i| ≤ q.1.1.Bc := hg.2 q.2
        _ ≤ |q.1.1.Bc| := le_abs_self _
        _ ≤ B := Finset.single_le_sum (f := fun d : Datum l (Kx := Kx) C => |d.Bc|) (fun _ _ => abs_nonneg _) q.1.2
    obtain ⟨ν, hν⟩ := exists_finProb_le_avg C hC c hcC hE hB hε
    let x : Kx → ℝ := fun k => if k ∈ S then ν.avg (F k) else 0
    refine ⟨x, fun k _ => ?_, Set.mem_iInter₂.2 fun d hd => subset_closure ⟨ν.mono (Set.biInter_subset_of_mem hd),
      fun k hk => ?_, fun j => ?_⟩⟩
    · by_cases hk : k ∈ S
      · obtain ⟨d, hd, hks⟩ := Finset.mem_biUnion.1 hk
        have h : |ν.avg (F k)| ≤ Bd k := ν.abs_avg_le fun i hi => (Set.mem_iInter₂.1 hi d hd).1.2 k hks
        show (if k ∈ S then ν.avg (F k) else 0) ∈ Icc (-|Bd k|) (|Bd k|)
        rw [if_pos hk]
        exact abs_le.1 (h.trans (le_abs_self _))
      · show (if k ∈ S then ν.avg (F k) else 0) ∈ Icc (-|Bd k|) (|Bd k|)
        rw [if_neg hk]; exact ⟨neg_nonpos.2 (abs_nonneg _), abs_nonneg _⟩
    · have hkS : k ∈ S := Finset.mem_biUnion.2 ⟨d, hd, hk⟩
      show (if k ∈ S then ν.avg (F k) else 0) = ν.avg (F k)
      rw [if_pos hkS]
    · exact le_trans (neg_le_neg (hεd d hd)) (hν ⟨⟨d, hd⟩, j⟩)
  obtain ⟨x, hxX, hx⟩ := hX.inter_iInter_nonempty (fun d : Datum l (Kx := Kx) C => closure (d.A (F := F) (Bd := Bd)))
    (fun _ => isClosed_closure) hfin
  exact ⟨x, fun k => abs_le.2 (hxX k (mem_univ k)), fun d => Set.mem_iInter.1 hx d⟩

/-- What membership in all closures gives: for every datum, a finite average on `E` that pins the
chosen observables to within `ε` of `x` and keeps the constraints above `-ε`. -/
theorem approx {x : Kx → ℝ} (hx : ∀ d : Datum l (Kx := Kx) C, x ∈ closure (d.A (F := F) (Bd := Bd)))
    (d : Datum l (Kx := Kx) C) :
    ∃ ν : FinProb d.E, (∀ k ∈ d.s, |ν.avg (F k) - x k| < d.ε) ∧ ∀ j, -d.ε ≤ ν.avg (d.c j) := by
  let U : Set (Kx → ℝ) := ⋂ k ∈ d.s, {y | |y k - x k| < d.ε}
  have hU : IsOpen U := isOpen_biInter_finset fun k _ =>
    isOpen_lt (continuous_abs.comp ((continuous_apply k).sub continuous_const)) continuous_const
  have hxU : x ∈ U := Set.mem_iInter₂.2 fun k _ => by simp [d.hε]
  obtain ⟨y, hyU, ν, hνs, hνc⟩ := mem_closure_iff.1 (hx d) U hU hxU
  refine ⟨ν.mono fun i hi => hi.1.1, fun k hk => ?_, hνc⟩
  have := Set.mem_iInter₂.1 hyU k hk
  show |ν.avg (F k) - x k| < d.ε
  simpa [hνs k hk] using this

/-! ### The two properties a generalised limit was used for -/

variable {F Bd C}

/-- Averages of a linear combination are within `(∑ |a k|) ε` of the combination of the values. -/
theorem abs_sub_avg_le {E : Set I} {x : Kx → ℝ} (ν : FinProb E) {s : Finset Kx} (a : Kx → ℝ) {ε : ℝ}
    (hν : ∀ k ∈ s, |ν.avg (F k) - x k| < ε) :
    |∑ k ∈ s, a k * x k - ν.avg (fun i => ∑ k ∈ s, a k * F k i)| ≤ (∑ k ∈ s, |a k|) * ε := by
  have e : ν.avg (fun i => ∑ k ∈ s, a k * F k i) = ∑ k ∈ s, a k * ν.avg (F k) := by
    rw [FinProb.avg_sum]; exact Finset.sum_congr rfl fun k _ => by
      rw [show (fun i => a k * F k i) = a k • F k from rfl, FinProb.avg_smul]
  rw [e, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [← mul_sub, abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (hν k hk).le (abs_nonneg _)

private def datum0 {E : Set I} (hE : E ∈ l) (s : Finset Kx) {ε : ℝ} (hε : 0 < ε) : Datum l (Kx := Kx) C :=
  ⟨E, hE, s, ε, hε, 0, Fin.elim0, fun j => j.elim0, 0, Eventually.of_forall fun _ j => j.elim0⟩

/-- **(i) Relations that hold eventually hold for the values.** If a linear combination of
observables eventually lies in `[d₁, d₂]`, so does the same combination of the values. -/
theorem mem_Icc_of_eventually {x : Kx → ℝ} (hx : ∀ d : Datum l (Kx := Kx) C, x ∈ closure (d.A (F := F) (Bd := Bd)))
    {s : Finset Kx} (a : Kx → ℝ) {d₁ d₂ : ℝ} (h : ∀ᶠ i in l, ∑ k ∈ s, a k * F k i ∈ Icc d₁ d₂) :
    ∑ k ∈ s, a k * x k ∈ Icc d₁ d₂ := by
  set A := ∑ k ∈ s, |a k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have key : ∀ η > 0, d₁ ≤ ∑ k ∈ s, a k * x k + η ∧ ∑ k ∈ s, a k * x k ≤ d₂ + η := by
    intro η hη
    have hε : 0 < η / (A + 1) := div_pos hη (by linarith)
    obtain ⟨ν, hν, -⟩ := approx F Bd C hx (datum0 (C := C) h s hε)
    have h1 : |∑ k ∈ s, a k * x k - ν.avg (fun i => ∑ k ∈ s, a k * F k i)| ≤ A * (η / (A + 1)) :=
      abs_sub_avg_le ν a hν
    have h2 : A * (η / (A + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    have lo : d₁ ≤ ν.avg (fun i => ∑ k ∈ s, a k * F k i) := ν.le_avg fun i hi => hi.1
    have hi : ν.avg (fun i => ∑ k ∈ s, a k * F k i) ≤ d₂ := ν.avg_le fun i hi => hi.2
    have := abs_le.1 (h1.trans h2)
    constructor <;> linarith [this.1, this.2]
  exact ⟨le_of_forall_pos_le_add fun η hη => (key η hη).1,
    le_of_forall_pos_le_add fun η hη => (key η hη).2⟩

/-- In particular the values respect every limit `t → 0` of a linear combination of observables. -/
theorem eq_of_tendsto {x : Kx → ℝ} (hx : ∀ d : Datum l (Kx := Kx) C, x ∈ closure (d.A (F := F) (Bd := Bd)))
    {s : Finset Kx} (a : Kx → ℝ) {L : ℝ} (h : Tendsto (fun i => ∑ k ∈ s, a k * F k i) l (nhds L)) :
    ∑ k ∈ s, a k * x k = L := by
  refine eq_of_forall_dist_le fun δ hδ => ?_
  have := mem_Icc_of_eventually hx a (h.eventually (Icc_mem_nhds (sub_lt_self L hδ) (lt_add_of_pos_right L hδ)))
  rw [Real.dist_eq, abs_le]; constructor <;> linarith [this.1, this.2]

/-- **(ii) Members of `C` stay nonnegative.** A member of `C`, bounded along `l`, that eventually equals
an affine combination of observables has that combination of the values nonnegative. (In Sernau's
`InvariantMean`, `C` is generated by Hadamard slacks; this is Hadamard's bound for the values.) -/
theorem nonneg_of_mem {x : Kx → ℝ} (hx : ∀ d : Datum l (Kx := Kx) C, x ∈ closure (d.A (F := F) (Bd := Bd)))
    {c : I → ℝ} (hc : c ∈ C) {Bc : ℝ} (hBc : ∀ᶠ i in l, |c i| ≤ Bc) (c₀ : ℝ) {s : Finset Kx} (a : Kx → ℝ)
    (h : ∀ᶠ i in l, c i = c₀ + ∑ k ∈ s, a k * F k i) : 0 ≤ c₀ + ∑ k ∈ s, a k * x k := by
  set A := ∑ k ∈ s, |a k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hε : 0 < η / (A + 1) := div_pos hη (by linarith)
  let d : Datum l (Kx := Kx) C := ⟨_, h, s, η / (A + 1), hε, 1, fun _ => c, fun _ => hc, Bc,
    hBc.mono fun _ hi _ => hi⟩
  obtain ⟨ν, hν, hνc⟩ := approx F Bd C hx d
  have h1 : |∑ k ∈ s, a k * x k - ν.avg (fun i => ∑ k ∈ s, a k * F k i)| ≤ A * (η / (A + 1)) :=
    abs_sub_avg_le ν a hν
  have h2 : A * (η / (A + 1)) ≤ η / (A + 1) * (A + 1) := by nlinarith
  have h3 : η / (A + 1) * (A + 1) = η := div_mul_cancel₀ η (by linarith)
  have hcE : ν.avg c = c₀ + ν.avg (fun i => ∑ k ∈ s, a k * F k i) := by
    rw [ν.avg_congr (fun i hi => hi)]
    have := FinProb.avg_add ν (fun _ => c₀) (fun i => ∑ k ∈ s, a k * F k i)
    rw [ν.avg_const] at this; exact this
  have := hνc 0
  have hb := abs_le.1 h1
  simp only [d] at this
  have hε1 : η / (A + 1) ≤ η := div_le_self hη.le (by linarith)
  nlinarith [hb.1, hb.2]

/-- The "uniform `t → 0` error bound" the layer-set memo asked for, on a finite set of constraints:
finitely many errors that each tend to `0` are eventually all below `ε` together. This is all the
argument above needs, because every datum is finite. -/
theorem eventually_all_lt {κ : Type*} (s : Finset κ) {e : κ → I → ℝ} (he : ∀ k ∈ s, Tendsto (e k) l (nhds 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∀ k ∈ s, |e k i| < ε :=
  (Filter.eventually_all_finset s).2 fun k hk => by
    simpa [Real.dist_eq] using (he k hk).eventually (Metric.ball_mem_nhds 0 hε)

end LayerCompactness

#print axioms LayerCompactness.exists_finProb_le_avg
#print axioms LayerCompactness.exists_values
#print axioms LayerCompactness.approx
#print axioms LayerCompactness.mem_Icc_of_eventually
#print axioms LayerCompactness.eq_of_tendsto
#print axioms LayerCompactness.nonneg_of_mem
#print axioms LayerCompactness.eventually_all_lt
