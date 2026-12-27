import OwnAbc.S05AWitt
import P.AbcPolynomialMethod.AuxiliaryBinaryForms.Chart

/-!
# Step 5a: triangularity of the matrix action and of the charts

Status: **ours** (Mathlib + our `WittWeight`, `WittTaylor`, `S05AWitt` + the release's *definitions*).
`step5a-math.md`, §2. Proves the release's statements `PrimeCharPCondition_98` (`frame`) and
`PrimeCharPCondition_97` (`chartImpl`).

Two Witt variables `x, y` of length `m+1`; digit `j` of either has degree `p^j` and index weight `j p^j`.

* The matrix action `(x, y) ↦ B'(x, y)` (constant `B'`): digits of `B'(x, y)` are sums of products of constants
  (weight `0`) and identity digits, so digit `j` has degree exactly `p^j` and index weight `≤ j p^j`
  (`S05AWitt`: `mul_at`, `add_at`). Every monomial of the image of `x^a y^b` keeps the degree and does not raise
  the index weight.
* The chart `x ↦ [x_0]·w^e`, `w = (1, x_1, …, x_m)`: digit `j` is `x_0^(p^j)` times a polynomial in `x_1, …, x_m`
  of index weight `≤ j p^j` (in characteristic `p` the index weight survives products, `S05AWitt`). So every
  monomial `b` of the image of a monomial `a` has `b(x_0) = mdeg_x(a)`, the same `y`-degree, index weight
  `≤ wt(a)`; and for `e = 1`, `mdeg_x(b) ≤ 2 b(x_0)`.

All bounds are the one principle "evaluation at a point whose digits sit at the right levels respects the
weight" (`ev_mem`), with the levels computed in `S05AWitt`.
-/

noncomputable section

namespace OwnAbc.Step5A
open MvPolynomial OwnAbc.WittWeight
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.ChartVanishingPolynomial

section Generic
variable {σ K : Type*} [CommRing K]

theorem natWeight_cast (f : σ → ℕ) (a : σ →₀ ℕ) : (Finsupp.weight f a : ℝ) = wt (fun t => (f t : ℝ)) a := by
  rw [Finsupp.weight_apply, wt, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [smul_eq_mul, Nat.cast_mul]

theorem monomial_mem (w : σ → ℝ) (a : σ →₀ ℕ) (c : K) : monomial a c ∈ polyF w (wt w a) := by
  classical
  refine (mem_polyF _ _ _).2 fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem le_of_mem {w : σ → ℝ} {γ : ℝ} {Q : MvPolynomial σ K} (hQ : Q ∈ polyF w γ) {b : σ →₀ ℕ}
    (hb : b ∈ Q.support) : wt w b ≤ γ := (mem_polyF _ _ _).1 hQ b hb

theorem neg_wt (w : σ → ℝ) (a : σ →₀ ℕ) : wt (fun t => -w t) a = -wt w a := by
  simp only [wt, Finsupp.sum, mul_neg, Finset.sum_neg_distrib]

end Generic

section Setup
variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] (m : ℕ)

local notation "σ2" => elimInr (depInProof 2 (m + 1))
local notation "R2" => idealMvPowerSeries K (depInProof 2 (m + 1))

/-- **Evaluation respects weights.** If digit `j` of `z l` sits at the source weight of `x_(l,j)`, measured in the
target weight, then `ev z` maps source level `γ` into target level `γ`. -/
theorem ev_mem {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (Φ : Filtration S)
    (hC : ∀ r : K, algebraMap K S r ∈ Φ.F 0) (v : elimInr dep → ℝ) (z : Pt p ι S)
    (hz : ∀ t : elimInr dep, (z t.1.1).coeff t.1.2 ∈ Φ.F (v t)) {γ : ℝ} {Q : idealMvPowerSeries K dep}
    (hQ : Q ∈ polyF v γ) : ev K dep z Q ∈ Φ.F γ := by
  have := aeval_mem Φ hC v γ 1 zero_le_one Q hQ (fun t => (z t.1.1).coeff t.1.2) (fun t => by rw [one_mul]; exact hz t)
  rw [one_mul] at this
  exact this

variable {p K m}

/-- Digits of a constant Witt vector have weight `0`. -/
theorem const_at {σ : Type*} (w : σ → ℝ) (c : WittVector p K) :
    DigitsAt (polyFil σ K w) (lev p fun _ => 0) (WittVector.map (algebraMap K (MvPolynomial σ K)) c) := fun j => by
  rw [WittVector.map_coeff]
  simp only [lev, zero_mul]
  exact C_mem_polyF (σ := σ) w (c.coeff j)

/-- Digits of the identity point. -/
theorem ident_at (w : σ2 → ℝ) (L : ℕ → ℝ) (l : Fin 2) (h : ∀ j (hj : j < m + 1), w ⟨(l, j), hj⟩ ≤ L j) :
    DigitsAt (polyFil σ2 K w) L (aevalIdentity p (depInProof 2 (m + 1)) K l) := fun j => by
  rw [OwnAbc.WittTaylor.aevalIdentity_coeff]
  split_ifs with hj
  · exact (polyFil σ2 K w).mono (h j hj) (X_mem_polyF _ _)
  · exact zero_mem _

theorem teich_at {σ : Type*} {w : σ → ℝ} {L : ℕ → ℝ} {c : MvPolynomial σ K} (hc : c ∈ polyF w (L 0)) :
    DigitsAt (polyFil σ K w) L (WittVector.teichmuller p c) := by
  have := vt_at (p := p) (polyFil σ K w) (L := L) 0 hc
  simpa using this

/-! ## The matrix action -/

/-- The action point `B'·(x, y)`. -/
def actPt (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) : Pt p (Fin 2) R2 :=
  WittVectorDegrees.arithmeticActionImpl B' (aevalIdentity p (depInProof 2 (m + 1)) K)

theorem actPt_eq (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (l : Fin 2) :
    actPt (m := m) B' l = ∑ k, WittVector.map (algebraMap K R2) (B' l k) * aevalIdentity p (depInProof 2 (m + 1)) K k := rfl

/-- Digits of `B'·(x, y)` at a monotone level `λ`, if the identity digits are there. -/
theorem actPt_at [CharP K p] (w : σ2 → ℝ) {lam : ℕ → ℝ} (hmono : Monotone lam)
    (h : ∀ l j (hj : j < m + 1), w ⟨(l, j), hj⟩ ≤ lev p lam j) (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (l : Fin 2) :
    DigitsAt (polyFil σ2 K w) (lev p lam) (actPt (m := m) B' l) := by
  rw [actPt_eq]
  refine sum_at _ (ratioOK_lev hmono) _ _ fun k _ => ?_
  exact mul_at _ (ratioOK_lev hmono) (mul_lev (lam₁ := fun _ => 0) (lam₂ := lam) (lam₃ := lam)
    (fun i k => by simpa using hmono (Nat.le_add_left k i))) (const_at w _) (ident_at w _ k (h k))

theorem action_eq_ev (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) :
    arithmeticActionAevalIdentity p K m B' = ev K _ (actPt (m := m) B') := rfl

/-- The action keeps the level of any weight whose identity digits sit at a monotone `λ`. -/
theorem action_mem [CharP K p] (w : σ2 → ℝ) {lam : ℕ → ℝ} (hmono : Monotone lam)
    (h : ∀ l j (hj : j < m + 1), w ⟨(l, j), hj⟩ = lev p lam j) (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    {γ : ℝ} {Q : R2} (hQ : Q ∈ polyF w γ) : arithmeticActionAevalIdentity p K m B' Q ∈ polyF w γ := by
  rw [action_eq_ev]
  refine ev_mem p K (polyFil σ2 K w) (fun r => C_mem_polyF w r) w _ (fun t => ?_) hQ
  obtain ⟨⟨l, j⟩, hj⟩ := t
  have := actPt_at w hmono (fun l j hj => (h l j hj).le) B' l j
  rwa [← h l j hj] at this

/-! ## Weights on the two-variable ring -/

/-- Index weight `j p^j`. -/
def wIdx (p m : ℕ) (v : elimInr (depInProof 2 (m + 1))) : ℝ := (v.1.2 : ℝ) * (p : ℝ) ^ v.1.2
/-- Total degree `p^j`. -/
def wDeg (p m : ℕ) (v : elimInr (depInProof 2 (m + 1))) : ℝ := (p : ℝ) ^ v.1.2
/-- Degree in the variable `l`. -/
def wDegL (p m : ℕ) (l : Fin 2) (v : elimInr (depInProof 2 (m + 1))) : ℝ := if v.1.1 = l then (p : ℝ) ^ v.1.2 else 0
/-- The exponent of `x_0`. -/
def wX0 (m : ℕ) (v : elimInr (depInProof 2 (m + 1))) : ℝ := if v.1.1 = 0 ∧ v.1.2 = 0 then 1 else 0

theorem mapDomainEqDegree_def (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (l : Fin 2) :
    mapDomainEqDegree p a l =
      Finsupp.weight (fun v : elimInr (depInProof 2 (m + 1)) => if v.1.1 = l then p ^ v.1.2 else 0) a := rfl

theorem finsuppWeight_5_def (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    finsuppWeight_5 p m a = Finsupp.weight (fun v : elimInr (depInProof 2 (m + 1)) => v.1.2 * p ^ v.1.2) a := rfl

theorem finsuppWeight_5_cast (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    (finsuppWeight_5 p m a : ℝ) = wt (wIdx p m) a := by
  rw [finsuppWeight_5_def, natWeight_cast]; congr 1; funext v; simp [wIdx]

theorem mapDomainEqDegree_cast (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (l : Fin 2) :
    (mapDomainEqDegree p a l : ℝ) = wt (wDegL p m l) a := by
  rw [mapDomainEqDegree_def, natWeight_cast]; congr 1; funext v; simp only [wDegL]; split_ifs <;> simp

/-- The variable `x_0`. -/
def x0v (m : ℕ) : elimInr (depInProof 2 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

theorem x0_cast (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    (a (x0v m) : ℝ) = wt (wX0 m) a := by
  classical
  rw [wt, Finsupp.sum]
  rw [Finset.sum_eq_single (x0v m)]
  · simp [wX0, x0v]
  · intro v _ hv
    have : ¬ (v.1.1 = 0 ∧ v.1.2 = 0) := fun h => hv (Subtype.ext (Prod.ext h.1 h.2))
    simp [wX0, this]
  · intro h; rw [Finsupp.notMem_support_iff.1 h]; simp

theorem wDeg_eq (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    wt (wDeg p m) a = wt (wDegL p m 0) a + wt (wDegL p m 1) a := by
  simp only [wt, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [wDeg, wDegL]
  rcases Fin.exists_fin_two.1 ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

/-! ## The release's `frame` -/

/-- **`frame`** (the release's `PrimeCharPCondition_98`). -/
theorem frame_own : PrimeCharPCondition_98 := by
  intro p _ K _ _ m B' a b hb
  have hmono1 : Monotone fun _ : ℕ => (1 : ℝ) := monotone_const
  have hmonom : Monotone fun _ : ℕ => (-1 : ℝ) := monotone_const
  have hmonoi : Monotone fun j : ℕ => (j : ℝ) := Nat.mono_cast
  -- degree, both ways
  have hup := le_of_mem (action_mem (wDeg p m) hmono1 (fun l j hj => by simp [wDeg, lev]) B'
    (monomial_mem _ a 1)) hb
  have hdn := le_of_mem (action_mem (fun v => -wDeg p m v) hmonom (fun l j hj => by simp [wDeg, lev]) B'
    (monomial_mem _ a 1)) hb
  rw [neg_wt, neg_wt] at hdn
  -- index weight
  have hidx := le_of_mem (action_mem (wIdx p m) hmonoi (fun l j hj => by simp [wIdx, lev]) B'
    (monomial_mem _ a 1)) hb
  refine ⟨?_, ?_⟩
  · have : (mapDomainEqDegree p b 0 + mapDomainEqDegree p b 1 : ℝ) = mapDomainEqDegree p a 0 + mapDomainEqDegree p a 1 := by
      rw [mapDomainEqDegree_cast, mapDomainEqDegree_cast, mapDomainEqDegree_cast, mapDomainEqDegree_cast,
        ← wDeg_eq, ← wDeg_eq]
      linarith
    exact_mod_cast this
  · have : (finsuppWeight_5 p m b : ℝ) ≤ finsuppWeight_5 p m a := by
      rw [finsuppWeight_5_cast, finsuppWeight_5_cast]; exact hidx
    exact_mod_cast this

/-! ## The chart -/

/-- The chart point `([x_0]·w^e, y)`. -/
def chartPt (e : ℕ) : Pt p (Fin 2) R2 :=
  ![WittVector.teichmuller p ((aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff 0) *
      WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff ^ e,
    aevalIdentity p (depInProof 2 (m + 1)) K 1]

theorem chartImpl_eq (e : ℕ) : chartImpl p K m e = ev K _ (chartPt (p := p) (K := K) (m := m) e) := rfl

/-- Digits of `w = (1, x_1, …, x_m)`. -/
theorem w7_at (w : σ2 → ℝ) (L : ℕ → ℝ) (h0 : 0 ≤ L 0) (h : ∀ j (hj : j < m + 1), 0 < j → w ⟨(0, j), hj⟩ ≤ L j) :
    DigitsAt (polyFil σ2 K w) L
      (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff) := fun j => by
  show (if j = 0 then (1 : R2) else (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff j) ∈ _
  split_ifs with hj0
  · exact (polyFil σ2 K w).mono (by rw [hj0]; exact h0) (polyFil σ2 K w).one_mem
  · rw [OwnAbc.WittTaylor.aevalIdentity_coeff]
    split_ifs with hj
    · exact (polyFil σ2 K w).mono (h j hj (Nat.pos_of_ne_zero hj0)) (X_mem_polyF _ _)
    · exact zero_mem _

/-- Digits of `[x_0]·w^e` at level `λ₃`, from `[x_0]` at `λ₁` and `w` at a superadditive `λ₂`. -/
theorem chart0_at [CharP K p] (w : σ2 → ℝ) {lam₁ lam₂ lam₃ : ℕ → ℝ} (hm₂ : Monotone lam₂) (hm₃ : Monotone lam₃)
    (h₂0 : 0 ≤ lam₂ 0) (hsup : ∀ i k, lam₂ i + lam₂ k ≤ lam₂ (i + k)) (hmul : ∀ i k, lam₁ i + lam₂ k ≤ lam₃ (i + k))
    (hx0 : w (x0v m) ≤ lev p lam₁ 0) (hw : ∀ j (hj : j < m + 1), 0 < j → w ⟨(0, j), hj⟩ ≤ lev p lam₂ j) (e : ℕ) :
    DigitsAt (polyFil σ2 K w) (lev p lam₃) (chartPt (p := p) (K := K) (m := m) e 0) := by
  show DigitsAt _ _ (WittVector.teichmuller p ((aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff 0) *
      WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff ^ e)
  refine mul_at _ (ratioOK_lev hm₃) (mul_lev hmul) (teich_at ?_) (pow_at _ (ratioOK_lev hm₂)
    (by simp only [lev, pow_zero, mul_one]; exact h₂0) (mul_lev hsup) (w7_at w _ (by simpa [lev] using h₂0) hw) e)
  rw [OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos (Nat.succ_pos m)]
  exact (polyFil σ2 K w).mono hx0 (X_mem_polyF _ _)

/-- `[x_0]·w` (the chart with `e = 1`), without the superadditivity of `λ₂`. -/
theorem chart0_one_at [CharP K p] (w : σ2 → ℝ) {lam₁ lam₂ lam₃ : ℕ → ℝ} (hm₃ : Monotone lam₃)
    (h₂0 : 0 ≤ lam₂ 0) (hmul : ∀ i k, lam₁ i + lam₂ k ≤ lam₃ (i + k))
    (hx0 : w (x0v m) ≤ lev p lam₁ 0) (hw : ∀ j (hj : j < m + 1), 0 < j → w ⟨(0, j), hj⟩ ≤ lev p lam₂ j) :
    DigitsAt (polyFil σ2 K w) (lev p lam₃) (chartPt (p := p) (K := K) (m := m) 1 0) := by
  show DigitsAt _ _ (WittVector.teichmuller p ((aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff 0) *
      WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff ^ 1)
  rw [pow_one]
  refine mul_at _ (ratioOK_lev hm₃) (mul_lev hmul) (teich_at ?_) (w7_at w _ (by simpa [lev] using h₂0) hw)
  rw [OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos (Nat.succ_pos m)]
  exact (polyFil σ2 K w).mono hx0 (X_mem_polyF _ _)

/-- Evaluation at the chart point, with the digit levels of the two components given. -/
theorem chart_mem (e : ℕ) (v w : σ2 → ℝ) (L₀ L₁ : ℕ → ℝ)
    (h₀ : DigitsAt (polyFil σ2 K w) L₀ (chartPt (p := p) (K := K) (m := m) e 0))
    (h₁ : DigitsAt (polyFil σ2 K w) L₁ (aevalIdentity p (depInProof 2 (m + 1)) K 1))
    (hv : ∀ t : σ2, (if t.1.1 = 0 then L₀ t.1.2 else L₁ t.1.2) ≤ v t)
    {γ : ℝ} {Q : R2} (hQ : Q ∈ polyF v γ) : chartImpl p K m e Q ∈ polyF w γ := by
  rw [chartImpl_eq]
  refine ev_mem p K (polyFil σ2 K w) (fun r => C_mem_polyF w r) v _ (fun t => ?_) hQ
  obtain ⟨⟨l, j⟩, hj⟩ := t
  have := hv ⟨(l, j), hj⟩
  rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl
  · simp only [if_true] at this; exact (polyFil σ2 K w).mono this (h₀ j)
  · simp only [one_ne_zero, if_false] at this
    exact (polyFil σ2 K w).mono this (h₁ j)

theorem mem_polyF_zero {σ : Type*} (Q : MvPolynomial σ K) : Q ∈ polyF (fun _ : σ => (0 : ℝ)) 0 :=
  (mem_polyF _ _ _).2 fun b _ => by simp [wt]

theorem wt_lin {σ : Type*} (f g : σ → ℝ) (c : ℝ) (a : σ →₀ ℕ) :
    wt (fun t => f t - c * g t) a = wt f a - c * wt g a := by
  simp only [wt, Finsupp.sum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **`chartImpl`** (the release's `PrimeCharPCondition_97`). -/
theorem chartImpl_own : PrimeCharPCondition_97 := by
  intro p _ K _ _ m e a
  have c0 : Monotone fun _ : ℕ => (0 : ℝ) := monotone_const
  have c1 : Monotone fun _ : ℕ => (1 : ℝ) := monotone_const
  have cm : Monotone fun _ : ℕ => (-1 : ℝ) := monotone_const
  have ci : Monotone fun j : ℕ => (j : ℝ) := Nat.mono_cast
  have hx0 : (x0v m).1.1 = 0 ∧ (x0v m).1.2 = 0 := ⟨rfl, rfl⟩
  refine ⟨fun b hb => ⟨?_, ?_, ?_⟩, fun b hb => ?_⟩
  · -- the exponent of `x_0`
    have hup := le_of_mem (chart_mem e (wDegL p m 0) (wX0 m) (lev p fun _ => 1) (lev p fun _ => 0)
      (chart0_at (wX0 m) (lam₁ := fun _ => 1) (lam₂ := fun _ => 0) c0 c1 le_rfl (fun _ _ => by norm_num)
        (fun _ _ => by norm_num) (by simp [wX0, lev, x0v]) (fun j hj hj0 => by simp [wX0, lev, hj0.ne']) e)
      (ident_at (wX0 m) _ 1 fun j hj => by simp [wX0, lev])
      (fun t => by
        obtain ⟨⟨l, j⟩, hj⟩ := t
        rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [wDegL, lev])
      (monomial_mem _ a 1)) hb
    have hdn := le_of_mem (chart_mem e (fun t => -wDegL p m 0 t) (fun t => -wX0 m t) (lev p fun _ => -1)
      (lev p fun _ => 0)
      (chart0_at _ (lam₁ := fun _ => -1) (lam₂ := fun _ => 0) c0 cm le_rfl (fun _ _ => by norm_num)
        (fun _ _ => by norm_num) (by simp [wX0, lev, x0v]) (fun j hj hj0 => by simp [wX0, lev, hj0.ne']) e)
      (ident_at _ _ 1 fun j hj => by simp [wX0, lev])
      (fun t => by
        obtain ⟨⟨l, j⟩, hj⟩ := t
        rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [wDegL, lev])
      (monomial_mem _ a 1)) hb
    rw [neg_wt, neg_wt] at hdn
    have : (b ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) = mapDomainEqDegree p a 0 := by
      rw [show (b ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) = b (x0v m) from rfl, x0_cast, mapDomainEqDegree_cast]
      linarith
    exact_mod_cast this
  · -- the degree in `y`
    have hup := le_of_mem (chart_mem e (wDegL p m 1) (wDegL p m 1) (lev p fun _ => 0) (lev p fun _ => 1)
      (chart0_at _ (lam₁ := fun _ => 0) (lam₂ := fun _ => 0) c0 c0 le_rfl (fun _ _ => by norm_num)
        (fun _ _ => by norm_num) (by simp [wDegL, lev, x0v]) (fun j hj hj0 => by simp [wDegL, lev]) e)
      (ident_at _ _ 1 fun j hj => by simp [wDegL, lev])
      (fun t => by
        obtain ⟨⟨l, j⟩, hj⟩ := t
        rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [wDegL, lev])
      (monomial_mem _ a 1)) hb
    have hdn := le_of_mem (chart_mem e (fun t => -wDegL p m 1 t) (fun t => -wDegL p m 1 t) (lev p fun _ => 0)
      (lev p fun _ => -1)
      (chart0_at _ (lam₁ := fun _ => 0) (lam₂ := fun _ => 0) c0 c0 le_rfl (fun _ _ => by norm_num)
        (fun _ _ => by norm_num) (by simp [wDegL, lev, x0v]) (fun j hj hj0 => by simp [wDegL, lev]) e)
      (ident_at _ _ 1 fun j hj => by simp [wDegL, lev])
      (fun t => by
        obtain ⟨⟨l, j⟩, hj⟩ := t
        rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [wDegL, lev])
      (monomial_mem _ a 1)) hb
    rw [neg_wt, neg_wt] at hdn
    have : (mapDomainEqDegree p b 1 : ℝ) = mapDomainEqDegree p a 1 := by
      rw [mapDomainEqDegree_cast, mapDomainEqDegree_cast]; linarith
    exact_mod_cast this
  · -- the index weight
    have h := le_of_mem (chart_mem e (wIdx p m) (wIdx p m) (lev p fun j => (j : ℝ)) (lev p fun j => (j : ℝ))
      (chart0_at _ (lam₁ := fun j => (j : ℝ)) (lam₂ := fun j => (j : ℝ)) ci ci (by norm_num)
        (fun i k => by push_cast; exact le_rfl) (fun i k => by push_cast; exact le_rfl)
        (by simp [wIdx, lev, x0v]) (fun j hj hj0 => by simp [wIdx, lev]) e)
      (ident_at _ _ 1 fun j hj => by simp [wIdx, lev])
      (fun t => by
        obtain ⟨⟨l, j⟩, hj⟩ := t
        rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [wIdx, lev])
      (monomial_mem _ a 1)) hb
    have : (finsuppWeight_5 p m b : ℝ) ≤ finsuppWeight_5 p m a := by
      rw [finsuppWeight_5_cast, finsuppWeight_5_cast]; exact h
    exact_mod_cast this
  · -- the chart bound for `e = 1`
    have h := le_of_mem (chart_mem 1 (fun _ => 0) (fun t => wDegL p m 0 t - 2 * wX0 m t) (lev p fun _ => 0)
      (lev p fun _ => 0)
      (chart0_one_at _ (lam₁ := fun _ => -1) (lam₂ := fun _ => 1) c0 (by norm_num) (fun _ _ => by norm_num)
        (by simp [wDegL, wX0, lev, x0v]; norm_num) (fun j hj hj0 => by simp [wDegL, wX0, lev, hj0.ne']))
      (ident_at _ _ 1 fun j hj => by simp [wDegL, wX0, lev])
      (fun t => by
        obtain ⟨⟨l, j⟩, hj⟩ := t
        rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [lev])
      (mem_polyF_zero (monomial a 1))) hb
    rw [wt_lin] at h
    have : (0 + mapDomainEqDegree p b 0 : ℝ) ≤ (1 + 1) * b ⟨(0, 0), Nat.succ_pos m⟩ := by
      rw [show (b ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) = b (x0v m) from rfl, x0_cast, mapDomainEqDegree_cast]
      linarith
    exact_mod_cast this

/-! ## Standalone level statements, for the existence step -/

section Levels
variable [CharP K p]

private theorem c0' : Monotone fun _ : ℕ => (0 : ℝ) := monotone_const
private theorem c1' : Monotone fun _ : ℕ => (1 : ℝ) := monotone_const
private theorem cm' : Monotone fun _ : ℕ => (-1 : ℝ) := monotone_const

/-- The action keeps the total degree, both ways. -/
theorem action_deg (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) {γ : ℝ} {Q : R2} (hQ : Q ∈ polyF (wDeg p m) γ) :
    arithmeticActionAevalIdentity p K m B' Q ∈ polyF (wDeg p m) γ :=
  action_mem (wDeg p m) c1' (fun l j hj => by simp [wDeg, lev]) B' hQ

theorem action_deg_neg (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) {γ : ℝ} {Q : R2}
    (hQ : Q ∈ polyF (fun v => -wDeg p m v) γ) :
    arithmeticActionAevalIdentity p K m B' Q ∈ polyF (fun v => -wDeg p m v) γ :=
  action_mem _ cm' (fun l j hj => by simp [wDeg, lev]) B' hQ

theorem action_idx (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) {γ : ℝ} {Q : R2} (hQ : Q ∈ polyF (wIdx p m) γ) :
    arithmeticActionAevalIdentity p K m B' Q ∈ polyF (wIdx p m) γ :=
  action_mem (wIdx p m) Nat.mono_cast (fun l j hj => by simp [wIdx, lev]) B' hQ

/-- The chart keeps the index weight. -/
theorem chart_idx (e : ℕ) {γ : ℝ} {Q : R2} (hQ : Q ∈ polyF (wIdx p m) γ) : chartImpl p K m e Q ∈ polyF (wIdx p m) γ :=
  chart_mem e (wIdx p m) (wIdx p m) (lev p fun j => (j : ℝ)) (lev p fun j => (j : ℝ))
    (chart0_at _ (lam₁ := fun j => (j : ℝ)) (lam₂ := fun j => (j : ℝ)) Nat.mono_cast Nat.mono_cast (by norm_num)
      (fun i k => by push_cast; exact le_rfl) (fun i k => by push_cast; exact le_rfl)
      (by simp [wIdx, lev, x0v]) (fun j hj hj0 => by simp [wIdx, lev]) e)
    (ident_at _ _ 1 fun j hj => by simp [wIdx, lev])
    (fun t => by
      obtain ⟨⟨l, j⟩, hj⟩ := t
      rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [wIdx, lev]) hQ

/-- The chart turns a lower bound on the `x`-degree into a lower bound on the exponent of `x_0`. -/
theorem chart_x0_lower (e : ℕ) {γ : ℝ} {Q : R2} (hQ : Q ∈ polyF (fun t => -wDegL p m 0 t) γ) :
    chartImpl p K m e Q ∈ polyF (fun t => -wX0 m t) γ :=
  chart_mem e (fun t => -wDegL p m 0 t) (fun t => -wX0 m t) (lev p fun _ => -1) (lev p fun _ => 0)
    (chart0_at _ (lam₁ := fun _ => -1) (lam₂ := fun _ => 0) c0' cm' le_rfl (fun _ _ => by norm_num)
      (fun _ _ => by norm_num) (by simp [wX0, lev, x0v]) (fun j hj hj0 => by simp [wX0, lev, hj0.ne']) e)
    (ident_at _ _ 1 fun j hj => by simp [wX0, lev])
    (fun t => by
      obtain ⟨⟨l, j⟩, hj⟩ := t
      rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [wDegL, lev]) hQ

/-- `x_0`-exponent plus `y`-degree of the image is the total degree of the source, upper bound. -/
theorem chart_tot (e : ℕ) {γ : ℝ} {Q : R2} (hQ : Q ∈ polyF (wDeg p m) γ) :
    chartImpl p K m e Q ∈ polyF (fun t => wX0 m t + wDegL p m 1 t) γ :=
  chart_mem e (wDeg p m) (fun t => wX0 m t + wDegL p m 1 t) (lev p fun _ => 1) (lev p fun _ => 1)
    (chart0_at _ (lam₁ := fun _ => 1) (lam₂ := fun _ => 0) c0' c1' le_rfl (fun _ _ => by norm_num)
      (fun _ _ => by norm_num) (by simp [wX0, wDegL, lev, x0v]) (fun j hj hj0 => by simp [wX0, wDegL, lev, hj0.ne']) e)
    (ident_at _ _ 1 fun j hj => by simp [wX0, wDegL, lev])
    (fun t => by
      obtain ⟨⟨l, j⟩, hj⟩ := t
      rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [wDeg, lev]) hQ

theorem chart_tot_neg (e : ℕ) {γ : ℝ} {Q : R2} (hQ : Q ∈ polyF (fun t => -wDeg p m t) γ) :
    chartImpl p K m e Q ∈ polyF (fun t => -(wX0 m t + wDegL p m 1 t)) γ :=
  chart_mem e (fun t => -wDeg p m t) (fun t => -(wX0 m t + wDegL p m 1 t)) (lev p fun _ => -1) (lev p fun _ => -1)
    (chart0_at _ (lam₁ := fun _ => -1) (lam₂ := fun _ => 0) c0' cm' le_rfl (fun _ _ => by norm_num)
      (fun _ _ => by norm_num) (by simp [wX0, wDegL, lev, x0v]) (fun j hj hj0 => by simp [wX0, wDegL, lev, hj0.ne']) e)
    (ident_at _ _ 1 fun j hj => by simp [wX0, wDegL, lev])
    (fun t => by
      obtain ⟨⟨l, j⟩, hj⟩ := t
      rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [wDeg, lev]) hQ

/-- The chart with `e = 1`: `mdeg_x(b) ≤ 2 b(x_0)` for every monomial of the image of anything. -/
theorem chart_one (Q : R2) : chartImpl p K m 1 Q ∈ polyF (fun t => wDegL p m 0 t - 2 * wX0 m t) 0 :=
  chart_mem 1 (fun _ => 0) (fun t => wDegL p m 0 t - 2 * wX0 m t) (lev p fun _ => 0) (lev p fun _ => 0)
    (chart0_one_at _ (lam₁ := fun _ => -1) (lam₂ := fun _ => 1) c0' (by norm_num) (fun _ _ => by norm_num)
      (by simp [wDegL, wX0, lev, x0v]; norm_num) (fun j hj hj0 => by simp [wDegL, wX0, lev, hj0.ne']))
    (ident_at _ _ 1 fun j hj => by simp [wDegL, wX0, lev])
    (fun t => by
      obtain ⟨⟨l, j⟩, hj⟩ := t
      rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [lev])
    (mem_polyF_zero Q)

end Levels

end Setup

end OwnAbc.Step5A
