import TensorNetworks.Imports

/-!
# Averaging cut ranks across crossing cuts is not "B-good"

Vrana and Zuiddam (arXiv 2611.34664, Nov 2026) show that a spectral point of complex `k`-tensors is
the same thing as a "B-good" function on the *jointly irreducible* tensors `B` (concise tensors fixed
by a group acting irreducibly on every leg): restriction to `B` is a bijection, and the point is
recovered by an explicit supremum (their Theorem 2.4). B-good means multiplicative, normalised and

  `a ≤ a₁ + ⋯ + a_q` in `B`  ⟹  `w a ≤ w a₁ + ⋯ + w a_q`.

On `B` the right way to *average* spectral points is a weighted geometric mean, and they use this to
build paths in the spectrum and the non-crossing (laminar) quantum functionals. Averaging cut ranks
over all lines of the plane with the Crofton measure is the natural way to try to build the planar
(curved, Euclidean) crossing point the same way: on a unit square `A B C D` it prices every wire by its
length and the four-leg unit (GHZ) tensor by the half-perimeter, exactly as the flat does.

This file shows that the attempt fails *on `B` itself*, so no spectral point at all agrees with the
Crofton mean on jointly irreducible tensors:

* `sidesAB = Φ_AB ⊗ Φ_CD` and `sidesAD = Φ_AD ⊗ Φ_BC` are the two side-pairings of the square, and
  `superposed = sidesAB + sidesAD` is their superposition, a restriction of their direct sum.
  All three are invariant under `M ⊗ M ⊗ M ⊗ M` for every orthogonal `M` (`sidesAB_invariant`,
  `sidesAD_invariant`), in particular under signed permutation matrices, which act irreducibly
  (Vrana–Zuiddam Lemma 3.2), and all three are concise; so all three lie in `B`.
* Each side-pairing has rank `≤ 1` across one of the two crossing 2|2 cuts, while the superposition
  has rank `≥ d² - 1` across both (`rank_superposed_AB_CD`, `rank_superposed_AD_BC`), and all
  singleton ranks equal `d`.
* Hence any weighted geometric mean `croftonMean α β₁ β₂` with positive weight on *both* crossing cuts
  violates B-goodness once `d` is large (`croftonMean_not_good`); for the square's Crofton weights it
  already fails at `d = 6` (`crofton_square_not_good`).

Every spectral point `φ` has `φ (superposed) ≤ φ sidesAB + φ sidesAD`: it treats a superposition of
two "geometries" tropically, while a cut average lets each cut pick its own cheap geometry.
-/

open Matrix

namespace TensorNetworks

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- A four-leg tensor with legs `A B C D` placed at the corners of a square, in cyclic order. -/
abbrev Tensor4 (K n : Type*) := n → n → n → n → K

/-- `Φ_AB ⊗ Φ_CD`: unit wires along the sides `AB` and `CD`. -/
def sidesAB : Tensor4 K n := fun i j k l => if i = j ∧ k = l then 1 else 0

/-- `Φ_AD ⊗ Φ_BC`: unit wires along the sides `AD` and `BC`. -/
def sidesAD : Tensor4 K n := fun i j k l => if i = l ∧ j = k then 1 else 0

/-- The superposition of the two side-pairings (a restriction of their direct sum). -/
def superposed : Tensor4 K n := fun i j k l => sidesAB i j k l + sidesAD i j k l

/-- Flattening across the cut `AB | CD`. -/
def flatABCD (T : Tensor4 K n) : Matrix (n × n) (n × n) K := Matrix.of fun p q => T p.1 p.2 q.1 q.2

/-- Flattening across the cut `AD | BC` (rows `(A, D)`, columns `(B, C)`). -/
def flatADBC (T : Tensor4 K n) : Matrix (n × n) (n × n) K := Matrix.of fun p q => T p.1 q.1 q.2 p.2

/-- Singleton flattenings. -/
def flatA (T : Tensor4 K n) : Matrix n (n × n × n) K := Matrix.of fun i q => T i q.1 q.2.1 q.2.2
def flatB (T : Tensor4 K n) : Matrix n (n × n × n) K := Matrix.of fun j q => T q.1 j q.2.1 q.2.2
def flatC (T : Tensor4 K n) : Matrix n (n × n × n) K := Matrix.of fun k q => T q.1 q.2.1 k q.2.2
def flatD (T : Tensor4 K n) : Matrix n (n × n × n) K := Matrix.of fun l q => T q.1 q.2.1 q.2.2 l

/-! ### Invariance (membership in `B`) -/

/-- The simultaneous action of `M` on all four legs. -/
def act (M : Matrix n n K) (T : Tensor4 K n) : Tensor4 K n := fun i j k l =>
  ∑ i', ∑ j', ∑ k', ∑ l', M i i' * M j j' * M k k' * M l l' * T i' j' k' l'

private lemma act_pairing (M : Matrix n n K) (i j k l : n) :
    (∑ i', ∑ j', ∑ k', ∑ l', M i i' * M j j' * M k k' * M l l' *
        (if i' = j' ∧ k' = l' then (1 : K) else 0)) = (M * Mᵀ) k l * (M * Mᵀ) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_eq_single i']
  · refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_eq_single k']
    · simp
      ring
    · intro l' _ hl
      simp [Ne.symm hl]
    · simp
  · intro j' _ hj
    simp [Ne.symm hj]
  · simp

/-- `Φ_AB ⊗ Φ_CD` is fixed by `M ⊗ M ⊗ M ⊗ M` for every orthogonal `M`. -/
theorem sidesAB_invariant (M : Matrix n n K) (hM : M * Mᵀ = 1) :
    act M (sidesAB : Tensor4 K n) = sidesAB := by
  funext i j k l
  simp only [act, sidesAB]
  rw [act_pairing, hM]
  simp only [Matrix.one_apply]
  by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2]

private lemma act_pairing' (M : Matrix n n K) (i j k l : n) :
    (∑ i', ∑ j', ∑ k', ∑ l', M i i' * M j j' * M k k' * M l l' *
        (if i' = l' ∧ j' = k' then (1 : K) else 0)) = (M * Mᵀ) j k * (M * Mᵀ) i l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_eq_single j']
  · rw [Finset.sum_eq_single i']
    · simp
      ring
    · intro l' _ hl
      simp [Ne.symm hl]
    · simp
  · intro k' _ hk
    simp [Ne.symm hk]
  · simp

/-- `Φ_AD ⊗ Φ_BC` is fixed by `M ⊗ M ⊗ M ⊗ M` for every orthogonal `M`. -/
theorem sidesAD_invariant (M : Matrix n n K) (hM : M * Mᵀ = 1) :
    act M (sidesAD : Tensor4 K n) = sidesAD := by
  funext i j k l
  simp only [act, sidesAD]
  rw [act_pairing', hM]
  simp only [Matrix.one_apply]
  by_cases h1 : i = l <;> by_cases h2 : j = k <;> simp [h1, h2]

/-- Hence the superposition is invariant too. -/
theorem superposed_invariant (M : Matrix n n K) (hM : M * Mᵀ = 1) :
    act M (superposed : Tensor4 K n) = superposed := by
  have h1 := sidesAB_invariant M hM
  have h2 := sidesAD_invariant M hM
  funext i j k l
  have e1 := congrFun (congrFun (congrFun (congrFun h1 i) j) k) l
  have e2 := congrFun (congrFun (congrFun (congrFun h2 i) j) k) l
  simp only [act] at e1 e2 ⊢
  simp only [superposed, mul_add, Finset.sum_add_distrib, e1, e2]

/-! ### Rank facts -/

/-- Matrix rank is subadditive. -/
theorem rank_add_le' {m p : Type*} [Fintype m] [Fintype p] (A B : Matrix m p K) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank K (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank K ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

/-- The diagonal indicator `vec(I)`. -/
def diagVec : n × n → K := fun p => if p.1 = p.2 then 1 else 0

theorem flatABCD_sidesAB : flatABCD (sidesAB : Tensor4 K n) = vecMulVec diagVec diagVec := by
  ext p q
  simp only [flatABCD, sidesAB, Matrix.of_apply, vecMulVec_apply, diagVec]
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]

theorem flatADBC_sidesAD : flatADBC (sidesAD : Tensor4 K n) = vecMulVec diagVec diagVec := by
  ext p q
  simp only [flatADBC, sidesAD, Matrix.of_apply, vecMulVec_apply, diagVec]
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]

theorem flatADBC_sidesAB : flatADBC (sidesAB : Tensor4 K n) = 1 := by
  ext ⟨i, l⟩ ⟨j, k⟩
  simp only [flatADBC, sidesAB, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2] <;> grind

theorem flatABCD_sidesAD_mul_self :
    flatABCD (sidesAD : Tensor4 K n) * flatABCD sidesAD = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, i)]
  · simp only [flatABCD, sidesAD, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : j = l <;> by_cases h2 : i = k <;> simp [h1, h2, eq_comm]
  · rintro ⟨a, b⟩ _ hb
    simp only [flatABCD, sidesAD, Matrix.of_apply]
    have : ¬ (i = b ∧ j = a) := by
      rintro ⟨rfl, rfl⟩
      exact hb rfl
    simp [this]
  · simp

theorem rank_sidesAB_ABCD : (flatABCD (sidesAB : Tensor4 K n)).rank ≤ 1 := by
  rw [flatABCD_sidesAB]; exact rank_vecMulVec_le _ _

theorem rank_sidesAD_ADBC : (flatADBC (sidesAD : Tensor4 K n)).rank ≤ 1 := by
  rw [flatADBC_sidesAD]; exact rank_vecMulVec_le _ _

theorem rank_sidesAB_ADBC :
    (flatADBC (sidesAB : Tensor4 K n)).rank = Fintype.card n * Fintype.card n := by
  rw [flatADBC_sidesAB, rank_one, Fintype.card_prod]

theorem rank_sidesAD_ABCD :
    (flatABCD (sidesAD : Tensor4 K n)).rank = Fintype.card n * Fintype.card n := by
  rw [← Fintype.card_prod]
  refine le_antisymm (rank_le_card_width _) ?_
  have := rank_mul_le_left (flatABCD (sidesAD : Tensor4 K n)) (flatABCD sidesAD)
  rwa [flatABCD_sidesAD_mul_self, rank_one] at this

/-- Across `AB | CD` the superposition has rank at least `d² - 1`. -/
theorem rank_superposed_ABCD :
    Fintype.card n * Fintype.card n ≤ (flatABCD (superposed : Tensor4 K n)).rank + 1 := by
  have hsplit : flatABCD (sidesAD : Tensor4 K n) =
      flatABCD superposed + vecMulVec (fun p => - diagVec p) diagVec := by
    ext p q
    simp only [flatABCD, superposed, Matrix.add_apply, Matrix.of_apply, vecMulVec_apply, diagVec,
      sidesAB, sidesAD]
    by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]
  calc Fintype.card n * Fintype.card n = (flatABCD (sidesAD : Tensor4 K n)).rank :=
        rank_sidesAD_ABCD.symm
    _ ≤ _ := by rw [hsplit]; exact (rank_add_le' _ _).trans (by gcongr; exact rank_vecMulVec_le _ _)

/-- Across `AD | BC` the superposition has rank at least `d² - 1`. -/
theorem rank_superposed_ADBC :
    Fintype.card n * Fintype.card n ≤ (flatADBC (superposed : Tensor4 K n)).rank + 1 := by
  have hsplit : flatADBC (sidesAB : Tensor4 K n) =
      flatADBC superposed + vecMulVec (fun p => - diagVec p) diagVec := by
    ext p q
    simp only [flatADBC, superposed, Matrix.add_apply, Matrix.of_apply, vecMulVec_apply, diagVec,
      sidesAB, sidesAD]
    by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]
  calc Fintype.card n * Fintype.card n = (flatADBC (sidesAB : Tensor4 K n)).rank :=
        rank_sidesAB_ADBC.symm
    _ ≤ _ := by rw [hsplit]; exact (rank_add_le' _ _).trans (by gcongr; exact rank_vecMulVec_le _ _)

section singletons

variable {a b : n}

/-- A fixed-point-free choice `c m ≠ m` (needs two distinct labels). -/
def other (a b : n) (m : n) : n := if m = a then b else a

theorem other_ne (hab : a ≠ b) (m : n) : other a b m ≠ m := by
  unfold other
  split_ifs with h
  · subst h; exact Ne.symm hab
  · exact Ne.symm h

/-- Selecting the columns `q(m)` of a singleton flattening turns it into the identity. -/
private theorem rank_ge_of_select {X : Matrix n (n × n × n) K} (q : n → n × n × n)
    (hq : ∀ i m, X i (q m) = if i = m then 1 else 0) :
    Fintype.card n ≤ X.rank := by
  let S : Matrix (n × n × n) n K := Matrix.of fun r m => if r = q m then 1 else 0
  have hXS : X * S = 1 := by
    ext i m
    rw [Matrix.mul_apply, Finset.sum_eq_single (q m)]
    · simp [S, hq, Matrix.one_apply]
    · intro r _ hr; simp [S, hr]
    · simp
  calc Fintype.card n = (X * S).rank := by rw [hXS, rank_one]
    _ ≤ X.rank := rank_mul_le_left _ _

theorem rank_superposed_A (hab : a ≠ b) :
    Fintype.card n ≤ (flatA (superposed : Tensor4 K n)).rank := by
  refine rank_ge_of_select (fun m => (other a b m, other a b m, m)) fun i m => ?_
  have hc := other_ne hab m
  simp only [flatA, superposed, sidesAB, sidesAD, Matrix.of_apply]
  by_cases h : i = m <;> simp [h, hc]

theorem rank_superposed_B (hab : a ≠ b) :
    Fintype.card n ≤ (flatB (superposed : Tensor4 K n)).rank := by
  refine rank_ge_of_select (fun m => (other a b m, m, other a b m)) fun j m => ?_
  have hc := other_ne hab m
  simp only [flatB, superposed, sidesAB, sidesAD, Matrix.of_apply]
  by_cases h : j = m <;> simp [h, hc, Ne.symm hc]

theorem rank_superposed_C (hab : a ≠ b) :
    Fintype.card n ≤ (flatC (superposed : Tensor4 K n)).rank := by
  refine rank_ge_of_select (fun m => (other a b m, m, other a b m)) fun k m => ?_
  have hc := other_ne hab m
  simp only [flatC, superposed, sidesAB, sidesAD, Matrix.of_apply]
  by_cases h : k = m <;> simp [h, hc, Ne.symm hc, eq_comm]

theorem rank_superposed_D (hab : a ≠ b) :
    Fintype.card n ≤ (flatD (superposed : Tensor4 K n)).rank := by
  refine rank_ge_of_select (fun m => (m, other a b m, other a b m)) fun l m => ?_
  have hc := other_ne hab m
  simp only [flatD, superposed, sidesAB, sidesAD, Matrix.of_apply]
  by_cases h : l = m <;> simp [h, hc, Ne.symm hc, eq_comm]

end singletons

/-! ### The Crofton mean and its failure -/

/-- Weighted geometric mean of flattening ranks: weight `α` on each singleton cut and `β₁`, `β₂` on
the two crossing 2|2 cuts `AB | CD` and `AD | BC` of the square. For the square's Crofton measure
(normalised so the four-leg unit tensor has price one) `α = (1 - √2/2)/2`, `β₁ = β₂ = (√2 - 1)/2`. -/
noncomputable def croftonMean (α β₁ β₂ : ℝ) (T : Tensor4 K n) : ℝ :=
  ((flatA T).rank * (flatB T).rank * (flatC T).rank * (flatD T).rank : ℝ) ^ α *
    ((flatABCD T).rank : ℝ) ^ β₁ * ((flatADBC T).rank : ℝ) ^ β₂

private lemma singletons_le (T : Tensor4 K n) :
    ((flatA T).rank * (flatB T).rank * (flatC T).rank * (flatD T).rank : ℝ) ≤
      (Fintype.card n : ℝ) ^ 4 := by
  have h1 : ((flatA T).rank : ℝ) ≤ Fintype.card n := by exact_mod_cast rank_le_card_height _
  have h2 : ((flatB T).rank : ℝ) ≤ Fintype.card n := by exact_mod_cast rank_le_card_height _
  have h3 : ((flatC T).rank : ℝ) ≤ Fintype.card n := by exact_mod_cast rank_le_card_height _
  have h4 : ((flatD T).rank : ℝ) ≤ Fintype.card n := by exact_mod_cast rank_le_card_height _
  calc _ ≤ (Fintype.card n : ℝ) * Fintype.card n * Fintype.card n * Fintype.card n := by gcongr
    _ = _ := by ring

/-- **Crossing cut averages are not B-good.** If the weights on both crossing cuts are nonnegative
and the dimension is large enough that `(d²)^β₂ + (d²)^β₁ < (d² - 1)^β₁ (d² - 1)^β₂` (true for all
large `d` as soon as `β₁, β₂ > 0`), the Crofton mean of the superposition exceeds the sum of the
Crofton means of the two side-pairings, although `superposed ≤ sidesAB ⊕ sidesAD` and all three are
jointly irreducible. So no spectral point agrees with the Crofton mean on jointly irreducible
tensors. -/
theorem croftonMean_not_good (α β₁ β₂ : ℝ) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    {a b : n} (hab : a ≠ b)
    (h : (((Fintype.card n : ℝ) ^ 2) ^ β₂ + ((Fintype.card n : ℝ) ^ 2) ^ β₁) <
      ((Fintype.card n : ℝ) ^ 2 - 1) ^ β₁ * ((Fintype.card n : ℝ) ^ 2 - 1) ^ β₂) :
    croftonMean α β₁ β₂ (sidesAB : Tensor4 K n) + croftonMean α β₁ β₂ (sidesAD : Tensor4 K n) <
      croftonMean α β₁ β₂ (superposed : Tensor4 K n) := by
  set D : ℝ := (Fintype.card n : ℝ) with hD
  have hD2 : (2 : ℝ) ≤ D := by
    have : 1 < Fintype.card n := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
    rw [hD]; exact_mod_cast this
  have hD0 : 0 < D := by linarith
  have hDD : (0 : ℝ) ≤ D ^ 2 - 1 := by nlinarith
  set P : ℝ := (D ^ 4) ^ α with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos (by positivity) _
  -- upper bounds for the two side-pairings
  have hy : croftonMean α β₁ β₂ (sidesAB : Tensor4 K n) ≤ P * (D ^ 2) ^ β₂ := by
    unfold croftonMean
    have e1 : (((flatABCD (sidesAB : Tensor4 K n)).rank : ℝ)) ^ β₁ ≤ 1 := by
      have : ((flatABCD (sidesAB : Tensor4 K n)).rank : ℝ) ≤ 1 := by
        exact_mod_cast rank_sidesAB_ABCD
      exact Real.rpow_le_one (by positivity) this hβ₁
    have e2 : ((flatADBC (sidesAB : Tensor4 K n)).rank : ℝ) = D ^ 2 := by
      rw [rank_sidesAB_ADBC, hD]; push_cast; ring
    rw [e2]
    have e0 := Real.rpow_le_rpow (by positivity) (singletons_le (sidesAB : Tensor4 K n)) hα
    calc _ ≤ P * 1 * (D ^ 2) ^ β₂ := by
          gcongr <;> positivity
      _ = _ := by ring
  have hz : croftonMean α β₁ β₂ (sidesAD : Tensor4 K n) ≤ P * (D ^ 2) ^ β₁ := by
    unfold croftonMean
    have e1 : (((flatADBC (sidesAD : Tensor4 K n)).rank : ℝ)) ^ β₂ ≤ 1 := by
      have : ((flatADBC (sidesAD : Tensor4 K n)).rank : ℝ) ≤ 1 := by
        exact_mod_cast rank_sidesAD_ADBC
      exact Real.rpow_le_one (by positivity) this hβ₂
    have e2 : ((flatABCD (sidesAD : Tensor4 K n)).rank : ℝ) = D ^ 2 := by
      rw [rank_sidesAD_ABCD, hD]; push_cast; ring
    rw [e2]
    have e0 := Real.rpow_le_rpow (by positivity) (singletons_le (sidesAD : Tensor4 K n)) hα
    calc _ ≤ P * (D ^ 2) ^ β₁ * 1 := by
          gcongr <;> positivity
      _ = _ := by ring
  -- lower bound for the superposition
  have hx : P * ((D ^ 2 - 1) ^ β₁ * (D ^ 2 - 1) ^ β₂) ≤ croftonMean α β₁ β₂ (superposed : Tensor4 K n) := by
    unfold croftonMean
    have s : D ^ 4 ≤ ((flatA (superposed : Tensor4 K n)).rank * (flatB (superposed : Tensor4 K n)).rank *
        (flatC (superposed : Tensor4 K n)).rank * (flatD (superposed : Tensor4 K n)).rank : ℝ) := by
      have h1 : D ≤ ((flatA (superposed : Tensor4 K n)).rank : ℝ) := by
        rw [hD]; exact_mod_cast rank_superposed_A hab
      have h2 : D ≤ ((flatB (superposed : Tensor4 K n)).rank : ℝ) := by
        rw [hD]; exact_mod_cast rank_superposed_B hab
      have h3 : D ≤ ((flatC (superposed : Tensor4 K n)).rank : ℝ) := by
        rw [hD]; exact_mod_cast rank_superposed_C hab
      have h4 : D ≤ ((flatD (superposed : Tensor4 K n)).rank : ℝ) := by
        rw [hD]; exact_mod_cast rank_superposed_D hab
      calc D ^ 4 = D * D * D * D := by ring
        _ ≤ _ := by gcongr
    have c1 : D ^ 2 - 1 ≤ ((flatABCD (superposed : Tensor4 K n)).rank : ℝ) := by
      have := rank_superposed_ABCD (K := K) (n := n)
      have : (Fintype.card n * Fintype.card n : ℝ) ≤
          ((flatABCD (superposed : Tensor4 K n)).rank : ℝ) + 1 := by exact_mod_cast this
      rw [hD]; nlinarith
    have c2 : D ^ 2 - 1 ≤ ((flatADBC (superposed : Tensor4 K n)).rank : ℝ) := by
      have := rank_superposed_ADBC (K := K) (n := n)
      have : (Fintype.card n * Fintype.card n : ℝ) ≤
          ((flatADBC (superposed : Tensor4 K n)).rank : ℝ) + 1 := by exact_mod_cast this
      rw [hD]; nlinarith
    have g0 := Real.rpow_le_rpow (by positivity) s hα
    have g1 := Real.rpow_le_rpow hDD c1 hβ₁
    have g2 := Real.rpow_le_rpow hDD c2 hβ₂
    calc P * ((D ^ 2 - 1) ^ β₁ * (D ^ 2 - 1) ^ β₂)
        = P * (D ^ 2 - 1) ^ β₁ * (D ^ 2 - 1) ^ β₂ := by ring
      _ ≤ _ := by
          gcongr
  calc _ ≤ P * (D ^ 2) ^ β₂ + P * (D ^ 2) ^ β₁ := add_le_add hy hz
    _ = P * ((D ^ 2) ^ β₂ + (D ^ 2) ^ β₁) := by ring
    _ < P * ((D ^ 2 - 1) ^ β₁ * (D ^ 2 - 1) ^ β₂) := by gcongr
    _ ≤ _ := hx

/-- The numerical input for the square: `(35/6)^(√2 - 1) > 2`. -/
theorem two_lt_rpow_sqrt_two : (2 : ℝ) < (35 / 6) ^ (Real.sqrt 2 - 1) := by
  have hs : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hmono : (35 / 6 : ℝ) ^ ((41 / 100 : ℝ)) ≤ (35 / 6) ^ (Real.sqrt 2 - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine lt_of_lt_of_le ?_ hmono
  by_contra hle
  push Not at hle
  have h100 : ((35 / 6 : ℝ) ^ ((41 / 100 : ℝ))) ^ (100 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h100
  norm_num at h100

/-- **The square's Crofton weights fail at `d = 6`.** -/
theorem crofton_square_not_good :
    let α := (1 - Real.sqrt 2 / 2) / 2
    let β := (Real.sqrt 2 - 1) / 2
    croftonMean α β β (sidesAB : Tensor4 ℚ (Fin 6)) + croftonMean α β β (sidesAD : Tensor4 ℚ (Fin 6)) <
      croftonMean α β β (superposed : Tensor4 ℚ (Fin 6)) := by
  intro α β
  have hs1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine croftonMean_not_good α β β (by simp only [α]; linarith) (by simp only [β]; linarith)
    (by simp only [β]; linarith) (a := (0 : Fin 6)) (b := 1) (by decide) ?_
  simp only [Fintype.card_fin]
  norm_num
  -- goal: 36 ^ β + 36 ^ β < 35 ^ β * 35 ^ β
  have hβ2 : β + β = Real.sqrt 2 - 1 := by simp only [β]; ring
  rw [← Real.rpow_add (by norm_num), hβ2]
  have h36 : (36 : ℝ) ^ β = (6 : ℝ) ^ (Real.sqrt 2 - 1) := by
    rw [show (36 : ℝ) = 6 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1; simp only [β]; ring
  rw [h36]
  have h35 : (35 : ℝ) ^ (Real.sqrt 2 - 1) = (35 / 6) ^ (Real.sqrt 2 - 1) * 6 ^ (Real.sqrt 2 - 1) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [h35]
  have h6 : 0 < (6 : ℝ) ^ (Real.sqrt 2 - 1) := Real.rpow_pos_of_pos (by norm_num) _
  nlinarith [two_lt_rpow_sqrt_two]

end TensorNetworks
