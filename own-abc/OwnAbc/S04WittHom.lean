import OwnAbc.S04Witt

/-!
# Step 4: Witt multiplication is homogeneous in each factor

Status: **ours** (Mathlib only). Digit `j` of `A · B` is a polynomial in the digits of `A` and `B`; giving the digit
`B_i` weight `p^i`, every monomial has `B`-weight exactly `p^j`. Proof by Teichmüller scaling of `B` with a formal
variable `c`: `A · ([c] B) = [c] (A · B)`, and `[c]` scales digit `i` by `c^(p^i)`; compare the powers of `c`.
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial WittVector Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-- The weight of the second factor's digits. -/
def wB (v : Fin 2 × ℕ) : ℕ := if v.1 = 1 then p ^ v.2 else 0

theorem aeval_monomial_scale {R : Type*} [CommRing R] {σ : Type*} (w : σ → ℕ) (m : σ →₀ ℕ) (r : R) :
    aeval (fun v => (X (some v) : MvPolynomial (Option σ) R) * X none ^ w v) (monomial m r) =
      monomial (Finsupp.mapDomain some m + Finsupp.single none (Finsupp.weight w m)) r := by
  classical
  rw [aeval_monomial, monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [Finsupp.prod_single_index (by simp)]
  simp only [algebraMap_eq, Finsupp.prod, mul_pow, prod_mul_distrib, ← pow_mul,
    prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _)]

theorem aeval_scale {R : Type*} [CommRing R] {σ : Type*} (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun v => (X (some v) : MvPolynomial (Option σ) R) * X none ^ w v) F =
      ∑ m ∈ F.support, monomial (Finsupp.mapDomain some m + Finsupp.single none (Finsupp.weight w m)) (F.coeff m) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  exact sum_congr rfl fun m _ => aeval_monomial_scale w m _

/-- Scaling the second factor's digits by `c^(p^i)` scales digit `j` of the product by `c^(p^j)`. -/
theorem wittMul_scale (j : ℕ) :
    aeval (fun v : Fin 2 × ℕ => (X (some v) : MvPolynomial (Option (Fin 2 × ℕ)) ℤ) * X none ^ wB (p := p) v)
      (wittMul p j) = X none ^ p ^ j * rename some (wittMul p j) := by
  set c : MvPolynomial (Option (Fin 2 × ℕ)) ℤ := X none
  set A : WittVector p (MvPolynomial (Option (Fin 2 × ℕ)) ℤ) := WittVector.mk p fun i => X (some (0, i))
  set B : WittVector p (MvPolynomial (Option (Fin 2 × ℕ)) ℤ) := WittVector.mk p fun i => X (some (1, i))
  have h := congrArg (fun x : WittVector p _ => x.coeff j)
    (show A * (teichmuller p c * B) = teichmuller p c * (A * B) by ring)
  rw [coeff_teichmuller_mul, mul_coeff, mul_coeff] at h
  convert h using 1
  · unfold peval
    apply congrArg (fun f => aeval f (wittMul p j))
    funext v
    rcases v with ⟨b, i⟩
    fin_cases b
    · simp [A, wB]
    · show X (some (1, i)) * c ^ (if (1 : Fin 2) = 1 then p ^ i else 0) = (teichmuller p c * B).coeff i
      rw [if_pos rfl, coeff_teichmuller_mul]
      simp [B, mul_comm]
  · congr 1
    unfold peval
    rw [← aeval_X_left_apply (rename some (wittMul p j)), aeval_rename]
    apply congrArg (fun f => aeval f (wittMul p j))
    funext v
    rcases v with ⟨b, i⟩
    fin_cases b <;> simp [A, B]

theorem coeff_X_pow_mul_rename {R : Type*} [CommRing R] {σ : Type*} (e : ℕ) (F : MvPolynomial σ R)
    (m : σ →₀ ℕ) (k : ℕ)
    (h : (X none ^ e * rename some F : MvPolynomial (Option σ) R).coeff
      (Finsupp.mapDomain some m + Finsupp.single none k) ≠ 0) : k = e := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul'] at h
  split_ifs at h with hle
  · have hle' := hle none
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.mapDomain_notin_range _ _
      (by simp : none ∉ Set.range some), zero_add] at hle'
    rw [one_mul] at h
    by_contra hne
    apply h
    apply coeff_rename_eq_zero
    intro u hu
    have := congrArg (fun f => f none) hu
    simp only [Finsupp.mapDomain_notin_range _ _ (by simp : none ∉ Set.range some), Finsupp.tsub_apply,
      Finsupp.add_apply, Finsupp.single_eq_same, zero_add] at this
    omega
  · exact absurd rfl h

/-- **Homogeneity from scaling.** If scaling every variable `v` by `c^(w v)` multiplies `F` by `c^N`, then every
monomial of `F` has weight `N`. -/
theorem weight_eq_of_scale {R : Type*} [CommRing R] {σ : Type*} (w : σ → ℕ) (F : MvPolynomial σ R) (N : ℕ)
    (hs : aeval (fun v => (X (some v) : MvPolynomial (Option σ) R) * X none ^ w v) F = X none ^ N * rename some F)
    {m : σ →₀ ℕ} (hm : m ∈ F.support) : Finsupp.weight w m = N := by
  classical
  have h := congrArg (fun G => G.coeff (Finsupp.mapDomain some m + Finsupp.single none
    (Finsupp.weight w m))) hs
  rw [aeval_scale, coeff_sum] at h
  rw [sum_eq_single m] at h
  · rw [coeff_monomial, if_pos rfl] at h
    exact coeff_X_pow_mul_rename _ _ m _ (h ▸ mem_support_iff.1 hm)
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    intro he
    apply hb
    ext v
    have hv := DFunLike.congr_fun he (some v)
    simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, if_false, add_zero] at hv
    rw [Finsupp.mapDomain_apply_of_injective (Option.some_injective σ),
      Finsupp.mapDomain_apply_of_injective (Option.some_injective σ)] at hv
    exact hv
  · intro h'; exact absurd hm h'

/-- **Witt multiplication is homogeneous of weight `p^j` in the second factor.** -/
theorem wittMul_hom (j : ℕ) {m : Fin 2 × ℕ →₀ ℕ} (hm : m ∈ (wittMul p j).support) :
    Finsupp.weight (wB (p := p)) m = p ^ j :=
  weight_eq_of_scale _ _ _ (wittMul_scale (p := p) j) hm

/-- The weight of the first factor's digits. -/
def wA (v : Fin 2 × ℕ) : ℕ := if v.1 = 0 then p ^ v.2 else 0

theorem wittMul_scaleA (j : ℕ) :
    aeval (fun v : Fin 2 × ℕ => (X (some v) : MvPolynomial (Option (Fin 2 × ℕ)) ℤ) * X none ^ wA (p := p) v)
      (wittMul p j) = X none ^ p ^ j * rename some (wittMul p j) := by
  set c : MvPolynomial (Option (Fin 2 × ℕ)) ℤ := X none
  set A : WittVector p (MvPolynomial (Option (Fin 2 × ℕ)) ℤ) := WittVector.mk p fun i => X (some (0, i))
  set B : WittVector p (MvPolynomial (Option (Fin 2 × ℕ)) ℤ) := WittVector.mk p fun i => X (some (1, i))
  have h := congrArg (fun x : WittVector p _ => x.coeff j)
    (show (teichmuller p c * A) * B = teichmuller p c * (A * B) by ring)
  rw [coeff_teichmuller_mul, mul_coeff, mul_coeff] at h
  convert h using 1
  · unfold peval
    apply congrArg (fun f => aeval f (wittMul p j))
    funext v
    rcases v with ⟨b, i⟩
    fin_cases b
    · show X (some (0, i)) * c ^ (if (0 : Fin 2) = 0 then p ^ i else 0) = (teichmuller p c * A).coeff i
      rw [if_pos rfl, coeff_teichmuller_mul]
      simp [A, mul_comm]
    · simp [B, wA]
  · congr 1
    unfold peval
    rw [← aeval_X_left_apply (rename some (wittMul p j)), aeval_rename]
    apply congrArg (fun f => aeval f (wittMul p j))
    funext v
    rcases v with ⟨b, i⟩
    fin_cases b <;> simp [A, B]

/-- **Witt multiplication is homogeneous of weight `p^j` in the first factor.** -/
theorem wittMul_homA (j : ℕ) {m : Fin 2 × ℕ →₀ ℕ} (hm : m ∈ (wittMul p j).support) :
    Finsupp.weight (wA (p := p)) m = p ^ j :=
  weight_eq_of_scale _ _ _ (wittMul_scaleA (p := p) j) hm

end OwnAbc.Step4
