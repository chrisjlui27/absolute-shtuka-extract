import OwnAbc.S03E2
import OwnAbc.S03Xi

/-!
# Input 17, part a: sums of Teichmüller vectors

Status: **ours** (Mathlib). `step3-math.md`, "Input 17, worked out".

Over `A[ε_0, ε_1, …]`, let `T = [ε_0] + … + [ε_(p−1)]` (Teichmüller vectors) and `m_p = ε_0 ⋯ ε_(p−1)`.
* `T_0 = Σ ε_k` (`teichSum_coeff_zero`);
* the coefficient of `m_p` in `T_1` is `1` in characteristic `p` (`teichSum_coeff_one`): the ghost equation
  `T_0^p + p T_1 = Σ ε_k^p` over `ℤ` gives `−p!/p = −(p−1)!`, and Wilson;
* `T_i` is homogeneous of degree `p^i` (`teichSum_upper`, `teichSum_lower`), because Witt addition is isobaric.
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight

section Free
variable {R : Type*} [CommRing R]

/-- The multilinear monomial `ε_0 ⋯ ε_(n−1)`. -/
def mlin (n : ℕ) : ℕ →₀ ℕ := ∑ k ∈ Finset.range n, Finsupp.single k 1

theorem mlin_succ (n : ℕ) : mlin (n + 1) = mlin n + Finsupp.single n 1 := by
  unfold mlin; rw [Finset.sum_range_succ]

theorem mlin_apply_self (n : ℕ) : mlin n n = 0 := by
  unfold mlin
  rw [Finsupp.finset_sum_apply]
  exact Finset.sum_eq_zero fun k hk => by
    rw [Finsupp.single_apply, if_neg (by have := Finset.mem_range.1 hk; omega)]

theorem coeff_eq_zero_of_free {P : MvPolynomial ℕ R} {k : ℕ} (hP : P ∈ supported R {i | i ≠ k})
    {a : ℕ →₀ ℕ} (ha : a k ≠ 0) : P.coeff a = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  by_contra h
  have : k ∈ P.vars := (mem_vars_iff_mem_support k).2 ⟨a, mem_support_iff.2 h, Finsupp.mem_support_iff.2 ha⟩
  exact (mem_supported.1 hP this) rfl

/-- `P` free of `ε_k`: the coefficient of `a ε_k` in `P ε_k^m` is `P_a` if `m = 1`, else `0`. -/
theorem coeff_mul_X_pow_free {P : MvPolynomial ℕ R} {k : ℕ} (hP : P ∈ supported R {i | i ≠ k})
    {a : ℕ →₀ ℕ} (ha : a k = 0) (m : ℕ) :
    (P * X k ^ m).coeff (a + Finsupp.single k 1) = if m = 1 then P.coeff a else 0 := by
  classical
  rw [X_pow_eq_monomial, coeff_mul_monomial', mul_one]
  by_cases hm : m = 1
  · subst hm
    rw [if_pos le_add_self, if_pos rfl, add_tsub_cancel_right]
  · rw [if_neg hm]
    split_ifs with hle
    · refine coeff_eq_zero_of_free hP ?_
      have := hle k
      simp only [Finsupp.add_apply, ha, Finsupp.single_eq_same, zero_add] at this
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, ha, Finsupp.single_eq_same]
      omega
    · rfl

theorem sum_X_supported [Nontrivial R] (n : ℕ) : (∑ k ∈ Finset.range n, X k : MvPolynomial ℕ R) ∈ supported R {i | i ≠ n} :=
  Subalgebra.sum_mem _ fun k hk => X_mem_supported.2 (by have := Finset.mem_range.1 hk; simp; omega)

/-- **The multinomial coefficient**: the coefficient of `ε_0 ⋯ ε_(n−1)` in `(Σ ε_k)^n` is `n!`. -/
theorem coeff_mlin_sum_pow [Nontrivial R] (n : ℕ) :
    ((∑ k ∈ Finset.range n, X k : MvPolynomial ℕ R) ^ n).coeff (mlin n) = n.factorial := by
  induction n with
  | zero => rw [pow_zero, Nat.factorial_zero, Nat.cast_one, show mlin 0 = 0 by simp [mlin], coeff_zero_one]
  | succ n ih =>
    set P : MvPolynomial ℕ R := ∑ k ∈ Finset.range n, X k
    have hfree : ∀ i, P ^ i ∈ supported R {i | i ≠ n} := fun i => pow_mem (sum_X_supported n) i
    have hterm : ∀ m ∈ Finset.range (n + 1 + 1), X n ^ m * P ^ (n + 1 - m) * ((n + 1).choose m : MvPolynomial ℕ R) =
        (C ((n + 1).choose m : R) * P ^ (n + 1 - m)) * X n ^ m := fun m _ => by
      rw [← map_natCast (C : R →+* MvPolynomial ℕ R)]; ring
    rw [Finset.sum_range_succ, add_comm P, add_pow, Finset.sum_congr rfl hterm, mlin_succ, coeff_sum]
    have hfree' : ∀ m, C ((n + 1).choose m : R) * P ^ (n + 1 - m) ∈ supported R {i | i ≠ n} := fun m =>
      mul_mem (Subalgebra.algebraMap_mem _ _) (hfree _)
    simp_rw [coeff_mul_X_pow_free (hfree' _) (mlin_apply_self n)]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1 + 1)) 1, if_pos (by simp), coeff_C_mul, Nat.add_sub_cancel, ih,
      Nat.choose_one_right, Nat.factorial_succ, Nat.cast_mul]

theorem mlin_apply (n k : ℕ) : mlin n k = if k < n then 1 else 0 := by
  classical
  unfold mlin
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq', if_congr Finset.mem_range rfl rfl]

theorem mlin_ne_single {n k e : ℕ} (he : 2 ≤ e) : mlin n ≠ Finsupp.single k e := fun h => by
  have := congrArg (· k) h
  simp only [Finsupp.single_eq_same, mlin_apply] at this
  split_ifs at this <;> omega

/-- In `Σ ε_k^e` (`e ≥ 2`) there is no multilinear term. -/
theorem coeff_mlin_sum_X_pow (n e : ℕ) (he : 2 ≤ e) :
    ((∑ k ∈ Finset.range n, X k ^ e : MvPolynomial ℕ R)).coeff (mlin n) = 0 := by
  classical
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [X_pow_eq_monomial, coeff_monomial, if_neg (mlin_ne_single he).symm]

end Free

section Teich
variable (p : ℕ) [hp : Fact p.Prime] (A : Type*) [CommRing A]

/-- `T = [ε_0] + … + [ε_(p−1)]`. -/
def teichSum : WittVector p (MvPolynomial ℕ A) :=
  ∑ k ∈ Finset.range p, WittVector.teichmuller p (X k : MvPolynomial ℕ A)

theorem teichSum_coeff_zero : (teichSum p A).coeff 0 = ∑ k ∈ Finset.range p, X k := by
  have h := map_sum (WittVector.constantCoeff (p := p) (R := MvPolynomial ℕ A))
    (fun k => WittVector.teichmuller p (X k : MvPolynomial ℕ A)) (Finset.range p)
  exact h

theorem teichSum_map {B : Type*} [CommRing B] (f : A →+* B) :
    WittVector.map (MvPolynomial.map f) (teichSum p A) = teichSum p B := by
  rw [teichSum, teichSum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [WittVector.map_teichmuller, map_X]

/-- Over `ℤ`: the multilinear coefficient of `T_1` is `−(p−1)!`. -/
theorem teichSum_coeff_one_int :
    ((teichSum p ℤ).coeff 1).coeff (mlin p) = -((p - 1).factorial : ℤ) := by
  have hg : WittVector.ghostComponent 1 (teichSum p ℤ) = ∑ k ∈ Finset.range p, (X k : MvPolynomial ℕ ℤ) ^ p := by
    rw [teichSum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [WittVector.ghostComponent_teichmuller, pow_one]
  rw [WittVector.ghostComponent_apply, wittPolynomial_one, map_add, map_mul, map_pow, aeval_C, aeval_X,
    aeval_X, teichSum_coeff_zero] at hg
  have h2 := congrArg (fun P : MvPolynomial ℕ ℤ => P.coeff (mlin p)) hg
  rw [MvPolynomial.coeff_add, coeff_mlin_sum_X_pow p p hp.out.two_le, coeff_mlin_sum_pow,
    ← Algebra.smul_def, coeff_smul, smul_eq_mul] at h2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hfac : (p.factorial : ℤ) = p * ((p - 1).factorial : ℤ) := by
    rw [← Nat.mul_factorial_pred hp.out.ne_zero]; push_cast; ring
  rw [hfac] at h2
  have : (p : ℤ) * (((teichSum p ℤ).coeff 1).coeff (mlin p) + ((p - 1).factorial : ℤ)) = 0 := by
    linear_combination h2
  have := (mul_eq_zero.1 this).resolve_left hp0
  linarith

/-- In characteristic `p`: the multilinear coefficient of `T_1` is `1` (Wilson). -/
theorem teichSum_coeff_one [CharP A p] : ((teichSum p A).coeff 1).coeff (mlin p) = 1 := by
  rw [← teichSum_map p ℤ (Int.castRingHom A), WittVector.map_coeff, coeff_map, teichSum_coeff_one_int]
  have hw : (((p - 1).factorial : ℕ) : A) = -1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) A) (ZMod.wilsons_lemma (p := p))
    rwa [map_natCast, map_neg, map_one] at this
  rw [eq_intCast, Int.cast_neg, Int.cast_natCast, hw, neg_neg]

/-- `T_i` has all its monomials of degree `≤ p^i` … -/
theorem teichSum_upper : DigitsIn p (polyFil ℕ A (fun _ => (1 : ℝ))) 1 (teichSum p A) := by
  refine Finset.sum_induction _ (DigitsIn p (polyFil ℕ A (fun _ => (1 : ℝ))) 1)
    (fun x y hx hy => add_mem' _ zero_le_one hx hy) (zero_mem' _ _) fun k _ => ?_
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [WittVector.teichmuller_coeff_zero, pow_zero, mul_one]; exact X_mem_polyF _ k
  · rw [WittVector.teichmuller_coeff_pos _ _ i hi]; exact zero_mem _

/-- … and `≥ p^i`. -/
theorem teichSum_lower : DigitsIn p (polyFil ℕ A (fun _ => (-1 : ℝ))) (-1) (teichSum p A) := by
  refine Finset.sum_induction _ (DigitsIn p (polyFil ℕ A (fun _ => (-1 : ℝ))) (-1))
    (fun x y hx hy => add_mem_neg _ zero_le_one hx hy) (zero_mem' _ _) fun k _ => ?_
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [WittVector.teichmuller_coeff_zero, pow_zero, mul_one]; exact X_mem_polyF _ k
  · rw [WittVector.teichmuller_coeff_pos _ _ i hi]; exact zero_mem _

end Teich

end OwnAbc.Step3
