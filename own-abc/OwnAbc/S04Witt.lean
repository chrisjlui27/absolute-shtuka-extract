import Mathlib

/-!
# Step 4, Witt toolkit: a finite inverse of `1 + V(…)`

Our own. In Witt length `n`, an element `T` with zero first digit has `T^n = 0`, so `1 + T` has the finite inverse
`(∑_{i<n} (-T)^i)`; we use its `d`-th power for `(1 + T)^(-d)`. (The release uses a binomial series instead; any
inverse mod `T^n` works, and the geometric one has the shortest proof.)
-/

namespace OwnAbc.Step4

open WittVector Finset

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

/-- A Witt vector with zero first digit has `m`-th power vanishing in the first `m` digits. -/
theorem pow_coeff_eq_zero {x : WittVector p R} (hx : x.coeff 0 = 0) (m : ℕ) :
    ∀ i < m, (x ^ m).coeff i = 0 := by
  have hV : x = verschiebung^[1] (x.shift 1) :=
    eq_iterate_verschiebung (fun i hi => by interval_cases i; exact hx)
  suffices h : ∀ m, ∃ y, x ^ m = verschiebung^[m] y by
    obtain ⟨y, hy⟩ := h m
    intro i hi; rw [hy]; exact iterate_verschiebung_coeff_eq_zero y hi
  intro m
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨frobenius^[1] y * frobenius^[m] (x.shift 1), ?_⟩
    rw [pow_succ, hy]
    conv_lhs => rw [hV]
    exact iterate_verschiebung_mul _ _ _ _

theorem truncate_pow_eq_zero {x : WittVector p R} (hx : x.coeff 0 = 0) (n : ℕ) :
    truncate n (x ^ n) = 0 := by
  ext i
  rw [coeff_truncate]
  simpa using pow_coeff_eq_zero hx n i i.2

/-- The finite inverse of `(1 + T)^d`. -/
noncomputable def invPow (T : WittVector p R) (n d : ℕ) : WittVector p R :=
  (∑ i ∈ range n, (-T) ^ i) ^ d

theorem truncate_invPow {T : WittVector p R} (hT : T.coeff 0 = 0) (n d : ℕ) :
    truncate n ((1 + T) ^ d * invPow T n d) = 1 := by
  have h : (1 + T) * ∑ i ∈ range n, (-T) ^ i = 1 - (-T) ^ n := by
    simpa [sub_neg_eq_add] using mul_neg_geom_sum (-T) n
  rw [invPow, ← mul_pow, h, map_pow, map_sub, map_one, neg_pow, map_mul, map_pow (truncate n) T n,
    ← map_pow, truncate_pow_eq_zero hT, mul_zero, sub_zero, one_pow]

/-- Digits below `n` of `(1+T)^d · invPow` are those of `1`. -/
theorem coeff_invPow {T : WittVector p R} (hT : T.coeff 0 = 0) (n d : ℕ) {i : ℕ} (hi : i < n) :
    ((1 + T) ^ d * invPow T n d).coeff i = (1 : WittVector p R).coeff i := by
  have h := congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) (truncate_invPow (p := p) hT n d)
  have h1 : (1 : TruncatedWittVector p n R) = truncate n 1 := (map_one _).symm
  rw [h1, coeff_truncate, coeff_truncate] at h
  exact h


section Teich

open MvPolynomial

omit [CharP R p] in
/-- The universal case of Teichmüller scaling, proved through ghost components over `ℚ`. -/
theorem teichmuller_mul_universal :
    teichmuller p (X none : MvPolynomial (Option ℕ) ℤ) * WittVector.mk p (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  set φ : MvPolynomial (Option ℕ) ℤ →+* MvPolynomial (Option ℕ) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hφ : Function.Injective φ := MvPolynomial.map_injective _ (Int.cast_injective)
  apply WittVector.map_injective φ hφ
  have : Invertible (p : MvPolynomial (Option ℕ) ℚ) :=
    (invertibleOfNonzero (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℚ) ≠ 0)).map (algebraMap ℚ _) |>.copy _
      (by simp)
  apply (ghostMap.bijective_of_invertible p (MvPolynomial (Option ℕ) ℚ)).1
  funext n
  rw [ghostMap_apply, ghostMap_apply, map_mul, map_teichmuller, map_mul, ghostComponent_teichmuller,
    ghostComponent_apply,
    ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [WittVector.map_coeff, WittVector.coeff_mk, map_mul, map_pow, φ, map_X]
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hi]
  ring

omit [CharP R p] in
/-- Teichmüller scaling: `([c]·x)_j = c^(p^j) · x_j`. -/
theorem coeff_teichmuller_mul (c : R) (x : WittVector p R) (j : ℕ) :
    (teichmuller p c * x).coeff j = c ^ p ^ j * x.coeff j := by
  let f : MvPolynomial (Option ℕ) ℤ →+* R := (aeval (fun o : Option ℕ => o.elim c x.coeff)).toRingHom
  have hx : WittVector.map f (WittVector.mk p (fun i => X (some i))) = x := by
    ext i; simp [f, WittVector.map_coeff]
  have hc : f (X none) = c := by simp [f]
  have := congrArg (fun y => (WittVector.map f y).coeff j) (teichmuller_mul_universal (p := p))
  simp only [map_mul, map_teichmuller, hx, hc] at this
  rw [this, WittVector.map_coeff, WittVector.coeff_mk]
  simp [f]

end Teich

end OwnAbc.Step4
