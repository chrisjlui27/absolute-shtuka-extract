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

/-- The finite inverse of `(1 + x)^d` modulo `x^n`, as an integer polynomial of degree `< n`: the `d`-th power of
the geometric series, reduced mod `x^n`. -/
noncomputable def invPoly (n d : ℕ) : Polynomial ℤ :=
  ((∑ i ∈ range n, (-Polynomial.X) ^ i) ^ d) %ₘ (Polynomial.X ^ n)

omit [CharP R p] in
theorem invPoly_spec (n d : ℕ) :
    (Polynomial.X : Polynomial ℤ) ^ n ∣ (1 + Polynomial.X) ^ d * invPoly n d - 1 := by
  set G : Polynomial ℤ := (∑ i ∈ range n, (-Polynomial.X) ^ i) ^ d
  have hG := Polynomial.modByMonic_add_div G (Polynomial.X ^ n)
  have h1 : (1 + Polynomial.X) * ∑ i ∈ range n, (-Polynomial.X : Polynomial ℤ) ^ i =
      1 - (-Polynomial.X) ^ n := by
    simpa [sub_neg_eq_add] using mul_neg_geom_sum (-Polynomial.X : Polynomial ℤ) n
  have h2 : (Polynomial.X : Polynomial ℤ) ^ n ∣ (1 + Polynomial.X) ^ d * G - 1 := by
    rw [← mul_pow, h1]
    have := sub_dvd_pow_sub_pow (1 - (-Polynomial.X : Polynomial ℤ) ^ n) 1 d
    rw [one_pow] at this
    refine dvd_trans ?_ this
    rw [sub_sub_cancel_left, neg_pow, dvd_neg]
    exact dvd_mul_left _ _
  have e : (1 + Polynomial.X) ^ d * invPoly n d - 1 =
      ((1 + Polynomial.X) ^ d * G - 1) - Polynomial.X ^ n * ((1 + Polynomial.X) ^ d * (G /ₘ Polynomial.X ^ n)) := by
    have : invPoly n d = G - Polynomial.X ^ n * (G /ₘ Polynomial.X ^ n) := by
      rw [invPoly]; exact eq_sub_of_add_eq hG
    rw [this]; ring
  rw [e]
  exact dvd_sub h2 (dvd_mul_right _ _)

omit [CharP R p] in
theorem coeff_invPoly_eq_zero {n d m : ℕ} (hm : n ≤ m) : (invPoly n d).coeff m = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [invPoly]
  · refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le ?_ hm)
    have := Polynomial.natDegree_modByMonic_lt ((∑ i ∈ range n, (-Polynomial.X : Polynomial ℤ) ^ i) ^ d)
      (Polynomial.monic_X_pow (R := ℤ) n) ?_
    · rwa [Polynomial.natDegree_X_pow] at this
    intro h
    have := congrArg Polynomial.natDegree h
    simp at this
    omega

/-- The finite inverse of `(1 + T)^d` in Witt length `n`. -/
noncomputable def invPow (T : WittVector p R) (n d : ℕ) : WittVector p R :=
  Polynomial.aeval T (invPoly n d)

theorem truncate_invPow {T : WittVector p R} (hT : T.coeff 0 = 0) (n d : ℕ) :
    truncate n ((1 + T) ^ d * invPow T n d) = 1 := by
  obtain ⟨Q, hQ⟩ := invPoly_spec n d
  have h := congrArg (Polynomial.aeval T) hQ
  simp only [map_sub, map_mul, map_pow, map_add, map_one, Polynomial.aeval_X] at h
  rw [invPow, ← sub_eq_zero, ← map_one (truncate n), ← map_sub, h, map_mul, map_pow,
    ← map_pow, truncate_pow_eq_zero hT, zero_mul]

/-- Digits below `n` of `(1+T)^d · invPow` are those of `1`. -/
theorem coeff_invPow {T : WittVector p R} (hT : T.coeff 0 = 0) (n d : ℕ) {i : ℕ} (hi : i < n) :
    ((1 + T) ^ d * invPow T n d).coeff i = (1 : WittVector p R).coeff i := by
  have h := congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) (truncate_invPow (p := p) hT n d)
  have h1 : (1 : TruncatedWittVector p n R) = truncate n 1 := (map_one _).symm
  rw [h1, coeff_truncate, coeff_truncate] at h
  exact h


/-- Integers congruent mod `p^n` have the same first `n` Witt digits. -/
theorem truncate_intCast_eq {a b : ℤ} {n : ℕ} (h : a ≡ b [ZMOD (p : ℤ) ^ n]) :
    truncate n (a : WittVector p R) = truncate n (b : WittVector p R) := by
  obtain ⟨m, hm⟩ := (Int.ModEq.dvd h.symm)
  have hab : (a : WittVector p R) = b + (m : WittVector p R) * (p : WittVector p R) ^ n := by
    have : a = b + m * (p : ℤ) ^ n := by linarith [hm]
    rw [this]; push_cast; ring
  rw [hab, map_add]
  have h0 : truncate n ((m : WittVector p R) * (p : WittVector p R) ^ n) = 0 := by
    ext i
    rw [coeff_truncate]
    simpa using mul_pow_charP_coeff_zero (m : WittVector p R) i.2
  rw [h0, add_zero]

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
