import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Basic.Real.Basic

/-!
# Fritz derivations at the residue endpoints of the 2-site integral spectrum

Companion to `research/fritz-derivation/fritz-derivation-memo.md` (project files, Dec 22 2026).

Fritz, *Abstract Vergleichsstellensätze for preordered semifields and semirings II*
(arXiv 2112.05949), adds to the spectrum monotone `φ`-derivations
`D (x * y) = φ x * D y + D x * φ y` at *degenerate* monotone homomorphisms `φ`
(those constant on preorder classes). This file records four facts.

1. `no_degenerate_hom`: if `0 ≤ 1` (every tensor-restriction semiring) there are no degenerate
   homomorphisms, so Part II adds nothing to Strassen's spectrum there.
2. `deriv_pow`, `deriv_sq_of_kernel`, `deriv_pow_of_unit`: every derivation is homogeneous;
   at a point that kills `c` it vanishes on `c ^ n` for `n ≥ 2`; at a point with `φ c = 1` it is
   linear in `n`. Neither can produce `log rad`, which satisfies `rad (c ^ n) = rad c`.
3. The ℓ-local Smith-exponent model of 2-site integral tensors: the residue endpoint `φ₀ = count 0`
   (rank mod ℓ) has the derivation `D₁ = count 1` (`count_one_tensor`), the size point has the
   derivation `Σ exponents = v_ℓ (det)` (`sum_tensor`). `D₁` is not monotone for integral restriction
   (`count_one_not_monotone`, `count_one_not_antitone`) and is monotone once the residue rank is
   frozen (`count_one_mono_of_residue`).
4. `pell_no_go`: the triples `1 + 8 y² = x²` have no prime dividing `abc` exactly once, so the
   endpoint derivation, summed with weights `log ℓ`, is `0` on an infinite family with `c → ∞`.
   No inequality `log c ≤ K · Σ_ℓ log ℓ · D₁ + C` can hold.
-/

namespace FritzDerivation

/-! ## 1. Degenerate homomorphisms need `1 ≱ 0` -/

/-- A degenerate monotone homomorphism is constant on preorder classes. If `0 ≤ 1` there is none. -/
theorem no_degenerate_hom {S : Type*} [Semiring S] [Preorder S] (h01 : (0 : S) ≤ 1)
    (φ : S →+* ℝ) (hdeg : ∀ x y : S, x ≤ y → φ x = φ y) : False := by
  have h := hdeg 0 1 h01
  simp at h

/-! ## 2. Derivations are homogeneous -/

section Derivation

variable {S : Type*} [CommSemiring S] (φ : S →+* ℝ) (D : S → ℝ)

/-- The Leibniz rule of a `φ`-derivation. -/
def IsDerivation : Prop := ∀ x y : S, D (x * y) = φ x * D y + D x * φ y

variable {φ D}

theorem deriv_pow (hD : IsDerivation φ D) (x : S) (n : ℕ) :
    D (x ^ (n + 1)) = (n + 1) * φ x ^ n * D x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hD, ih, map_pow]
    push_cast
    ring

/-- At a point that kills `c` (a residue endpoint with `ℓ ∣ c`) a derivation vanishes on `c ^ n`,
`n ≥ 2`: first-order information only sees `c` to first order. -/
theorem deriv_sq_of_kernel (hD : IsDerivation φ D) {c : S} (hc : φ c = 0) (n : ℕ) :
    D (c ^ (n + 2)) = 0 := by
  rw [deriv_pow hD, hc]
  simp

/-- At a point with `φ c = 1` (e.g. the size point on a `1 × 1` tensor) a derivation is linear in
the exponent, like a valuation. -/
theorem deriv_pow_of_unit (hD : IsDerivation φ D) {c : S} (hc : φ c = 1) (n : ℕ) :
    D (c ^ (n + 1)) = (n + 1) * D c := by
  rw [deriv_pow hD, hc]
  simp

/-- A derivation that is also power-invariant, as `log rad` is (`rad (c²) = rad c`), vanishes at
every `c` with `φ c = 1` and at every `c` with `φ c = 0`. -/
theorem rad_like_deriv_vanishes (hD : IsDerivation φ D) {c : S}
    (hrad : D (c ^ 2) = D c) (hc : φ c = 1 ∨ φ c = 0) : D c = 0 := by
  rcases hc with hc | hc
  · have h := deriv_pow_of_unit hD hc 1
    rw [hrad] at h
    norm_num at h
    linarith
  · have h := deriv_sq_of_kernel hD hc 0
    simpa [hrad] using h

end Derivation

/-! ## 3. The ℓ-local Smith-exponent model

At a prime `ℓ`, a full-rank integral matrix up to `GL(ℤ_ℓ)`-equivalence is the multiset of
`ℓ`-adic valuations of its elementary divisors. Block sum is `+`; Kronecker product sends
exponents `a, b` to `a + b` (Smith forms of diagonal matrices multiply). -/

/-- Smith exponents at one prime. -/
abbrev Exps := Multiset ℕ

/-- Kronecker product on Smith exponents. -/
def tensor (T U : Exps) : Exps := (T ×ˢ U).map (fun p => p.1 + p.2)

@[simp] theorem tensor_zero_left (U : Exps) : tensor 0 U = 0 := by simp [tensor]

theorem tensor_cons (a : ℕ) (T U : Exps) :
    tensor (a ::ₘ T) U = U.map (a + ·) + tensor T U := by
  simp [tensor, Multiset.cons_product, Multiset.map_map]

theorem count_map_add (a k : ℕ) (U : Exps) :
    (U.map (a + ·)).count k = if a ≤ k then U.count (k - a) else 0 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Multiset.count_map_eq_count' _ _ (add_right_injective a)]
    simp
  · rw [Multiset.count_eq_zero]
    simp only [Multiset.mem_map, not_exists, not_and]
    intro x _ hx
    omega

theorem card_tensor (T U : Exps) :
    Multiset.card (tensor T U) = Multiset.card T * Multiset.card U := by
  simp [tensor]

/-- The residue endpoint `φ₀ = rank mod ℓ = #{exponent 0}` is multiplicative. -/
theorem count_zero_tensor (T U : Exps) :
    (tensor T U).count 0 = T.count 0 * U.count 0 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    rw [tensor_cons, Multiset.count_add, count_map_add, ih, Multiset.count_cons]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp; ring
    · have : ¬ a ≤ 0 := by omega
      have : (0 : ℕ) ≠ a := by omega
      simp [*]

/-- **The endpoint derivation.** `D₁ = #{exponent 1}` is a `φ₀`-derivation:
`D₁ (T ⊗ U) = φ₀ T · D₁ U + D₁ T · φ₀ U`. It is `d/dε` at `ε = 0` of `Σ ε^{aᵢ}`. -/
theorem count_one_tensor (T U : Exps) :
    (tensor T U).count 1 = T.count 0 * U.count 1 + T.count 1 * U.count 0 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    rw [tensor_cons, Multiset.count_add, count_map_add, ih, Multiset.count_cons,
      Multiset.count_cons]
    match a with
    | 0 => simp; ring
    | 1 => simp; ring
    | n + 2 =>
      have h1 : ¬ n + 2 ≤ 1 := by omega
      simp [h1]

/-- At the size point (`ε = 1`) the derivation is `Σ exponents = v_ℓ (det)`:
`v(det (T ⊗ U)) = |U| · v(det T) + |T| · v(det U)`. Weighted by `log ℓ` and summed this is
`log |det|`, a height. -/
theorem sum_tensor (T U : Exps) :
    (tensor T U).sum = Multiset.card U * T.sum + Multiset.card T * U.sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    rw [tensor_cons, Multiset.sum_add, ih, Multiset.sum_cons, Multiset.card_cons,
      Multiset.sum_map_add]
    simp [Multiset.map_const', Multiset.sum_replicate]
    ring

/-- Rank modulo `ℓ^{k+1}`: the number of exponents `≤ k`. -/
def rk (k : ℕ) (T : Exps) : ℕ := T.countP (· ≤ k)

/-- Integral restriction `PMQ` between full-rank square matrices of the same size, read at `ℓ`:
ranks modulo every `ℓ^{k+1}` can only drop. -/
def Restricts (T U : Exps) : Prop :=
  Multiset.card T = Multiset.card U ∧ ∀ k, rk k T ≤ rk k U

theorem rk_cons (k a : ℕ) (T : Exps) : rk k (a ::ₘ T) = rk k T + if a ≤ k then 1 else 0 :=
  Multiset.countP_cons _ _ _

theorem count_one_eq (T : Exps) : T.count 1 + rk 0 T = rk 1 T := by
  induction T using Multiset.induction_on with
  | empty => simp [rk]
  | cons a T ih =>
    rw [rk_cons, rk_cons, Multiset.count_cons]
    split_ifs <;> omega

/-- `ℓ · I₁` restricts to `I₁` but has larger `D₁`: not monotone. -/
theorem count_one_not_monotone :
    Restricts (1 ::ₘ 0) (0 ::ₘ 0) ∧ (1 ::ₘ 0 : Exps).count 1 > (0 ::ₘ 0 : Exps).count 1 := by
  refine ⟨⟨rfl, fun k => ?_⟩, by decide⟩
  rw [rk_cons, rk_cons]
  split_ifs <;> (simp [rk]; try omega)

/-- `ℓ² · I₁` restricts to `ℓ · I₁` but has smaller `D₁`: not antitone either. -/
theorem count_one_not_antitone :
    Restricts (2 ::ₘ 0) (1 ::ₘ 0) ∧ (2 ::ₘ 0 : Exps).count 1 < (1 ::ₘ 0 : Exps).count 1 := by
  refine ⟨⟨rfl, fun k => ?_⟩, by decide⟩
  rw [rk_cons, rk_cons]
  split_ifs <;> (simp [rk]; try omega)

/-- Once the residue rank is frozen (restriction by matrices invertible mod `ℓ`, which makes `φ₀`
degenerate in Fritz's sense), `D₁` is monotone. -/
theorem count_one_mono_of_residue {T U : Exps} (h : Restricts T U) (h0 : rk 0 T = rk 0 U) :
    T.count 1 ≤ U.count 1 := by
  have hT := count_one_eq T
  have hU := count_one_eq U
  have := h.2 1
  omega

/-! ## 4. The Pell no-go -/

/-- Solutions of `x² = 8 y² + 1`: `(3,1), (17,6), (99,35), …`. -/
def pell : ℕ → ℕ × ℕ
  | 0 => (3, 1)
  | n + 1 => (3 * (pell n).1 + 8 * (pell n).2, (pell n).1 + 3 * (pell n).2)

theorem pell_eq (n : ℕ) : (pell n).1 ^ 2 = 8 * (pell n).2 ^ 2 + 1 := by
  induction n with
  | zero => simp [pell]
  | succ n ih =>
    simp only [pell]
    nlinarith [ih]

theorem pell_pos (n : ℕ) : 0 < (pell n).1 ∧ 0 < (pell n).2 := by
  induction n with
  | zero => simp [pell]
  | succ n ih => simp only [pell]; omega

theorem pell_ge (n : ℕ) : n + 3 ≤ (pell n).1 := by
  induction n with
  | zero => simp [pell]
  | succ n ih =>
    have := (pell_pos n).2
    simp only [pell]
    omega

/-- No prime divides `2 m²` exactly once when `m` is even. -/
theorem padicValNat_two_mul_sq_ne_one {m : ℕ} (hm0 : m ≠ 0) (hm : 2 ∣ m) (ℓ : ℕ)
    (hℓ : ℓ.Prime) : padicValNat ℓ (2 * m ^ 2) ≠ 1 := by
  have := Fact.mk hℓ
  rw [padicValNat.mul (by norm_num) (pow_ne_zero 2 hm0), padicValNat.pow m 2]
  by_cases h2 : ℓ = 2
  · subst h2
    have : 1 ≤ padicValNat 2 m := one_le_padicValNat_of_dvd hm0 hm
    simp
    omega
  · have : padicValNat ℓ 2 = 0 :=
      padicValNat.eq_zero_of_not_dvd (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hℓ
        Nat.prime_two).1 h))
    omega

/-- **Pell no-go.** For every bound `C` there is an abc triple `1 + 8y² = x²` with `c = x² > C`
and no prime dividing `abc` exactly once. So the residue-endpoint derivation
`Σ_ℓ log ℓ · D₁,ℓ (abc) = log ∏_{ℓ ∥ abc} ℓ` vanishes on an infinite family with `c → ∞`. -/
theorem pell_no_go (C : ℕ) : ∃ x y : ℕ, 1 + 8 * y ^ 2 = x ^ 2 ∧ C < x ^ 2 ∧
    ∀ ℓ : ℕ, ℓ.Prime → padicValNat ℓ (1 * (8 * y ^ 2) * x ^ 2) ≠ 1 := by
  obtain ⟨hx, hy⟩ := pell_pos C
  refine ⟨(pell C).1, (pell C).2, by rw [pell_eq]; ring, ?_, ?_⟩
  · have := pell_ge C
    nlinarith
  · intro ℓ hℓ
    have hm : 1 * (8 * (pell C).2 ^ 2) * (pell C).1 ^ 2 =
        2 * (2 * (pell C).1 * (pell C).2) ^ 2 := by ring
    rw [hm]
    exact padicValNat_two_mul_sq_ne_one (by positivity) (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _)
      ℓ hℓ

end FritzDerivation
