/-
Clause "read at each prime by the cheapest lift along `t = ℓ`" of the Definition.

Lean anchor for `research/zl-grading-clause/zl-grading-clause-memo.md` §2 (Dec 25 2026), against the
release's per-prime functional `sInfLog`
(`P/Framework/FlatPrimeFunctionals/PadicTensorValuations/SInfIntegral.lean`).

A *monomial lift* of a rational tensor `T` along `t ↦ ℓ` is a finite formal sum `∑ⱼ sⱼ t^(mⱼ)` of
monomials with nonzero `ℓ`-integral coefficient tensors `sⱼ` and integer degrees `mⱼ` (negative degrees
allowed), whose value at `t = ℓ` is `T`. Its *Gauss cost* for a base valuation `F` and a unit `G` is
`∑ⱼ ε^(mⱼ) φ(sⱼ)` with `ε = exp (-1/G)` and `φ = exp (F / G)`.

* `sInfLog_eq_sInf_lift`: **`sInfLog F ℓ G T y = inf over monomial lifts L of T of G · log (cost L)`**.
  The release's functional is the infimum of the Gauss cost over the fibre of `t ↦ ℓ`: a pushforward,
  with no map back.
* `costSet_smul_prime`: multiplying a lift by `t` gives `cost-set (ℓ • T) = cost-set T - 1`; this is the
  formal source of the release's `ψ(ℓ T) = ψ(T) - 1`, and the reason negative degrees are needed.
* `exists_lift_add`: the concatenation of two lifts is a lift of the sum, and costs add (the sum bound).

What is *not* proved: that one may merge monomials of equal degree, that is, that the infimum over
Laurent polynomials `∑ₘ sₘ tᵐ` with distinct degrees equals the one over monomial lifts. The memo's
hand proof uses `φ(s + s') ≤ φ(s) + φ(s')` for this. The field `TensorValuation.add` gives only
`F(s + s') ≤ max (F s) (F s') + F(equality tensor)`, which does not imply it for every `G`. The
infimum over merged lifts is at least `sInfLog` (they are monomial lifts). `LiftInfimumMerged.lean`
proves equality when `exp (F / G)` is subadditive, and the memo of Dec 25
(`research/lean-anchor-gaps/`) gives a valuation and `G` for which equality fails.
-/
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.SInfIntegral
import P.Framework.TensorValuations.LabelledTensors.OfIsomorphic

noncomputable section

namespace AbsoluteShtuka.LiftInfimum

open ArithmeticProofFramework ArithmeticProofFramework.FlatRealization Finset

variable {V P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

/-- A lift of `T` along `t ↦ ℓ`, presented as a finite sum of monomials `coeff j · t ^ deg j` with
nonzero `ℓ`-integral coefficients. -/
structure MonomialLift (ℓ : ℕ) (T : (∀ v, X v) → ℚ) where
  /-- The number of monomials. -/
  J : ℕ
  /-- The coefficient tensors. -/
  coeff : Fin J → (∀ v, X v) → ℚ
  /-- The degrees in `t`. -/
  deg : Fin J → ℤ
  ne_zero : ∀ j, coeff j ≠ 0
  integral : ∀ j x, padicNorm ℓ (coeff j x) ≤ 1
  /-- The value at `t = ℓ` is `T`. -/
  eval : T = ∑ j, ((ℓ : ℚ) ^ deg j) • coeff j

/-- The Gauss cost `∑ⱼ ε^(mⱼ) φ(sⱼ)` of a monomial lift, `ε = exp (-1/G)`, `φ = exp (F/G)`. -/
def MonomialLift.cost {ℓ : ℕ} {T : (∀ v, X v) → ℚ} (L : MonomialLift ℓ T) (F : TensorValuation P)
    (G : ℝ) (y : V → P) : ℝ :=
  ∑ j, Real.exp (-(L.deg j : ℝ) / G) * Real.exp (F.val (labelledTensor (L.coeff j) y) / G)

/-- The set of the costs `G log (cost L)` of the monomial lifts of `T`. -/
def costSet (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : Set ℝ :=
  {r | ∃ L : MonomialLift ℓ T, r = G * Real.log (L.cost F G y)}

/-- A valuation does not see nonzero rational scalars. -/
theorem val_smul [Nonempty V] (F : TensorValuation P) {c : ℚ} (hc : c ≠ 0) {S : (∀ v, X v) → ℚ}
    (hS : S ≠ 0) (y : V → P) :
    F.val (labelledTensor (c • S) y) = F.val (labelledTensor S y) := by
  have hcS : c • S ≠ 0 := smul_ne_zero hc hS
  refine le_antisymm (F.mono _ _ y (IsRationalTensorRestriction.smul c S) hcS) ?_
  have back := F.mono _ _ y (IsRationalTensorRestriction.smul c⁻¹ (c • S))
    (by rwa [inv_smul_smul₀ hc])
  rwa [inv_smul_smul₀ hc] at back

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem prime_ne_zero : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.out.ne_zero

/-- The `ℓ`-adic norm of `ℓ ^ m`. -/
theorem padicNorm_prime_zpow (m : ℤ) : padicNorm ℓ ((ℓ : ℚ) ^ m) = (ℓ : ℚ) ^ (-m) := by
  have pow (n : ℕ) : padicNorm ℓ ((ℓ : ℚ) ^ n) = (ℓ : ℚ) ^ (-(n : ℤ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, Nat.cast_succ, neg_add,
        zpow_add₀ prime_ne_zero, zpow_neg_one]
  cases m with
  | ofNat n => simpa using pow n
  | negSucc n =>
    rw [zpow_negSucc, inv_eq_one_div, padicNorm.div, pow (n + 1), padicNorm.one, one_div,
      ← zpow_neg, Int.negSucc_eq]
    push_cast
    rfl

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
/-- `t` has norm at most `ℓ ^ (-m)` iff `ℓ ^ (-m) t` is `ℓ`-integral. -/
theorem padicNormCondition_iff (m : ℤ) (t : (∀ v, X v) → ℚ) :
    PadicNormCondition ℓ m t ↔ ∀ x, padicNorm ℓ ((((ℓ : ℚ) ^ (-m)) • t) x) ≤ 1 := by
  have pos : (0 : ℚ) < (ℓ : ℚ) ^ m := zpow_pos (Nat.cast_pos.2 hℓ.out.pos) m
  refine forall_congr' fun x => ?_
  rw [Pi.smul_apply, smul_eq_mul, padicNorm.mul, padicNorm_prime_zpow, neg_neg, zpow_neg,
    inv_eq_one_div, le_div_iff₀ pos, mul_comm]

variable [Nonempty V]

/-- **The release's per-prime functional is an infimum over lifts.** `sInfLog F ℓ G T y` is the
infimum of `G log (Gauss cost)` over the monomial lifts of `T` along `t ↦ ℓ`. -/
theorem sInfLog_eq_sInf_lift (F : TensorValuation P) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) :
    sInfLog F ℓ G T y = sInf (costSet F ℓ G T y) := by
  have exp_split (f : ℝ) (m : ℤ) :
      Real.exp ((f - m) / G) = Real.exp (-(m : ℝ) / G) * Real.exp (f / G) := by
    rw [← Real.exp_add]; congr 1; ring
  refine congrArg sInf (Set.ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨J, t, m, h, sum, rfl⟩
    refine ⟨⟨J, fun j => ((ℓ : ℚ) ^ (-m j)) • t j, m,
      fun j => smul_ne_zero (zpow_ne_zero _ prime_ne_zero) (h j).1,
      fun j => (padicNormCondition_iff (m j) (t j)).1 (h j).2, ?_⟩, ?_⟩
    · rw [sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← zpow_add₀ prime_ne_zero, add_neg_cancel, zpow_zero, one_smul]
    · simp only [MonomialLift.cost, exp_split,
        val_smul F (zpow_ne_zero _ prime_ne_zero) (h _).1]
  · rintro ⟨L, rfl⟩
    refine ⟨L.J, fun j => ((ℓ : ℚ) ^ L.deg j) • L.coeff j, L.deg, fun j => ⟨
      smul_ne_zero (zpow_ne_zero _ prime_ne_zero) (L.ne_zero j), ?_⟩, L.eval, ?_⟩
    · rw [padicNormCondition_iff]
      intro x
      rw [smul_smul, ← zpow_add₀ prime_ne_zero, neg_add_cancel, zpow_zero, one_smul]
      exact L.integral j x
    · simp only [MonomialLift.cost, exp_split,
        val_smul F (zpow_ne_zero _ prime_ne_zero) (L.ne_zero _)]

omit hℓ [Nonempty V] in
/-- A lift of `S` is a lift of any tensor equal to `S`. -/
def MonomialLift.cast {S T : (∀ v, X v) → ℚ} (L : MonomialLift ℓ S) (h : S = T) :
    MonomialLift ℓ T :=
  ⟨L.J, L.coeff, L.deg, L.ne_zero, L.integral, h ▸ L.eval⟩

/-- Multiply a lift by `t ^ k`. -/
def MonomialLift.shift {T : (∀ v, X v) → ℚ} (L : MonomialLift ℓ T) (k : ℤ) :
    MonomialLift ℓ (((ℓ : ℚ) ^ k) • T) where
  J := L.J
  coeff := L.coeff
  deg j := L.deg j + k
  ne_zero := L.ne_zero
  integral := L.integral
  eval := by
    conv_lhs => rw [L.eval]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← zpow_add₀ prime_ne_zero, add_comm]

omit [Nonempty V] in
theorem MonomialLift.cost_shift {T : (∀ v, X v) → ℚ} (L : MonomialLift ℓ T) (k : ℤ)
    (F : TensorValuation P) (G : ℝ) (y : V → P) :
    (L.shift k).cost F G y = Real.exp (-(k : ℝ) / G) * L.cost F G y := by
  simp only [MonomialLift.cost, MonomialLift.shift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← Real.exp_add]
  congr 1
  push_cast
  ring

omit hℓ [Nonempty V] in
/-- A lift of a nonzero tensor has positive cost. -/
theorem MonomialLift.cost_pos {T : (∀ v, X v) → ℚ} (L : MonomialLift ℓ T) (hT : T ≠ 0)
    (F : TensorValuation P) (G : ℝ) (y : V → P) : 0 < L.cost F G y := by
  have : Nonempty (Fin L.J) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hT (by rw [L.eval, Finset.univ_eq_empty, Finset.sum_empty])
  exact Finset.sum_pos (fun j _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty

/-- **Homogeneity from lifts.** The costs of the lifts of `ℓ ^ k • T` are those of `T` lowered by
`k`: multiply the lifts by `t ^ k`. -/
theorem costSet_smul_zpow (F : TensorValuation P) {G : ℝ} (hG : G ≠ 0) {T : (∀ v, X v) → ℚ}
    (hT : T ≠ 0) (y : V → P) (k : ℤ) :
    costSet F ℓ G (((ℓ : ℚ) ^ k) • T) y = (fun r : ℝ => r - k) '' costSet F ℓ G T y := by
  have step {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (k : ℤ) (L : MonomialLift ℓ T) :
      G * Real.log ((L.shift k).cost F G y) = G * Real.log (L.cost F G y) - k := by
    rw [L.cost_shift, Real.log_mul (Real.exp_pos _).ne' (L.cost_pos hT F G y).ne', Real.log_exp]
    field_simp
    ring
  ext r
  constructor
  · rintro ⟨L, rfl⟩
    have hkT : ((ℓ : ℚ) ^ k) • T ≠ 0 := smul_ne_zero (zpow_ne_zero _ prime_ne_zero) hT
    have back : ((ℓ : ℚ) ^ (-k)) • ((ℓ : ℚ) ^ k) • T = T := by
      rw [smul_smul, ← zpow_add₀ prime_ne_zero, neg_add_cancel, zpow_zero, one_smul]
    refine ⟨G * Real.log (((L.shift (-k)).cast back).cost F G y), ⟨(L.shift (-k)).cast back, rfl⟩, ?_⟩
    have := step hkT (-k) L
    rw [show ((L.shift (-k)).cast back).cost F G y = (L.shift (-k)).cost F G y from rfl, this]
    push_cast
    ring
  · rintro ⟨_, ⟨L, rfl⟩, rfl⟩
    exact ⟨L.shift k, (step hT k L).symm⟩

/-- `cost-set (ℓ • T) = cost-set T - 1`. -/
theorem costSet_smul_prime (F : TensorValuation P) {G : ℝ} (hG : G ≠ 0) {T : (∀ v, X v) → ℚ}
    (hT : T ≠ 0) (y : V → P) :
    costSet F ℓ G ((ℓ : ℚ) • T) y = (fun r : ℝ => r - 1) '' costSet F ℓ G T y := by
  simpa using costSet_smul_zpow (ℓ := ℓ) F hG hT y 1

omit hℓ [Nonempty V] in
/-- The concatenation of two lifts is a lift of the sum, and costs add. -/
theorem exists_lift_add {S T : (∀ v, X v) → ℚ} (L : MonomialLift ℓ S) (M : MonomialLift ℓ T)
    (F : TensorValuation P) (G : ℝ) (y : V → P) :
    ∃ N : MonomialLift ℓ (S + T), N.cost F G y = L.cost F G y + M.cost F G y := by
  refine ⟨⟨L.J + M.J, Fin.append L.coeff M.coeff, Fin.append L.deg M.deg, ?_, ?_, ?_⟩, ?_⟩
  · intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [L.ne_zero, M.ne_zero]
  · intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [L.integral, M.integral]
  · rw [Fin.sum_univ_add]; simp [← L.eval, ← M.eval]
  · simp [MonomialLift.cost, Fin.sum_univ_add]

end AbsoluteShtuka.LiftInfimum
