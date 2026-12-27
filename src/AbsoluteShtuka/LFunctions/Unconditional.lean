import AbsoluteShtuka.LFunctions.ModularDegree
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerProof
import P.SzpiroConjecture.FixedLocusForms.NeZeroModularForm
import P.SzpiroConjecture.FixedLocusForms.MatrixDetFinTwo

/-!
# The modular degree bound, made unconditional

`ModularDegree.lean` proves Frey's degree conjecture `D ≤ C(δ)·M^(2+δ)` from our compiled abc,
but only for curves that come with a weight-2 cusp form `f` on `Γ₀(M)` whose q-expansion is the
curve's `aₙ`: modularity was a hypothesis, because Mathlib lacks Wiles–Breuil–Conrad–Diamond–Taylor.

OpenAI's release (github.com/openai/math @ 25d68c07) proves modularity in Lean:
`OAI.NumberTheory.RankCircuits.LT.modularity : XL.Modularity`. Its form is an *Atlas*: for every
elliptic `E/ℚ` there are Euler data `A` (traces `A.trace q`, determinants `A.det q`) whose local
polynomials equal Mathlib's `localPolynomial` of `E` over `ℚ_q` at **every** prime, and a level `N`
with a cusp form `f ∈ S₂(Γ₀(N))` whose q-series is `∑ A.coeff n qⁿ` and which is a Fricke
eigenform (`f ∣ W_N = ±f`). The level satisfies `q ∤ N ↔ A.good q` and, at bad primes,
`v_q(N) = 1 ↔ A.trace q ≠ 0` (`Atlas.StrongAt`).

This file builds the bridge between that form and the form the Szpiro-project files want:

* `coeff_eq_euler`, `pair_eq`, `lFunction_eq_coeff`: `A.coeff n` equals Mathlib's
  `E.LFunction n` (an Euler product over the height-one primes of `𝓞 ℚ`), using the release's
  `EC.LFunction_eq` (transport `adicCompletion ℚ ≃ ℚ_p`) and `EC.localPolynomial_eq`;
* `qExpansion_of_score`: the q-series identity gives Mathlib's `qExpansion` coefficients;
* `corollariesCondition_16_of_fricke`: `f ∣ W_N = ε f` is the Atkin–Lehner form
  `f(τ') = ε·N·τ²·f(τ)` for `Nττ' = −1` used by the Szpiro files.

Results:

* `modularity` — `WeierstrassCurveCuspFormCondition_4`, the modularity hypothesis of
  `modularDegree_le_conductor`, now a theorem.
* `modularDegree_le_unconditional` — for every globally minimal `W/ℤ` and its period lattice `L`
  there **exists** a weight-2 cusp form `f` on `Γ₀(M)` with `E`'s coefficients, a Fricke
  eigenform, and the (Manin-scaled) modular parametrisation degree satisfies
  `D ≤ C(δ)·M^(2+δ)`. No modularity hypothesis is left.
* `modularDegree_le_conductor_of_newformFact` — the conductor-pinned version needs only the
  release's open newform fact `CuspFormPrimeCondition`.

Caveats carried over from `ModularDegree.lean` (Dec 26 referee): `D` is the degree for an
existentially chosen Manin scale `c ≥ 1`, and the release lemma bounding that scale by
`C·log(2M)` (`ManinConstantBounds`) compiles but has not been vetted against the literature.
The level `M` here is the level of the release's form; it has exactly the bad primes of `E` as
prime factors, with exponent 1 exactly at multiplicative primes, but the exponent at additive
primes is not pinned (that is what `CuspFormPrimeCondition` is used for).
-/

namespace AbsoluteShtuka.LFunctions.Unconditional

open CongruenceSubgroup UpperHalfPlane Corollaries
open OAI.NumberTheory.RankCircuits.XL.Classic
open OAI.NumberTheory.Transcendence.Modularity
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke toReal slash_rat rat_slash_apply
  pos_W det_W denom_toReal val_W smul_W)

/-! ### Euler data: the release's `Atlas` coefficients are Mathlib's `E.LFunction` -/

lemma pp_eq (A : Atlas) (q : Nat.Primes) (k : ℕ) :
    A.pp q k = eulerCoeff (A.trace q) (A.det q) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Atlas.pp]
  | one => simp [Atlas.pp]
  | more k ih₁ ih₂ => rw [Atlas.pp, eulerCoeff_add_two, ih₁, ih₂]

lemma coeff_eq_euler (A : Atlas) (n : ℕ) : A.coeff n = euler A.trace A.det n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Atlas.coeff]
  rw [Atlas.coeff, ite_eq_right hn, euler_prod _ _ hn,
    finprod_eq_prod_of_mulSupport_subset (s := eulerSupport n)]
  · exact Finset.prod_congr rfl fun p _ => pp_eq A p _
  · intro p hp
    rw [Function.mem_mulSupport] at hp
    rw [Finset.mem_coe, mem_eulerSupport]
    intro h0
    exact hp (by rw [h0, Atlas.pp])

lemma pair_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] (A : Atlas)
    (h : ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (q : Nat.Primes) : (EC.pair E q).1 = A.trace q ∧ (EC.pair E q).2 = A.det q := by
  have : (E.baseChange ℚ_[q]).IsElliptic := by unfold WeierstrassCurve.baseChange; infer_instance
  have h1 := h q
  rw [EC.localPolynomial_eq, Atlas.poly] at h1
  have c1 := congrArg (fun P => Polynomial.coeff P 1) h1
  have c2 := congrArg (fun P => Polynomial.coeff P 2) h1
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X] at c1 c2
  norm_num at c1 c2
  exact ⟨c1, c2⟩

lemma lFunction_eq_coeff (E : WeierstrassCurve ℚ) [E.IsElliptic] (A : Atlas)
    (h : ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (n : ℕ) : E.LFunction n = A.coeff n := by
  have ht : (fun q => (EC.pair E q).1) = A.trace := funext fun q => (pair_eq E A h q).1
  have hd : (fun q => (EC.pair E q).2) = A.det := funext fun q => (pair_eq E A h q).2
  rw [EC.LFunction_eq, coeff_eq_euler, ht, hd]

/-! ### q-expansions and the Fricke involution -/

lemma qExpansion_of_score {N : ℕ} (f : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ)
    (hs : Score f (fun n => (a n : ℂ))) : QExpansionCoeffCondition f a := by
  intro n
  have h1 : (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [strictPeriods_Gamma0]
  exact (ModularFormClass.qExpansion_coeff_unique one_pos h1
    (fun τ => by simpa [smul_eq_mul] using hs τ) n).symm

lemma fricke_apply_of_eq {N : ℕ} (hN : 0 < N) (f : ℍ → ℂ) (ε : ℂ)
    (he : fricke N f = ε • f) (τ τ' : ℍ) (hττ : (N : ℂ) * τ * τ' = -1) :
    f τ' = ε * N * (τ : ℂ) ^ 2 * f τ := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : toReal (OAI.NumberTheory.Transcendence.MixedTate.Modular.W N) • τ = τ' := by
    apply UpperHalfPlane.ext
    rw [smul_W hN]
    field_simp
    linear_combination (-1 : ℂ) * hττ
  have hf := congrFun he τ
  rw [fricke, ← slash_rat, rat_slash_apply (pos_W hN), hz, det_W hN, denom_toReal,
    val_W hN, Pi.smul_apply] at hf
  norm_num [smul_eq_mul] at hf
  field_simp at hf
  linear_combination hf

lemma corollariesCondition_16_of_fricke {N : ℕ} (hN : 0 < N) (f : CuspForm (Gamma0 N) 2)
    (he : fricke N f = f ∨ fricke N f = -(f : ℍ → ℂ)) : CorollariesCondition_16 f := by
  rcases he with he | he
  · refine ⟨1, fun τ τ' h => ?_⟩
    have := fricke_apply_of_eq hN f 1 (by simpa using he) τ τ' h
    simpa using this
  · refine ⟨-1, fun τ τ' h => ?_⟩
    have := fricke_apply_of_eq hN f (-1) (by simpa using he) τ τ' h
    simpa using this

/-! ### Modularity in the Szpiro project's form -/

/-- **Modularity** (Wiles–BCDT), from OpenAI's Lean, in the form the release's Szpiro files take
as a hypothesis: every elliptic curve over `ℚ` has a weight-2 Fricke-eigen cusp form on some
`Γ₀(M)` whose q-expansion is Mathlib's `E.LFunction`. -/
theorem modularity : WeierstrassCurveCuspFormCondition_4 := by
  intro W hΔ
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.2 hΔ⟩
  obtain ⟨A, ⟨N, hA⟩, hpoly⟩ := OAI.NumberTheory.RankCircuits.LT.modularity W inferInstance
  obtain ⟨f, hs, he⟩ := hA.cusp
  refine ⟨N, f, hA.pos, qExpansion_of_score f _ ?_, corollariesCondition_16_of_fricke hA.pos f he⟩
  have : (fun n => ((A.coeff n : ℤ) : ℂ)) = fun n => ((W.LFunction n : ℤ) : ℂ) :=
    funext fun n => by rw [lFunction_eq_coeff W A hpoly n]
  rw [← this]
  exact hs

/-! ### The degree bound with no modularity hypothesis -/

/-- **Frey's degree conjecture, unconditionally** (given our compiled abc and OpenAI's compiled
modularity). For every `δ > 0` there is `C` such that every globally minimal `W/ℤ`, with period
lattice `L`, has a weight-2 cusp form `f` on some `Γ₀(M)` with `E`'s coefficients (a Fricke
eigenform), and the modular parametrisation, Manin-scaled by some `c ≥ 1`, has degree
`D ≤ C·M^(2+δ)`. -/
theorem modularDegree_le_unconditional :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair),
      W.Δ ≠ 0 → IsGloballyMinimal W → CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) L →
      ∃ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), 1 ≤ M ∧
        QExpansionCoeffCondition f (W.baseChange ℚ).LFunction ∧ CorollariesCondition_16 f ∧
        1 ≤ c ∧ PeriodicQParamLatticeCondition (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        mulActionOrbitRel (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ) := by
  intro δ hδ
  obtain ⟨C, hC⟩ := modularDegree_le δ hδ
  refine ⟨C, fun W L hΔ hmin hL => ?_⟩
  have hΔℚ : (W.baseChange ℚ).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, algebraMap_int_eq,
      eq_intCast]
    exact_mod_cast hΔ
  obtain ⟨M, f, hM, hq, hfr⟩ := modularity (W.baseChange ℚ) hΔℚ
  obtain ⟨c, D, hc, hper, hD, hle⟩ := hC W L M f ⟨hΔ, hmin, hL, hM, hq⟩
  exact ⟨M, f, c, D, hM, hq, hfr, hc, hper, hD, hle⟩

/-- **Degree conjecture with the level pinned to the conductor-type product `N′`**, with the
modularity hypothesis discharged; only the release's open newform fact remains. -/
theorem modularDegree_le_conductor_of_newformFact (hNew : CuspFormPrimeCondition) :
    WeierstrassCurveIsGloballyMinimal_25 ∧ WeierstrassCurveIsGloballyMinimal_27 :=
  modularDegree_le_conductor hNew modularity

/-! ### Semistable curves: the level is the conductor -/

/-- Mathlib's minimal model of `W` over `ℚ_q`. -/
noncomputable abbrev localMin (W : WeierstrassCurve ℚ) (q : Nat.Primes) : WeierstrassCurve ℚ_[q] :=
  (W.baseChange ℚ_[q]).minimal ℤ_[q]

lemma card_residue (q : Nat.Primes) : Nat.card (IsLocalRing.ResidueField ℤ_[q]) = q.val :=
  (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)

open Classical in
lemma localPolynomial_coeff_two (W : WeierstrassCurve ℚ) (q : Nat.Primes) :
    ((W.baseChange ℚ_[q]).localPolynomial ℤ_[q]).coeff 2 =
      if (localMin W q).HasGoodReduction ℤ_[q] then (q.val : ℤ) else 0 := by
  rw [WeierstrassCurve.localPolynomial, card_residue]
  split_ifs <;> simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X] <;> norm_num

open Classical in
lemma localPolynomial_coeff_one (W : WeierstrassCurve ℚ) (q : Nat.Primes)
    (hb : ¬ (localMin W q).HasGoodReduction ℤ_[q]) :
    ((W.baseChange ℚ_[q]).localPolynomial ℤ_[q]).coeff 1 =
      if (localMin W q).HasSplitMultiplicativeReduction ℤ_[q] then -1
      else if (localMin W q).HasMultiplicativeReduction ℤ_[q] then 1 else 0 := by
  rw [WeierstrassCurve.localPolynomial, ite_eq_right hb]
  split_ifs <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]

lemma good_iff (W : WeierstrassCurve ℚ) (A : Atlas) (q : Nat.Primes)
    (hpoly : (W.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q) :
    A.good q ↔ (localMin W q).HasGoodReduction ℤ_[q] := by
  classical
  have c2 := congrArg (fun P => Polynomial.coeff P 2) hpoly
  simp only [localPolynomial_coeff_two, Atlas.poly, Atlas.det] at c2
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X] at c2
  norm_num at c2
  have hq : (q.val : ℤ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  by_cases hg : A.good q <;> by_cases hh : (localMin W q).HasGoodReduction ℤ_[q]
  · exact iff_of_true hg hh
  · rw [ite_eq_left hg, ite_eq_right hh] at c2; exact absurd c2.symm hq
  · rw [ite_eq_right hg, ite_eq_left hh] at c2; exact absurd c2 hq
  · exact iff_of_false hg hh

lemma trace_ne_zero_of_not_good (W : WeierstrassCurve ℚ) (A : Atlas) (q : Nat.Primes)
    (hpoly : (W.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (hss : ¬ (localMin W q).HasAdditiveReduction ℤ_[q]) (hg : ¬ A.good q) :
    A.trace q ≠ 0 := by
  classical
  have hb : ¬ (localMin W q).HasGoodReduction ℤ_[q] := fun h => hg ((good_iff W A q hpoly).2 h)
  have hm : (localMin W q).HasMultiplicativeReduction ℤ_[q] := by
    rcases WeierstrassCurve.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      ℤ_[q] (W := localMin W q) with h | h | h
    · exact absurd h hb
    · exact h
    · exact absurd h hss
  have c1 := congrArg (fun P => Polynomial.coeff P 1) hpoly
  simp only [localPolynomial_coeff_one W q hb, Atlas.poly] at c1
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X] at c1
  norm_num at c1
  intro ht
  rw [ht] at c1
  by_cases hs : (localMin W q).HasSplitMultiplicativeReduction ℤ_[q]
  · rw [ite_eq_left hs] at c1; norm_num at c1
  · rw [ite_eq_right hs, ite_eq_left hm] at c1; norm_num at c1

/-- **Modularity at the conductor for semistable curves.** If `E/ℚ` has no additive reduction,
the release's form has squarefree level `M` whose prime factors are exactly the primes of bad
reduction, i.e. `M` is the conductor of `E`. -/
theorem modularity_semistable (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hss : ∀ q : Nat.Primes, ¬ (localMin W q).HasAdditiveReduction ℤ_[q]) :
    ∃ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M ∧ Squarefree M ∧
      (∀ q : Nat.Primes, q.val ∣ M ↔ ¬ (localMin W q).HasGoodReduction ℤ_[q]) ∧
      QExpansionCoeffCondition f W.LFunction ∧ CorollariesCondition_16 f := by
  obtain ⟨A, ⟨N, hA⟩, hpoly⟩ := OAI.NumberTheory.RankCircuits.LT.modularity W inferInstance
  obtain ⟨f, hs, he⟩ := hA.cusp
  have hN0 : N ≠ 0 := hA.pos.ne'
  have hfac : ∀ q : Nat.Primes, N.factorization q.val ≤ 1 := by
    intro q
    by_cases hg : A.good q
    · rw [(hA.good q).1 hg]; exact zero_le_one
    · rw [((hA.bad q) hg).1 (trace_ne_zero_of_not_good W A q (hpoly q) (hss q) hg)]
  refine ⟨N, f, hA.pos, ?_, fun q => ?_, qExpansion_of_score f _ ?_,
    corollariesCondition_16_of_fricke hA.pos f he⟩
  · rw [Nat.squarefree_iff_factorization_le_one hN0]
    intro p
    by_cases hp : p.Prime
    · exact hfac ⟨p, hp⟩
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact zero_le_one
  · rw [← good_iff W A q (hpoly q), hA.good q, q.prop.dvd_iff_one_le_factorization hN0]
    omega
  · have : (fun n => ((A.coeff n : ℤ) : ℂ)) = fun n => ((W.LFunction n : ℤ) : ℂ) :=
      funext fun n => by rw [lFunction_eq_coeff W A hpoly n]
    rw [← this]
    exact hs

/-- **Level of the release's form, any curve.** `q ∣ M` exactly at the primes of bad reduction,
and `v_q(M) = 1` at every bad prime where the reduction is not additive. (At additive primes the
exponent is `≥ 2` but not bounded here.) -/
theorem modularity_level (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M ∧
      QExpansionCoeffCondition f W.LFunction ∧ CorollariesCondition_16 f ∧
      (∀ q : Nat.Primes, q.val ∣ M ↔ ¬ (localMin W q).HasGoodReduction ℤ_[q]) ∧
      (∀ q : Nat.Primes, ¬ (localMin W q).HasGoodReduction ℤ_[q] →
        ¬ (localMin W q).HasAdditiveReduction ℤ_[q] → M.factorization q.val = 1) := by
  obtain ⟨A, ⟨N, hA⟩, hpoly⟩ := OAI.NumberTheory.RankCircuits.LT.modularity W inferInstance
  obtain ⟨f, hs, he⟩ := hA.cusp
  have hN0 : N ≠ 0 := hA.pos.ne'
  refine ⟨N, f, hA.pos, qExpansion_of_score f _ ?_, corollariesCondition_16_of_fricke hA.pos f he,
    fun q => ?_, fun q hb hna => ?_⟩
  · have : (fun n => ((A.coeff n : ℤ) : ℂ)) = fun n => ((W.LFunction n : ℤ) : ℂ) :=
      funext fun n => by rw [lFunction_eq_coeff W A hpoly n]
    rw [← this]
    exact hs
  · rw [← good_iff W A q (hpoly q), hA.good q, q.prop.dvd_iff_one_le_factorization hN0]
    omega
  · have hg : ¬ A.good q := fun h => hb ((good_iff W A q (hpoly q)).1 h)
    exact ((hA.bad q) hg).1 (trace_ne_zero_of_not_good W A q (hpoly q) hna hg)

/-- **Frey's degree conjecture at the conductor, for semistable curves, unconditionally.**
For every `δ > 0` there is `C` such that every globally minimal `W/ℤ` with no additive reduction
has a weight-2 cusp form `f` on `Γ₀(N)` with `E`'s coefficients, `N` squarefree with prime factors exactly
the bad primes (so `N` is the conductor), and the Manin-scaled modular degree is `≤ C·N^(2+δ)`.
Frey curves of abc triples, suitably normalised, are of this kind. -/
theorem modularDegree_le_conductor_semistable :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair),
      W.Δ ≠ 0 → IsGloballyMinimal W → CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) L →
      (∀ q : Nat.Primes, ¬ (localMin (W.baseChange ℚ) q).HasAdditiveReduction ℤ_[q]) →
      ∃ (N : ℕ) (f : CuspForm (Gamma0 N) 2) (c D : ℕ), 1 ≤ N ∧ Squarefree N ∧
        (∀ q : Nat.Primes, q.val ∣ N ↔ ¬ (localMin (W.baseChange ℚ) q).HasGoodReduction ℤ_[q]) ∧
        QExpansionCoeffCondition f (W.baseChange ℚ).LFunction ∧ CorollariesCondition_16 f ∧
        1 ≤ c ∧ PeriodicQParamLatticeCondition (Gamma0 N) (W.baseChange ℚ).LFunction c L ∧
        mulActionOrbitRel (Gamma0 N) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C * (N : ℝ) ^ (2 + δ) := by
  intro δ hδ
  obtain ⟨C, hC⟩ := modularDegree_le δ hδ
  refine ⟨C, fun W L hΔ hmin hL hss => ?_⟩
  have hΔℚ : (W.baseChange ℚ).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, algebraMap_int_eq,
      eq_intCast]
    exact_mod_cast hΔ
  have : (W.baseChange ℚ).IsElliptic := ⟨isUnit_iff_ne_zero.2 hΔℚ⟩
  obtain ⟨N, f, hN, hsq, hbad, hq, hfr⟩ := modularity_semistable (W.baseChange ℚ) hss
  obtain ⟨c, D, hc, hper, hD, hle⟩ := hC W L N f ⟨hΔ, hmin, hL, hN, hq⟩
  exact ⟨N, f, c, D, hN, hsq, hbad, hq, hfr, hc, hper, hD, hle⟩

/-- **Degree conjecture at the conductor-type product `N′`, fully unconditional.** The newform
fact `CuspFormPrimeCondition` is proved in the release (`neZeroModularForm matrixDetFinTwo_2`,
found by the sibling thread for PR 95), and modularity is `modularity` above. So for every
`δ > 0` there is `C` such that every globally minimal `W/ℤ` has a cusp form on `Γ₀(M)` with
`N′ ∣ M ∣ 2¹²·3³·N′` and Manin-scaled degree `D ≤ C·N′^(2+δ)`; plus the Goldfeld–Szpiro-type
bounds on `L^{(r)}(E,1)`. -/
theorem modularDegree_le_conductor_unconditional :
    WeierstrassCurveIsGloballyMinimal_25 ∧ WeierstrassCurveIsGloballyMinimal_27 :=
  modularDegree_le_conductor (neZeroModularForm matrixDetFinTwo_2) modularity

end AbsoluteShtuka.LFunctions.Unconditional
