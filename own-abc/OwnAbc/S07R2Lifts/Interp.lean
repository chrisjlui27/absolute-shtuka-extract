import P.ResidueGeometry.ResidueBoundAssembly.Arithmetic
import OwnAbc.Audit

/-!
# Step 7 round 2, lifts, piece 4: `test` (release `logBoundUnfold`) and its pairing bound (release
`Ultralimits.distLeMatrix_3`), ours modulo six facts about the Frobenius-limit interpolation

Plain math: `lifts-memo.md` §3. Vocabulary. `FL N z s` = `frobeniusLimit p N z s`, the Frobenius-limit
interpolation through the nodes `N ⊂ P¹(K)` with values `z`, evaluated at `s`. `Ξ_{N,z}` = `submoduleInProof_34 p N z`,
the global object (a filtration of the binary-form lattice) whose fibres are the `FL N z s`. `I_s(x, ξ)` =
`submonoidEnd.isIntegralToSubring s x ξ`, the pairing of a value `x` at the point `s` with a global `ξ`;
`E(ξ)` = `ξ.ringHomEqSupport` (the degree, `≥ 0`); `Φ_{N,z}(ξ) = Σ_{v∈N} I_v(z_v, ξ) − E(ξ)`.

The six facts, imported (each a one-line application of the release):
* (V) variational characterisation: `Ξ_{N,z}` has finite degree, `Φ_{N,z}(ξ) ≤ ⟨ξ, Ξ_{N,z}⟩` for every
  finite-degree `ξ`, and `Φ_{N,z}(Ξ_{N,z}) = |Ξ_{N,z}|²` (release `submoduleInProof_52`);
* (Fib) the fibres of `Ξ_{N,z}` are the interpolation: `Ξ_{N,z}(s) = FL N z s` (`submoduleIdentity_2`);
* (Ev) evaluation at a point preserves radius and can only increase pairings (`matrixIdentityMatrixEq`,
  `matrixBound_5`);
* (Lip) `I_s(·, ξ)` is `|ξ|`-Lipschitz, and `I_s(0, ξ) = 0` (`subLeDist`, `valueEqZero_29`);
* (Off) **off-node bound**: for `s ∉ N`, `|N| ≥ 2`, `ξ ≥ |N| − 2`: `⟨Ξ_{N,z}, η⟩/ξ ≤ I_s(ξ⁻¹·FL N z s, η)` (`matrixBound_19`);
* (PH) CAT(0) cone: `a⟨x, y⟩ ≤ ⟨a·x, y⟩` for `a ≤ 1` (`matrixBound_219`, geodesic comparison).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace OwnAbc.S07R2Lifts
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.BinaryForms
open RadialMetricAction
open scoped NNReal BigOperators

/-! ## The six facts -/

/-- (V) -/
def FLVar : Prop :=
  ∀ {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M),
    submonoidEnd.DegMatrixCondition N z (submoduleInProof_34 p N z)

/-- (Fib) -/
def FLFib : Prop :=
  ∀ {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (s : OnePoint K),
    (submoduleInProof_34 p N z).ringHomBound s = frobeniusLimit p N z s

/-- (Ev) -/
def FLEval : Prop :=
  ∀ {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
    (ξ η : submonoidEnd Λ M) (s : OnePoint K),
    radius (ξ.ringHomBound s) = radius ξ ∧ conePairing ξ η ≤ conePairing (ξ.ringHomBound s) (η.ringHomBound s)

/-- (Lip) -/
def FLLip : Prop :=
  ∀ {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
    (ξ : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F),
    submonoidEnd.isIntegralToSubring s z ξ - submonoidEnd.isIntegralToSubring s z' ξ ≤ dist z z' * radius ξ ∧
      submonoidEnd.isIntegralToSubring s (0 : M.F) ξ = 0

/-- (Off) -/
def FLOff : Prop :=
  ∀ {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M), 2 ≤ N.card →
    ∀ {s : OnePoint K}, s ∉ N → ∀ (ξ : ℝ≥0), (N.card : ℝ) - 2 ≤ ξ → ξ ≠ 0 → ∀ η : MonotoneCharZeroCondition p M,
      conePairing (submoduleInProof_34 p N z) η / ξ ≤ submonoidEnd.isIntegralToSubring s (ξ⁻¹ • frobeniusLimit p N z s) η

/-- (PH) -/
def ConeHom : Prop :=
  ∀ {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {a : ℝ≥0}, a ≤ 1 → ∀ x y : X,
    a * conePairing x y ≤ conePairing (a • x) y

/-! ## Elementary facts (ours, from the definitions) -/

theorem pairing_comm {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) :
    conePairing x y = conePairing y x := by
  unfold conePairing; rw [dist_comm]; ring

theorem pairing_self {X : Type*} [MetricSpace X] [RadialMetricAction X] (x : X) :
    conePairing x x = radius x ^ 2 := by
  unfold conePairing; simp

theorem degree_nonneg {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
    (ξ : submonoidEnd Λ M) : 0 ≤ ξ.ringHomEqSupport := ENNReal.toReal_nonneg

section FL
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

/-- The interpolation has constant radius, equal to that of `Ξ` (from Fib, Ev). -/
theorem fl_radius (fib : FLFib) (ev : FLEval) (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M)
    (s : OnePoint K) : radius (frobeniusLimit p N z s) = radius (submoduleInProof_34 p N z) := by
  rw [← fib p N z s, (ev (submoduleInProof_34 p N z) (submoduleInProof_34 p N z) s).1]

/-- `I_t(x, ξ) ≤ |x|·|ξ|` (from Lip). -/
theorem I_le (lip : FLLip) {Λ : Frobenius K} (ξ : submonoidEnd Λ M) (t : OnePoint K) (x : M.F) :
    submonoidEnd.isIntegralToSubring t x ξ ≤ radius x * radius ξ := by
  have h := lip ξ t x 0
  rw [h.2, sub_zero] at h
  exact h.1

/-- **Radius of the interpolation is at most the sum of the radii** (release `sumBound_5`/`sumBound_9`), from V and
Lip: `|Ξ|² = Σ I_t(z_t, Ξ) − E(Ξ) ≤ |Ξ| Σ |z_t|`. -/
theorem fl_radius_le (var : FLVar) (lip : FLLip) (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) :
    radius (submoduleInProof_34 p N z) ≤ ∑ t ∈ N, radius (z t) := by
  have e := (var p N z).eq
  unfold submonoidEnd.TotalDegreeTopCondition at e
  have hs : ∑ t ∈ N, submonoidEnd.isIntegralToSubring t (z t) (submoduleInProof_34 p N z) ≤
      (∑ t ∈ N, radius (z t)) * radius (submoduleInProof_34 p N z) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun t _ => I_le lip _ t (z t)
  have hE := degree_nonneg (submoduleInProof_34 p N z)
  have hR : 0 ≤ radius (submoduleInProof_34 p N z) := dist_nonneg
  have hS : 0 ≤ ∑ t ∈ N, radius (z t) := Finset.sum_nonneg fun t _ => dist_nonneg
  nlinarith

/-- **The pairing bound** (ours; the `r = 0` case of release `Ultralimits.distLeMatrix_3`, which is all
`logBoundUnfold` uses). With `R = |FL N' q s|`:
`Σ_{v∈N} (R²/ξ − d(a_v, ξ⁻¹·FL N' q v)·R) − R(Σ_{t∈N'} |q_t| − R) ≤ ⟨FL N a s, FL N' q s⟩`. -/
theorem pairing_of (var : FLVar) (fib : FLFib) (ev : FLEval) (lip : FLLip) (off : FLOff)
    (N N' : Finset (OnePoint K)) (hd : Disjoint N N') (h2 : 2 ≤ N'.card) (a q : OnePoint K → OneCoordFiltration M)
    (ξ : ℝ≥0) (hξ : (N'.card : ℝ) - 2 ≤ ξ) (hξ0 : ξ ≠ 0) (s : OnePoint K) :
    ∑ v ∈ N, (radius (frobeniusLimit p N' q s) ^ 2 / ξ -
        dist (a v) (ξ⁻¹ • frobeniusLimit p N' q v) * radius (frobeniusLimit p N' q s)) -
      radius (frobeniusLimit p N' q s) * (∑ t ∈ N', radius (q t) - radius (frobeniusLimit p N' q s)) ≤
    conePairing (frobeniusLimit p N a s) (frobeniusLimit p N' q s) := by
  set Ξ := submoduleInProof_34 p N' q
  set H := submoduleInProof_34 p N a
  have hR : radius (frobeniusLimit p N' q s) = radius Ξ := fl_radius p fib ev N' q s
  rw [hR]
  -- (1) the variational inequality of `H` at `Ξ`
  have h1 := (var p N a).le Ξ (var p N' q).fin
  unfold submonoidEnd.TotalDegreeTopCondition at h1
  -- (2) evaluation at `s`
  have h2' := (ev Ξ H s).2
  rw [fib, fib] at h2'
  have c₀ := pairing_comm (frobeniusLimit p N' q s) (frobeniusLimit p N a s)
  -- (3) the degree of `Ξ`
  have h3 : Ξ.ringHomEqSupport ≤ radius Ξ * (∑ t ∈ N', radius (q t) - radius Ξ) := by
    have e := (var p N' q).eq
    unfold submonoidEnd.TotalDegreeTopCondition at e
    have : ∑ t ∈ N', submonoidEnd.isIntegralToSubring t (q t) Ξ ≤ radius Ξ * ∑ t ∈ N', radius (q t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => by linarith [I_le lip Ξ t (q t)]
    nlinarith
  -- (4) each node of `N` is off `N'`
  have h4 : ∀ v ∈ N, radius Ξ ^ 2 / ξ - dist (a v) (ξ⁻¹ • frobeniusLimit p N' q v) * radius Ξ ≤
      submonoidEnd.isIntegralToSubring v (a v) Ξ := fun v hv => by
    have c₁ := off p N' q h2 (Finset.disjoint_left.1 hd hv) ξ hξ hξ0 Ξ
    rw [pairing_self] at c₁
    have c₂ := (lip Ξ v (ξ⁻¹ • frobeniusLimit p N' q v) (a v)).1
    rw [dist_comm] at c₂
    linarith
  have hs := Finset.sum_le_sum h4
  linarith

end FL

/-! ## The integer nodes (ours, Mathlib only) -/

section Glue
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

open Classical in
/-- The node set of `hZImpl`: the integers `c i` as points of `P¹(K)`. -/
def nodeSet {k : ℕ} (c : Fin k → ℤ) : Finset (OnePoint K) := Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
/-- The values of `hZImpl`, extended by `0` off the nodes. -/
def nodeVal {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

theorem hZImpl_eq (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F)
    (s : ℤ) : hZImpl p c z s = frobeniusLimit p (nodeSet (K := K) c) (nodeVal c z) ((s : K) : OnePoint K) := rfl

variable {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : K))
include hc

theorem nodeVal_at (z : Fin k → M.F) (i : Fin k) : nodeVal c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [nodeVal, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

theorem sum_nodeSet {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ nodeSet (K := K) c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  unfold nodeSet
  rw [Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)]

theorem card_nodeSet : (nodeSet (K := K) c).card = k := by
  classical
  unfold nodeSet
  rw [Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e), Finset.card_univ, Fintype.card_fin]

end Glue

theorem intCast_ne {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b) (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

theorem radius_smul' {X : Type*} [MetricSpace X] [RadialMetricAction X] (a : ℝ≥0) (x : X) :
    radius (a • x) = a * radius x := by
  have h0 : a • (0 : X) = 0 := by
    rw [← RadialMetricAction.zero_smul' (0 : X), smul_smul, mul_zero]
  unfold radius
  rw [← RadialMetricAction.dist_smul_eq_mul, h0]

open Arithmetic.E.WidthExponentTheory in
open ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition (existsIdealMvPolynomial) in
/-- **`test` is ours** (release `logBoundUnfold`, statement `PrimeNeZeroCondition_14`), from the six facts.
Plain math (memo §3.1): `k = ⌈l⌉`, `g = ` interpolation of `q(1), …, q(k)` at the nodes `1, …, k`;
`γ(σ) = g(σ)/k`, `μ = |g|/k`. The radius of `g` is constant; `d(γ, q) ≤ 3/t` from the hypothesis on `q`;
`kν − |g| ≤ S/(ν − 1)` from `(kν)² − 2kS ≤ |g|² ≤ (kν)²`; then the pairing bound at the nodes `0, −1, …, −(h+1)`
(disjoint from `1..k` because `h + 1 + k < p`) with `ξ = k`, and `k⁻¹⟨x, g⟩ ≤ ⟨x, g/k⟩`. -/
theorem test_of (var : FLVar) (fib : FLFib) (ev : FLEval) (lip : FLLip) (off : FLOff) (ph : ConeHom) :
    PrimeNeZeroCondition_14 := by
  intro p _ _ V n t η l ν q logBound hν hq
  unfold SumIdentityDistCondition at hq
  have t0 : 0 < t := by linarith [logBound.factorialBound]
  have t1 : 1 ≤ t := by linarith [logBound.factorialBound]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have hceil : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [logBound.par.two_le_l])
  have hl7 : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [logBound.pow, pow_add t 7 13, logBound.factorialBound]
  have hh : (sumIdentity_11 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at hq hl hceil
  generalize hH : sumIdentity_11 t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [logBound.par.lp]
    exact_mod_cast this
  have k3 : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  have kpos : (0 : ℝ) < k := by positivity
  -- the nodes are distinct in `K`
  have node : ∀ v : Fin (h + 2), (existsIdealMvPolynomial (h + 2) v : ℤ) = -((v : ℕ) : ℤ) := fun v => rfl
  have hc' : Function.Injective fun i : Fin k => (((((i : ℕ) : ℤ) + 1 : ℤ)) : AlgebraicClosure (ZMod p)) := by
    intro i j e
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (intCast_ne (p := p) (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (intCast_ne (p := p) (by omega) (by omega))
  have hc : Function.Injective fun v : Fin (h + 2) =>
      ((existsIdealMvPolynomial (h + 2) v : ℤ) : AlgebraicClosure (ZMod p)) := by
    intro i j e
    simp only [node] at e
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e.symm (intCast_ne (p := p) (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e (intCast_ne (p := p) (by omega) (by omega))
  have hd : ∀ (i : Fin k) (v : Fin (h + 2)), (((((i : ℕ) : ℤ) + 1 : ℤ)) : AlgebraicClosure (ZMod p)) ≠
      ((existsIdealMvPolynomial (h + 2) v : ℤ) : AlgebraicClosure (ZMod p)) := fun i v e => by
    rw [node] at e
    exact intCast_ne (p := p) (by omega) (by omega) e.symm
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := hZImpl p c' z
  have hz : ∑ i, radius (z i) = k * ν := by simp [z, fun σ => (hq σ).1]
  have hTest : ∀ σ, radius (g σ) = radius (g 0) := fun σ => by
    simp only [g, hZImpl_eq]
    rw [fl_radius p fib ev, fl_radius p fib ev]
  have hSB : ∀ σ, radius (g σ) ≤ k * ν := fun σ => by
    simp only [g, hZImpl_eq]
    rw [fl_radius p fib ev, ← hz]
    refine (fl_radius_le p var lip _ _).trans_eq ?_
    rw [sum_nodeSet hc']
    exact Finset.sum_congr rfl fun i _ => by rw [nodeVal_at hc']
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * radius (g 0), fun σ => ?_⟩
  obtain ⟨hqσ, -, hg⟩ := hq σ
  obtain ⟨low, hgd⟩ := hg (g σ) rfl
  have hrad : radius ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * radius (g σ) := by rw [radius_smul']; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, RadialMetricAction.dist_smul_eq_mul]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one kpos).2 hl)
  refine ⟨by rw [hrad, hTest], hdist, fun a _ => ?_⟩
  set G := radius (g σ) with hG
  have G0 : 0 ≤ G := dist_nonneg
  rw [← hTest σ, ← hG]
  have key : k * ν - G ≤ sumIdentity_22 η l / (ν - 1) := by
    have hpos : 0 ≤ k * ν - G := by linarith [hSB σ]
    have hnu : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := abs_dist_sub_le (q σ) ((k : ℝ≥0)⁻¹ • g σ) 0
      have hq0 : dist (q σ) 0 = ν := hqσ
      have hr0 : dist ((k : ℝ≥0)⁻¹ • g σ) 0 = (k : ℝ)⁻¹ * G := hrad
      rw [hq0, hr0, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have t3 : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [logBound.factorialBound]
    have hk2 : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) kpos.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ kpos.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * sumIdentity_22 η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) hpos]
    exact le_of_mul_le_mul_left this (by positivity)
  -- the pairing bound
  have disj : Disjoint (nodeSet (K := AlgebraicClosure (ZMod p)) (existsIdealMvPolynomial (h + 2)))
      (nodeSet (K := AlgebraicClosure (ZMod p)) c') := by
    classical
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [nodeSet, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have card' : (nodeSet (K := AlgebraicClosure (ZMod p)) c').card = k := card_nodeSet hc'
  have test := pairing_of p var fib ev lip off _ _ disj (by rw [card']; omega)
    (nodeVal (existsIdealMvPolynomial (h + 2)) a) (nodeVal c' z) (k : ℝ≥0) (by rw [card']; simp)
    (by positivity) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  rw [sum_nodeSet hc, sum_nodeSet hc'] at test
  simp only [nodeVal_at hc, ← hZImpl_eq] at test
  have hsum' : ∑ i : Fin k, radius (nodeVal c' z ((((((i : ℕ) : ℤ) + 1 : ℤ) : AlgebraicClosure (ZMod p))) :
      OnePoint (AlgebraicClosure (ZMod p)))) = k * ν := by
    rw [← hz]; exact Finset.sum_congr rfl fun i _ => congrArg radius (nodeVal_at hc' z i)
  rw [hsum'] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v)) * G) -
    G * (k * ν - G) ≤ conePairing (hZImpl p (existsIdealMvPolynomial (h + 2)) a σ) (g σ) at test
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v))) -
      sumIdentity_22 η l / (ν - 1)) ≤ conePairing (hZImpl p (existsIdealMvPolynomial (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key G0]
  have hom : ((k : ℝ≥0)⁻¹ : ℝ≥0) * conePairing (g σ) (hZImpl p (existsIdealMvPolynomial (h + 2)) a σ) ≤
      conePairing ((k : ℝ≥0)⁻¹ • g σ) (hZImpl p (existsIdealMvPolynomial (h + 2)) a σ) :=
    ph (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k))) _ _
  rw [pairing_comm (g σ), pairing_comm ((k : ℝ≥0)⁻¹ • g σ)] at hom
  push_cast at hom
  calc (k : ℝ)⁻¹ * G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v))) -
        sumIdentity_22 η l / (ν - 1))
      = (k : ℝ)⁻¹ * (G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v))) -
        sumIdentity_22 η l / (ν - 1))) := by ring
    _ ≤ (k : ℝ)⁻¹ * conePairing (hZImpl p (existsIdealMvPolynomial (h + 2)) a σ) (g σ) :=
        mul_le_mul_of_nonneg_left main (by positivity)
    _ ≤ _ := hom

/-! ## The release's facts plugged in (imported applications) -/

theorem flVar_imported : FLVar := by
  intro K _ _ M p _ _ _ N z; exact submoduleInProof_52 p N z

theorem flFib_imported : FLFib := by
  intro K _ _ M p _ _ _ N z s; exact submoduleIdentity_2 p N z s

theorem flEval_imported : FLEval := fun ξ η s =>
  ⟨submonoidEnd.matrixIdentityMatrixEq ξ s, submonoidEnd.matrixBound_5 ξ η s⟩

theorem flLip_imported : FLLip := fun ξ s z z' =>
  ⟨submonoidEnd.subLeDist ξ s z z', submonoidEnd.valueEqZero_29 ξ s⟩

theorem flOff_imported : FLOff := by
  intro K _ _ M p _ _ _ N z h2 s hs ξ hξ h0 η; exact matrixBound_19 p N z h2 hs ξ hξ h0 η

theorem coneHom_imported : ConeHom := fun ha x y => RadialMetricAction.ZeroSmulMetricSpaceTheory.matrixBound_219 ha x y

theorem test_imported : Arithmetic.E.WidthExponentTheory.PrimeNeZeroCondition_14 :=
  test_of flVar_imported flFib_imported flEval_imported flLip_imported flOff_imported coneHom_imported

end OwnAbc.S07R2Lifts
/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R2Lifts.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R2Lifts.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R2Lifts.walkable env n do continue
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
      if ctors then
        if let .inductInfo iv := ci then
          for d in iv.ctors do
            unless seen.contains d do stack := stack.push d
  return seen

open Lean Meta Elab Command in
def OwnAbc.S07R2Lifts.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
  let mut out : NameSet := {}
  for n in cl do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          (!withProj && env.isProjectionFn n) do
        out := out.insert n
  return out

open Lean Meta Elab Command in
def OwnAbc.S07R2Lifts.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R2Lifts.repoThmsOf env (OwnAbc.S07R2Lifts.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R2Lifts.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R2Lifts.repoThmsOf env (OwnAbc.S07R2Lifts.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r2_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r2_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R2Lifts.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r2_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r2_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R2Lifts.repoThms env c
    let sb := OwnAbc.S07R2Lifts.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r2_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r2_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R2Lifts.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r2_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r2_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R2Lifts.repoThms env ca
  let sb := OwnAbc.S07R2Lifts.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r2_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r2_direct " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let mut seen : NameSet := {}
    let mut stack : Array Name := #[c]
    let mut thms : Array Name := #[]
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      if seen.contains n then continue
      seen := seen.insert n
      match env.getModuleIdxFor? n with
      | some idx =>
        if OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! then
          if let some (.thmInfo _) := env.find? n then
            let last := match n with | .str _ s => s | _ => ""
            unless env.isProjectionFn n || n.isInternal || (n.toString.splitOn "_eq_").length > 1 ||
                n.toString.endsWith ".eq_def" || last.startsWith "eq_" || Lean.Meta.isInstanceCore env n do
              thms := thms.push n
        continue
      | none =>
        if let some ci := env.find? n then
          for d in ci.type.getUsedConstants do
            unless seen.contains d do stack := stack.push d
          if let some v := ci.value? (allowOpaque := true) then
            for d in v.getUsedConstants do
              unless seen.contains d do stack := stack.push d
    logInfo m!"{c}: release theorems cited directly {thms.size}: {(thms.qsort (·.toString < ·.toString)).toList}"

open Lean Meta Elab Command in
/-- `#r2_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r2_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R2Lifts.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R2Lifts.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R2Lifts.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r2_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r2_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R2Lifts.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R2Lifts.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"


/-! ## Check -/
section Check
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework.Ultralimits
#r2_direct OwnAbc.S07R2Lifts.pairing_of OwnAbc.S07R2Lifts.fl_radius_le OwnAbc.S07R2Lifts.test_of
#r2_proof OwnAbc.S07R2Lifts.pairing_of OwnAbc.S07R2Lifts.test_of
#r2_size OwnAbc.S07R2Lifts.test_imported logBoundUnfold distLeMatrix_3
#r2_size OwnAbc.S07R2Lifts.flVar_imported OwnAbc.S07R2Lifts.flFib_imported OwnAbc.S07R2Lifts.flEval_imported
  OwnAbc.S07R2Lifts.flLip_imported OwnAbc.S07R2Lifts.flOff_imported OwnAbc.S07R2Lifts.coneHom_imported
#r2_minusU OwnAbc.S07R2Lifts.flOff_imported OwnAbc.S07R2Lifts.flVar_imported OwnAbc.S07R2Lifts.flFib_imported
#r2_minusU OwnAbc.S07R2Lifts.flVar_imported OwnAbc.S07R2Lifts.flOff_imported OwnAbc.S07R2Lifts.flFib_imported
#r2_minusU OwnAbc.S07R2Lifts.flFib_imported OwnAbc.S07R2Lifts.flOff_imported OwnAbc.S07R2Lifts.flVar_imported
#r2_minusU logBoundUnfold OwnAbc.S07R2Lifts.test_imported
#r2_proof OwnAbc.S07R2Lifts.flVar_imported OwnAbc.S07R2Lifts.flOff_imported OwnAbc.S07R2Lifts.flFib_imported
#print axioms OwnAbc.S07R2Lifts.test_of
#print axioms OwnAbc.S07R2Lifts.test_imported
end Check
