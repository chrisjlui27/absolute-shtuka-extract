import OwnAbc.Audit
import P.AbcPolynomialMethod.GradedOperatorSlices.DepLinearMap
import P.AbcPolynomialMethod.GradedOperatorSlices.DepUniv

/-!
# Step 7c, one layer down: the interpolation lemma Π and the local inverse at a Witt point

Status: **ours**.
* `interpolation` proves the release's `PrimeDepCondition_34` (release: `depLinearMap_2`) from the duality data (D)
  alone (D is a *hypothesis of the statement*, not an imported theorem).
* `localInverse` proves `PrimeDepCondition_35` (release: `depUniv_5`) with two imported leaves as hypotheses:
  Witt translation does not raise weight, and translation by `y` then `-y` is the identity.

Plain math (memo §B.3, §B.4).
*Constant term of a translate* (`constCoeff_translate`): `τ_y F = F(y +_W X)` has constant term `F(y)`, because
setting `X = 0` in the Witt sum `y +_W X` gives `y`.
*Π.* Let `π_N : R → (R_{<N})^∨` be onto with kernel `R_{≥N}` and `π_N(E_v · R^T_{≤x}) = ann(V_T(v̂,x) ∩ R_{<N})`.
If every `F ∈ R_{<N}` vanishing to order `> x` at all `v ∈ ws` has `F(ẑ) = 0`, then
`π_N(E_z) ∈ ann(⋂_v V_T(v̂,x)) = Σ_v ann(V_T(v̂,x)) = π_N(Σ_v E_v R^T_{≤x})` (double annihilator in finite dimension),
because `π_N(E_z) = π_N(E_z·1)` annihilates `V(ẑ, 0) ⊇ {F : F(ẑ) = 0}`; so `E_z ∈ Σ_v E_v R^T_{≤x} + ker π_N`.
*Local inverse.* If `c = F(ẑ) ≠ 0`, translate to `ẑ`: `F' = c(1 - u)` with `u` without constant term, so every
monomial of `u` has weight `≥ δ = p^{-n}`. With `kδ > x`, `F'·c⁻¹(1 + u + … + u^{k-1})G' = (1 - u^k)G'`; keep the part
`H'` of the cofactor of weight `≤ x`; the remainder `u^kG' + (rest)·F'` has weight `> x`. Translate back.
-/

/-! Refined audit (ours, this folder only): the release theorems that the **proof** of `c` adds, i.e. those in the
closure of `c` that are neither in the closure of the constants of its statement (its vocabulary: release definitions
and instances carry proofs of their own) nor projections of Prop-valued structure fields (field access on a
hypothesis). `raw` is the count of `#audit_ours`. -/
section RefinedAudit
open Lean Meta Elab Command
partial def closureFrom (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
  return seen
elab "#audit_proof " id:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some ci := env.find? c | throwError "unknown"
  let full := closureFrom env #[c]
  let voc := closureFrom env ci.type.getUsedConstants
  let mut thms : Array Name := #[]
  let mut projs : Nat := 0
  let mut raw : Nat := 0
  for n in full do
    let some idx := env.getModuleIdxFor? n | continue
    unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do continue
    let some (.thmInfo _) := env.find? n | continue
    if n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
      (match n with | .str _ s => s.startsWith "eq_" | _ => false) then continue
    raw := raw + 1
    if voc.contains n then continue
    let pre := n.getPrefix
    if (getStructureInfo? env pre).isSome && ((getStructureInfo? env pre).get!.fieldNames.contains n.getString!.toName) then
      projs := projs + 1; continue
    thms := thms.push n
  let shown := if thms.size ≤ 60 then m!"{thms.qsort (·.toString < ·.toString) |>.toList}" else m!"(list omitted)"
  logInfo m!"{c}: raw repository theorems {raw}; proof-added release theorems {thms.size} (field projections {projs}): {shown}"
end RefinedAudit

set_option autoImplicit false
noncomputable section

namespace OwnAbc.S07Pinch
open MvPolynomial
open Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section Translate
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

/-- The constant term of the Witt translate `τ_y F` is `F(y)`. -/
theorem constCoeff_translate (y : Pt p ι K) (F : idealMvPowerSeries K dep) :
    constantCoeff (algebraicIndependentEqZero dep K y F) = ev K dep y F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [algebraicIndependentEqZero, ev]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f v hf =>
    simp only [map_mul, hf]
    congr 1
    simp only [algebraicIndependentEqZero, ev, aeval_X, Pi.add_apply]
    rw [← WittVector.map_coeff, map_add]
    have h0 : WittVector.map (constantCoeff : idealMvPowerSeries K dep →+* K) (aevalIdentity p dep K v.1.1) = 0 := by
      ext j
      rw [WittVector.map_coeff, WittVector.zero_coeff]
      unfold aevalIdentity
      rw [WittVector.coeff_mk]
      split_ifs
      · exact constantCoeff_X (R := K) (σ := elimInr dep) _
      · exact map_zero (constantCoeff : idealMvPowerSeries K dep →+* K)
    have h1 : WittVector.map (constantCoeff : idealMvPowerSeries K dep →+* K)
        (Pt.map (C : K →+* idealMvPowerSeries K dep) y v.1.1) = y v.1.1 := by
      show WittVector.map _ (WittVector.map C (y v.1.1)) = _
      ext j
      simp only [WittVector.map_coeff, constantCoeff_C]
    rw [h0, h1, add_zero]

/-- A polynomial vanishing at `y` vanishes there to order `> 0` (nonzero monomials have positive weight). -/
theorem mem_vanish_zero_of_eval {y : Pt p ι K} {F : idealMvPowerSeries K dep} [DecidableEq ι] [Fintype ι]
    (h : ev K dep y F = 0) : F ∈ submoduleDep_4 dep K y (valuationLtOne_2 Finset.univ) 0 := by
  show algebraicIndependentEqZero dep K y F ∈ submoduleDep_7 p dep K (valuationLtOne_2 Finset.univ) 0
  rw [submoduleDep_7, mem_restrictSupport_iff]
  intro a ha
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  by_cases ha0 : a = 0
  · exfalso
    subst ha0
    have ha' := mem_support_iff.1 (Finset.mem_coe.1 ha)
    rw [← constantCoeff_eq, constCoeff_translate, h] at ha'
    exact ha' rfl
  · obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by simpa using Finsupp.ne_iff.1 ha0
    show 0 < asIdealEqP p (valuationLtOne_2 Finset.univ) a
    unfold asIdealEqP
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun w _ => ?_) ⟨v, Finsupp.mem_support_iff.2 hv, ?_⟩
    · simp only [valuationLtOne_2, Finset.mem_univ, ite_true, one_mul, natDegreeBound]
      positivity
    · simp only [valuationLtOne_2, Finset.mem_univ, ite_true, one_mul, natDegreeBound]
      have : (0 : ℝ) < a v := Nat.cast_pos.2 (Nat.pos_of_ne_zero hv)
      positivity
end Translate

/-- The one imported leaf of Π: the space `R_{<N}` of Witt-coordinate polynomials of weight `< N` is
finite-dimensional (release instance `instFiniteSubtypeIdealMvPowerSeriesMemSubmoduleSubmoduleDep_5`). -/
def FiniteLowWeight : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (dep : ι → ℕ) (N : ℝ),
  Module.Finite (intermediateFieldAlgebraicClosure p) (submoduleDep_5 p dep (intermediateFieldAlgebraicClosure p) N)

/-- **Π, the interpolation lemma** (ours; the duality data (D) is part of the statement). -/
theorem interpolation (hfin : FiniteLowWeight) : PrimeDepCondition_34 := by
  intro p _ ι _ _ dep π E hD N x z ws T _ hNp hz
  have := hfin p ι dep N
  set K := intermediateFieldAlgebraicClosure p
  set S := ⨆ w ∈ ws, (submoduleDep_10 p dep K (valuationLtOne_2 T) x).map (LinearMap.mulLeft K (E w))
  -- it suffices to hit `π_N(E_z)`; the kernel of `π_N` is `R_{≥N}`
  suffices h : π N (E z) ∈ S.map (π N) by
    obtain ⟨s, hs, hs'⟩ := h
    have hk : E z - s ∈ submoduleDep_9 p dep K 1 N := by
      rw [← hD.ker N hNp, LinearMap.mem_ker, map_sub, hs', sub_self]
    simpa using Submodule.add_mem_sup hs hk
  -- the image of `S` is the sum of the annihilators of the vanishing spaces
  have hmap : S.map (π N) = ⨆ w ∈ ws, natDegreeEqPolynomial p dep K N
      (submoduleDep_4 dep K (wittVector_2 p K w) (valuationLtOne_2 T) x) := by
    simp only [S, Submodule.map_iSup]
    exact iSup_congr fun w => iSup_congr fun _ => hD.realInProof_21 N hNp w T x
  rw [hmap]
  set b := ⨆ w ∈ ws, natDegreeEqPolynomial p dep K N (submoduleDep_4 dep K (wittVector_2 p K w) (valuationLtOne_2 T) x)
  -- double annihilator: `b = ann(coann b)`
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b), Submodule.mem_dualAnnihilator]
  intro v hv
  -- `v` vanishes to order `> x` at every `w ∈ ws`
  have hw : ∀ w ∈ ws, v.1 ∈ submoduleDep_4 dep K (wittVector_2 p K w) (valuationLtOne_2 T) x := by
    intro w hw
    have hle : natDegreeEqPolynomial p dep K N (submoduleDep_4 dep K (wittVector_2 p K w) (valuationLtOne_2 T) x) ≤ b :=
      le_iSup₂_of_le w hw le_rfl
    have := Submodule.dualCoannihilator_anti hle hv
    rwa [natDegreeEqPolynomial, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.mem_comap] at this
  -- so `v(ẑ) = 0`, and `π_N(E_z · 1)` annihilates the polynomials vanishing at `ẑ`
  have h1 : E z ∈ (submoduleDep_10 p dep K (valuationLtOne_2 Finset.univ) 0).map (LinearMap.mulLeft K (E z)) := by
    classical
    refine ⟨1, ?_, mul_one _⟩
    rw [SetLike.mem_coe, submoduleDep_10, ← C_1, mem_restrictSupport_iff]
    intro a ha
    simp only [support_C, one_ne_zero, ite_false, Finset.coe_singleton, Set.mem_singleton_iff] at ha
    subst ha
    show finsuppWeight p (valuationLtOne_2 Finset.univ) 0 ≤ 0
    simp [finsuppWeight]
  have h2 := Submodule.mem_map_of_mem (f := π N) h1
  rw [hD.realInProof_21 N hNp, natDegreeEqPolynomial, Submodule.mem_dualAnnihilator] at h2
  exact h2 v (mem_vanish_zero_of_eval (hz v.1 v.2 hw))

section Weights
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

/-- Weights add under multiplication: `R_{≥a} · R_{≥b} ⊆ R_{≥a+b}`. -/
theorem mul_mem_ge {ω : ι → ℝ} {a b : ℝ} {Q R : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep_3 p dep K ω a) (hR : R ∈ submoduleDep_3 p dep K ω b) :
    Q * R ∈ submoduleDep_3 p dep K ω (a + b) := by
  classical
  rw [submoduleDep_3, mem_restrictSupport_iff] at *
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.1 (support_mul Q R (Finset.mem_coe.1 hc))
  have h1 := hQ (Finset.mem_coe.2 hd)
  have h2 := hR (Finset.mem_coe.2 he)
  simp only [Set.mem_setOf_eq, asIdealEqP, map_add] at *
  linarith

/-- `R_{>a} · R_{≥b} ⊆ R_{>a+b}`. -/
theorem mul_mem_gt {ω : ι → ℝ} {a b : ℝ} {Q R : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep_7 p dep K ω a) (hR : R ∈ submoduleDep_3 p dep K ω b) :
    Q * R ∈ submoduleDep_7 p dep K ω (a + b) := by
  classical
  rw [submoduleDep_7, mem_restrictSupport_iff] at *
  rw [submoduleDep_3, mem_restrictSupport_iff] at hR
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.1 (support_mul Q R (Finset.mem_coe.1 hc))
  have h1 := hQ (Finset.mem_coe.2 hd)
  have h2 := hR (Finset.mem_coe.2 he)
  simp only [Set.mem_setOf_eq, asIdealEqP, map_add] at *
  linarith

theorem pow_mem_ge {ω : ι → ℝ} {a : ℝ} {Q : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep_3 p dep K ω a) (k : ℕ) : Q ^ k ∈ submoduleDep_3 p dep K ω (k * a) := by
  classical
  induction k with
  | zero =>
    rw [pow_zero, submoduleDep_3, ← C_1, mem_restrictSupport_iff]
    intro c hc
    simp only [support_C, one_ne_zero, ite_false, Finset.coe_singleton, Set.mem_singleton_iff] at hc
    subst hc
    simp [asIdealEqP]
  | succ k ih =>
    rw [pow_succ]
    have := mul_mem_ge ih hQ
    rwa [show ((k : ℝ) * a + a) = ((k + 1 : ℕ) : ℝ) * a by push_cast; ring] at this

theorem mem_ge_zero [Fintype ι] (Q : idealMvPowerSeries K dep) : Q ∈ submoduleDep_3 p dep K 1 0 := by
  rw [submoduleDep_3, mem_restrictSupport_iff]
  intro c _
  show 0 ≤ asIdealEqP p 1 c
  unfold asIdealEqP
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => smul_nonneg (Nat.zero_le _) ?_
  simp only [Pi.one_apply, one_mul, natDegreeBound]
  positivity

theorem valuationLtOne_univ [Fintype ι] [DecidableEq ι] : valuationLtOne_2 (Finset.univ : Finset ι) = 1 :=
  funext fun l => by simp [valuationLtOne_2]
end Weights

/-- Imported leaf 1 of the local inverse: Witt translation does not raise weight (release `depMembership_16`). -/
def TranslationFiltered : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : Pt p ι (intermediateFieldAlgebraicClosure p)) (γ : ℝ) (Q : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep),
  Q ∈ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 γ →
    algebraicIndependentEqZero dep (intermediateFieldAlgebraicClosure p) y Q ∈ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 γ

/-- Imported leaf 2: translating by `-y` and then by `y` is the identity (release `trdegIdentity_2`, `depEqAlgHom`). -/
def TranslationGroup : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (dep : ι → ℕ) (y : Pt p ι (intermediateFieldAlgebraicClosure p))
  (Q : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep),
  algebraicIndependentEqZero dep (intermediateFieldAlgebraicClosure p) y
    (algebraicIndependentEqZero dep (intermediateFieldAlgebraicClosure p) (-y) Q) = Q

/-- **Local inverse at a Witt point** (ours, given the two translation leaves). -/
theorem localInverse (hfilt : TranslationFiltered) (hgrp : TranslationGroup) : PrimeDepCondition_35 := by
  intro p _ ι _ _ dep z F G x hF
  classical
  set K := intermediateFieldAlgebraicClosure p
  rw [valuationLtOne_univ]
  generalize wittVector_2 p K z = y at hF ⊢
  set τ := algebraicIndependentEqZero dep K y
  set F' := τ F
  set G' := τ G
  set c := ev K dep y F with hc
  have hcF : constantCoeff F' = c := constCoeff_translate y F
  set u : idealMvPowerSeries K dep := 1 - C c⁻¹ * F' with hu
  have hu0 : constantCoeff u = 0 := by
    rw [hu, map_sub, map_one, map_mul, constantCoeff_C, hcF, inv_mul_cancel₀ hF, sub_self]
  -- every monomial of `u` has weight `≥ δ = p^{-n}`
  obtain ⟨n, hn⟩ : ∃ n, ∀ l, dep l ≤ n := ⟨Finset.univ.sup dep, fun l => Finset.le_sup (Finset.mem_univ l)⟩
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  set δ : ℝ := 1 / (p : ℝ) ^ n
  have hδ : 0 < δ := by positivity
  have huδ : u ∈ submoduleDep_3 p dep K 1 δ := by
    rw [submoduleDep_3, mem_restrictSupport_iff]
    intro a ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.1 (Finset.mem_coe.1 ha)) (by rw [← constantCoeff_eq, hu0])
    obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by simpa using Finsupp.ne_iff.1 ha0
    show δ ≤ Finsupp.weight _ a
    rw [Finsupp.weight_apply, Finsupp.sum]
    have hterm : ∀ w ∈ a.support, (0 : ℝ) ≤ a w • ((1 : ι → ℝ) w.1.1 * natDegreeBound p w) := fun w _ => by
      simp only [Pi.one_apply, one_mul, natDegreeBound]; positivity
    refine le_trans ?_ (Finset.single_le_sum hterm (Finsupp.mem_support_iff.2 hv))
    simp only [Pi.one_apply, one_mul, natDegreeBound, nsmul_eq_mul]
    have h0 : (0 : ℝ) < (p : ℝ) ^ dep v.1.1 := by positivity
    have hav : (1 : ℝ) ≤ a v := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hv)
    calc δ ≤ 1 / (p : ℝ) ^ dep v.1.1 := one_div_le_one_div_of_le h0 (pow_le_pow_right₀ hp1 (hn _))
      _ ≤ (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 := div_le_div_of_nonneg_right (one_le_pow₀ hp1) h0.le
      _ ≤ a v * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1) := le_mul_of_one_le_left (by positivity) hav
  -- geometric series
  obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
  have hxk : x < k * δ := (div_lt_iff₀ hδ).1 hk
  set Cof : idealMvPowerSeries K dep := C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G'
  have hFu : F' = C c * (1 - u) := by
    rw [hu, sub_sub_cancel, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hF, C_1, one_mul]
  have key : F' * Cof = (1 - u ^ k) * G' := by
    have hcc : C c * C c⁻¹ = (1 : idealMvPowerSeries K dep) := by rw [← C_mul, mul_inv_cancel₀ hF, C_1]
    calc F' * Cof = (C c * C c⁻¹) * ((1 - u) * ∑ i ∈ Finset.range k, u ^ i) * G' := by rw [hFu]; ring
      _ = (1 - u ^ k) * G' := by rw [hcc, one_mul, mul_neg_geom_sum]
  -- keep the part of the cofactor of weight `≤ x`
  set H' : idealMvPowerSeries K dep :=
    ∑ a ∈ Cof.support.filter (fun a => asIdealEqP p 1 a ≤ x), monomial a (Cof.coeff a)
  set rest : idealMvPowerSeries K dep :=
    ∑ a ∈ Cof.support.filter (fun a => ¬ asIdealEqP p 1 a ≤ x), monomial a (Cof.coeff a)
  have hsplit : Cof = H' + rest := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact Cof.as_sum
  have hmono : ∀ (S : Set (elimInr dep →₀ ℕ)) (a : elimInr dep →₀ ℕ) (r : K), a ∈ S →
      monomial a r ∈ restrictSupport K S := fun S a r ha => by
    rw [mem_restrictSupport_iff]
    intro b hb
    rw [Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))]
    exact ha
  have hH' : H' ∈ submoduleDep p dep K 1 x :=
    Submodule.sum_mem _ fun a ha => hmono _ a _ (Finset.mem_filter.1 ha).2
  have hrest : rest ∈ submoduleDep_7 p dep K 1 x :=
    Submodule.sum_mem _ fun a ha => hmono _ a _ (not_le.1 (Finset.mem_filter.1 ha).2)
  have hrem : G' - F' * H' = u ^ k * G' + rest * F' := by
    have : F' * H' = F' * Cof - F' * rest := by rw [hsplit]; ring
    rw [this, key]; ring
  -- translate back
  refine ⟨algebraicIndependentEqZero dep K (-y) H', ?_, ?_⟩
  · -- translation keeps weight `≤ x`: it keeps `< x + ε` for every `ε > 0`
    rw [submoduleDep, mem_restrictSupport_iff]
    intro a ha
    show asIdealEqP p 1 a ≤ x
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hlt : H' ∈ submoduleDep_6 p dep K 1 (x + ε) := by
      rw [submoduleDep, mem_restrictSupport_iff] at hH'
      rw [submoduleDep_6, mem_restrictSupport_iff]
      exact fun b hb => lt_of_le_of_lt (hH' hb) (lt_add_of_pos_right x hε)
    have := hfilt p ι dep (-y) (x + ε) H' hlt
    rw [submoduleDep_6, mem_restrictSupport_iff] at this
    exact this ha
  · show τ (G - F * algebraicIndependentEqZero dep K (-y) H') ∈ submoduleDep_7 p dep K 1 x
    rw [map_sub, map_mul, hgrp p ι dep y H']
    show G' - F' * H' ∈ _
    rw [hrem]
    refine Submodule.add_mem _ ?_ ?_
    · have h1 := mul_mem_ge (pow_mem_ge huδ k) (mem_ge_zero G')
      rw [submoduleDep_3, mem_restrictSupport_iff] at h1
      rw [submoduleDep_7, mem_restrictSupport_iff]
      exact fun a ha => lt_of_lt_of_le (show x < (k : ℝ) * δ + 0 by linarith) (h1 ha)
    · simpa using mul_mem_gt hrest (mem_ge_zero F')

end OwnAbc.S07Pinch

#audit_proof OwnAbc.S07Pinch.constCoeff_translate
#audit_proof OwnAbc.S07Pinch.interpolation
theorem OwnAbc.S07Pinch.interpolation_imported : Arithmetic.AbcPolynomialMethod.PrimeDepCondition_34 :=
  OwnAbc.S07Pinch.interpolation fun _ _ _ _ _ N =>
    ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.instFiniteSubtypeIdealMvPowerSeriesMemSubmoduleSubmoduleDep_5 N
#audit_proof OwnAbc.S07Pinch.interpolation_imported
#audit_proof Arithmetic.AbcPolynomialMethod.depLinearMap_2
#audit_proof Arithmetic.AbcPolynomialMethod.depUniv_5
#print axioms OwnAbc.S07Pinch.interpolation
#audit_proof OwnAbc.S07Pinch.localInverse
#print axioms OwnAbc.S07Pinch.localInverse
theorem OwnAbc.S07Pinch.localInverse_imported : Arithmetic.AbcPolynomialMethod.PrimeDepCondition_35 :=
  OwnAbc.S07Pinch.localInverse
    (fun _ _ _ _ _ _ y _ _ hQ =>
      ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depMembership_16 (fun _ => zero_le_one) y hQ)
    (fun _ _ _ _ y Q => by
      rw [← ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.trdegIdentity_2, add_neg_cancel,
        ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depEqAlgHom, AlgHom.id_apply])
#audit_proof OwnAbc.S07Pinch.localInverse_imported
#audit_proof ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depMembership_16
#audit_proof ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.trdegIdentity_2
