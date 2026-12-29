import OwnAbc.Audit
import P.ResidueGeometry.GroupActionModules.CeilAnti
import P.CellFunctionalCalculus.FrobeniusLimitApproximation.MvPolynomialIdentity
import P.Framework.PointHyperplaneModels.SL2Representations.DistCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegerStep
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC
import P.CellFunctionalCalculus.CellStabilisers.IsComplStep
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import P.ResidueGeometry.FibreBounds.RelIndexIdentity
import P.ResidueGeometry.GroupActionModules.SubgroupZMod
import P.ResidueGeometry.GroupActionModules.FrangeAct
import P.CellFunctionalCalculus.CellStabilisers.TorCell
import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe


/-! ## Audit commands (ours, this folder). Same definitions as `S07Pinch` (`#audit_proof`: raw = release theorems in the
closure, the `#audit_ours` count without `.eq_N` lemmas; proof-added = those outside the closure of the statement's
constants and not projections of Prop-structure fields). Faster walk: the closure is not entered at Mathlib/core
constants, which cannot refer to the release; the counts are unchanged by this. -/
section FastAudit
open Lean Meta Elab Command
def isOwnOrRepo (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    OwnAbc.Audit.isRepoModule m || m.getRoot == `OwnAbc

partial def fastClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless isOwnOrRepo env n do continue
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
      -- a structure of hypotheses (our `Leaves…`) is its constructor's fields
      if let .inductInfo iv := ci then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return seen

def isCountedThm (env : Environment) (n : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? n | return false
  unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do return false
  let some (.thmInfo _) := env.find? n | return false
  if n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
    (match n with | .str _ s => s.startsWith "eq_" | _ => false) then return false
  return true

elab "#audit_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let some ci := env.find? c | throwError "unknown"
    let full := fastClosure env #[c]
    let voc := fastClosure env ci.type.getUsedConstants
    let mut thms : Array Name := #[]
    let mut projs : Nat := 0
    let mut raw : Nat := 0
    for n in full do
      unless isCountedThm env n do continue
      raw := raw + 1
      if voc.contains n then continue
      let pre := n.getPrefix
      if (getStructureInfo? env pre).isSome && ((getStructureInfo? env pre).get!.fieldNames.contains n.getString!.toName) then
        projs := projs + 1; continue
      thms := thms.push n
    let shown := if thms.size ≤ 40 then m!"{thms.qsort (·.toString < ·.toString) |>.toList}" else m!"(list omitted)"
    logInfo m!"AUDIT {c}: raw {raw}; proof-added {thms.size} (field projections {projs}): {shown}"

/-- Number of release theorems in the union of the closures of the given constants. -/
elab "#audit_union " lbl:str ids:ident* : command => do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for id in ids do
    roots := roots.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id)
  let full := fastClosure env roots
  let mut raw : Nat := 0
  for n in full do
    if isCountedThm env n then raw := raw + 1
  logInfo m!"UNION {lbl.getString} ({roots.size} constants): {raw} release theorems"
end FastAudit

section FindAudit
open Lean Meta Elab Command
/-- `#audit_named "s₁" "s₂" …`: audit every release theorem whose last name component is one of the given strings. -/
elab "#audit_named " ss:str* : command => do
  let env ← getEnv
  let mut hits : Array Name := #[]
  for (n, ci) in env.constants.toList do
    match n with
    | .str _ last =>
      if ss.any (·.getString == last) then
        if let .thmInfo _ := ci then
          if isCountedThm env n then hits := hits.push n
    | _ => pure ()
  for n in hits do
    let some ci := env.find? n | continue
    let full := fastClosure env #[n]
    let voc := fastClosure env ci.type.getUsedConstants
    let mut raw : Nat := 0
    let mut add : Nat := 0
    for m in full do
      unless isCountedThm env m do continue
      raw := raw + 1
      if voc.contains m then continue
      let pre := m.getPrefix
      if (getStructureInfo? env pre).isSome && ((getStructureInfo? env pre).get!.fieldNames.contains m.getString!.toName) then continue
      add := add + 1
    logInfo m!"SIZE {n} raw {raw} added {add}"
end FindAudit

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators

namespace OwnAbc.S07R2Witt
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction BinaryForms

/-! ## Part (b): step comparisons through the Frobenius limit (ours) — `stepBoundInProof_16`

Plain math (memo §7). If `a_r ≤ a'_{r-α}`, `b_r ≤ b'_{r-β}`, `c_r ≤ c'_{r-γ}` for all `r`, then the Frobenius limits of
the three-point data `(a,b,c)` and `(a',b',c')` at `0, 1, ∞` satisfy `FL_r ≤ FL'_{r-(α+β+γ)}` at every point `s`.
Two facts about Langer's limit (track 37) suffice: it is monotone in each input (`stepBoundInProof_9`), and shifting
the inputs by `c_v` shifts the limit by `Σ_v c_v` (`natAbsIdentity_7`). Shift `(a',b',c')` by `(α,β,γ)` and apply
monotonicity. -/

namespace FLShift
open ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory

structure Leaves : Prop where
  mono : type_of% @ArithmeticProofFramework.ResidueGeometry.stepBoundInProof_9
  shift : type_of% @ArithmeticProofFramework.ResidueGeometry.natAbsIdentity_7
  sum3 : type_of% @sumEqIdealInclusion
  mem3 : type_of% @subfieldIff_5
  at0 : type_of% @subfieldEqA
  at1 : type_of% @subfieldEqB
  atInf : type_of% @onePointEqC

end FLShift

open ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory in
/-- **Part (b), ours.** Step comparisons pass through the three-point Frobenius limit, constants adding. -/
theorem flShift_of (H : FLShift.Leaves) : type_of% @stepBoundInProof_16 := by
  intro p _ M a b c a' b' c' α β γ ha hb hc s r
  classical
  let k : OnePoint (PrimeFieldClosure p) → ℝ := fun v =>
    if v = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then α
    else if v = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then β else γ
  have k0 : k ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = α := by simp [k]
  have k1 : k ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = β := by simp [k]
  have kInf : k OnePoint.infty = γ := by simp [k]
  have sum : ∑ v ∈ onePointZMod_3 p, k v = α + β + γ := by rw [H.sum3, k0, k1, kInf]
  have e : (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a' b' c') s).step (r - (α + β + γ)) =
      (frobeniusLimit p (onePointZMod_3 p) (fun v => (onePointZMod_8 a' b' c' v).shift (k v)) s).step r := by
    rw [H.shift, sum]; rfl
  rw [e]
  refine H.mono p _ _ _ s (fun v hv r' => ?_) r
  change (onePointZMod_8 a b c v).step r' ≤ (onePointZMod_8 a' b' c' v).step (r' - k v)
  rcases H.mem3.1 hv with rfl | rfl | rfl
  · rw [H.at0, H.at0, k0]; exact ha r'
  · rw [H.at1, H.at1, k1]; exact hb r'
  · rw [H.atInf, H.atInf, kInf]; exact hc r'

/-! ## Part (c): the functional calculus of the binomial step functions (ours down to `relLeLab`) —
`SubringGenEvalCanData.stepBoundInProof_2`

Plain math (memo §8). Data: opposite filtrations `L₀, L'` with grading `G` (`G_{≥i} = L₀_{i h}`, `G_{<i} = L'_{-ih}`,
`h = 1/p^j`), and a filtration `L₁` which is a *fixed point*: for every dilation `Λ = p^e`, the fibre at `v` of every
split truncated three-point configuration is at least as close to `Λ·L₁` as its inputs are to `(Λ·L₀, Λ·L₁, Λ·L')`
(`DistCondition`). Claim: the binomial step function `f_n(H) = binom(-H-1, n)` of the grading moves `L₁` down by at
most `n·h`: `f_n(N)(L₁_β) ≤ L₁_{β-nh}`.
1. (`relLeLab`, imported: the Lucas/Hasse core) For the truncated configuration at dilation `Λ = p^{j+a+b}` and radius
   `R`, the relative rank of `f_n(N)(L₁_β)` against `L₁_{β-nh-θ}` (`θ = 1/p^{j+a}`) is at most
   `(|x₁|² − |fibre|²)/2W² + rank(boundary boxes)`. (In the truncated configuration `f_n(N)` is the `p^q n`-th Hasse
   derivative of the vector-polynomial sections, by Lucas's theorem `binom(i, p^q n) ≡ binom(-H-1, n)`.)
2. (`labLeMul`, imported) the fixed-point condition bounds the radius defect by `E·Λ`, uniformly.
3. So the relative rank is `≤ E p^{j+a}/p^b + rank(boundary)`; let `b → ∞` (ours, `relLeBoundary`).
4. (`notInPrimeBound_2`, imported) the boundary boxes have rank `≤ ε` for small `θ` and suitable `N`, because `L₀`
   has no atoms.
5. Left-continuity of `L₁` turns `rel ≤ ε` for all `ε` and all `γ < β-nh` into inclusion (ours). -/

namespace FunCalc
open ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory FiniteMassSubmoduleSystem

structure Leaves : Prop where
  relLeLab : type_of% @SubringGenEvalCanData.relLeLab
  labLeMul : type_of% @SubringGenEvalCanData.labLeMul
  boundary : type_of% @SubringGenEvalCanData.notInPrimeBound_2
  relBound : type_of% @RealValuedLattice.relBound.{0}
  aLeB : type_of% @RealValuedLattice.aLeB.{0}

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (S : SubringGenEvalCanData M) [Infinite K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Step 3: the relative rank is bounded by the boundary term alone (the release's `relLeNotInPrime`). -/
theorem relLeBoundary (H : Leaves) {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (hvImpl : v ≠ 0)
    (hfix : ∀ e, S.DistCondition v ((p : ℝ≥0) ^ e)) (n a : ℕ) (β : ℝ) (N : ℤ) :
    RealValuedLattice.rel ((S.L₁.step β).subInProof_3 (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ rank (notInPrime S.G (S.idealMvPolynomial_2 (1 / p ^ (j + a))) N) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨E, hE⟩ := H.labLeMul S v
  have lim : Tendsto (fun b : ℕ => E * p ^ (j + a) / (p : ℝ) ^ b + rank (notInPrime S.G (S.idealMvPolynomial_2 (1 / p ^ (j + a))) N)) atTop
      (𝓝 (0 + _)) := ((tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop _).add_const _
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun b => ?_
  have hΛ : (p : ℝ≥0) ^ (j + a + b) ≠ 0 := by positivity
  have mul : Tendsto (fun k : ℕ => p ^ (a + b) * (p ^ n * k)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by positivity)).const_mul_atTop' (by positivity)
  have int : ∀ c : ℤ, ∀ᶠ R : ℕ in atTop, c ≤ R := fun c => tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨k, hk, hN, hβ⟩ := (mul.eventually ((hE _ hΛ (one_le_pow₀ (by exact_mod_cast hp.le)) (hfix _)).and
    ((int ((p ^ (a + b) : ℕ) * N)).and (int (|⌊((p : ℝ≥0) ^ (j + a + b) : ℝ≥0) * β⌋| + 2 * (p ^ b : ℕ) +
      (p ^ (a + b) * n : ℕ)))))).exists
  refine (H.relLeLab S p hΛ (θ := 1 / p ^ (j + a)) ?_ ?_ (by positivity) (Nat.pow_le_pow_right hp.le (by omega))
    (Nat.lt_pow_self hp) rfl hN hβ hvImpl).trans (add_le_add ?_ le_rfl)
  · rw [hh]; push_cast; field_simp; ring
  · push_cast; field_simp; ring
  · refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    push_cast; field_simp; ring

end FunCalc

open ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory in
/-- **Part (c), ours down to the Lucas/Hasse core `relLeLab`.** -/
theorem funCalc_of (H : FunCalc.Leaves) : type_of% @SubringGenEvalCanData.stepBoundInProof_2 := by
  intro K _ M S _ p _ _ j hh ha v hvImpl hfix n β
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun a => Nat.le_add_left a j) tendsto_id)).const_div_atTop 1
  rw [S.L₁.left (β - n * S.h)]
  refine le_iInf₂ fun γ hγ => H.aLeB (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := H.boundary S (by rw [hh]; positivity) ha hε
  obtain ⟨a, h₁, h₂⟩ := ((lim.eventually hN).and (lim.eventually_le_const (sub_pos.2 (Set.mem_Iio.1 hγ)))).exists
  rw [zero_add]
  exact (H.relBound _ (S.L₁.anti (by linarith))).trans
    ((FunCalc.relLeBoundary S p H hh hvImpl hfix n a β N).trans (h₁ (by positivity)))

/-! ## Node 7: the digit-indicator functions move a fixed point by at most `i/p^j` (ours) — `stepBoundInProof_2`

Plain math (memo §9). `N` a pair of opposite cell filtrations (`N.up`, `N.totalDegreeIffEval`) without atoms, `y`
with `FL(N.up, y, N.down)(1) = y` (node 4). For each digit level `j` the cells give a `ℤ`-grading `G` with
`G_{≥i} = N.up_{i/p^j}` and `G_{<i} = N.down_{>-i/p^j}` (`existsStepStab`). This is the data of part (c) with `h = 1/p^j`
(the `<`-side matches because `N.down` has no atoms: `aEqB_4` + rank count `addIdentity_64`). The fixed-point
condition holds at every Frobenius power: the Frobenius limit is 1-Lipschitz (`distBound_141`), equals the fibre of
the split configuration (`subfieldOnePointEq`), and commutes with dilation by `p^e` up to Frobenius on the point
(`powEqSubfield`), and `1^{p^e} = 1`. Part (c) gives the claim. -/

namespace Node7
open ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory

structure Leaves : Prop where
  funCalc : type_of% @ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory.SubringGenEvalCanData.stepBoundInProof_2
  grading : type_of% @MatrixZModCondition.existsStepStab
  compl : type_of% @FiniteMassSubmoduleSystem.isComplStep.{0}
  eqOfLe : type_of% @FiniteMassSubmoduleSystem.aEqB_4.{0}
  rankCompl : type_of% @FiniteMassSubmoduleSystem.addIdentity_64.{0}
  gradCompl : type_of% @SubalgebraEndIdemSupportIdentityData_2.isComplLinearMap
  lipschitz : type_of% @distBound_141
  fibre : type_of% @subfieldOnePointEq
  dilate : type_of% @powEqSubfield

end Node7

/-- **Node 7, ours** (from part (c) and the leaves `Node7.Leaves`). -/
theorem node7_of (H : Node7.Leaves) : type_of% @ArithmeticProofFramework.PrimePowerModules.stepBoundInProof_2 := by
  intro p _ M N y aevalIdentityEqZero_2 fix j i β
  obtain ⟨G, -, fn, ge, lt⟩ := H.grading N (Fact.out : p.Prime).ne_zero j
  have compl := fun a => H.compl N.topInProof (aevalIdentityEqZero_2 a)
  have nonnegativeLtOne : ∀ l : ℤ, G.valuationStrictBound_2 l = N.totalDegreeIffEval.step (-(l / (p : ℝ) ^ j)) := fun l => by
    refine H.eqOfLe ((lt l).trans_le (iSup₂_le fun b hb => N.totalDegreeIffEval.anti (le_of_lt hb))) ?_
    linarith [H.rankCompl (compl (l / (p : ℝ) ^ j)), H.rankCompl (ge l ▸ H.gradCompl G l)]
  let S : SubAddChooseEqTheory.SubringGenEvalCanData M := ⟨N.up, N.totalDegreeIffEval, y, G, 1 / p ^ j, compl,
    fun l => by rw [ge, mul_one_div], fun l => by rw [nonnegativeLtOne, mul_one_div]⟩
  have fixed : ∀ e, S.DistCondition (1, 1) ((p : ℝ≥0) ^ e) := fun e T => by
    have h := H.lipschitz T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y) ((p : ℝ≥0) ^ e • N.totalDegreeIffEval)
      (1 : PrimeFieldClosure p)
    rwa [H.fibre, H.dilate, one_pow, show frobeniusLimit p _ _ _ = y from fix] at h
  rw [← fn, ← mul_one_div]
  exact H.funCalc S p rfl aevalIdentityEqZero_2 (v := (1, 1)) (by simp) fixed i β

/-! ## Node 9: `ceil(t^{p^D}) ≈ tor_D(t)⁻¹·y` within `3/p^D` (ours) — `subfieldTor`

Plain math (memo §10). Dilate by `p^D` and discretise `y` to integer steps: `b = ⌈p^D y⌉`. In the grading `G` of digit
level `D`, `b` is *low* (node 7 with `j = D`: `binom(-N-1,n)` moves `b_l` into `b_{l-n}`). Part (a) (node 9a) gives
`FL(G_≥, b, G_<)(t) = t^{-N}·b = tor_D(t)⁻¹ b` exactly. Compare the configurations `(p^D N.up, p^D y, p^D N.down)` and
`(G_≥, b, G_<)` with part (b): rounding costs `1` at the point `1` (for `b`) and `1` at `0` (for `G_≥`) in one
direction, `1` at `∞` in the other, so the two limits agree within `2` (dilated units). The Frobenius limit commutes
with dilation up to `t ↦ t^{p^D}` (`powEqSubfield`). Undo the dilation: `2/p^D`, and one more `1/p^D` from rounding
the argument, so `3/p^D`. -/

namespace Node9
open ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory

structure Leaves : Prop where
  node7 : type_of% @ArithmeticProofFramework.PrimePowerModules.stepBoundInProof_2
  torus : type_of% @mvPolynomialIdentity_81
  flShift : type_of% @stepBoundInProof_16
  grading : type_of% @MatrixZModCondition.existsStepStab
  dil : type_of% @L2Filtration.stepBoundInProof.{0}
  dilate : type_of% @powEqSubfield
  stepA : type_of% @mvPolynomialIdentity_53
  stepA' : type_of% @natAbsEqSub
  unitStep : type_of% @ArithmeticProofFramework.ResidueGeometry.stepIdentity_6
  imgMono : type_of% @SubmoduleSystem.Sub.monotoneLLe.{0}
  torPow : type_of% @MatrixZModCondition.torEqPow

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition M} {y : M.F}

/-- The dilated comparison with constant `2` (the release's private `subfieldGe`). -/
theorem dilated (H : Leaves) (aevalIdentityEqZero_2 : ∀ a, N.up.rankMeasure {a} = 0) (fix : ceilInProof N y (1 : PrimeFieldClosure p) = y)
    (D : ℕ) {t : (PrimeFieldClosure p)ˣ} (ht : t ≠ 1) :
    CondSuccCondition ((p : ℝ≥0) ^ D • ceilInProof N y ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p))
      (subgroupSub (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, -, fn, ge, lt⟩ := H.grading N hp D
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have step : ∀ (z : M.F) a, ((p : ℝ≥0) ^ D • z).step a = z.step (a / p ^ D) := fun z a => by
    rw [H.dil hΛ, NNReal.coe_pow, NNReal.coe_natCast]
  have anti : ∀ (z : M.F) {a a' : ℝ}, a ≤ a' → z.step (a' / p ^ D) ≤ z.step (a / p ^ D) := fun z _ _ h =>
    z.anti (div_le_div_of_nonneg_right h pos.le)
  have ceil : ∀ a : ℝ, (⌈a - 1⌉ : ℝ) ≤ a := fun a => by
    linarith [Int.ceil_lt_add_one (a - 1)]
  set b : M.F := ((p : ℝ≥0) ^ D • y).discretize 1 0 one_pos
  have hb : ∀ a, b.step a = y.step (⌈a⌉ / p ^ D) := fun a => by
    change ((p : ℝ≥0) ^ D • y).step (0 + 1 * ⌈(a - 0) / 1⌉) = _
    rw [step, sub_zero, div_one, one_mul, zero_add]
  have low : ∀ n, SubAddChooseEqTheory.AntiCondition (fun l : ℤ => b.step l) n
      (G.instMulIdentityCard (stabInProof_2 (PrimeFieldClosure p) (-1) (-1) n)) := fun n l => by
    simp only [hb, Int.ceil_intCast, fn]
    rw [Int.cast_sub, Int.cast_natCast, sub_div]
    exact H.node7 aevalIdentityEqZero_2 fix D n _
  have fib : frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 (mvPolynomialInProof_3 G) b (natAbsInProof_2 G)) (t : PrimeFieldClosure p) =
      subalgebraEndStep (N.tor p D t)⁻¹ b :=
    H.torus G (fun a => by rw [hb, hb, Int.ceil_intCast]) low t.ne_zero
      (fun h => ht (Units.ext h)) (by rw [← map_inv, H.torPow, fn, Units.val_inv_eq_inv_val])
  rw [ceilInProof, ← H.dilate]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine (H.flShift (a' := mvPolynomialInProof_3 G) (b' := b) (c' := natAbsInProof_2 G) (α := 1) (β := 1) (γ := 0)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ a).trans ?_
    · rw [step, H.stepA, ge]
      exact anti _ (ceil r)
    · rw [step, hb]
      exact anti _ (ceil r)
    · rw [step, H.stepA', lt, sub_zero]
      refine le_iSup₂_of_le (r / p ^ D) ?_ le_rfl
      rw [← neg_div, gt_iff_lt, div_lt_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [fib, H.unitStep]
      change (b.step _).subInProof_3 _ ≤ ((((p : ℝ≥0) ^ D • y)).step _).subInProof_3 _
      rw [hb, step]
      exact H.imgMono _ (anti _ (le_trans (by linarith) (Int.le_ceil _)))
  · refine le_trans ?_ ((H.flShift (a := mvPolynomialInProof_3 G) (b := b) (c := natAbsInProof_2 G) (α := 0) (β := 0) (γ := 1)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ (a - 1)).trans (L2Filtration.anti _ (by linarith)))
    · rw [fib, H.unitStep]
      change ((((p : ℝ≥0) ^ D • y)).step _).subInProof_3 _ ≤ (b.step _).subInProof_3 _
      rw [hb, step]
      exact H.imgMono _ (anti _ (ceil a))
    · rw [step, H.stepA, ge, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, hb, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, H.stepA', lt]
      refine iSup₂_le fun c hc => N.totalDegreeIffEval.anti (le_trans ?_ (le_of_lt hc))
      rw [← neg_div, div_le_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.le_ceil r]

end Node9

/-- **Node 9, ours** (from node 7, part (a) = node 9a, part (b), and `Node9.Leaves`). -/
theorem node9_of (H : Node9.Leaves) : type_of% @ArithmeticProofFramework.PrimePowerModules.subfieldTor := by
  intro p _ M N y aevalIdentityEqZero_2 fix D t
  have hp := (Fact.out : p.Prime).pos
  rcases eq_or_ne t 1 with rfl | ht
  · rw [map_one, inv_one, map_one, one_smul, Units.val_one, one_pow, fix]
    exact ⟨fun _ => y.anti (sub_le_self _ (by positivity)), fun _ => y.anti (sub_le_self _ (by positivity))⟩
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have up : ∀ a : ℝ, a * p ^ D / ((p : ℝ≥0) ^ D : ℝ≥0) = a := fun a => by push_cast; field_simp
  have down : ∀ a : ℝ, a - 3 / (p : ℝ) ^ D ≤ (a * p ^ D - 2) / ((p : ℝ≥0) ^ D : ℝ≥0) := fun a => by
    rw [sub_div, up]
    push_cast
    gcongr
    norm_num
  obtain ⟨h₁, h₂⟩ := Node9.dilated H aevalIdentityEqZero_2 fix D ht
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := h₁ (a * p ^ D)
    change _ ≤ ((((p : ℝ≥0) ^ D • y)).step _).subInProof_3 _ at this
    rw [H.dil hΛ, H.dil hΛ, up] at this
    exact this.trans (H.imgMono _ (y.anti (down a)))
  · have := h₂ (a * p ^ D)
    change ((((p : ℝ≥0) ^ D • y)).step _).subInProof_3 _ ≤ _ at this
    rw [H.dil hΛ, H.dil hΛ, up] at this
    exact this.trans (L2Filtration.anti _ (down a))

/-- Nodes 7 and 9 with (b) and (c) ours: the remaining leaves of node 9. -/
theorem node9_deep (Hb : FLShift.Leaves) (Hc : FunCalc.Leaves)
    (H7 : type_of% @MatrixZModCondition.existsStepStab ∧ type_of% @FiniteMassSubmoduleSystem.isComplStep.{0} ∧
      type_of% @FiniteMassSubmoduleSystem.aEqB_4.{0} ∧ type_of% @FiniteMassSubmoduleSystem.addIdentity_64.{0} ∧
      type_of% @SubalgebraEndIdemSupportIdentityData_2.isComplLinearMap ∧
      type_of% @CeilSubOneCeilIntCastTheory.distBound_141 ∧ type_of% @CeilSubOneCeilIntCastTheory.subfieldOnePointEq ∧
      type_of% @CeilSubOneCeilIntCastTheory.powEqSubfield)
    (torus : type_of% @CeilSubOneCeilIntCastTheory.mvPolynomialIdentity_81)
    (H9 : type_of% @L2Filtration.stepBoundInProof.{0} ∧ type_of% @CeilSubOneCeilIntCastTheory.mvPolynomialIdentity_53 ∧
      type_of% @CeilSubOneCeilIntCastTheory.natAbsEqSub ∧ type_of% @ArithmeticProofFramework.ResidueGeometry.stepIdentity_6 ∧
      type_of% @SubmoduleSystem.Sub.monotoneLLe.{0} ∧ type_of% @MatrixZModCondition.torEqPow) :
    type_of% @ArithmeticProofFramework.PrimePowerModules.subfieldTor :=
  node9_of ⟨node7_of ⟨funCalc_of Hc, H7.1, H7.2.1, H7.2.2.1, H7.2.2.2.1, H7.2.2.2.2.1, H7.2.2.2.2.2.1, H7.2.2.2.2.2.2.1,
    H7.2.2.2.2.2.2.2⟩, torus, flShift_of Hb, H7.1, H9.1, H7.2.2.2.2.2.2.2, H9.2.1, H9.2.2.1, H9.2.2.2.1, H9.2.2.2.2.1,
    H9.2.2.2.2.2⟩

end OwnAbc.S07R2Witt

namespace OwnAbc.S07R2Witt.Check
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory

theorem flShift_imported : type_of% @stepBoundInProof_16 :=
  flShift_of ⟨@stepBoundInProof_9, @natAbsIdentity_7, @sumEqIdealInclusion, @subfieldIff_5, @subfieldEqA, @subfieldEqB, @onePointEqC⟩
theorem funCalc_imported : type_of% @SubringGenEvalCanData.stepBoundInProof_2 :=
  funCalc_of ⟨@SubringGenEvalCanData.relLeLab, @SubringGenEvalCanData.labLeMul, @SubringGenEvalCanData.notInPrimeBound_2,
    @RealValuedLattice.relBound, @RealValuedLattice.aLeB⟩
theorem node9_imported : type_of% @ArithmeticProofFramework.PrimePowerModules.subfieldTor :=
  node9_deep ⟨@stepBoundInProof_9, @natAbsIdentity_7, @sumEqIdealInclusion, @subfieldIff_5, @subfieldEqA, @subfieldEqB, @onePointEqC⟩
    ⟨@SubringGenEvalCanData.relLeLab, @SubringGenEvalCanData.labLeMul, @SubringGenEvalCanData.notInPrimeBound_2,
      @RealValuedLattice.relBound, @RealValuedLattice.aLeB⟩
    ⟨@MatrixZModCondition.existsStepStab, @FiniteMassSubmoduleSystem.isComplStep, @FiniteMassSubmoduleSystem.aEqB_4,
      @FiniteMassSubmoduleSystem.addIdentity_64, @SubalgebraEndIdemSupportIdentityData_2.isComplLinearMap, @distBound_141,
      @subfieldOnePointEq, @powEqSubfield⟩
    @mvPolynomialIdentity_81
    ⟨@L2Filtration.stepBoundInProof, @mvPolynomialIdentity_53, @natAbsEqSub, @stepIdentity_6, @SubmoduleSystem.Sub.monotoneLLe,
      @MatrixZModCondition.torEqPow⟩
end OwnAbc.S07R2Witt.Check


/-! ## Nodes 4, 6, 8, 10 (ours): from node 9 to the freshman's dream

Plain math (memo §11). Notation of `ValNegFgSpanSingletonTheory`: `L_s = ζ(lattice of col₀ + s·col₁)` for the line
lattices (`polynomialInProof_2 X a b s`), `n = X.nlImpl a` the opposite pair of coordinate `a`, `ceil(s)` the Frobenius
limit of `(n.up, L_1, n.down)` at `s` (`wfDvdMonoidComap`), `rel(s)` the Frobenius limit of the three coordinate data
(`relIndexIdentity`).
* Node 4 (`polynomialIdentity_27`, fixed point `ceil(1) = L_1`): `rel(s) = ceil(s) ⊞ m.up` with `m` the opposite pair
  of the plane `(a, b)` (`matrixIdentity_215`), and node 3 (`polynomialIdentity_67`, the geometry axiom `zMod_43` at
  `s = 1`) says `rel(1) = L_1 ⊞ m.up`. Both `ceil(1)` and `L_1` are in the apartment of `m`, so the summand `m.up`
  cancels (`IsOpposite.equivEqZero`).
* Node 6 (`subIdentity_77`): the shear `a = subgroupZMod_26` fixes `m` (`subfieldEqPowBound`, `subgroupZMod_39`), and
  `a·rel(s) = rel(1−s)` (node 5, `subIdentity_162`, the axiom `base`); cancel `m.up` again: `a·ceil(s) = ceil(1−s)`.
* Node 8 (`polynomialInProof_29`): node 7 for `L_1` (fixed by node 4, `n.up` atomless `valueEqZero_306`) gives the
  digit-indicator bounds; the span argument `outPrime_12` turns them into `TorCondition p D 1` (memo §8.3).
* Node 10 (`submoduleTor`, freshman's dream): for `σ + τ = 1`, `1 − σ^{p^D} = τ^{p^D}`. Node 9 for `σ`, acted on by
  the shear, with node 6 and the rewrite `torEqSubmodule` (the shear factors through `a'` and commutes with the
  torus), compared with node 9 for `τ`: `3 + 3 = 6`. -/

namespace OwnAbc.S07R2Witt
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

namespace TorCmp
variable {L : Type} [CompleteRankLattice L] {x y z : L2Filtration L} {c c' : ℝ}
theorem symm (h : CondSuccCondition x y c) : CondSuccCondition y x c := ⟨h.2, h.1⟩
theorem trans (h : CondSuccCondition x y c) (h' : CondSuccCondition y z c') : CondSuccCondition x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 _).trans_eq (by rw [sub_sub])),
    fun a => (h'.2 a).trans ((h.2 _).trans_eq (by rw [sub_sub, add_comm]))⟩
theorem smul (e : subgroupInProof_17 L) (h : CondSuccCondition x y c) : CondSuccCondition (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
end TorCmp

open ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory in
/-- **Node 4, ours.** -/
theorem node4_of (cancel : type_of% @L2Filtration.IsOpposite.equivEqZero.{0}) (keep415 : type_of% @matrixInProof_415)
    (keep2 : type_of% @matrixPolynomial_2) (split : type_of% @matrixIdentity_215) (node3 : type_of% @polynomialIdentity_67) :
    type_of% @polynomialIdentity_27 := by
  intro p m _ Ω κ X a b h
  exact cancel (matrixInProof_152 X a b).topInProof (keep415 X h _) (keep2 X h 1) ((split X h _).symm.trans (node3 X h))

open ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory in
/-- **Node 6, ours.** -/
theorem node6_of (cancel : type_of% @L2Filtration.IsOpposite.equivEqZero.{0}) (keep415 : type_of% @matrixInProof_415)
    (split : type_of% @matrixIdentity_215) (node5 : type_of% @subIdentity_162)
    (fixPair : type_of% @SubfieldActSubgroupZModModulesData.subfieldEqPowBound) (shearFix : type_of% @subgroupZMod_39)
    (actKeep : type_of% @subgroupInProof_17.comapBound.{0}) (actBox : type_of% @subgroupInProof_17.boxIdentity.{0}) :
    type_of% @subIdentity_77 := by
  intro p m _ Ω κ X a b h s
  have fix := fixPair X (shearFix (p := p) (m := m) h)
  have up : X.a (subgroupZMod_26 p m a b) • (matrixInProof_152 X a b).up = (matrixInProof_152 X a b).up := congrArg MatrixZModCondition.up fix
  have down : X.a (subgroupZMod_26 p m a b) • (matrixInProof_152 X a b).totalDegreeIffEval = (matrixInProof_152 X a b).totalDegreeIffEval :=
    congrArg MatrixZModCondition.totalDegreeIffEval fix
  have keep := actKeep (X.a (subgroupZMod_26 p m a b)) (keep415 X h s)
  rw [up, down] at keep
  refine cancel (matrixInProof_152 X a b).topInProof keep (keep415 X h _) ?_
  rw [← split X h, ← node5 X h, split X h, actBox, up]

open ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory in
/-- **Node 8, ours** (the span argument `outPrime_12` applied to node 7). -/
theorem node8_of (span : type_of% @outPrime_12) (node7 : type_of% @ArithmeticProofFramework.PrimePowerModules.stepBoundInProof_2)
    (atomless : type_of% @valueEqZero_306) (node4 : type_of% @polynomialIdentity_27) : type_of% @polynomialInProof_29 := by
  intro p m _ Ω κ X a b h D
  exact span p (node7 (atomless X a) (node4 X h)) D

open ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory in
/-- **Node 10, ours** (the freshman's dream `(σ+τ)^{p^D} = σ^{p^D} + τ^{p^D}`). -/
theorem node10_of (node9 : type_of% @ArithmeticProofFramework.PrimePowerModules.subfieldTor) (atomless : type_of% @valueEqZero_306)
    (node4 : type_of% @polynomialIdentity_27) (node6 : type_of% @subIdentity_77) (torShear : type_of% @torEqSubmodule) :
    type_of% @submoduleTor := by
  intro p m _ Ω κ X a b h D σ τ e
  have pow : 1 - (σ : PrimeFieldClosure p) ^ p ^ D = (τ : PrimeFieldClosure p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have left := TorCmp.smul (X.a (subgroupZMod_26 p m a b)) (node9 (atomless X a) (node4 X h) D σ)
  rw [node6 X h, torShear X h, pow] at left
  have both := TorCmp.trans (TorCmp.symm left) (node9 (atomless X a) (node4 X h) D τ)
  rwa [← add_div, show (3 : ℝ) + 3 = 6 by norm_num] at both

end OwnAbc.S07R2Witt

namespace OwnAbc.S07R2Witt.Check
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory
theorem node4_imported : type_of% @polynomialIdentity_27 :=
  node4_of @L2Filtration.IsOpposite.equivEqZero @matrixInProof_415 @matrixPolynomial_2 @matrixIdentity_215 @polynomialIdentity_67
theorem node6_imported : type_of% @subIdentity_77 :=
  node6_of @L2Filtration.IsOpposite.equivEqZero @matrixInProof_415 @matrixIdentity_215 @subIdentity_162
    @SubfieldActSubgroupZModModulesData.subfieldEqPowBound @subgroupZMod_39 @subgroupInProof_17.comapBound @subgroupInProof_17.boxIdentity
theorem node8_imported : type_of% @polynomialInProof_29 :=
  node8_of @outPrime_12 @ArithmeticProofFramework.PrimePowerModules.stepBoundInProof_2 @valueEqZero_306 @polynomialIdentity_27
/-- Node 10 with nodes 4, 6, 9 ours (node 9 through `node9_imported`, i.e. with (b), (c), node 7 ours). -/
theorem node10_imported : type_of% @submoduleTor :=
  node10_of node9_imported @valueEqZero_306 node4_imported node6_imported @torEqSubmodule
end OwnAbc.S07R2Witt.Check

#audit_proof OwnAbc.S07R2Witt.flShift_of OwnAbc.S07R2Witt.funCalc_of OwnAbc.S07R2Witt.node7_of OwnAbc.S07R2Witt.node9_of OwnAbc.S07R2Witt.node9_deep OwnAbc.S07R2Witt.node4_of OwnAbc.S07R2Witt.node6_of OwnAbc.S07R2Witt.node8_of OwnAbc.S07R2Witt.node10_of
#audit_proof ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory.stepBoundInProof_16 ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory.SubringGenEvalCanData.stepBoundInProof_2 ArithmeticProofFramework.PrimePowerModules.stepBoundInProof_2 ArithmeticProofFramework.PrimePowerModules.subfieldTor
#audit_proof OwnAbc.S07R2Witt.Check.flShift_imported OwnAbc.S07R2Witt.Check.funCalc_imported OwnAbc.S07R2Witt.Check.node9_imported OwnAbc.S07R2Witt.Check.node10_imported
#audit_proof ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory.submoduleTor ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory.polynomialIdentity_27 ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory.subIdentity_77
#print axioms OwnAbc.S07R2Witt.Check.node10_imported
#print axioms OwnAbc.S07R2Witt.node9_deep
