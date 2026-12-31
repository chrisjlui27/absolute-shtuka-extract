import P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import OwnAbc.Audit

/-!
# Step 7 round 19: the partner-side constructions under `algebraMapEqIsUnit`

Plain math: `research/step7-core/round19/partner-side-memo.md`.

Partner existence `algebraMapEqIsUnit` (round 18: `algebraMapEqIsUnit_of`, steps P1–P7) cites, besides the tail
signature, four constructions written here as ours:
* (P1) the shift extension `logBound_8` (`logBound_8_of`, hypotheses `ShiftFacts`);
* (P2) the normalization `existsNullCondition_5` (`existsNullCondition_5_of`, `NormFacts`), with the rank-minimal
  extension `existsChainIsChain_of`, `existsPreorderLift_of` (`MinFacts`) and `subIdentity_55_of` (`HomFacts`);
* (P5) the shifted flag `ZModTailDistSigData.appBound` (`appBound_of`, `FlagFacts` ⊇ round 18's `LowFacts`);
* (P6) the completion `SubDegLowFlagData.existsNullCondition_3` (`existsNullCondition_3_of`, `ComplFacts`), with the
  tower datum `existsWittVectorTruncate_of` (`TowerFacts`) and the tower's model `smulEqLowGt_of` (`TowerModelFacts`).
Fields of the hypothesis structures are typed `type_of% @releaseLemma` (the statement, elaborated, with no reference to
the release theorem), or written out where the release lemma is private or a definition's specification.
Round 18's layers (`S07R18Sig/Sig.lean`, sections (A)–(F) and their release instances) are copied verbatim below, so
that `algebraMapEqIsUnit` can be assembled with every layer of rounds 18 and 19 ours. The opposite construction
`existsSub`/`existsZModFix` and the ultraproduct `existsSubGtCls` stay hypotheses (another thread's work).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Measurement tools (round 19; closure walk of `S07R18Sig`, children cached across a command) -/
section R19Tools
open Lean Meta Elab Command

namespace OwnAbc.S07R19Part.Tools

/-- Release or local constant (Mathlib/core are pruned: they never mention release constants). -/
def walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

/-- Counting convention of rounds 3–18: repository theorems, projections / internal / equation lemmas excluded. -/
def isRepoThm (env : Environment) (n : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? n | return false
  unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do return false
  match env.find? n with
  | some (.thmInfo _) =>
    return !(n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
      env.isProjectionFn n)
  | _ => return false

def childrenOf (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  return out

/-- Closure (constructors added when `ctors`), children cached. -/
def closure (env : Environment) (cache : NameMap (Array Name)) (roots : Array Name) (ctors : Bool := false) :
    NameSet × NameMap (Array Name) := Id.run do
  let mut cache := cache
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless walkable env n do continue
    let cs := match cache.find? n with
      | some v => v
      | none => childrenOf env n
    cache := cache.insert n cs
    for d in cs do
      unless seen.contains d do stack := stack.push d
    if ctors then
      if let some (.inductInfo iv) := env.find? n then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return (seen, cache)

def thmsOf (env : Environment) (s : NameSet) : NameSet := Id.run do
  let mut out : NameSet := {}
  for n in s do
    if isRepoThm env n then out := out.insert n
  return out

/-- Resolve a name, also a private name given by its suffix. -/
def resolve (id : Syntax) : CommandElabM Name := do
  let env ← getEnv
  try liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  catch _ =>
    let s := id.getId.toString
    let mut found : Option Name := none
    for (n, _) in env.constants.toList do
      if found.isNone && n.toString.endsWith ("." ++ s) && (n.toString.splitOn "_private").length > 1 then
        found := some n
    match found with
    | some n => pure n
    | none => throwError "unknown {s}"

def inOther (sets : Array NameSet) (i : Nat) (n : Name) : Bool := Id.run do
  for j in [0:sets.size] do
    if j != i && sets[j]!.contains n then return true
  return false

def sortNames (s : Array Name) : List Name := (s.qsort (·.toString < ·.toString)).toList

end OwnAbc.S07R19Part.Tools

open OwnAbc.S07R19Part.Tools in
/-- `#r19_rows c …`: closure, statement vocabulary, beyond vocabulary (children cached). -/
elab "#r19_rows " ids:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for id in ids do
    let c ← resolve id
    let (cl, c1) := closure env cache #[c]
    cache := c1
    let sa := thmsOf env cl
    let some ci := env.find? c | continue
    let (vl, c2) := closure env cache ci.type.getUsedConstants true
    cache := c2
    let sb := thmsOf env vl
    let mut ex : Array Name := #[]
    for n in sa do
      unless sb.contains n do ex := ex.push n
    lines := lines.push s!"{c}: closure {sa.size}; vocabulary {sb.size}; beyond vocabulary {ex.size}{if ex.size ≤ 12 then s!" {sortNames ex}" else ""}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open OwnAbc.S07R19Part.Tools in
/-- `#r19_block core₁ … | t₁ …`: with C = ∪ closure(coreᵢ): each target's closure and its part outside C; the
union and pairwise intersections outside C; the part shared by ≥ 2 targets; each target's own part (outside C and the
other targets). -/
elab "#r19_block " cs:ident* " | " ts:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut C : NameSet := {}
  let mut cn : Array Name := #[]
  for c in cs do
    let c' ← resolve c
    cn := cn.push c'
    let (cl, c1) := closure env cache #[c']
    cache := c1
    for n in thmsOf env cl do C := C.insert n
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  let mut lines : Array String := #[s!"core ∪{cn.toList}: {C.size}"]
  for t in ts do
    let t' ← resolve t
    let (cl, c1) := closure env cache #[t']
    cache := c1
    let s := thmsOf env cl
    let mut o : NameSet := {}
    for n in s do
      unless C.contains n do o := o.insert n
    names := names.push t'
    sets := sets.push o
    lines := lines.push s!"  {t'}: closure {s.size}; outside core {o.size}"
  let mut uni : NameSet := {}
  for s in sets do
    for n in s do uni := uni.insert n
  let mut shared : NameSet := {}
  let mut all : NameSet := {}
  for n in uni do
    let k := (sets.filter (·.contains n)).size
    if k ≥ 2 then shared := shared.insert n
    if k == sets.size then all := all.insert n
  lines := lines.push s!"  union outside core {uni.size}; shared by ≥ 2: {shared.size}; in all: {all.size}"
  for i in [0:names.size] do
    for j in [i+1:names.size] do
      let mut k : Nat := 0
      for n in sets[i]! do
        if sets[j]!.contains n then k := k + 1
      lines := lines.push s!"  ∩ {names[i]!} / {names[j]!}: {k}"
  for i in [0:names.size] do
    let mut own : Nat := 0
    for n in sets[i]! do
      unless (inOther sets i n) do own := own + 1
    lines := lines.push s!"  own {names[i]!}: {own}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open OwnAbc.S07R19Part.Tools in
/-- `#r19_roots core₁ … | t₁ … | k`: the theorems outside the core shared by ≥ 2 of the targets, ranked by how much of
that shared block their own closure covers (top `k`); for the top ones, which targets reach them. -/
elab "#r19_roots " cs:ident* " | " ts:ident* " | " k:num : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut C : NameSet := {}
  for c in cs do
    let (cl, c1) := closure env cache #[← resolve c]
    cache := c1
    for n in thmsOf env cl do C := C.insert n
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for t in ts do
    let t' ← resolve t
    let (cl, c1) := closure env cache #[t']
    cache := c1
    let mut o : NameSet := {}
    for n in thmsOf env cl do
      unless C.contains n do o := o.insert n
    names := names.push t'
    sets := sets.push o
  let mut shared : NameSet := {}
  let mut uni : NameSet := {}
  for s in sets do
    for n in s do uni := uni.insert n
  for n in uni do
    if (sets.filter (·.contains n)).size ≥ 2 then shared := shared.insert n
  let mut rows : Array (Nat × Nat × Name) := #[]
  for n in shared do
    let (cl, c1) := closure env cache #[n]
    cache := c1
    let mut a : Nat := 0
    let mut b : Nat := 0
    for m in thmsOf env cl do
      if shared.contains m then a := a + 1
      unless C.contains m do b := b + 1
    rows := rows.push (a, b, n)
  let sorted := rows.qsort (fun x y => x.1 > y.1 || (x.1 == y.1 && x.2.1 < y.2.1))
  let mut lines : Array String := #[s!"shared block outside core: {shared.size}"]
  for r in sorted.toList.take k.getNat do
    let who : Nat := (sets.filter (·.contains r.2.2)).size
    lines := lines.push s!"  {r.2.2}: covers {r.1} of shared; outside core {r.2.1}; reached by {who}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open OwnAbc.S07R19Part.Tools in
/-- `#r19_deps c | core₁ …`: the repository theorems cited directly by `c` (private helpers of `c` expanded one level),
each with its closure, its part outside the core C, and its own part (outside C and the other citations); then
`c` outside C ∪ (all citations). -/
elab "#r19_deps " c:ident " | " cs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut C : NameSet := {}
  for x in cs do
    let (cl, c1) := closure env cache #[← resolve x]
    cache := c1
    for n in thmsOf env cl do C := C.insert n
  let cn ← resolve c
  let (clc, c0) := closure env cache #[cn]
  cache := c0
  let sc := thmsOf env clc
  let some ci := env.find? cn | throwError "?"
  let some v := ci.value? (allowOpaque := true) | throwError "no value"
  let mut deps : Array Name := #[]
  let mut todo : Array Name := v.getUsedConstants
  let mut seenP : NameSet := {}
  while !todo.isEmpty do
    let d := todo.back!
    todo := todo.pop
    if seenP.contains d || d == cn then continue
    seenP := seenP.insert d
    let some idx := env.getModuleIdxFor? d | continue
    unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do continue
    if (d.toString.splitOn "_private").length > 1 || d.isInternal then
      for e in childrenOf env d do todo := todo.push e
      continue
    if let some (.thmInfo _) := env.find? d then
      unless env.isProjectionFn d do deps := deps.push d
  let mut sets : Array NameSet := #[]
  let mut full : Array Nat := #[]
  for d in deps do
    let (cl, c1) := closure env cache #[d]
    cache := c1
    let s := thmsOf env cl
    full := full.push s.size
    let mut o : NameSet := {}
    for n in s do
      unless C.contains n do o := o.insert n
    sets := sets.push o
  let mut uni : NameSet := {}
  for s in sets do
    for n in s do uni := uni.insert n
  let mut k : Nat := 0
  for n in sc do
    unless C.contains n || uni.contains n do k := k + 1
  let mut sc' : Nat := 0
  for n in sc do
    unless C.contains n do sc' := sc' + 1
  let mut rows : Array (Nat × String) := #[]
  for i in [0:deps.size] do
    let mut own : Nat := 0
    for n in sets[i]! do
      unless (inOther sets i n) do own := own + 1
    rows := rows.push (sets[i]!.size, s!"  {deps[i]!}: {full[i]!}; outside core {sets[i]!.size}; own {own}")
  let sorted := rows.qsort (fun a b => a.1 > b.1)
  logInfo m!"{cn}: {sc.size}; outside core {sc'}; outside core ∪ citations {k}\n{String.intercalate "\n" (sorted.toList.map (·.2))}"

open OwnAbc.S07R19Part.Tools in
/-- `#r19_list c | core₁ …`: the theorems of `c` outside the core, listed. -/
elab "#r19_list " c:ident " | " cs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut C : NameSet := {}
  for x in cs do
    let (cl, c1) := closure env cache #[← resolve x]
    cache := c1
    for n in thmsOf env cl do C := C.insert n
  let (cl, _) := closure env cache #[← resolve c]
  let mut out : Array Name := #[]
  for n in thmsOf env cl do
    unless C.contains n do out := out.push n
  logInfo m!"outside {out.size}: {sortNames out}"

/-- `#r19_direct2 c …`: release theorems cited directly by the local closure of `c` (equation lemmas, projections,
instances and internal names skipped). Ours = the empty list. -/
elab "#r19_direct2 " ids:ident* : command => do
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
            let isEqn := last == "eq_def" || (last.startsWith "eq_" && (last.drop 3).all Char.isDigit)
            unless env.isProjectionFn n || n.isInternal || isEqn || Lean.Meta.isInstanceCore env n do
              thms := thms.push n
        continue
      | none =>
        if let some ci := env.find? n then
          for d in ci.type.getUsedConstants do
            unless seen.contains d do stack := stack.push d
          if let some v := ci.value? (allowOpaque := true) then
            for d in v.getUsedConstants do
              unless seen.contains d do stack := stack.push d
    logInfo m!"{c}: release theorems cited directly (strict) {thms.size}: {OwnAbc.S07R19Part.Tools.sortNames thms}"

end R19Tools

/-! # Round 18's layers (copied verbatim from `S07R18Sig/Sig.lean`, sections (A)–(F) and release instances) -/
/-! # (A) near-orthogonality -/
namespace OwnAbc.S07R18Sig
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open PointHyperplaneModel

/-- The cone and orbit facts below the near-orthogonality `matrixLeMul_5` (each field is the statement of the release
lemma named in its docstring). -/
structure IndepFacts : Prop where
  /-- `SublatticeMemMemIsComplData.lamEqFinrankIdentity`: a fixed vector is `-n` for an opposite pair splitting all images. -/
  unpack : type_of% @SublatticeMemMemIsComplData.lamEqFinrankIdentity
  /-- `PointHyperplaneModel.matrixNonpos_7`: line and hyperplane filtrations pair `≤ 0` with fixed vectors. -/
  ptsNonpos : type_of% @PointHyperplaneModel.matrixNonpos_7
  /-- `SublatticeMemMemIsComplData.matrixBound_211`: a half-space of a fixed vector is closed and convex. -/
  halfConvex : type_of% @SublatticeMemMemIsComplData.matrixBound_211
  /-- `SublatticeMemMemIsComplData.matrixBound_140`: pairing with a fixed vector is subadditive on box sums. -/
  boxSub : type_of% @SublatticeMemMemIsComplData.matrixBound_140
  /-- `IsometryEquivCondition.cMembership_2`: closed convex sets contain box limits of their eventual members. -/
  limMem : type_of% @IsometryEquivCondition.cMembership_2.{0}
  /-- `matrixIdentity_4`: pairing is homogeneous. -/
  pairSmul : type_of% @matrixIdentity_4.{0}
  /-- `Action.matrixIdentity_807`: pairing with a fixed vector is invariant. -/
  fixedPair : type_of% @Action.matrixIdentity_807
  /-- `equivSwapApplyLeftEq_3`. -/
  swap : type_of% @equivSwapApplyLeftEq_3
  /-- `valueNeZero_3`. -/
  ne3 : type_of% @valueNeZero_3
  /-- `valueNeZero_5`. -/
  ne5 : type_of% @valueNeZero_5
  /-- `ZModTailDistSigData.elimNeZero`: the family `H (e n)` is an isometric orbit. -/
  orbitH : type_of% @ZModTailDistSigData.elimNeZero
  /-- `ZModTailDistSigData.isAlgClosedUnusedSectionVarsEq`: `b'` is fixed. -/
  fixB : type_of% @ZModTailDistSigData.isAlgClosedUnusedSectionVarsEq
  /-- `ZModTailDistSigData.rangeEqEq`: the dual signature's `b'` is fixed. -/
  fixDual : type_of% @ZModTailDistSigData.rangeEqEq
  /-- `matrixBound_99`: pairing with the transposed vector is below pairing with the orbit's box limit. -/
  swapLim : type_of% @matrixBound_99
  /-- `filterUpwardsGt`: the orbit's box limit is fixed. -/
  limFixed : type_of% @filterUpwardsGt
  /-- `IsometryEquivCondition.leOfSqLeSqSqNonnegLe`: a box limit is no longer than the first term. -/
  limRad : type_of% @IsometryEquivCondition.leOfSqLeSqSqNonnegLe.{0}
  /-- `subgroupZModGt`: the transposition orbit of a fixed vector is isometric. -/
  orbit : type_of% @subgroupZModGt
  /-- `coneIdentity_4`: rank-preserving maps keep the radius. -/
  radMap : type_of% @coneIdentity_4

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {ε : ℝ}

/-- **Ours** [`ZModTailDistSigData.matrixLeMul_6`]. An `ε`-dominating signature pairs at most `ε·|u|` with every fixed `u`. -/
theorem matrixLeMul_6_of (F : IndepFacts) (Φ : ZModTailDistSigData X ε) (hc : SublatticeMemMemIsComplData a)
    (hΦ : Φ.DerivationIntermediateFieldCondition ε) {u : M.F} (hu : ∀ g, a.smul g u = u) :
    conePairing Φ.fromBlocksIdentity u ≤ ε * radius u := by
  obtain ⟨hF, hH⟩ := F.ptsNonpos X hu
  have h₀ : conePairing Φ.H₀ u ≤ ε * radius u := by
    obtain ⟨N, φ, h, n, n', topInProof, norm, comapBound, e⟩ := F.unpack hc hu
    have pos := hΦ N φ h n n' topInProof comapBound
    simp only [e, norm] at pos
    have : 0 ≤ ∑ s, -conePairing (X.F (pointVector s)) u :=
      Finset.sum_nonneg fun s _ => neg_nonneg.2 (hF _ (F.ne5 s))
    linarith
  have hb : conePairing Φ.b u ≤ ε * radius u := by
    change trdegEqCardinal (fun n => Φ.H (e p n)) ∈ {x | conePairing x u ≤ ε * radius u}
    refine F.limMem (F.orbitH Φ) (F.halfConvex hc hu (mul_nonneg ((abs_nonneg _).trans Φ.norm) (dist_nonneg : 0 ≤ radius u)))
      (.of_forall fun n => ?_)
    have he : a.smul (valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 n)) Φ.H₀ = Φ.H (e p n) := by
      rw [Φ.hToLinearMapIdentity _ _ (F.ne3 0), F.swap]
    show conePairing (Φ.H (e p n)) u ≤ ε * radius u
    rwa [← he, F.fixedPair hu]
  have := F.boxSub hc hu Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [F.pairSmul] at this
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hH
  exact this.trans (by linarith)

/-- **Ours** [`ZModTailDistSigData.matrixLeMul_5`]. Near-orthogonality: an `ε`-dominating signature `Φ` of `X` and any
signature `Ψ` of the dual model satisfy `⟨Φ.b', w·Ψ.b'⟩ ≤ ε |Ψ.b'|` (`w` the transposition of the first two coordinates). -/
theorem matrixLeMul_5_of (F : IndepFacts) (hc : SublatticeMemMemIsComplData a) (Φ : ZModTailDistSigData X ε)
    (hΦ : Φ.DerivationIntermediateFieldCondition ε) {ε' : ℝ} (Ψ : ZModTailDistSigData X.evalIdentity_3 ε') :
    conePairing Φ.fromBlocksIdentity (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity) ≤ ε * radius Ψ.fromBlocksIdentity := by
  have hw := F.fixDual Ψ
  refine (F.swapLim hw (F.fixB Φ)).trans ((matrixLeMul_6_of F Φ hc hΦ (F.limFixed hw)).trans ?_)
  refine mul_le_mul_of_nonneg_left ((F.limRad (F.orbit hw)).trans_eq ?_) ((abs_nonneg _).trans Φ.norm)
  exact F.radMap _ _ _
end OwnAbc.S07R18Sig

/-! # (C) the ultrapower -/
namespace OwnAbc.S07R18Sig
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

/-- **Ours** (no release theorem): an `L2Filtration` is determined by its steps. -/
theorem filt_ext {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} (h : x.step = y.step) : x = y := by
  cases x; cases y; cases h; rfl

/-- The ultraproduct facts below the ultrapower `existsDiagAct`. -/
structure DiagFacts : Prop where
  /-- `existsSubGtCls`: the ultraproduct of mass-1 systems exists. -/
  prod : type_of% @existsSubGtCls
  /-- `LieFinrankCondition.subEqApp`: actions that are eventually defined pass to the ultraproduct. -/
  act : type_of% @LieFinrankCondition.subEqApp
  /-- `LieFinrankCondition.toRingHomEqAlgebraMap`: eventually defined rank-preserving maps pass to the ultraproduct. -/
  hom : type_of% @LieFinrankCondition.toRingHomEqAlgebraMap
  /-- `LieFinrankCondition.eNNRealLeMetric`: the ultraproduct has mass 1. -/
  mass : type_of% @LieFinrankCondition.eNNRealLeMetric
  /-- `LieFinrankCondition.limIdentity_11`: lax maps pass to the ultraproduct, compatibly with ultralimits. -/
  lax : type_of% @LieFinrankCondition.limIdentity_11
  /-- `valuationPrimes.const`: constant sequences are tight. -/
  const : type_of% @valuationPrimes.const

variable {K : Type} [Field K] {G : Type} [Group G] {I : Type}

/-- **Ours** [private `limIdentity_12`]. The diagonal embedding sends `x` to the ultralimit of the constant sequence. -/
theorem diagLim_of (F : DiagFacts) {𝒰 : Ultrafilter I} {O : FamIsClosedIInterData K G} {Ω : FiniteMassSubmoduleSystem.{0} K}
    {b : Action G Ω} (U : LieFinrankCondition 𝒰 (fun _ => O.M) Ω) (i : SubAppZModLeComapData O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x : O.M.F) : i.linearMapIff x = U.lim fun _ => x := by
  refine filt_ext (funext fun t => ?_)
  rw [U.stepEqIio _ (F.const x), (i.linearMapIff x).left]
  exact biInf_congr fun r _ => hi Unit _

/-- **Ours** [private `appEqCls`]. The ultrapower of one system with action, and its diagonal embedding. -/
theorem diagOne_of (F : DiagFacts) (𝒰 : Ultrafilter I) (O : FamIsClosedIInterData K G) :
    ∃ (P : FamIsClosedIInterData K G) (U : LieFinrankCondition 𝒰 (fun _ => O.M) P.M) (i : SubAppZModLeComapData O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  have one : ∀ _ : I, O.M.mass = 1 := fun _ => O.one
  obtain ⟨Ω, ⟨U⟩⟩ := F.prod 𝒰 (fun _ => O.M) one
  obtain ⟨a, ha⟩ := F.act U one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun _ => O.a.comp (Subgroup.subtype ⊤)
  have act : ∀ g ι [Fintype ι] A, (a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) :=
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm
  obtain ⟨Φ, hΦ⟩ := F.hom U one Set.univ univ_mem (fun _ _ => SubmoduleSystem.Hom.idImpl _) fun _ _ _ _ _ => rfl
  have diag : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A => (hΦ ι A).2 _ fun _ _ => rfl
  exact ⟨⟨Ω, a, F.mass U one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by rw [diag, diag, act]⟩, diag, act⟩

/-- **Ours** [`existsDiagAct`]. The ultrapower of a pair of systems with a map between them, with the diagonal
embeddings and the ultraproduct structure (`UltrafilterExtSrcClsData`). -/
theorem existsDiagAct_of (F : DiagFacts) (𝒰 : Ultrafilter I) (S : MetricSpaceCountablePolynomialDep K G) :
    ∃ T, Nonempty (UltrafilterExtSrcClsData 𝒰 S T) := by
  obtain ⟨P, U, i, diag, act⟩ := diagOne_of F 𝒰 S.src
  obtain ⟨P', U', i', diag', act'⟩ := diagOne_of F 𝒰 S.tgt
  obtain ⟨D, grImpl, linearMapIff⟩ := F.lax U (fun _ => S.src.one) U' fun _ => S.d.toLaxHom
  have zMod_5 : ∀ g ι [Fintype ι] A, D.app ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.app ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [act, act', grImpl, S.d.zMod_5]
  refine ⟨⟨P, P', ⟨D, zMod_5⟩⟩, ⟨⟨⟨i, i', fun x => ?_⟩, U, U', diag, diag', act, act', grImpl⟩⟩⟩
  rw [diagLim_of F U i diag, diagLim_of F U' i' diag']
  exact linearMapIff _ (F.const x)

end OwnAbc.S07R18Sig

/-! # (B) ultralimits of signatures -/
namespace OwnAbc.S07R18Sig
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open PointHyperplaneModel

/-- The ultralimit facts below `ZModTailDistSigData.existsLimSig`. -/
structure LimFacts : Prop where
  /-- `UltrafilterExtSrcClsData.limIdentity_6`: the diagonal embedding is the ultralimit of constant sequences. -/
  diag : type_of% @UltrafilterExtSrcClsData.limIdentity_6
  /-- `LieFinrankCondition.tendstoGtLim`: pairings pass to ultralimits of tight sequences. -/
  pair : type_of% @LieFinrankCondition.tendstoGtLim
  /-- `LieFinrankCondition.tendstoGtLam`: radii pass to ultralimits. -/
  rad : type_of% @LieFinrankCondition.tendstoGtLam
  /-- `LieFinrankCondition.tendstoGtDist`: distances pass to ultralimits. -/
  dist : type_of% @LieFinrankCondition.tendstoGtDist
  /-- `LieFinrankCondition.tendstoGtLim_2`: first moments pass to ultralimits. -/
  mom : type_of% @LieFinrankCondition.tendstoGtLim_2
  /-- `LieFinrankCondition.limIdentity`: ultralimits commute with box sums. -/
  box : type_of% @LieFinrankCondition.limIdentity
  /-- `LieFinrankCondition.limIdentity_7`: ultralimits commute with truncation. -/
  trunc : type_of% @LieFinrankCondition.limIdentity_7
  /-- `LieFinrankCondition.valuationPrimesEqLim`: ultralimits commute with box limits of isometric orbits. -/
  boxLim : type_of% @LieFinrankCondition.valuationPrimesEqLim
  /-- `tendstoGtMatrix_25`: the Frobenius-limit star passes to ultralimits. -/
  star : type_of% @tendstoGtMatrix_25
  /-- `UltrafilterExtSrcClsData.srcEqLim`: the action passes to ultralimits. -/
  act : type_of% @UltrafilterExtSrcClsData.srcEqLim
  /-- `valuationPrimes.const`. -/
  const : type_of% @valuationPrimes.const
  /-- `valuationPrimes.box`. -/
  tightBox : type_of% @valuationPrimes.box
  /-- `valuationPrimes.valuationToNNRealCoe`: tightness depends only on the rank measures. -/
  tightCongr : type_of% @valuationPrimes.valuationToNNRealCoe
  /-- `valuationPrimes.inlConditionLeDist`: truncations are tight. -/
  tightTrunc : type_of% @valuationPrimes.inlConditionLeDist
  /-- `FiniteMassSubmoduleSystem.coneIdentity_3`. -/
  rankMeas : type_of% @FiniteMassSubmoduleSystem.coneIdentity_3.{0}
  /-- `PerfectRingInfiniteTheory.zModIdentity_3`: `GL` is transitive on nonzero vectors. -/
  trans : type_of% @PerfectRingInfiniteTheory.zModIdentity_3
  /-- `ZModTailDistSigData.elimNeZero`. -/
  orbitH : type_of% @ZModTailDistSigData.elimNeZero
  /-- `valueNeZero_3`. -/
  ne3 : type_of% @valueNeZero_3
  /-- `valueNeZero_5`. -/
  ne5 : type_of% @valueNeZero_5
  /-- transport of a model along an embedding (`aevalIdentityInfiniteEq`, star). -/
  tStar : type_of% @IsometryPerfectRingTheory.aevalIdentityInfiniteEq
  /-- `IsometryPerfectRingTheory.distIdentity_56`. -/
  tTrunc : type_of% @IsometryPerfectRingTheory.distIdentity_56
  /-- `IsometryPerfectRingTheory.coneIdentityDistEqEq_2`. -/
  tRad : type_of% @IsometryPerfectRingTheory.coneIdentityDistEqEq_2
  /-- `IsometryPerfectRingTheory.nullConditionEq_3`. -/
  tF : type_of% @PointHyperplaneModel.nullConditionEq_3
  /-- `IsometryPerfectRingTheory.nullConditionEq_2`. -/
  tH : type_of% @PointHyperplaneModel.nullConditionEq_2
  /-- `IsometryPerfectRingTheory.mvPolynomialIdentity_2`. -/
  tSmul : type_of% @IsometryPerfectRingTheory.mvPolynomialIdentity_2
  /-- `IsometryPerfectRingTheory.aevalIdentityIdentity_25`. -/
  tAeval : type_of% @IsometryPerfectRingTheory.aevalIdentityIdentity_25
  /-- `IsometryPerfectRingTheory.perfectRingEq`. -/
  tV : type_of% @IsometryPerfectRingTheory.perfectRingEq
  /-- `IsometryPerfectRingTheory.iffDistDistIdentity`. -/
  tSplit : type_of% @IsometryPerfectRingTheory.iffDistDistIdentity
  /-- `IsometryPerfectRingTheory.coneIdentityDistEqEq`. -/
  tBox : type_of% @IsometryPerfectRingTheory.coneIdentityDistEqEq
  /-- `IsometryPerfectRingTheory.matrixIdentity_146`. -/
  tPair : type_of% @IsometryPerfectRingTheory.matrixIdentity_146

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
variable {I : Type} {𝒰 : Ultrafilter I}

section Ultra
variable (F : LimFacts) {G : Type} [Group G] {S T : MetricSpaceCountablePolynomialDep K G} (E : UltrafilterExtSrcClsData 𝒰 S T)
  {x : I → S.src.M.F} (hx : valuationPrimes 𝒰 x)
include F hx

/-- **Ours** [`UltrafilterExtSrcClsData.tendstoGtMatrix_17`]. -/
theorem limPairConst_of (y : S.src.M.F) :
    Tendsto (fun n => conePairing (x n) y) 𝒰 (𝓝 (conePairing (E.U.lim x) (E.i.linearMapIff y))) :=
  F.diag E y ▸ F.pair E.U (fun _ => S.src.one) hx (F.const y)

/-- **Ours** [`UltrafilterExtSrcClsData.valuationPrimesEqLim_3`]. -/
theorem limBoxConst_of (y : S.src.M.F) :
    valuationPrimes 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.linearMapIff y :=
  ⟨F.tightBox (fun _ => S.src.one) hx (F.const y), F.diag E y ▸ F.box E.U (fun _ => S.src.one) hx (F.const y)⟩

/-- **Ours** [`UltrafilterExtSrcClsData.tendstoGtLim_3`]. -/
theorem limBal_of (y y' : S.src.M.F) :
    Tendsto (fun n => polynomialMvPolynomial_2 y y' (x n)) 𝒰
      (𝓝 (polynomialMvPolynomial_2 (E.i.linearMapIff y) (E.i.linearMapIff y') (E.U.lim x))) :=
  ((limPairConst_of F E hx y).add (limPairConst_of F E hx y')).neg

/-- **Ours** [`UltrafilterExtSrcClsData.tendstoGtDist_3`]. -/
theorem limTail_of (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).truncate A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).truncate A))) :=
  F.trunc E.U (fun _ => S.src.one) A hx ▸ F.dist E.U (fun _ => S.src.one) hx (F.tightTrunc x A)
end Ultra

variable {S T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)} (E : UltrafilterExtSrcClsData 𝒰 S T)
  {X : PointHyperplaneModel S.src.a} {ε : I → ℝ}

/-- **Ours** [private `isAlgClosedTendstoEq`]. All values `H j`, `j ≠ 0`, have the rank measure of `H₀`. -/
theorem rankH_of (F : LimFacts) {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
    {X : PointHyperplaneModel a} {η : ℝ} (Φ : ZModTailDistSigData X η) {j} (hj : j ≠ 0) :
    (Φ.H j).rankMeasure = Φ.H₀.rankMeasure := by
  obtain ⟨g, rfl⟩ := F.trans hj
  rw [← Φ.hToLinearMapIdentity g _ (F.ne3 0)]
  exact F.rankMeas _ _ _

/-- **Ours** [private `valuationPrimesGt`]. The values of `ε_n`-signatures with `ε_n → 0` form tight sequences
(their tails are dominated by the star's tail). -/
theorem tightH_of (F : LimFacts) (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, ZModTailDistSigData X (ε n)) {j} (hj : j ≠ 0) :
    valuationPrimes 𝒰 fun n => (Φ n).H j := by
  refine F.tightCongr (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => rankH_of F (Φ n) hj
  obtain ⟨A, hA⟩ := F.const (𝒰 := 𝒰) X.onePointInfty_3 (δ / 2) (half_pos hδ)
  refine ⟨A, ?_⟩
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]

variable [IsAlgClosed K]

/-- **Ours** [private `ZModTailDistSigData.limIdentity_14`]. The ultralimit of `ε_n`-signatures (`ε_n → 0`) is an exact
signature of the transported model: every defining inequality passes to the limit. -/
theorem limSig_of (F : LimFacts) (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, ZModTailDistSigData X (ε n)) :
    ∃ Φ' : ZModTailDistSigData (X.topNullCondition E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.mass = 1 := fun _ => S.src.one
  have h₀ := tightH_of F hε Φ (F.ne3 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    hToLinearMapIdentity g j hj := by
      simp only [F.act E _ (tightH_of F hε Φ hj), fun n => (Φ n).hToLinearMapIdentity g j hj]
    smulTopEq c j hc := by simp only [fun n => (Φ n).smulTopEq c j hc]
    tail A := by
      rw [F.tStar, F.tTrunc]
      exact le_of_tendsto_of_tendsto' (limTail_of F E h₀ A) (hε.const_add _) fun n => (Φ n).tail A
    norm := by
      rw [F.tStar, F.tRad]
      exact le_of_tendsto_of_tendsto' ((F.rad E.U one h₀).sub_const _).abs hε fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (F.mom E.U one h₀).abs hε fun n => (Φ n).mean
    comapBoundZeroLeOneLe i hi :=
      le_of_tendsto_of_tendsto' (limBal_of F E h₀ _ _) hε fun n => (Φ n).comapBoundZeroLeOneLe i hi
    hMatrixBound_5 := by
      simp only [F.tF, F.tRad]
      exact le_of_tendsto_of_tendsto' (((limPairConst_of F E h₀ _).add (limPairConst_of F E h₀ _)).sub_const _).abs hε
        fun n => (Φ n).hMatrixBound_5
    finsuppEqAdd := ?_ }, fun _ => rfl⟩
  have label := fun s => limBoxConst_of F E (tightH_of F hε Φ (F.ne5 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  have lim := F.star E.U one _ fun s => (label s).1
  have e : (fun s => E.U.lim fun n => (Φ n).H (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) =
      fun s => E.U.lim (fun n => (Φ n).H (pointVector s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • E.i.linearMapIff (X.h 0) :=
    funext fun s => (label s).2.trans (by rw [F.tSmul])
  rw [e] at lim
  show (p ^ 2 + p + 1) * ((X.topNullCondition E.i).aevalIdentity_4 - p * radius ((X.topNullCondition E.i).f 0) ^ 2) ≤
    matrixInProof_54 (fun s => E.U.lim (fun n => (Φ n).H (pointVector s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) •
      (X.topNullCondition E.i).h 0) ^ 2 + 0
  rw [F.tAeval, PointHyperplaneModel.f, F.tF, F.tRad, PointHyperplaneModel.h, F.tH]
  exact ge_of_tendsto' ((lim.pow 2).add hε) fun n => (Φ n).finsuppEqAdd

/-- **Ours** [`ZModTailDistSigData.existsLimSig`]. Ultralimits of `ε_n`-signatures with `ε_n → 0`: an exact signature
whose `b'` and `sig` are the ultralimits, and which inherits every balance, domination and `elimInr` bound that holds
along the sequence. -/
theorem existsLimSig_of (F : LimFacts) (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, ZModTailDistSigData X (ε n)) :
    ∃ Φ' : ZModTailDistSigData (X.topNullCondition E.i) 0,
      (valuationPrimes 𝒰 (fun n => (Φ n).fromBlocksIdentity) ∧ Φ'.fromBlocksIdentity = E.U.lim fun n => (Φ n).fromBlocksIdentity) ∧
      (valuationPrimes 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).AtTopCondition_3 G (ε n)) → Φ'.AtTopCondition_3 (G.topNullCondition E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).ElimInrCondition_2 (ε n) Z) → Φ'.ElimInrCondition_2 0 (E.i.linearMapIff Z)) ∧
      ∀ Y, (∀ n, (Φ n).elimInr (ε n) Y) → Φ'.elimInr 0 (Y.topNullCondition E.i) := by
  obtain ⟨Φ', hH⟩ := limSig_of E F hε Φ
  have h₀ := tightH_of F hε Φ (F.ne3 0)
  have orbit : IsometryEquivCondition fun k => E.U.lim fun n => (Φ n).H (e p k) := by
    have h := F.orbitH Φ'
    rwa [show (fun k => Φ'.H (e p k)) = (fun k => E.U.lim fun n => (Φ n).H (e p k)) from funext fun k => hH _] at h
  obtain ⟨hB, hBlim⟩ := F.boxLim E.U (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) h₀
    (fun n => F.orbitH (Φ n)) (fun k n => rankH_of F (Φ n) (F.ne3 k)) orbit
  have hb : Φ'.b = E.U.lim fun n => (Φ n).b := by
    show trdegEqCardinal (fun k => Φ'.H (e p k)) = _
    rw [show (fun k => Φ'.H (e p k)) = (fun k => E.U.lim fun n => (Φ n).H (e p k)) from funext fun k => hH _]
    exact hBlim.symm
  obtain ⟨hs₁, hs₂⟩ := limBoxConst_of F E hB ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  obtain ⟨hq₁, hq₂⟩ := limBoxConst_of F E h₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨hs₁, ?_⟩, ⟨hq₁, ?_⟩, fun G hG i hi => ?_, fun Z hZ hk => ?_, fun Y hY hk => ?_⟩
  · rw [ZModTailDistSigData.fromBlocksIdentity, hb, PointHyperplaneModel.h, F.tH, ← F.tSmul]
    exact hs₂.symm
  · rw [ZModTailDistSigData.sig, ZModTailDistSigData.H₀, hH, F.tV, ← F.tSmul]
    exact hq₂.symm
  · rw [ZModTailDistSigData.H₀, hH]
    exact le_of_tendsto_of_tendsto' (limBal_of F E h₀ _ _) hε fun n => hG n i hi
  · simp only [hH, F.tF, F.tPair, F.tRad]
    exact le_of_tendsto_of_tendsto' ((hε.mul_const _).const_sub _) (limPairConst_of F E h₀ Z)
      fun n => hZ n ((F.tSplit E.i).1 hk)
  · show (Y.topNullCondition E.i).aevalIdentity_4 ≤ (X.topNullCondition E.i).aevalIdentity_4 +
        2 * (p + 1) * conePairing (Φ'.H (e p 0)) ((Y.topNullCondition E.i).F (e p 0) ⊞₂ (X.topNullCondition E.i).H (coordFunctional p 0)) +
        2 * ((p + 1) * radius ((Y.topNullCondition E.i).F (e p 0) ⊞₂ (X.topNullCondition E.i).H (coordFunctional p 0))) ^ 2 +
        0 * (1 + radius ((Y.topNullCondition E.i).F (e p 0) ⊞₂ (X.topNullCondition E.i).H (coordFunctional p 0))) ^ 2
    rw [hH, F.tAeval, F.tAeval, F.tF, F.tH, ← F.tBox, F.tRad]
    exact ge_of_tendsto' (((((limPairConst_of F E h₀ _).const_mul _).const_add _).add_const _).add (hε.mul_const _))
      fun n => hY n ((F.tSplit E.i).1 hk)

end OwnAbc.S07R18Sig

/-! # (E) the lower bound S²/2 ≤ |b′|² -/
namespace OwnAbc.S07R18Sig
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open PointHyperplaneModel PerfectRingInfiniteTheory

/-- The facts below the lower bound `ZModTailDistSigData.powBoundInProof_176` (`S²/2 ≤ |b'|²`). -/
structure LowFacts : Prop where
  /-- `existsZModFix`: a fixed vector acquires a fixed opposite after a rank-preserving extension. -/
  fix : type_of% @existsZModFix
  /-- `ZModTailDistSigData.filterUpwardsIsAlgClosedEq`: the box limit `b` is fixed. -/
  fixB : type_of% @ZModTailDistSigData.filterUpwardsIsAlgClosedEq
  /-- `PerfectRingInfiniteTheory.matrixNonpos_4`: two distinct shifted values pair `≤ 0`. -/
  shiftNonpos : type_of% @PerfectRingInfiniteTheory.matrixNonpos_4
  /-- `PerfectRingInfiniteTheory.matrixIdentity_274`: the shifted values have one common pairwise pairing. -/
  shiftPair : type_of% @PerfectRingInfiniteTheory.matrixIdentity_274
  /-- `PerfectRingInfiniteTheory.valuationSubringEqPow_2`: `|H_v − b|² = |H₀|² − |b|²`. -/
  shiftRad : type_of% @PerfectRingInfiniteTheory.valuationSubringEqPow_2
  /-- `PerfectRingInfiniteTheory.matrixBound_34`: removing `b` from the star costs at most `(p+1)²|b ⊞ t h₀|²`. -/
  starShift : type_of% @PerfectRingInfiniteTheory.matrixBound_34
  /-- `matrixLePow_8`: the star of `p+1` equal-length values with one common pairing `t` is `≤ (p²+1) n + 2 p t`. -/
  starGram : type_of% @matrixLePow_8
  /-- `subAppEq_2`: lax maps keep the mass. -/
  mass : type_of% @subAppEq_2
  /-- `negNonposMatrix`. -/
  bal : type_of% @negNonposMatrix
  /-- `ZModTailDistSigData.powIdentity_130`. -/
  radB : type_of% @ZModTailDistSigData.powIdentity_130
  /-- `ZModTailDistSigData.matrixEqPow_15`. -/
  pairB : type_of% @ZModTailDistSigData.matrixEqPow_15
  /-- `ZModTailDistSigData.powEqAevalIdentity`. -/
  radH : type_of% @ZModTailDistSigData.powEqAevalIdentity
  /-- `redIdentity_5`. -/
  red : type_of% @redIdentity_5
  /-- `valueNeZero_3`. -/
  ne3 : type_of% @valueNeZero_3
  /-- `valueNeZero_5`. -/
  ne5 : type_of% @valueNeZero_5

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
set_option linter.unusedSectionVars false
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a}
  (Φ : ZModTailDistSigData X 0) (hM : M.mass = 1)
  {a' : Action (eventuallyFixingGL p) N} {c : ZModSubAppLeComapData (a.comp (valuationEqOne_7 p succSuccInjective)) a'}
  {b' : N.F} (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom Φ.b b')
include hM

include hc in
/-- **Ours** [private `valuationSubringLeMatrix`]. Extremality, read on the shifted values `Q_v = H_v − b`:
`(p²+1)|Q₀|² + p(S² − 2|b'|²) ≤ |star Q|²`. -/
theorem lowExtremal_of (F : LowFacts) :
    (p ^ 2 + 1) * radius (valuationSubringInProof Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * radius Φ.fromBlocksIdentity ^ 2) ≤
      matrixInProof_54 (fun s => valuationSubringInProof Φ c b' (pointVector s)) ^ 2 := by
  have h₁ := Φ.finsuppEqAdd.trans_eq (add_zero _)
  have h₂ := F.starShift Φ hc hM (F.bal (Φ.comapBoundZeroLeOneLe 0 zero_le_two)) ((p : ℝ≥0) / (p + 1))
  have hk : (p : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : ((p : ℝ) + 1) ^ 2 * (radius Φ.b ^ 2 + (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) ^ 2 * radius (X.f 0) ^ 2 -
      2 * (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * conePairing Φ.b (X.f 0)) =
      (p + 1) ^ 2 * radius Φ.b ^ 2 + p ^ 2 * radius (X.f 0) ^ 2 - 2 * p * (p + 1) * conePairing Φ.b (X.f 0) := by
    push_cast
    field_simp
  rw [h₃, F.pairB, F.radB] at h₂
  rw [F.red hM] at h₁
  rw [F.shiftRad Φ hc (F.ne3 0), F.radH, F.red hM, F.radB]
  linarith

include hc in
/-- **Ours** [private `powLeMatrix_25`]. With the Gram bound for the star: `S²/2 ≤ |b'|² + ⟨Q₀, Q₁⟩`. -/
theorem lowGram_of (F : LowFacts) (hb' : ∀ g, a'.smul g b' = b') :
    X.S ^ 2 / 2 ≤ radius Φ.fromBlocksIdentity ^ 2 +
      conePairing (valuationSubringInProof Φ c b' (e p 0)) (valuationSubringInProof Φ c b' (e p 1)) := by
  have h₁ := lowExtremal_of Φ hM hc F
  have h₂ := F.starGram ((F.mass c.toLaxHom).trans hM) (fun s => valuationSubringInProof Φ c b' (pointVector s))
    (fun s => F.shiftRad Φ hc (F.ne5 s)) fun _ _ h => F.shiftPair Φ hb' h
  rw [F.shiftRad Φ hc (F.ne3 0)] at h₁
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine le_of_mul_le_mul_left ?_ hp
  linarith

/-- **Ours** [`ZModTailDistSigData.powBoundInProof_176`]. Every exact signature has `S²/2 ≤ |b'|²`. -/
theorem powBoundInProof_176_of (F : LowFacts) : X.S ^ 2 / 2 ≤ radius Φ.fromBlocksIdentity ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ := F.fix ⟨M, a.comp (valuationEqOne_7 p succSuccInjective), hM⟩ Φ.b (F.fixB Φ)
  linarith [lowGram_of Φ hM hc F hb', F.shiftNonpos Φ hc hb']

end OwnAbc.S07R18Sig

/-! # (D) the assembly of the tail signature -/
namespace OwnAbc.S07R18Sig
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open PointHyperplaneModel

/-- The four pieces of the tail signature and the small facts of its assembly. -/
structure AsmFacts : Prop where
  /-- `matrixBound_54` (rounds 4–17): `ε`-signatures of `X` and of the dual, with the cross inequality. -/
  approx : type_of% @matrixBound_54
  /-- `ZModTailDistSigData.matrixLeMul_5`: near-orthogonality (ours: `matrixLeMul_5_of`). -/
  indep : type_of% @ZModTailDistSigData.matrixLeMul_5
  /-- `existsDiagAct`: the ultrapower with its diagonal embedding. -/
  diag : type_of% @existsDiagAct
  /-- `ZModTailDistSigData.existsLimSig`: ultralimits of `ε_n`-signatures are exact signatures. -/
  lim : type_of% @ZModTailDistSigData.existsLimSig
  /-- `ZModTailDistSigData.powBoundInProof_176`: an exact signature has `S²/2 ≤ |b'|²`. -/
  low : type_of% @ZModTailDistSigData.powBoundInProof_176
  /-- `ZModTailDistSigData.valuationConditionElimInr`. -/
  mapBal : type_of% @ZModTailDistSigData.valuationConditionElimInr
  /-- `ZModTailDistSigData.sigEqSigEq`. -/
  mapB : type_of% @ZModTailDistSigData.sigEqSigEq
  /-- `ZModTailDistSigData.sigIdentity`. -/
  mapSig : type_of% @ZModTailDistSigData.sigIdentity
  /-- `SubAppZModLeComapData.finrankBoundIdentity_6`. -/
  restr : type_of% @SubAppZModLeComapData.finrankBoundIdentity_6
  /-- `UltrafilterExtSrcClsData.srcEqLim`. -/
  actLim : type_of% @UltrafilterExtSrcClsData.srcEqLim
  /-- `SubAppZModLeComapData.zModEq`. -/
  equiv : type_of% @SubAppZModLeComapData.zModEq
  /-- `valuationPrimes.valuationToNNRealCoe`. -/
  tightCongr : type_of% @valuationPrimes.valuationToNNRealCoe
  /-- `FiniteMassSubmoduleSystem.coneIdentity_3`. -/
  rankMeas : type_of% @FiniteMassSubmoduleSystem.coneIdentity_3.{0}
  /-- `PerfectRingInfiniteTheory.coneIdentityActIdentityEq_2`. -/
  radAct : type_of% @PerfectRingInfiniteTheory.coneIdentityActIdentityEq_2
  /-- `LieFinrankCondition.tendstoGtLam`. -/
  limRad : type_of% @LieFinrankCondition.tendstoGtLam
  /-- `LieFinrankCondition.tendstoGtLim`. -/
  limPair : type_of% @LieFinrankCondition.tendstoGtLim
  /-- `IsometryPerfectRingTheory.matrixIdentity_146`. -/
  pairMap : type_of% @IsometryPerfectRingTheory.matrixIdentity_146
  /-- `IsometryPerfectRingTheory.coneIdentityDistEqEq_2`. -/
  radMap : type_of% @IsometryPerfectRingTheory.coneIdentityDistEqEq_2
  /-- `ZModTailDistSigData.matrixEqPow_9`: `⟨sig, b'⟩ = |b'|²` for an exact signature. -/
  sigB : type_of% @ZModTailDistSigData.matrixEqPow_9
  /-- `ZModTailDistSigData.sigEqPow`: `|sig|² = S²` for an exact signature. -/
  sigRad : type_of% @ZModTailDistSigData.sigEqPow
  /-- `PointHyperplaneModel.starIdentityConeIdentityEq`. -/
  starMap : type_of% @PointHyperplaneModel.starIdentityConeIdentityEq
  /-- `PointHyperplaneModel.evalIdentityIdentity_16`. -/
  starDual : type_of% @PointHyperplaneModel.evalIdentityIdentity_16
  /-- `RadialMetricAction.matrixBound`: `⟨z,x⟩ + ⟨z,y⟩ ≤ ⟨z, x ⊞ y⟩`. -/
  boxSuper : type_of% @RadialMetricAction.matrixBound.{0}
  /-- `RadialMetricAction.matrixLeMul` (Cauchy–Schwarz). -/
  cs : type_of% @RadialMetricAction.matrixLeMul.{0}
  /-- `RadialMetricAction.powEqMatrix`. -/
  boxSq : type_of% @RadialMetricAction.powEqMatrix.{0}

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
set_option linter.unusedSectionVars false

/-- **Ours** [private `powLeNorm` in `AlgebraMapEqIsUnit.lean`]. Two vectors in the "acute cone" of `σ` that are mutually
obtuse have squared lengths summing to at most `|σ|²`. -/
theorem powLeNorm_of (F : AsmFacts) {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ u w : X}
    (hu : radius u ^ 2 ≤ conePairing σ u) (hw : radius w ^ 2 ≤ conePairing σ w) (h : conePairing u w ≤ 0) :
    radius u ^ 2 + radius w ^ 2 ≤ radius σ ^ 2 := by
  have h₁ := F.boxSuper σ u w
  have h₂ := (le_abs_self _).trans (F.cs σ (u ⊞₂ w))
  have h₃ := F.boxSq u w
  have h₄ : 0 ≤ radius σ := dist_nonneg
  have h₅ : 0 ≤ radius (u ⊞₂ w) := dist_nonneg
  nlinarith [sq_nonneg (radius σ - radius (u ⊞₂ w))]

/-- **Ours** [`powBoundInProof_565`]. The tail signature: after an extension, an exact signature `Φ` balanced against the
whole family with `|Φ.b'|² ≤ S²/2`. -/
theorem powBoundInProof_565_of (F : AsmFacts) {O₀ O₁ : FamIsClosedIInterData K (eventuallyFixingGL p)}
    (j : SubAppZModLeComapData O₀.a O₁.a) (hc : SublatticeMemMemIsComplData O₀.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → PointHyperplaneModel O₀.a) (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : FamIsClosedIInterData K (eventuallyFixingGL p)) (i : SubAppZModLeComapData O₁.a O₂.a)
      (Φ : ZModTailDistSigData (((𝒢 i₀).topNullCondition j).topNullCondition i) 0),
      (∀ k, Φ.AtTopCondition_3 (((𝒢 k).topNullCondition j).topNullCondition i) 0) ∧
      radius Φ.fromBlocksIdentity ^ 2 ≤ (((𝒢 i₀).topNullCondition j).topNullCondition i).S ^ 2 / 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  choose Φ Ψ dom bal cut using fun n => F.approx O₀.one 𝒢 h i₀ (ε := ε n) Nat.one_div_pos_of_nat
  have indep := fun n => F.indep O₀.one hc (Φ n) (dom n) (Ψ n)
  obtain ⟨T, ⟨E⟩⟩ := F.diag (hyperfilter ℕ) O₁.dataAt
  have one : ∀ _ : ℕ, O₁.M.mass = 1 := fun _ => O₁.one
  obtain ⟨Φ', ⟨hb₁, hbl⟩, ⟨hs₁, hsig⟩, hK, -⟩ := F.lim E hε fun n => (Φ n).map O₀.one j
  obtain ⟨Ψ', ⟨hSrc_11, hbq⟩, ⟨hSrc_8, hSrc_4⟩, -⟩ :=
    F.lim (E.finrankBound (rankLeMinpoly p)) hε fun n => (Ψ n).map O₀.one (j.finrankBound (rankLeMinpoly p))
  refine ⟨T.src, E.i, Φ', fun k => hK _ fun n => F.mapBal (Φ n) O₀.one j (bal n k), ?_⟩
  simp only [F.mapB, F.mapSig, F.restr] at hb₁ hbl hs₁ hsig hSrc_11 hbq hSrc_8 hSrc_4
  replace hbq : Ψ'.fromBlocksIdentity = E.U.lim fun n => j.linearMapIff (Ψ n).fromBlocksIdentity := hbq
  replace hSrc_4 : Ψ'.sig = E.U.lim fun n => j.linearMapIff (Ψ n).sig := hSrc_4
  obtain ⟨w, hw⟩ : ∃ w, w = T.src.a.smul (subgroupZMod_5 p 0 1) Ψ'.fromBlocksIdentity := ⟨_, rfl⟩
  have hWEqLim : w = E.U.lim fun n => j.linearMapIff (O₀.a.smul (subgroupZMod_5 p 0 1) (Ψ n).fromBlocksIdentity) := by
    simp only [hw, hbq, F.actLim E _ hSrc_11, F.equiv j]
  have tight : valuationPrimes (hyperfilter ℕ) (N := fun _ => O₁.M)
      fun n => j.linearMapIff (O₀.a.smul (subgroupZMod_5 p 0 1) (Ψ n).fromBlocksIdentity) :=
    F.tightCongr hSrc_11 fun n => by rw [F.equiv j]; exact F.rankMeas _ _ _
  have radW : radius w = radius Ψ'.fromBlocksIdentity := hw ▸ F.radAct _ _ _
  have orth : conePairing Φ'.fromBlocksIdentity w ≤ 0 := by
    have lim := hε.mul (F.limRad E.U one hSrc_11)
    rw [zero_mul] at lim
    rw [hbl, hWEqLim]
    refine le_of_tendsto_of_tendsto' (F.limPair E.U one hb₁ tight) lim fun n => ?_
    simpa only [F.pairMap, F.radMap] using indep n
  have col : radius w ^ 2 ≤ conePairing Φ'.sig w := by
    have lim := (F.limPair E.U one hSrc_8 hSrc_11).sub hε
    have lim' := F.limPair E.U one hs₁ tight
    rw [sub_zero, ← hSrc_4, ← hbq, F.sigB Ψ', ← radW] at lim
    rw [← hsig, ← hWEqLim] at lim'
    refine le_of_tendsto_of_tendsto' lim lim' fun n => ?_
    simpa only [F.pairMap] using cut n
  have sum := powLeNorm_of F (F.sigB Φ').ge col orth
  have low := F.low Ψ' T.src.one
  rw [F.starMap O₁.one, F.starMap O₀.one, F.starDual O₀.one] at low
  rw [F.sigRad Φ' T.src.one, radW] at sum
  rw [F.starMap O₁.one, F.starMap O₀.one] at sum ⊢
  linarith

end OwnAbc.S07R18Sig

/-! # (F) partner existence `algebraMapEqIsUnit` -/
namespace OwnAbc.S07R18Sig
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open PointHyperplaneModel

/-- The steps of partner existence `algebraMapEqIsUnit` around the tail signature (P1–P7 of round 3). -/
structure PartnerFacts : Prop where
  /-- `powBoundInProof_565`: the tail signature (ours: `powBoundInProof_565_of`). -/
  tail : type_of% @powBoundInProof_565
  /-- `logBound_8` (P1): an extension with the shift structure `ArithmeticCondition_19`. -/
  shift : type_of% @logBound_8
  /-- `existsNullCondition_5` (P2): normalize the family to one with a complement datum. -/
  normal : type_of% @existsNullCondition_5
  /-- `PointHyperplaneModel.iffSetoidMatrix`: compatibility is invariant under transport. -/
  compat : type_of% @PointHyperplaneModel.iffSetoidMatrix
  /-- `ZModSubAppLeComapData.NullCondition.topBoxCondition`. -/
  nullCompat : type_of% @ZModSubAppLeComapData.NullCondition.topBoxCondition
  /-- `existsZModFix` (P4): the fixed vector `b` acquires a fixed opposite. -/
  fix : type_of% @existsZModFix
  /-- `ZModTailDistSigData.filterUpwardsIsAlgClosedEq`. -/
  fixB : type_of% @ZModTailDistSigData.filterUpwardsIsAlgClosedEq
  /-- `ZModTailDistSigData.appBound` (P5): the shifted family `Q` with the star bound and the distance identity. -/
  shiftFam : type_of% @ZModTailDistSigData.appBound
  /-- `SubDegLowFlagData.existsNullCondition_3` (P6): `Q` extends to a point–hyperplane model `P`. -/
  extend : type_of% @SubDegLowFlagData.existsNullCondition_3
  /-- `PointHyperplaneModel.nullCondition_7`. -/
  null7 : type_of% @PointHyperplaneModel.nullCondition_7
  /-- `ZModSubAppLeComapData.NullCondition.congr`. -/
  nullCongr : type_of% @ZModSubAppLeComapData.NullCondition.congr
  /-- `ZModSubAppLeComapData.NullCondition.trans`. -/
  nullTrans : type_of% @ZModSubAppLeComapData.NullCondition.trans
  /-- `ZModSubAppLeComapData.NullCondition.finrankBound`. -/
  nullRestr : type_of% @ZModSubAppLeComapData.NullCondition.finrankBound
  /-- `ArithmeticCondition_19.comapAlgebraMap_2`. -/
  shiftEqv : type_of% @ArithmeticCondition_19.comapAlgebraMap_2
  /-- `leAntisymmSqLeSq` (P7): the partner criterion `ExpSymCondition`. -/
  crit : type_of% @leAntisymmSqLeSq
  /-- `PointHyperplaneModel.matrixIdentitySetoidLe`. -/
  starMono : type_of% @PointHyperplaneModel.matrixIdentitySetoidLe
  /-- `PointHyperplaneModel.finrankBoundIdentity_9`. -/
  starRestr : type_of% @PointHyperplaneModel.finrankBoundIdentity_9
  /-- `matrixBound_16`: the star does not decrease under lax maps. -/
  starLax : type_of% @matrixBound_16
  /-- `matrixIdentityLipschitzWithEq`. -/
  radLax : type_of% @matrixIdentityLipschitzWithEq
  /-- `PointHyperplaneModel.coeffIdentity_10`. -/
  fRestr : type_of% @PointHyperplaneModel.coeffIdentity_10
  /-- `lipschitzWithInProof_3`: lax maps are 1-Lipschitz. -/
  lip : type_of% @lipschitzWithInProof_3
  /-- `matrixEq`. -/
  laxSmul : type_of% @matrixEq
  /-- `valueNeZero_3`. -/
  ne3 : type_of% @valueNeZero_3
  /-- `valueNeZero_5`. -/
  ne5 : type_of% @valueNeZero_5

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

/-- **Ours** [`algebraMapEqIsUnit`]. Partner existence: after an extension, every compatible family has a partner `P`
of its `i₀`-th member, compatible with the whole family. -/
theorem algebraMapEqIsUnit_of (F : PartnerFacts) (O : FamIsClosedIInterData K (eventuallyFixingGL p)) {ι : Type} [Fintype ι]
    (𝒢 : ι → PointHyperplaneModel O.a) (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a)
      (𝒢' : ι → PointHyperplaneModel O'.a) (P : PointHyperplaneModel O'.a),
      (∀ i, d.NullCondition (𝒢 i) (𝒢' i)) ∧ (∀ i, Compatible (𝒢' i) P) ∧ ExpSymCondition (𝒢' i₀) P := by
  obtain ⟨T, ⟨σ⟩⟩ := F.shift succSuccInjective O.dataAt
  obtain ⟨O₁, O₀, d₁, j, 𝒢₀, hc, h₁⟩ := F.normal T.src (fun i => (𝒢 i).topNullCondition σ.E.i)
    fun i k => (F.compat _).2 (h i k)
  have h₀ : ∀ i k, Compatible (𝒢₀ i) (𝒢₀ k) := fun i k =>
    (F.compat j).1 (F.nullCompat (h₁ i) (h₁ k) ((F.compat _).2 (h i k))).1
  obtain ⟨O₂, i₂, Φ, hK, hb⟩ := F.tail j hc 𝒢₀ h₀ i₀
  obtain ⟨hHb, c, b', hgr, hb'⟩ := F.fix (O₂.finrankBound (valuationEqOne_7 p succSuccInjective)) Φ.b (F.fixB Φ)
  obtain ⟨Q, -, hfar, hstar, hdist, hG⟩ := F.shiftFam Φ O₂.one hb c hgr hb'
  obtain ⟨O₃, r, P, hP, hG'⟩ := F.extend hHb Q hfar
  choose G₃ hG₃ hQ using fun k => hG _ (hK k)
  choose 𝒢' h𝒢' hcomp using fun k => hG' _ (hQ k)
  have chain : ∀ k, (σ.E'.i.valueNonnegPolynomialLe.trans ((d₁.finrankBound _).trans
      ((i₂.valueNonnegPolynomialLe.finrankBound _).trans (c.trans r)))).NullCondition (𝒢 k) (𝒢' k) := fun k =>
    F.nullTrans (F.nullCongr (F.null7 σ.E'.i (𝒢 k)) ⟨rfl, rfl⟩ (F.shiftEqv σ (𝒢 k)))
      (F.nullTrans (F.nullRestr (h₁ k) succSuccInjective) (F.nullTrans (F.nullRestr (F.null7 i₂ _) succSuccInjective)
        (F.nullTrans (hG₃ k) (h𝒢' k))))
  refine ⟨O₃, _, 𝒢', P, chain, hcomp, F.crit O₃.one (hcomp i₀)
    (x := (((𝒢₀ i₀).topNullCondition j).topNullCondition i₂).S ^ 2) ?_ ?_ ?_⟩
  · have h₂ := F.starMono (O₂.finrankBound (valuationEqOne_7 p succSuccInjective)).one (F.nullTrans (hG₃ i₀) (h𝒢' i₀))
    rw [F.starRestr O₂.one] at h₂
    exact pow_le_pow_left₀ dist_nonneg h₂ 2
  · have h₂ := F.starLax hHb.one r.toLaxHom fun s => Q.F (pointVector s)
    have h₃ : P.aevalIdentity_4 = matrixInProof_54 (fun s => r.toLaxHom.mapFiltration (Q.F (pointVector s))) ^ 2 := by
      show matrixInProof_54 (fun s => P.F (pointVector s)) ^ 2 = _
      rw [show (fun s => P.F (pointVector s)) = (fun s => r.toLaxHom.mapFiltration (Q.F (pointVector s))) from
        funext fun s => hP _ (F.ne5 s)]
    have h₄ : radius (P.f 0) = radius (Q.F (e p 0)) := by
      rw [PointHyperplaneModel.f, hP _ (F.ne3 0)]; exact F.radLax _ _
    rw [h₃, h₄]
    exact hstar.trans (pow_le_pow_left₀ dist_nonneg h₂ 2)
  · rw [← hdist, PointHyperplaneModel.f, hP _ (F.ne3 0), (h𝒢' i₀).1, (hG₃ i₀).1, F.fRestr]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h₂ := (F.lip r.toLaxHom).dist_le_mul (Q.F (e p 0))
      ((((p : ℝ≥0) + 1) / 2) • c.linearMapIff ((((𝒢₀ i₀).topNullCondition j).topNullCondition i₂).f 1))
    rw [F.laxSmul] at h₂
    simp only [ZModSubAppLeComapData.linearMapIff, NNReal.coe_one, one_mul] at h₂
    exact h₂

end OwnAbc.S07R18Sig

/-! # Release leaves plugged in (imported versions; these cite release theorems) -/
namespace OwnAbc.S07R18Sig
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open PointHyperplaneModel PerfectRingInfiniteTheory

theorem indepFacts_release : IndepFacts where
  unpack := @SublatticeMemMemIsComplData.lamEqFinrankIdentity
  ptsNonpos := @PointHyperplaneModel.matrixNonpos_7
  halfConvex := @SublatticeMemMemIsComplData.matrixBound_211
  boxSub := @SublatticeMemMemIsComplData.matrixBound_140
  limMem := @IsometryEquivCondition.cMembership_2
  pairSmul := @matrixIdentity_4
  fixedPair := @Action.matrixIdentity_807
  swap := @equivSwapApplyLeftEq_3
  ne3 := @valueNeZero_3
  ne5 := @valueNeZero_5
  orbitH := @ZModTailDistSigData.elimNeZero
  fixB := @ZModTailDistSigData.isAlgClosedUnusedSectionVarsEq
  fixDual := @ZModTailDistSigData.rangeEqEq
  swapLim := @matrixBound_99
  limFixed := @filterUpwardsGt
  limRad := @IsometryEquivCondition.leOfSqLeSqSqNonnegLe
  orbit := @subgroupZModGt
  radMap := @coneIdentity_4

theorem diagFacts_release : DiagFacts where
  prod := @existsSubGtCls
  act := @LieFinrankCondition.subEqApp
  hom := @LieFinrankCondition.toRingHomEqAlgebraMap
  mass := @LieFinrankCondition.eNNRealLeMetric
  lax := @LieFinrankCondition.limIdentity_11
  const := @valuationPrimes.const

theorem limFacts_release : LimFacts where
  diag := @UltrafilterExtSrcClsData.limIdentity_6
  pair := @LieFinrankCondition.tendstoGtLim
  rad := @LieFinrankCondition.tendstoGtLam
  dist := @LieFinrankCondition.tendstoGtDist
  mom := @LieFinrankCondition.tendstoGtLim_2
  box := @LieFinrankCondition.limIdentity
  trunc := @LieFinrankCondition.limIdentity_7
  boxLim := @LieFinrankCondition.valuationPrimesEqLim
  star := @tendstoGtMatrix_25
  act := @UltrafilterExtSrcClsData.srcEqLim
  const := @valuationPrimes.const
  tightBox := @valuationPrimes.box
  tightCongr := @valuationPrimes.valuationToNNRealCoe
  tightTrunc := @valuationPrimes.inlConditionLeDist
  rankMeas := @FiniteMassSubmoduleSystem.coneIdentity_3
  trans := @PerfectRingInfiniteTheory.zModIdentity_3
  orbitH := @ZModTailDistSigData.elimNeZero
  ne3 := @valueNeZero_3
  ne5 := @valueNeZero_5
  tStar := @IsometryPerfectRingTheory.aevalIdentityInfiniteEq
  tTrunc := @IsometryPerfectRingTheory.distIdentity_56
  tRad := @IsometryPerfectRingTheory.coneIdentityDistEqEq_2
  tF := @PointHyperplaneModel.nullConditionEq_3
  tH := @PointHyperplaneModel.nullConditionEq_2
  tSmul := @IsometryPerfectRingTheory.mvPolynomialIdentity_2
  tAeval := @IsometryPerfectRingTheory.aevalIdentityIdentity_25
  tV := @IsometryPerfectRingTheory.perfectRingEq
  tSplit := @IsometryPerfectRingTheory.iffDistDistIdentity
  tBox := @IsometryPerfectRingTheory.coneIdentityDistEqEq
  tPair := @IsometryPerfectRingTheory.matrixIdentity_146

theorem lowFacts_release : LowFacts where
  fix := @existsZModFix
  fixB := @ZModTailDistSigData.filterUpwardsIsAlgClosedEq
  shiftNonpos := @PerfectRingInfiniteTheory.matrixNonpos_4
  shiftPair := @PerfectRingInfiniteTheory.matrixIdentity_274
  shiftRad := @PerfectRingInfiniteTheory.valuationSubringEqPow_2
  starShift := @PerfectRingInfiniteTheory.matrixBound_34
  starGram := @matrixLePow_8
  mass := @subAppEq_2
  bal := @negNonposMatrix
  radB := @ZModTailDistSigData.powIdentity_130
  pairB := @ZModTailDistSigData.matrixEqPow_15
  radH := @ZModTailDistSigData.powEqAevalIdentity
  red := @redIdentity_5
  ne3 := @valueNeZero_3
  ne5 := @valueNeZero_5

/-- The assembly's facts with the four pieces as in the release. -/
theorem asmFacts_release : AsmFacts where
  approx := @matrixBound_54
  indep := @ZModTailDistSigData.matrixLeMul_5
  diag := @existsDiagAct
  lim := @ZModTailDistSigData.existsLimSig
  low := @ZModTailDistSigData.powBoundInProof_176
  mapBal := @ZModTailDistSigData.valuationConditionElimInr
  mapB := @ZModTailDistSigData.sigEqSigEq
  mapSig := @ZModTailDistSigData.sigIdentity
  restr := @SubAppZModLeComapData.finrankBoundIdentity_6
  actLim := @UltrafilterExtSrcClsData.srcEqLim
  equiv := @SubAppZModLeComapData.zModEq
  tightCongr := @valuationPrimes.valuationToNNRealCoe
  rankMeas := @FiniteMassSubmoduleSystem.coneIdentity_3
  radAct := @PerfectRingInfiniteTheory.coneIdentityActIdentityEq_2
  limRad := @LieFinrankCondition.tendstoGtLam
  limPair := @LieFinrankCondition.tendstoGtLim
  pairMap := @IsometryPerfectRingTheory.matrixIdentity_146
  radMap := @IsometryPerfectRingTheory.coneIdentityDistEqEq_2
  sigB := @ZModTailDistSigData.matrixEqPow_9
  sigRad := @ZModTailDistSigData.sigEqPow
  starMap := @PointHyperplaneModel.starIdentityConeIdentityEq
  starDual := @PointHyperplaneModel.evalIdentityIdentity_16
  boxSuper := @RadialMetricAction.matrixBound
  cs := @RadialMetricAction.matrixLeMul
  boxSq := @RadialMetricAction.powEqMatrix

/-- The assembly's facts with our four pieces (each with its release leaves plugged in). -/
theorem asmFacts_ours : AsmFacts :=
  { asmFacts_release with
    indep := by intros; apply matrixLeMul_5_of indepFacts_release <;> assumption
    diag := by intros; apply existsDiagAct_of diagFacts_release
    lim := by intros; apply existsLimSig_of _ limFacts_release; assumption
    low := by intros; apply powBoundInProof_176_of _ ‹_› lowFacts_release }

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem matrixLeMul_5_imp {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a}
    {ε : ℝ} (hc : SublatticeMemMemIsComplData a) (Φ : ZModTailDistSigData X ε) (hΦ : Φ.DerivationIntermediateFieldCondition ε)
    {ε' : ℝ} (Ψ : ZModTailDistSigData X.evalIdentity_3 ε') :
    conePairing Φ.fromBlocksIdentity (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity) ≤ ε * radius Ψ.fromBlocksIdentity :=
  matrixLeMul_5_of indepFacts_release hc Φ hΦ Ψ

theorem existsDiagAct_imp {G I : Type} [Group G] (𝒰 : Ultrafilter I) (S : MetricSpaceCountablePolynomialDep K G) :
    ∃ T, Nonempty (UltrafilterExtSrcClsData 𝒰 S T) := existsDiagAct_of diagFacts_release 𝒰 S

theorem existsLimSig_imp {I : Type} {𝒰 : Ultrafilter I} {S T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)}
    (E : UltrafilterExtSrcClsData 𝒰 S T) {X : PointHyperplaneModel S.src.a} {ε : I → ℝ} (hε : Tendsto ε 𝒰 (𝓝 0))
    (Φ : ∀ n, ZModTailDistSigData X (ε n)) :
    ∃ Φ' : ZModTailDistSigData (X.topNullCondition E.i) 0,
      (valuationPrimes 𝒰 (fun n => (Φ n).fromBlocksIdentity) ∧ Φ'.fromBlocksIdentity = E.U.lim fun n => (Φ n).fromBlocksIdentity) ∧
      (valuationPrimes 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).AtTopCondition_3 G (ε n)) → Φ'.AtTopCondition_3 (G.topNullCondition E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).ElimInrCondition_2 (ε n) Z) → Φ'.ElimInrCondition_2 0 (E.i.linearMapIff Z)) ∧
      ∀ Y, (∀ n, (Φ n).elimInr (ε n) Y) → Φ'.elimInr 0 (Y.topNullCondition E.i) :=
  existsLimSig_of E limFacts_release hε Φ

theorem powBoundInProof_176_imp {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
    {X : PointHyperplaneModel a} (Φ : ZModTailDistSigData X 0) (hM : M.mass = 1) :
    X.S ^ 2 / 2 ≤ radius Φ.fromBlocksIdentity ^ 2 := powBoundInProof_176_of Φ hM lowFacts_release

/-- Release pieces, our assembly. -/
theorem powBoundInProof_565_imp {O₀ O₁ : FamIsClosedIInterData K (eventuallyFixingGL p)}
    (j : SubAppZModLeComapData O₀.a O₁.a) (hc : SublatticeMemMemIsComplData O₀.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → PointHyperplaneModel O₀.a) (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : FamIsClosedIInterData K (eventuallyFixingGL p)) (i : SubAppZModLeComapData O₁.a O₂.a)
      (Φ : ZModTailDistSigData (((𝒢 i₀).topNullCondition j).topNullCondition i) 0),
      (∀ k, Φ.AtTopCondition_3 (((𝒢 k).topNullCondition j).topNullCondition i) 0) ∧
      radius Φ.fromBlocksIdentity ^ 2 ≤ (((𝒢 i₀).topNullCondition j).topNullCondition i).S ^ 2 / 2 :=
  powBoundInProof_565_of asmFacts_release j hc 𝒢 h i₀

/-- Every layer of this file ours, release leaves plugged in. -/
theorem powBoundInProof_565_imp_all {O₀ O₁ : FamIsClosedIInterData K (eventuallyFixingGL p)}
    (j : SubAppZModLeComapData O₀.a O₁.a) (hc : SublatticeMemMemIsComplData O₀.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → PointHyperplaneModel O₀.a) (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : FamIsClosedIInterData K (eventuallyFixingGL p)) (i : SubAppZModLeComapData O₁.a O₂.a)
      (Φ : ZModTailDistSigData (((𝒢 i₀).topNullCondition j).topNullCondition i) 0),
      (∀ k, Φ.AtTopCondition_3 (((𝒢 k).topNullCondition j).topNullCondition i) 0) ∧
      radius Φ.fromBlocksIdentity ^ 2 ≤ (((𝒢 i₀).topNullCondition j).topNullCondition i).S ^ 2 / 2 :=
  powBoundInProof_565_of asmFacts_ours j hc 𝒢 h i₀

theorem partnerFacts_release : PartnerFacts where
  tail := @powBoundInProof_565
  shift := @logBound_8
  normal := @existsNullCondition_5
  compat := @PointHyperplaneModel.iffSetoidMatrix
  nullCompat := @ZModSubAppLeComapData.NullCondition.topBoxCondition
  fix := @existsZModFix
  fixB := @ZModTailDistSigData.filterUpwardsIsAlgClosedEq
  shiftFam := @ZModTailDistSigData.appBound
  extend := @SubDegLowFlagData.existsNullCondition_3
  null7 := @PointHyperplaneModel.nullCondition_7
  nullCongr := @ZModSubAppLeComapData.NullCondition.congr
  nullTrans := @ZModSubAppLeComapData.NullCondition.trans
  nullRestr := @ZModSubAppLeComapData.NullCondition.finrankBound
  shiftEqv := @ArithmeticCondition_19.comapAlgebraMap_2
  crit := @leAntisymmSqLeSq
  starMono := @PointHyperplaneModel.matrixIdentitySetoidLe
  starRestr := @PointHyperplaneModel.finrankBoundIdentity_9
  starLax := @matrixBound_16
  radLax := @matrixIdentityLipschitzWithEq
  fRestr := @PointHyperplaneModel.coeffIdentity_10
  lip := @lipschitzWithInProof_3
  laxSmul := @matrixEq
  ne3 := @valueNeZero_3
  ne5 := @valueNeZero_5

/-- Partner facts with our tail signature (every layer of this file ours, release leaves plugged in). -/
theorem partnerFacts_ours : PartnerFacts :=
  { partnerFacts_release with tail := by intros; apply powBoundInProof_565_imp_all <;> assumption }

theorem algebraMapEqIsUnit_imp (O : FamIsClosedIInterData K (eventuallyFixingGL p)) {ι : Type} [Fintype ι]
    (𝒢 : ι → PointHyperplaneModel O.a) (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a)
      (𝒢' : ι → PointHyperplaneModel O'.a) (P : PointHyperplaneModel O'.a),
      (∀ i, d.NullCondition (𝒢 i) (𝒢' i)) ∧ (∀ i, Compatible (𝒢' i) P) ∧ ExpSymCondition (𝒢' i₀) P :=
  algebraMapEqIsUnit_of partnerFacts_release O 𝒢 h i₀

theorem algebraMapEqIsUnit_imp_all (O : FamIsClosedIInterData K (eventuallyFixingGL p)) {ι : Type} [Fintype ι]
    (𝒢 : ι → PointHyperplaneModel O.a) (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a)
      (𝒢' : ι → PointHyperplaneModel O'.a) (P : PointHyperplaneModel O'.a),
      (∀ i, d.NullCondition (𝒢 i) (𝒢' i)) ∧ (∀ i, Compatible (𝒢' i) P) ∧ ExpSymCondition (𝒢' i₀) P :=
  algebraMapEqIsUnit_of partnerFacts_ours O 𝒢 h i₀

end OwnAbc.S07R18Sig

/-! # Round 19 (P1) shift extension -/
namespace OwnAbc.S07R19Part
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

/-- The facts below the shift extension `logBound_8` (P1). -/
structure ShiftFacts : Prop where
  /-- `existsDiagAct`: the ultrapower with its diagonal embedding (ours in round 18: `existsDiagAct_of`). -/
  diag : type_of% @existsDiagAct
  /-- `BiInfCongrLeRecTheory.isCoprimeIdentity`: group elements `c n` whose conjugation converges to `ρ` give, in the
  ultrapower, the rank-preserving `ρ`-equivariant map `x ↦ lim c n · x`. -/
  conjLim : type_of% @BiInfCongrLeRecTheory.isCoprimeIdentity
  /-- private `approxIdentity` (from `tendstoIdentity`, which defines `approx`): conjugation by `approx p ι n`
  converges to the shift `valuationEqOne_7 p ι`. -/
  approxConj : ∀ {p : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) (g : eventuallyFixingGL p),
    ∀ᶠ n in atTop, approx p ι n * g * (approx p ι n)⁻¹ = valuationEqOne_7 p ι g
  /-- `UltrafilterExtSrcClsData.limIdentity_5`: `d` commutes with ultralimits. -/
  dLim : type_of% @UltrafilterExtSrcClsData.limIdentity_5
  /-- `UltrafilterExtSrcClsData.limIdentity_6`: the diagonal image is the constant ultralimit (source). -/
  diagSrc : type_of% @UltrafilterExtSrcClsData.limIdentity_6
  /-- `UltrafilterExtSrcClsData.limIdentity_4`: the same on the target. -/
  diagTgt : type_of% @UltrafilterExtSrcClsData.limIdentity_4
  /-- `LieFinrankCondition.tendstoGtLim`: pairings converge to the pairing of the ultralimits. -/
  pairLim : type_of% @LieFinrankCondition.tendstoGtLim
  /-- `valuationPrimes.const`: constant sequences are tight. -/
  constTight : type_of% @valuationPrimes.const
  /-- `ZModSubAppLeComapData.zModEq`: equivariant maps commute with the action on filtrations. -/
  dEq : type_of% @ZModSubAppLeComapData.zModEq

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

/-- **Ours** [`logBound_8`] (P1). For an injection `ι : ℕ ↪ ℕ` (used with `n ↦ n + 2`) every system `S` has an
extension `T` carrying the shift structure: maps `j, j'` from `S` into `T` twisted by the shift, commuting with `d`,
with `⟨j x, i y⟩ = t` whenever `⟨approx_n · x, y⟩ = t` eventually. -/
theorem logBound_8_of (F : ShiftFacts) (ι : ℕ ↪ ℕ) (S : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) :
    ∃ T, Nonempty (ArithmeticCondition_19 ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := F.diag (hyperfilter ℕ) S
  have conj := fun g => Nat.hyperfilter_le_atTop (F.approxConj (p := p) ι g)
  obtain ⟨j, hj⟩ := F.conjLim ⟨E.U, E.act⟩ (approx p ι) (valuationEqOne_7 p ι) conj
  obtain ⟨j', hj'⟩ := F.conjLim ⟨E.U', E.act'⟩ (approx p ι) (valuationEqOne_7 p ι) conj
  have comm : ∀ x, T.d.linearMapIff (j.linearMapIff x) = j'.linearMapIff (S.d.linearMapIff x) := fun x => by
    rw [(hj x).2, (hj' _).2, F.dLim E (hj x).1]
    exact congrArg _ (funext fun n => F.dEq S.d _ x)
  refine ⟨T, ⟨E.toExt, ⟨j, j', comm⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · rw [(hj x).2, F.diagSrc]
    exact tendsto_nhds_unique (F.pairLim E.U (fun _ => S.src.one) (hj x).1 (F.constTight y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
  · rw [(hj' x).2, F.diagTgt]
    exact tendsto_nhds_unique (F.pairLim E.U' (fun _ => S.tgt.one) (hj' x).1 (F.constTight y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))

end OwnAbc.S07R19Part

/-! # Round 19 (P2) normalization -/
namespace OwnAbc.S07R19Part
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open PointHyperplaneModel

/-- **Ours** (no release theorem; as round 18): an `L2Filtration` is determined by its steps. -/
theorem filt_ext {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} (h : x.step = y.step) : x = y := by
  cases x; cases y; cases h; rfl

/-- The facts below the normalization `existsNullCondition_5` (P2). -/
structure NormFacts : Prop where
  /-- `existsChainIsChain`: a rank-minimal extension keeping given pairs opposite (Zorn on rank functions). -/
  minExt : type_of% @existsChainIsChain
  /-- `PointHyperplaneModel.nullCondition_6`: transport of a model along an extension that keeps `(f₀, h₀)` opposite. -/
  transport : type_of% @PointHyperplaneModel.nullCondition_6
  /-- `ZModSubAppLeComapData.NullCondition.topBoxCondition`: compatibility is preserved by transport. -/
  nullCompat : type_of% @ZModSubAppLeComapData.NullCondition.topBoxCondition
  /-- `eqvEqUniv`: restriction to the subsystem generated by the steps of the family. -/
  restrict : type_of% @eqvEqUniv
  /-- `SubAppZModLeComapData.zModEq`. -/
  jEq : type_of% @SubAppZModLeComapData.zModEq
  /-- `existsZModFix`: a fixed vector acquires a fixed opposite after an extension (the opposite construction). -/
  fix : type_of% @existsZModFix
  /-- `topDistIdentity`: pairs split by `V` stay opposite after the extension. -/
  split : type_of% @topDistIdentity
  /-- `fixFix`: a fixed generated subspace is split by `(f₀, h₀)` of every model compatible with the family. -/
  fixSplit : type_of% @fixFix
  /-- `SubmoduleSystem.Hom.appEqTop`. -/
  homTop : type_of% @SubmoduleSystem.Hom.appEqTop.{0}
  /-- `FiniteMassSubmoduleSystem.impMonoSubset`: the generated closure is monotone. -/
  genMono : type_of% @FiniteMassSubmoduleSystem.impMonoSubset.{0}
  /-- `subIdentity_55`: a lax map preserving the ranks of all generated configurations is a homomorphism. -/
  toHom : type_of% @subIdentity_55
  /-- `FiniteMassSubmoduleSystem.appIdentity_14`. -/
  appSup : type_of% @FiniteMassSubmoduleSystem.appIdentity_14.{0}
  /-- `SubmoduleSystem.Hom.appIdentity_6`. -/
  appCol : type_of% @SubmoduleSystem.Hom.appIdentity_6.{0}

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

/-- **Ours** [`existsNullCondition_5`] (P2). Every compatible family, after an extension `d`, is the image under a
rank-preserving `j` of a family on a system `O₀` that carries a complement datum. -/
theorem existsNullCondition_5_of (F : NormFacts) (O : FamIsClosedIInterData K (eventuallyFixingGL p)) {ι : Type}
    (𝒢 : ι → PointHyperplaneModel O.a) (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) :
    ∃ (O₁ O₀ : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O₁.a)
      (j : SubAppZModLeComapData O₀.a O₁.a) (𝒢₀ : ι → PointHyperplaneModel O₀.a),
      SublatticeMemMemIsComplData O₀.a ∧ ∀ i, d.NullCondition (𝒢 i) ((𝒢₀ i).topNullCondition j) := by
  obtain ⟨O₁, d, hd, min⟩ := F.minExt O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0) fun i => (𝒢 i).antipodal
  let 𝒢₁ : ι → PointHyperplaneModel O₁.a := fun i => (𝒢 i).map d (hd i)
  have h₁ : ∀ i k, Compatible (𝒢₁ i) (𝒢₁ k) := fun i k =>
    (F.nullCompat (F.transport d (hd i)) (F.transport d (hd k)) (h i k)).1
  obtain ⟨O₀, j, 𝒢₀, eqv, cl, gen⟩ := F.restrict O₁ 𝒢₁
  refine ⟨O₁, O₀, d, j, 𝒢₀, fun u hu => ?_, eqv⟩
  have fix : ∀ g, O₁.a.smul g (j.linearMapIff u) = j.linearMapIff u := fun g => by rw [← F.jEq, hu]
  obtain ⟨O₂, c, V', hc, -⟩ := F.fix O₁ (j.linearMapIff u) fix
  have same := min O₂ c fun i => (F.split hc (hd i) fun t =>
    F.fixSplit (fun k => h₁ k i) (cl (u.step t)) fun g => congrArg (L2Filtration.step · t) (fix g)).1
  let 𝒰 : Set (O₀.M.Sub Unit) := {S | j.hom.app Unit S ∈ Set.range (d.app Unit)}
  have top : ⊤ ∈ 𝒰 := ⟨⊤, (d.app_top Unit).trans (F.homTop j.hom).symm⟩
  have hgen : ∀ κ [Fintype κ], O₀.M.genClosure 𝒰 κ = Set.univ := fun κ _ => by
    refine Set.eq_univ_of_univ_subset ((gen κ).ge.trans (F.genMono ?_))
    rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  obtain ⟨φ, hφ⟩ := F.toHom (j.valueNonnegPolynomialLe.trans c).toLaxHom top hgen fun m n t A hA => by
    choose B hB using hA
    have e := congrFun same ⟨m, n, t, B⟩
    simp only [supUnivEqISup, ZModSubAppLeComapData.trans, OrderHom.comp_coe, Function.comp_apply, hB] at e
    rw [← j.logLeNatAbs, F.appSup]
    simp only [F.appCol]
    exact e
  have rk : ∀ κ [Fintype κ] (A : O₀.M.Sub κ),
      FiniteMassSubmoduleSystem.rank (M := O₂.M) (φ.app κ A) = FiniteMassSubmoduleSystem.rank A :=
    fun κ _ A => by rw [hφ, FiniteMassSubmoduleSystem.LaxHom.rank_app]
  have img : ∀ x, FiniteMassSubmoduleSystem.mapFiltration φ (rk Unit) x = c.linearMapIff (j.linearMapIff x) :=
    fun x => filt_ext (funext fun t => hφ Unit _)
  exact ⟨O₂.M, φ, rk, V', img u ▸ hc.topInProof, fun x => img u ▸ img x ▸ hc.comapBound _⟩


/-- **Ours** (Mathlib only; the release's private `degreeEqZero`): Zorn for a minimal element. -/
theorem zornMin {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) : ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y :=
  let ⟨m, _, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s h _ ne.some_mem
  ⟨m, hm.1, fun _ hy => hm.2 hy⟩

/-- The facts below the rank-minimal extension `existsChainIsChain`. -/
structure MinFacts : Prop where
  /-- `tendstoGt_37`: the ultraproduct of a family of extensions along an ultrafilter is an extension whose rank
  function is the ultralimit of theirs, keeping pairs opposite that all of them keep opposite. -/
  ultraExt : type_of% @tendstoGt_37
  /-- `monotoneISupLeLe`: ranks do not increase under lax maps. -/
  rankMono : type_of% @monotoneISupLeLe
  /-- The identity extension (the release's `(SubAppZModLeComapData.reflImpl O.a).valueNonnegPolynomialLe`, whose
  `linearMapIff` is the identity by definition). -/
  idExt : ∀ {K : Type} [Field K] {G : Type} [Group G] (O : FamIsClosedIInterData K G),
    ∃ d : ZModSubAppLeComapData O.a O.a, ∀ y, d.linearMapIff y = y

variable {G : Type} [Group G]

/-- **Ours** [`existsPreorderLift`]. A family of extensions whose rank functions are codirected has a common
lower bound: an extension below all of them (ultraproduct along an ultrafilter finer than `atBot`). -/
theorem existsPreorderLift_of (F : MinFacts) (O : FamIsClosedIInterData K G) {I : Type} [Nonempty I]
    (O' : I → FamIsClosedIInterData K G) (d : ∀ i, ZModSubAppLeComapData O.a (O' i).a)
    (dir : Directed (· ≥ ·) fun i => supUnivEqISup (d i).toLaxHom) :
    ∃ (Ω : FamIsClosedIInterData K G) (D : ZModSubAppLeComapData O.a Ω.a),
      (∀ x x', (∀ i, L2Filtration.IsOpposite ((d i).linearMapIff x) ((d i).linearMapIff x')) →
        L2Filtration.IsOpposite (D.linearMapIff x) (D.linearMapIff x')) ∧
      ∀ i, supUnivEqISup D.toLaxHom ≤ supUnivEqISup (d i).toLaxHom := by
  let _ : Preorder I := .lift fun i => supUnivEqISup (d i).toLaxHom
  have : IsCodirectedOrder I := ⟨dir⟩
  obtain ⟨Ω, D, hopp, lim⟩ := F.ultraExt O (Ultrafilter.of atBot) O' d
  refine ⟨Ω, D, hopp, fun i q => le_of_tendsto (lim q) ?_⟩
  exact ((eventually_le_atBot i).filter_mono (Ultrafilter.of_le _)).mono fun k hk => hk q

/-- **Ours** [`existsChainIsChain`]. A rank-minimal extension: among extensions keeping the pairs `(x j, x' j)`
opposite, one whose rank function no further such extension lowers (Zorn on rank functions). -/
theorem existsChainIsChain_of (F : MinFacts) (O : FamIsClosedIInterData K G) {J : Type} (x x' : J → O.M.F)
    (h : ∀ j, L2Filtration.IsOpposite (x j) (x' j)) :
    ∃ (O₁ : FamIsClosedIInterData K G) (d : ZModSubAppLeComapData O.a O₁.a),
      (∀ j, L2Filtration.IsOpposite (d.linearMapIff (x j)) (d.linearMapIff (x' j))) ∧
      ∀ (O₂ : FamIsClosedIInterData K G) (c : ZModSubAppLeComapData O₁.a O₂.a),
        (∀ j, L2Filtration.IsOpposite (c.linearMapIff (d.linearMapIff (x j))) (c.linearMapIff (d.linearMapIff (x' j)))) →
        supUnivEqISup (d.trans c).toLaxHom = supUnivEqISup d.toLaxHom := by
  let s : Set (MatrixSubCarrier O.M → ℝ) := {r | ∃ (O₁ : FamIsClosedIInterData K G) (d : ZModSubAppLeComapData O.a O₁.a),
    (∀ j, L2Filtration.IsOpposite (d.linearMapIff (x j)) (d.linearMapIff (x' j))) ∧ supUnivEqISup d.toLaxHom = r}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z := fun c hs hc y hy => by
    choose O' d hd e using fun i : c => hs i.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨Ω, D, hopp, le⟩ := existsPreorderLift_of F O O' d (by simpa only [e] using hc.directedOn.directed_val)
    exact ⟨_, ⟨Ω, D, fun j => hopp _ _ fun i => hd i j, rfl⟩, fun z hz => (le ⟨z, hz⟩).trans_eq (e _)⟩
  obtain ⟨d₀, hd₀⟩ := F.idExt O
  obtain ⟨_, ⟨O₁, d, hd, rfl⟩, min⟩ :=
    zornMin s ⟨_, O, d₀, fun j => by rw [hd₀, hd₀]; exact h j, rfl⟩ chain
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have le : supUnivEqISup (d.trans c).toLaxHom ≤ supUnivEqISup d.toLaxHom := fun q => F.rankMono c.toLaxHom _ _
  exact le_antisymm le (min _ ⟨O₂, d.trans c, hc, rfl⟩ le)


/-- The facts below `subIdentity_55` (a rank-preserving lax map on a generating family is a homomorphism). -/
structure HomFacts : Prop where
  /-- `FiniteMassSubmoduleSystem.toRingHomEqAlgebraMap`: an assignment on a generating family of `Unit`-subspaces
  that preserves the ranks of all matrix configurations extends to a rank-preserving homomorphism. -/
  extend : type_of% @FiniteMassSubmoduleSystem.toRingHomEqAlgebraMap.{0}
  /-- `submatrixIdentity_27`: ranks of configurations are invariant under reindexing. -/
  reindex : type_of% @submatrixIdentity_27
  /-- `RealValuedLattice.leAntisymmLeOfForallPosLeAddEq`: two rank-compatible maps agreeing on a dense set agree. -/
  dense : type_of% @RealValuedLattice.leAntisymmLeOfForallPosLeAddEq.{0, 0}
  /-- `FiniteMassSubmoduleSystem.appSub`. -/
  homDist : type_of% @FiniteMassSubmoduleSystem.appSub.{0}
  /-- `RealValuedLattice.subBound_4`. -/
  laxDist : type_of% @RealValuedLattice.subBound_4.{0, 0}
  /-- `appSub_5`: a rank-preserving homomorphism and a lax map agreeing on generators agree on everything they
  generate. -/
  onGen : type_of% @appSub_5

/-- **Ours** [`subIdentity_55`]. A lax map `c` that preserves the ranks of all configurations of a generating family
`𝒰 ∋ ⊤` agrees with a rank-preserving homomorphism. -/
theorem subIdentity_55_of (F : HomFacts) {M N : FiniteMassSubmoduleSystem.{0} K} (c : FiniteMassSubmoduleSystem.LaxHom M N)
    {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.genClosure 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      FiniteMassSubmoduleSystem.rank (subInProof_89 t fun i => c.app Unit (A i)) = FiniteMassSubmoduleSystem.rank (subInProof_89 t A)) :
    ∃ φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.app κ A := by
  let U : Option 𝒰 → M.Sub Unit := fun x => x.elim ⊤ Subtype.val
  have hU : Set.range U = 𝒰 := Set.Subset.antisymm
    (Set.range_subset_iff.2 fun x => by cases x with | none => exact top | some x => exact x.2)
    fun A hA => ⟨some ⟨A, hA⟩, rfl⟩
  obtain ⟨φ, hφ, rk⟩ := F.extend M N U (fun x => c.app Unit (U x)) rfl (c.app_top Unit)
    (by rw [hU]; exact hgen) fun {ι κ} _ _ x t => by
      rw [← F.reindex (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t,
        ← F.reindex (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t]
      exact (h _ _ _ _ fun i => hU ▸ Set.mem_range_self _).symm
  refine ⟨φ, fun κ _ => F.dense (L := M.Sub κ) (L' := N.Sub κ) (s := {A | SubmoduleSystem.GeneratedBy 𝒰 κ A})
    (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (F.homDist φ (rk κ) A B).le)
    (F.laxDist (c.app κ).mono (c.rank_app κ)) fun A hA => F.onGen c φ rk (fun V hV => ?_) hA⟩
  exact hφ (some ⟨V, hV⟩)

end OwnAbc.S07R19Part

/-! # Round 19 (P5) shifted flag -/
namespace OwnAbc.S07R19Part
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open PointHyperplaneModel PerfectRingInfiniteTheory

/-- The facts below the shifted flag `ZModTailDistSigData.appBound` (P5), besides round 18's `LowFacts`. -/
structure FlagFacts : Prop where
  /-- round 18's facts below the lower bound (`lowExtremal_of`, `lowGram_of`, `powBoundInProof_176_of`). -/
  low : OwnAbc.S07R18Sig.LowFacts
  /-- `PerfectRingInfiniteTheory.outPrimeEq_2`: equality in the star bound of `p+1` orthogonal equal vectors forces
  flatness `z_a ⊞ z_b = z_a ⊞ z_s`. -/
  flat : type_of% @PerfectRingInfiniteTheory.outPrimeEq_2
  /-- `RadialMetricAction.boxMidIdentityEq`: `⊞` is commutative. -/
  boxComm : type_of% @RadialMetricAction.boxMidIdentityEq.{0}
  /-- `PerfectRingInfiniteTheory.valuationSubringIdentity_12`: the shifted family is equivariant. -/
  shiftEquiv : type_of% @PerfectRingInfiniteTheory.valuationSubringIdentity_12
  /-- `PerfectRingInfiniteTheory.valuationSubringEqZero_3`: `Q₀` has first moment 0. -/
  shiftMean : type_of% @PerfectRingInfiniteTheory.valuationSubringEqZero_3
  /-- `PerfectRingInfiniteTheory.matrixNonpos_3`: `Q₀` pairs `≤ 0` with eventually shift-fixed vectors. -/
  shiftHQ : type_of% @PerfectRingInfiniteTheory.matrixNonpos_3
  /-- `PerfectRingInfiniteTheory.valuationSubringEqMatrix`: balance of `H_v` against an opposite pair splitting `b`
  passes to `Q_v`, with the distance identity. -/
  shiftBal : type_of% @PerfectRingInfiniteTheory.valuationSubringEqMatrix
  /-- `PerfectRingInfiniteTheory.eqOrNeElim`: `(G.f i, G.h i)` are opposite. -/
  opp : type_of% @PerfectRingInfiniteTheory.eqOrNeElim
  /-- `PerfectRingInfiniteTheory.zModMatrix_5`: `b` is balanced at `i+1`. -/
  bBal : type_of% @PerfectRingInfiniteTheory.zModMatrix_5
  /-- `PerfectRingInfiniteTheory.matrixIdentity_355`: `⟨b, f_{i+1}⟩ = ⟨b, h_{i+1}⟩ = 0`. -/
  bPair : type_of% @PerfectRingInfiniteTheory.matrixIdentity_355
  /-- `ZModTailDistSigData.matrixIdentity_201`. -/
  pairF1 : type_of% @ZModTailDistSigData.matrixIdentity_201
  /-- `RadialMetricAction.integrableOnEqIoi`: `d(x,y)² = |x|² + |y|² − 2⟨x,y⟩`. -/
  distSq : type_of% @RadialMetricAction.integrableOnEqIoi.{0}
  /-- `RadialMetricAction.valuationIdentity_3`: `|c x| = c |x|`. -/
  radSmul : type_of% @RadialMetricAction.valuationIdentity_3.{0}
  /-- `RadialMetricAction.matrixIdentity_2`: `⟨x, c y⟩ = c ⟨x, y⟩`. -/
  pairSmul : type_of% @RadialMetricAction.matrixIdentity_2.{0}
  /-- `matrixIdentityLipschitzWithEq`: lax maps preserve radii. -/
  radLax : type_of% @matrixIdentityLipschitzWithEq
  /-- `PointHyperplaneModel.powIdentity_12`: all `f_v` have the same radius. -/
  radF : type_of% @PointHyperplaneModel.powIdentity_12
  /-- `PerfectRingInfiniteTheory.zModEqZero_5`. -/
  hBal : type_of% @PerfectRingInfiniteTheory.zModEqZero_5
  /-- `finsuppLapplyIdentity_2`: `e_i^*(e_j) = δ_ij`. -/
  coordE : type_of% @finsuppLapplyIdentity_2
  /-- `zModIdentity_10`: the shift sends `e_n` to `e_{ι n}`. -/
  shiftE : type_of% @zModIdentity_10
  /-- `finsuppLapplyIdentity`: the shift sends `e_n^*` to `e_{ι n}^*`. -/
  shiftCoord : type_of% @finsuppLapplyIdentity
  /-- `eventuallyGtAtTopMono`. -/
  evGt : type_of% @eventuallyGtAtTopMono
  /-- `PointHyperplaneModel.coeffIdentity_10`. -/
  fRestr : type_of% @PointHyperplaneModel.coeffIdentity_10
  /-- `PointHyperplaneModel.finrankBoundIdentity_2`. -/
  hRestr : type_of% @PointHyperplaneModel.finrankBoundIdentity_2
  /-- `topDistIdentity`: pairs split by `b` stay opposite after the extension. -/
  split : type_of% @topDistIdentity
  /-- `PointHyperplaneModel.nullCondition_6`. -/
  transport : type_of% @PointHyperplaneModel.nullCondition_6

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a}
  (Φ : ZModTailDistSigData X 0) (hM : M.mass = 1)
include hM

/-- **Ours** [`ZModTailDistSigData.appBound`] (P5). If the exact signature attains the bound `|b'|² ≤ S²/2`, the shifted
values `Q_v = c(H_v) ⊞ b'` form a flag: equivariant, mean 0, pairwise orthogonal, flat, pairing `≤ 0` with eventually
fixed vectors; with `(p²+1)|Q₀|² ≤ |star Q|²`, `d(Q₀, ((p+1)/2) c(f₁))² = S²/2`, and every model the signature is
balanced against transports to one the flag is balanced against. -/
theorem appBound_of (F : FlagFacts) (hb : radius Φ.fromBlocksIdentity ^ 2 ≤ X.S ^ 2 / 2) {a' : Action (eventuallyFixingGL p) N}
    (c : ZModSubAppLeComapData (a.comp (valuationEqOne_7 p succSuccInjective)) a')
    {b' : N.F} (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom Φ.b b') (hb' : ∀ g, a'.smul g b' = b') :
    ∃ Q : SubDegLowFlagData a', (∀ v, Q.F v = c.linearMapIff (Φ.H v) ⊞₂ b') ∧ Q.AtTopHQCondition ∧
      (p ^ 2 + 1) * radius (Q.F (e p 0)) ^ 2 ≤ matrixInProof_54 (fun s => Q.F (pointVector s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.linearMapIff (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : PointHyperplaneModel a, Φ.AtTopCondition_3 G 0 → ∃ G' : PointHyperplaneModel a',
        c.NullCondition (G.finrankBound succSuccInjective) G' ∧ Q.AtTopCondition_3 G' := by
  have L := F.low
  have hbl : radius Φ.fromBlocksIdentity ^ 2 = X.S ^ 2 / 2 :=
    le_antisymm hb (OwnAbc.S07R18Sig.powBoundInProof_176_of Φ hM L)
  have orth : conePairing (valuationSubringInProof Φ c b' (e p 0)) (valuationSubringInProof Φ c b' (e p 1)) = 0 :=
    le_antisymm (L.shiftNonpos Φ hc hb') (by linarith [OwnAbc.S07R18Sig.lowGram_of Φ hM hc L hb'])
  have star : (p ^ 2 + 1) * radius (valuationSubringInProof Φ c b' (e p 0)) ^ 2 ≤
      matrixInProof_54 (fun s => valuationSubringInProof Φ c b' (pointVector s)) ^ 2 := by
    have := OwnAbc.S07R18Sig.lowExtremal_of Φ hM hc L
    rw [hbl] at this
    linarith
  have flat : valuationSubringInProof Φ c b' (e p 0 + e p 1) ⊞₂ valuationSubringInProof Φ c b' (e p 1) =
      valuationSubringInProof Φ c b' (e p 0) ⊞₂ valuationSubringInProof Φ c b' (e p 1) := by
    have := F.flat (fun s => valuationSubringInProof Φ c b' (pointVector s))
      (fun s => (L.shiftRad Φ hc (L.ne5 s)).trans (L.shiftRad Φ hc (L.ne3 0)).symm)
      (fun _ _ h => (L.shiftPair Φ hb' h).trans orth) star (a := OnePoint.infty) (b := (1 : ZMod p))
      (s := (0 : ZMod p)) (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
    change valuationSubringInProof Φ c b' (e p 1) ⊞₂ valuationSubringInProof Φ c b' (e p 0 + (1 : ZMod p) • e p 1) =
      valuationSubringInProof Φ c b' (e p 1) ⊞₂ valuationSubringInProof Φ c b' (e p 0 + (0 : ZMod p) • e p 1) at this
    rw [_root_.one_smul, _root_.zero_smul, add_zero] at this
    rw [F.boxComm, this, F.boxComm]
  refine ⟨⟨valuationSubringInProof Φ c b', fun g _ => F.shiftEquiv Φ hb' g,
    fun r v hr => by
      show c.toLaxHom.mapFiltration (Φ.H (r • v)) ⊞₂ b' = c.toLaxHom.mapFiltration (Φ.H v) ⊞₂ b'
      rw [Φ.smulTopEq r v hr],
    F.shiftMean Φ hc, orth, flat⟩, fun _ => rfl, fun _ => F.shiftHQ Φ hc hb', star, ?_, fun G hG => ?_⟩
  · have bal2 : X.IsBalancedAt 2 Φ.H₀ := L.bal (Φ.comapBoundZeroLeOneLe 2 le_rfl)
    have h₁ := (F.shiftBal Φ hc (F.opp X 1) (F.bBal Φ bal2 0) (L.bal (Φ.comapBoundZeroLeOneLe 1 one_le_two))).2
    rw [(F.bPair Φ bal2 0).1, F.pairF1] at h₁
    change dist (valuationSubringInProof Φ c b' (e p 0)) _ ^ 2 = _
    change dist (valuationSubringInProof Φ c b' (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.toLaxHom.mapFiltration (X.f 1)) ^ 2 = _
    rw [F.distSq, F.radSmul, F.pairSmul, h₁, L.shiftRad Φ hc (L.ne3 0), L.radH,
      L.red hM, L.radB, hbl, F.radLax, F.radF X (L.ne3 1)]
    push_cast
    ring
  · have bal2 : G.IsBalancedAt 2 Φ.H₀ := L.bal (hG 2 le_rfl)
    have hb1 := F.bBal Φ bal2 0
    have bal1 : G.IsBalancedAt 1 (Φ.H (e p 1)) := by
      have h01 : coordFunctional p 0 (e p 1) = 0 := by rw [F.coordE]; simp
      have h00 : coordFunctional p 0 (e p 0) ≠ 0 := by rw [F.coordE]; simp
      have := (F.hBal Φ bal2 (v := e p 0) (L.ne3 1) (F.evGt 0) h01 h00).1
      rw [F.shiftE, F.shiftCoord] at this
      exact this
    have hk : c.DifferentiableOnIccCondition (G.finrankBound succSuccInjective) := by
      show L2Filtration.IsOpposite (c.linearMapIff ((G.finrankBound succSuccInjective).f 0))
        (c.linearMapIff ((G.finrankBound succSuccInjective).h 0))
      rw [F.fRestr, F.hRestr]
      exact (F.split hc (F.opp G 1) hb1).1
    have tr := F.transport c hk
    set G' := (G.finrankBound succSuccInjective).map c hk with hG'
    refine ⟨G', tr, ?_⟩
    show L2Filtration.PairingsCancelOnSteps (G'.f 0) (G'.h 0) _ ∧ L2Filtration.PairingsCancelOnSteps (G'.f 0) (G'.h 0) _
    rw [tr.1, tr.2, F.fRestr, F.hRestr]
    exact ⟨(F.shiftBal Φ hc (F.opp G 1) hb1 (L.bal (hG 1 one_le_two))).1, (F.shiftBal Φ hc (F.opp G 1) hb1 bal1).1⟩

end OwnAbc.S07R19Part

/-! # Round 19 (P6) completion -/
namespace OwnAbc.S07R19Part
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

/-- The facts below the completion `SubDegLowFlagData.existsNullCondition_3` (P6). -/
structure ComplFacts : Prop where
  /-- `Top.existsWittVectorTruncate`: the tower datum (extensions `c_n` with fixed opposites `V'_n` of the flag sums
  `S(A_n)`, their ultraproduct `Ω` with the glued action). -/
  tower : type_of% @Top.existsWittVectorTruncate
  /-- `Top.TowerConstantsImpl.smulEqLowGt`: the points `d(Q v)` and hyperplanes `H φ = lim (S(A_n ∩ ker φ) − S(A_n))`
  satisfy the axioms of a point–hyperplane model. -/
  model : type_of% @Top.TowerConstantsImpl.smulEqLowGt
  /-- `Top.TowerConstantsImpl.comapBound`: an opposite pair splitting the flag stays opposite and splits the
  hyperplanes. -/
  split : type_of% @Top.TowerConstantsImpl.comapBound
  /-- `Top.eqOrNeFix`: a model balanced against `Q e₀, Q e₁` is balanced against every `Q e_i`. -/
  balAll : type_of% @Top.eqOrNeFix
  /-- `matrixIdentity_36`: balance passes through an extension keeping the pair opposite. -/
  balMap : type_of% @matrixIdentity_36
  /-- `PointHyperplaneModel.nullCondition_6`. -/
  transport : type_of% @PointHyperplaneModel.nullCondition_6
  /-- `PointHyperplaneModel.Compatible.symm`. -/
  compatSymm : type_of% @PointHyperplaneModel.Compatible.symm

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

/-- **Ours** [`SubDegLowFlagData.existsNullCondition_3`] (P6). A flag `Q` pairing `≤ 0` with eventually shift-fixed
vectors extends, after an extension `d`, to a point–hyperplane model `P` with points `d(Q v)`; every model balanced
against the flag transports to one compatible with `P`. -/
theorem existsNullCondition_3_of (F : ComplFacts) (O : FamIsClosedIInterData K (eventuallyFixingGL p))
    (Q : SubDegLowFlagData O.a) (hQ : Q.AtTopHQCondition) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a)
      (P : PointHyperplaneModel O'.a), (∀ v ≠ 0, P.F v = d.linearMapIff (Q.F v)) ∧
      ∀ G : PointHyperplaneModel O.a, Q.AtTopCondition_3 G →
        ∃ G' : PointHyperplaneModel O'.a, d.NullCondition G G' ∧ PointHyperplaneModel.Compatible G' P := by
  obtain ⟨T⟩ := F.tower hQ
  refine ⟨T.Ω, T.d, (F.model T hQ).toModel, fun _ _ => rfl, fun G hG => ?_⟩
  obtain ⟨hopp, hH⟩ := F.split T hQ G.antipodal (F.balAll hG)
  have hF := fun i => (F.balMap T.d.toLaxHom hopp (F.balAll hG i)).1
  exact ⟨G.map T.d hopp, F.transport T.d hopp, F.compatSymm ⟨hF 0, hH 0, hF 1, hH 1⟩⟩



/-- The facts below the hyperplane model of the tower, `Top.TowerConstantsImpl.smulEqLowGt`. -/
structure TowerModelFacts : Prop where
  /-- `ZModSubAppLeComapData.zModEq`. -/
  dEq : type_of% @ZModSubAppLeComapData.zModEq
  /-- `Top.TowerConstantsImpl.hyperfilterLowSignIdentityEq`: `g · H φ = H (g · φ)`. -/
  hEquiv : type_of% @Top.TowerConstantsImpl.hyperfilterLowSignIdentityEq
  /-- `matrixAntisymmEq`: lax maps preserve the first moment. -/
  meanLax : type_of% @matrixAntisymmEq
  /-- `Top.TowerConstantsImpl.topInProof`: `d(Q u)` and `H φ` are opposite when `φ u ≠ 0`. -/
  opp : type_of% @Top.TowerConstantsImpl.topInProof
  /-- `Top.TowerConstantsImpl.matrixIdentity_283`: orthogonality of points, and of points and hyperplanes through them. -/
  orth : type_of% @Top.TowerConstantsImpl.matrixIdentity_283
  /-- `Top.TowerConstantsImpl.matrixEqLinearMap_3`: two hyperplanes are orthogonal and `H φ ⊞ H ψ` is the limit over
  `ker φ ∩ ker ψ`. -/
  hypSum : type_of% @Top.TowerConstantsImpl.matrixEqLinearMap_3
  /-- `Top.TowerConstantsImpl.matrixIdentityTransLeEq`: `d` is additive on orthogonal points. -/
  dAdd : type_of% @Top.TowerConstantsImpl.matrixIdentityTransLeEq
  /-- `finsuppLapplyIdentity_2`: `e_i^*(e_j) = δ_ij`. -/
  coordE : type_of% @finsuppLapplyIdentity_2

section
variable {O : FamIsClosedIInterData K (eventuallyFixingGL p)} {Q : SubDegLowFlagData O.a}

/-- **Ours** [`Top.TowerConstantsImpl.smulEqLowGt`]. The points `d(Q v)` and the hyperplanes `H φ` of the tower form a
point–hyperplane model. -/
theorem smulEqLowGt_of (F : TowerModelFacts) (T : Top.TowerConstantsImpl O Q) (hQ : Q.AtTopHQCondition) :
    IsPointHyperplaneModel T.Ω.a (fun v => T.d.linearMapIff (Q.F v)) T.H := by
  have c00 : coordFunctional p 0 (e p 0) ≠ 0 := by rw [F.coordE]; simp
  have c11 : coordFunctional p 1 (e p 1) ≠ 0 := by rw [F.coordE]; simp
  have c10 : coordFunctional p 1 (e p 0) = 0 := by rw [F.coordE]; simp
  have c01 : coordFunctional p 0 (e p 1) = 0 := by rw [F.coordE]; simp
  have e0 : e p 0 ≠ 0 := fun h => c00 (by rw [h, map_zero])
  exact {
    smul_F := fun g v hv => by rw [← F.dEq, Q.subgroupZMod_4 g v hv]
    smul_H := fun g φ hφ => F.hEquiv T hQ g hφ.1
    F_smul := fun c v hc => by rw [Q.smulEq c v hc]
    H_smul := fun c φ hc => congrArg T.U.mvPolynomialIffHyperfilter (funext fun n => by
      show (T.c n).mapFiltration (Top.supportLeUniv Q (Top.A p n ⊓ LinearMap.ker (c • φ))) ⊞₂ T.V' n =
        (T.c n).mapFiltration (Top.supportLeUniv Q (Top.A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
      rw [LinearMap.ker_smul φ c hc])
    mean := (F.meanLax _ _).trans Q.mean
    antipodal := F.opp T hQ c00
    conePairing_F_F_eq_zero := (F.orth T hQ (ψ := coordFunctional p 1) e0 c10 c11).1
    conePairing_F_H_eq_zero := (F.orth T hQ (v := e p 1) e0 c10 c11).2
    conePairing_H_H_eq_zero := (F.hypSum T hQ (u := e p 0) (v := e p 1) c00 c10 c11).1
    box_F_add_self_left := by
      have ne : e p 0 + e p 1 ≠ 0 := fun h => c00 (by
        have := congrArg (coordFunctional p 0) h
        rw [map_add, c01, add_zero, map_zero] at this
        exact this)
      have s0 : (coordFunctional p 1 - coordFunctional p 0) (e p 0 + e p 1) = 0 := by
        rw [LinearMap.sub_apply, map_add, map_add, c10, c01, F.coordE, F.coordE]; simp
      have s1 : (coordFunctional p 1 - coordFunctional p 0) (e p 1) ≠ 0 := by
        rw [LinearMap.sub_apply, c01, sub_zero]; exact c11
      rw [← F.dAdd T hQ (ψ := coordFunctional p 1 - coordFunctional p 0) ne s0 s1,
        ← F.dAdd T hQ (ψ := coordFunctional p 1) e0 c10 c11, Q.addIdentity_9]
    box_H_add_self_left := by
      have a0 : (coordFunctional p 0 + coordFunctional p 1) (e p 0) ≠ 0 := by
        rw [LinearMap.add_apply, c10, add_zero]; exact c00
      rw [(F.hypSum T hQ (u := e p 0) (v := e p 1) a0 c10 c11).2,
        (F.hypSum T hQ (u := e p 0) (v := e p 1) c00 c10 c11).2]
      refine congrArg T.U.mvPolynomialIffHyperfilter (funext fun n =>
        congrArg (fun B => (T.c n).mapFiltration (Top.supportLeUniv Q B) ⊞₂ T.V' n) ?_)
      ext v
      simp +contextual [Submodule.mem_inf, and_assoc] }

/-- The facts below the tower datum `Top.existsWittVectorTruncate`. -/
structure TowerFacts : Prop where
  /-- `existsZModFix`: the opposite construction. -/
  fix : type_of% @existsZModFix
  /-- `Top.toLinearMapIdentity_3`: `g · S(B) = S(g B)` for the flag sums. -/
  sumEquiv : type_of% @Top.toLinearMapIdentity_3
  /-- `Top.toLinearMapEqB`: elements of the stabilizer of `B` fix `B`. -/
  stabB : type_of% @Top.toLinearMapEqB
  /-- `FiniteMassSubmoduleSystem.subGt`: ultraproducts of systems of bounded mass exist. -/
  ultra : type_of% @FiniteMassSubmoduleSystem.subGt.{0}
  /-- `Top.filterEqIdealInclusion`: actions of subgroups that eventually contain every `g` glue on the ultraproduct. -/
  glue : type_of% @Top.filterEqIdealInclusion
  /-- `Top.gMembership_12`: every `g` eventually stabilizes `A_n`. -/
  stabEv : type_of% @Top.gMembership_12
  /-- `FiniteMassSubmoduleSystem.LaxHom.eNNRealLeMetric`: lax maps keep the mass bounded. -/
  massLax : type_of% @FiniteMassSubmoduleSystem.LaxHom.eNNRealLeMetric.{0}
  /-- `FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.clsIdentity`: classes depend only on germs. -/
  germ : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.clsIdentity.{0}
  /-- `FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.srcEqLim`: the action commutes with ultralimits. -/
  actLim : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.srcEqLim.{0}
  /-- `CompleteRankLattice.UltrafilterSubmoduleSystemProduct.limsupCongrMonoEq`: ultralimits depend only on germs. -/
  limGerm : type_of% @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.limsupCongrMonoEq.{0}
  /-- `FiniteMassSubmoduleSystem.coneIdentity`: lax maps commute with `⊞`-shifts by the action. -/
  boxAct : type_of% @FiniteMassSubmoduleSystem.coneIdentity.{0}

section
open Top
variable {O : FamIsClosedIInterData K (eventuallyFixingGL p)} {Q : SubDegLowFlagData O.a}

/-- **Ours** (Mathlib only): the coordinate subspaces `A_n` are finite-dimensional. -/
theorem fdA (n : ℕ) : FiniteDimensional (ZMod p) (A p n) := by
  show FiniteDimensional (ZMod p) (Finsupp.supported (ZMod p) (ZMod p) ((Finset.range n : Finset ℕ) : Set ℕ))
  rw [Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ ((Finset.range n).finite_toSet.image _)

/-- **Ours** [`Top.existsWittVectorTruncate`]. The tower datum: for each `n` an extension `c_n` in which the flag sum
`S(A_n)` (fixed by the stabilizer of `A_n`) acquires a fixed opposite `V'_n`; the ultraproduct `Ω` of these systems
along a free ultrafilter, with the action glued from the stabilizers (every `g` eventually stabilizes `A_n`). -/
theorem existsWittVectorTruncate_of (F : TowerFacts) (hQ : Q.AtTopHQCondition) : Nonempty (TowerConstantsImpl O Q) := by
  have : ∀ n, FiniteDimensional (ZMod p) (A p n) := fdA
  choose O' c V' hV fix using fun n => F.fix (O.finrankBound (adjoinLeSubmodule (A p n)).subtype)
    (supportLeUniv Q (A p n)) fun g => (F.sumEquiv hQ g.1 _).trans (congrArg _ (F.stabB g.2))
  obtain ⟨Ω, ⟨U⟩⟩ := F.ultra (hyperfilter ℕ) (fun n => (O' n).M) 1 fun n => (O' n).one.le
  obtain ⟨B, π, hπ, hB⟩ := F.glue U _ (fun g => Nat.hyperfilter_le_atTop (F.stabEv g)) fun n => (O' n).a
  have eqv : ∀ g, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : O.M.Sub ι),
      ((O' n).a.hom (π g n)).app ι ((c n).app ι S) = (c n).app ι ((O.a.hom g).app ι S) :=
    fun g => (hπ g).mono fun n hn ι _ S =>
      ((c n).zMod_5 (π g n) ι S).symm.trans (congrArg (fun γ => (c n).app ι ((O.a.hom γ).app ι S)) hn)
  refine ⟨{
    N := fun n => (O' n).M
    c := fun n => (c n).toLaxHom
    V' := V'
    filterInProof_3 := hV
    Ω := ⟨Ω, ⟨B.toAction, B.logLeNatAbs⟩, (F.massLax (U.valueNonnegPolynomialLe fun n => (c n).toLaxHom)).trans O.one⟩
    U := U
    zMod_5 := fun g ι _ S => ((hB g ι _).trans (F.germ U ((eqv g).mono fun n hn => hn ι S))).symm
    hHyperfilterGt := fun g x hx => ?_ }⟩
  refine (F.actLim U (b := B) (fun n => (O' n).a.rank_hom_app (π g n)) (hB g Unit) hx).trans ?_
  refine F.limGerm (U.subInProof_35 Unit) ((eqv g).mono fun n hn => ?_)
  rw [F.boxAct]
  exact congrArg₂ _ (filt_ext (funext fun t => hn Unit _)) (fix n (π g n))

end

end

end OwnAbc.S07R19Part

/-! # Release leaves plugged in (imported versions; these cite release theorems) -/
namespace OwnAbc.S07R19Part
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open PointHyperplaneModel PerfectRingInfiniteTheory

theorem shiftFacts_release : ShiftFacts where
  diag := @existsDiagAct
  conjLim := @BiInfCongrLeRecTheory.isCoprimeIdentity
  approxConj := fun ι g => (tendstoIdentity ι).choose_spec.2.2.1 g
  dLim := @UltrafilterExtSrcClsData.limIdentity_5
  diagSrc := @UltrafilterExtSrcClsData.limIdentity_6
  diagTgt := @UltrafilterExtSrcClsData.limIdentity_4
  pairLim := @LieFinrankCondition.tendstoGtLim
  constTight := @valuationPrimes.const
  dEq := @ZModSubAppLeComapData.zModEq

/-- With round 18's ultrapower `existsDiagAct_of`. -/
theorem shiftFacts_ours : ShiftFacts :=
  { shiftFacts_release with diag := by intros; apply OwnAbc.S07R18Sig.existsDiagAct_of OwnAbc.S07R18Sig.diagFacts_release }

theorem minFacts_release : MinFacts where
  ultraExt := @tendstoGt_37
  rankMono := @monotoneISupLeLe
  idExt := fun O => ⟨(SubAppZModLeComapData.reflImpl O.a).valueNonnegPolynomialLe, fun _ => rfl⟩

theorem homFacts_release : HomFacts where
  extend := @FiniteMassSubmoduleSystem.toRingHomEqAlgebraMap
  reindex := @submatrixIdentity_27
  dense := @RealValuedLattice.leAntisymmLeOfForallPosLeAddEq
  homDist := @FiniteMassSubmoduleSystem.appSub
  laxDist := @RealValuedLattice.subBound_4
  onGen := @appSub_5

theorem normFacts_release : NormFacts where
  minExt := @existsChainIsChain
  transport := @PointHyperplaneModel.nullCondition_6
  nullCompat := @ZModSubAppLeComapData.NullCondition.topBoxCondition
  restrict := @eqvEqUniv
  jEq := @SubAppZModLeComapData.zModEq
  fix := @existsZModFix
  split := @topDistIdentity
  fixSplit := @fixFix
  homTop := @SubmoduleSystem.Hom.appEqTop
  genMono := @FiniteMassSubmoduleSystem.impMonoSubset
  toHom := @subIdentity_55
  appSup := @FiniteMassSubmoduleSystem.appIdentity_14
  appCol := @SubmoduleSystem.Hom.appIdentity_6

/-- With our `existsChainIsChain_of` and `subIdentity_55_of`. -/
theorem normFacts_ours : NormFacts :=
  { normFacts_release with
    minExt := by intros; apply existsChainIsChain_of minFacts_release <;> assumption
    toHom := by intros; apply subIdentity_55_of homFacts_release <;> assumption }

theorem flagFacts_release : FlagFacts where
  low := OwnAbc.S07R18Sig.lowFacts_release
  flat := @PerfectRingInfiniteTheory.outPrimeEq_2
  boxComm := @RadialMetricAction.boxMidIdentityEq
  shiftEquiv := @PerfectRingInfiniteTheory.valuationSubringIdentity_12
  shiftMean := @PerfectRingInfiniteTheory.valuationSubringEqZero_3
  shiftHQ := @PerfectRingInfiniteTheory.matrixNonpos_3
  shiftBal := @PerfectRingInfiniteTheory.valuationSubringEqMatrix
  opp := @PerfectRingInfiniteTheory.eqOrNeElim
  bBal := @PerfectRingInfiniteTheory.zModMatrix_5
  bPair := @PerfectRingInfiniteTheory.matrixIdentity_355
  pairF1 := @ZModTailDistSigData.matrixIdentity_201
  distSq := @RadialMetricAction.integrableOnEqIoi
  radSmul := @RadialMetricAction.valuationIdentity_3
  pairSmul := @RadialMetricAction.matrixIdentity_2
  radLax := @matrixIdentityLipschitzWithEq
  radF := @PointHyperplaneModel.powIdentity_12
  hBal := @PerfectRingInfiniteTheory.zModEqZero_5
  coordE := @finsuppLapplyIdentity_2
  shiftE := @zModIdentity_10
  shiftCoord := @finsuppLapplyIdentity
  evGt := @eventuallyGtAtTopMono
  fRestr := @PointHyperplaneModel.coeffIdentity_10
  hRestr := @PointHyperplaneModel.finrankBoundIdentity_2
  split := @topDistIdentity
  transport := @PointHyperplaneModel.nullCondition_6

theorem towerModelFacts_release : TowerModelFacts where
  dEq := @ZModSubAppLeComapData.zModEq
  hEquiv := @Top.TowerConstantsImpl.hyperfilterLowSignIdentityEq
  meanLax := @matrixAntisymmEq
  opp := @Top.TowerConstantsImpl.topInProof
  orth := @Top.TowerConstantsImpl.matrixIdentity_283
  hypSum := @Top.TowerConstantsImpl.matrixEqLinearMap_3
  dAdd := @Top.TowerConstantsImpl.matrixIdentityTransLeEq
  coordE := @finsuppLapplyIdentity_2

theorem towerFacts_release : TowerFacts where
  fix := @existsZModFix
  sumEquiv := @Top.toLinearMapIdentity_3
  stabB := @Top.toLinearMapEqB
  ultra := @FiniteMassSubmoduleSystem.subGt
  glue := @Top.filterEqIdealInclusion
  stabEv := @Top.gMembership_12
  massLax := @FiniteMassSubmoduleSystem.LaxHom.eNNRealLeMetric
  germ := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.clsIdentity
  actLim := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.srcEqLim
  limGerm := @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.limsupCongrMonoEq
  boxAct := @FiniteMassSubmoduleSystem.coneIdentity

theorem complFacts_release : ComplFacts where
  tower := @Top.existsWittVectorTruncate
  model := @Top.TowerConstantsImpl.smulEqLowGt
  split := @Top.TowerConstantsImpl.comapBound
  balAll := @Top.eqOrNeFix
  balMap := @matrixIdentity_36
  transport := @PointHyperplaneModel.nullCondition_6
  compatSymm := @PointHyperplaneModel.Compatible.symm

/-- With our tower datum and tower model. -/
theorem complFacts_ours : ComplFacts :=
  { complFacts_release with
    tower := by intros; apply existsWittVectorTruncate_of towerFacts_release <;> assumption
    model := by intros; apply smulEqLowGt_of towerModelFacts_release <;> assumption }

/-! ## Imported versions of the four constructions (release leaves plugged into our layers) -/

theorem logBound_8_imp {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ)
    (S : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) : ∃ T, Nonempty (ArithmeticCondition_19 ι S T) :=
  logBound_8_of shiftFacts_release ι S

theorem logBound_8_imp_all {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ)
    (S : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) : ∃ T, Nonempty (ArithmeticCondition_19 ι S T) :=
  logBound_8_of shiftFacts_ours ι S

theorem existsNullCondition_5_imp {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (O : FamIsClosedIInterData K (eventuallyFixingGL p)) {ι : Type} (𝒢 : ι → PointHyperplaneModel O.a)
    (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) :
    ∃ (O₁ O₀ : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O₁.a)
      (j : SubAppZModLeComapData O₀.a O₁.a) (𝒢₀ : ι → PointHyperplaneModel O₀.a),
      SublatticeMemMemIsComplData O₀.a ∧ ∀ i, d.NullCondition (𝒢 i) ((𝒢₀ i).topNullCondition j) :=
  existsNullCondition_5_of normFacts_release O 𝒢 h

theorem existsNullCondition_5_imp_all {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (O : FamIsClosedIInterData K (eventuallyFixingGL p)) {ι : Type} (𝒢 : ι → PointHyperplaneModel O.a)
    (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) :
    ∃ (O₁ O₀ : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O₁.a)
      (j : SubAppZModLeComapData O₀.a O₁.a) (𝒢₀ : ι → PointHyperplaneModel O₀.a),
      SublatticeMemMemIsComplData O₀.a ∧ ∀ i, d.NullCondition (𝒢 i) ((𝒢₀ i).topNullCondition j) :=
  existsNullCondition_5_of normFacts_ours O 𝒢 h

theorem existsNullCondition_3_imp {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (Q : SubDegLowFlagData O.a) (hQ : Q.AtTopHQCondition) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a)
      (P : PointHyperplaneModel O'.a), (∀ v ≠ 0, P.F v = d.linearMapIff (Q.F v)) ∧
      ∀ G : PointHyperplaneModel O.a, Q.AtTopCondition_3 G →
        ∃ G' : PointHyperplaneModel O'.a, d.NullCondition G G' ∧ PointHyperplaneModel.Compatible G' P :=
  existsNullCondition_3_of complFacts_release O Q hQ

theorem existsNullCondition_3_imp_all {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (Q : SubDegLowFlagData O.a) (hQ : Q.AtTopHQCondition) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a)
      (P : PointHyperplaneModel O'.a), (∀ v ≠ 0, P.F v = d.linearMapIff (Q.F v)) ∧
      ∀ G : PointHyperplaneModel O.a, Q.AtTopCondition_3 G →
        ∃ G' : PointHyperplaneModel O'.a, d.NullCondition G G' ∧ PointHyperplaneModel.Compatible G' P :=
  existsNullCondition_3_of complFacts_ours O Q hQ

section
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a}

theorem appBound_imp (Φ : ZModTailDistSigData X 0) (hM : M.mass = 1) (hb : radius Φ.fromBlocksIdentity ^ 2 ≤ X.S ^ 2 / 2)
    {a' : Action (eventuallyFixingGL p) N} (c : ZModSubAppLeComapData (a.comp (valuationEqOne_7 p succSuccInjective)) a')
    {b' : N.F} (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom Φ.b b') (hb' : ∀ g, a'.smul g b' = b') :
    ∃ Q : SubDegLowFlagData a', (∀ v, Q.F v = c.linearMapIff (Φ.H v) ⊞₂ b') ∧ Q.AtTopHQCondition ∧
      (p ^ 2 + 1) * radius (Q.F (e p 0)) ^ 2 ≤ matrixInProof_54 (fun s => Q.F (pointVector s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.linearMapIff (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : PointHyperplaneModel a, Φ.AtTopCondition_3 G 0 → ∃ G' : PointHyperplaneModel a',
        c.NullCondition (G.finrankBound succSuccInjective) G' ∧ Q.AtTopCondition_3 G' :=
  appBound_of Φ hM flagFacts_release hb c hc hb'

end

/-! ## Partner existence with the round-19 layers -/

/-- Round 18's `PartnerFacts` with the four constructions replaced by our layers (release leaves below them; the tail
signature as in the release). -/
theorem partnerFacts_r19 : OwnAbc.S07R18Sig.PartnerFacts :=
  { OwnAbc.S07R18Sig.partnerFacts_release with
    shift := by intros; apply logBound_8_of shiftFacts_release <;> assumption
    normal := by intros; apply existsNullCondition_5_of normFacts_ours <;> assumption
    shiftFam := by intros; apply appBound_of _ ‹_› flagFacts_release <;> assumption
    extend := by intros; apply existsNullCondition_3_of complFacts_ours <;> assumption }

/-- Every layer of rounds 18 and 19 ours (round 18's tail signature and ultrapower too). -/
theorem partnerFacts_all : OwnAbc.S07R18Sig.PartnerFacts :=
  { OwnAbc.S07R18Sig.partnerFacts_ours with
    shift := by intros; apply logBound_8_of shiftFacts_ours <;> assumption
    normal := by intros; apply existsNullCondition_5_of normFacts_ours <;> assumption
    shiftFam := by intros; apply appBound_of _ ‹_› flagFacts_release <;> assumption
    extend := by intros; apply existsNullCondition_3_of complFacts_ours <;> assumption }

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem algebraMapEqIsUnit_imp19 (O : FamIsClosedIInterData K (eventuallyFixingGL p)) {ι : Type} [Fintype ι]
    (𝒢 : ι → PointHyperplaneModel O.a) (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a)
      (𝒢' : ι → PointHyperplaneModel O'.a) (P : PointHyperplaneModel O'.a),
      (∀ i, d.NullCondition (𝒢 i) (𝒢' i)) ∧ (∀ i, Compatible (𝒢' i) P) ∧ ExpSymCondition (𝒢' i₀) P :=
  OwnAbc.S07R18Sig.algebraMapEqIsUnit_of partnerFacts_r19 O 𝒢 h i₀

theorem algebraMapEqIsUnit_imp_all19 (O : FamIsClosedIInterData K (eventuallyFixingGL p)) {ι : Type} [Fintype ι]
    (𝒢 : ι → PointHyperplaneModel O.a) (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a)
      (𝒢' : ι → PointHyperplaneModel O'.a) (P : PointHyperplaneModel O'.a),
      (∀ i, d.NullCondition (𝒢 i) (𝒢' i)) ∧ (∀ i, Compatible (𝒢' i) P) ∧ ExpSymCondition (𝒢' i₀) P :=
  OwnAbc.S07R18Sig.algebraMapEqIsUnit_of partnerFacts_all O 𝒢 h i₀

end OwnAbc.S07R19Part

/-! # Audit: strict direct citations (ours = empty list), beyond-vocabulary counts (ours = 0), axioms -/
open OwnAbc.S07R19Part in
#r19_direct2 logBound_8_of filt_ext zornMin existsPreorderLift_of existsChainIsChain_of subIdentity_55_of
  existsNullCondition_5_of appBound_of existsNullCondition_3_of smulEqLowGt_of fdA existsWittVectorTruncate_of
open OwnAbc.S07R19Part in
#r19_rows logBound_8_of existsPreorderLift_of existsChainIsChain_of subIdentity_55_of existsNullCondition_5_of
  appBound_of existsNullCondition_3_of smulEqLowGt_of fdA existsWittVectorTruncate_of
#print axioms OwnAbc.S07R19Part.logBound_8_of
#print axioms OwnAbc.S07R19Part.existsNullCondition_5_of
#print axioms OwnAbc.S07R19Part.appBound_of
#print axioms OwnAbc.S07R19Part.existsNullCondition_3_of
#print axioms OwnAbc.S07R19Part.algebraMapEqIsUnit_imp_all19

/-! # Sizes: release vs imported versions (release leaves plugged into our layers; closures without projections) -/
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry OwnAbc.S07R19Part in
#r19_rows logBound_8 logBound_8_imp logBound_8_imp_all existsNullCondition_5 existsNullCondition_5_imp
  existsNullCondition_5_imp_all ZModTailDistSigData.appBound appBound_imp SubDegLowFlagData.existsNullCondition_3
  existsNullCondition_3_imp existsNullCondition_3_imp_all algebraMapEqIsUnit OwnAbc.S07R18Sig.algebraMapEqIsUnit_imp
  OwnAbc.S07R18Sig.algebraMapEqIsUnit_imp_all algebraMapEqIsUnit_imp19 algebraMapEqIsUnit_imp_all19

/-! # Outside the core: core18, then core18 + the opposite construction + the ultraproduct -/
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry OwnAbc.S07R19Part in
#r19_block tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54 |
  logBound_8_imp_all existsNullCondition_5_imp_all appBound_imp existsNullCondition_3_imp_all
  OwnAbc.S07R18Sig.algebraMapEqIsUnit_imp_all algebraMapEqIsUnit_imp_all19
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry OwnAbc.S07R19Part in
#r19_block tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54
  FiniteMassSubmoduleSystem.existsSub existsSubGtCls |
  logBound_8_imp_all existsNullCondition_5_imp_all appBound_imp existsNullCondition_3_imp_all
  OwnAbc.S07R18Sig.algebraMapEqIsUnit_imp_all algebraMapEqIsUnit_imp_all19

/-! # The leaves still imported under the new layers, outside core18 + `existsSub` + `existsSubGtCls` -/
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry PerfectRingInfiniteTheory OwnAbc.S07R19Part in
#r19_block tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54
  FiniteMassSubmoduleSystem.existsSub existsSubGtCls |
  BiInfCongrLeRecTheory.isCoprimeIdentity UltrafilterExtSrcClsData.limIdentity_5
  tendstoGt_37 FiniteMassSubmoduleSystem.toRingHomEqAlgebraMap appSub_5 eqvEqUniv fixFix topDistIdentity
  ZModSubAppLeComapData.NullCondition.topBoxCondition
  outPrimeEq_2 valuationSubringEqMatrix matrixBound_34 matrixNonpos_3 valuationSubringEqZero_3
  Top.toLinearMapIdentity_3 Top.filterEqIdealInclusion Top.TowerConstantsImpl.matrixEqLinearMap_3
  Top.TowerConstantsImpl.hyperfilterLowSignIdentityEq Top.TowerConstantsImpl.topInProof
  Top.TowerConstantsImpl.comapBound Top.eqOrNeFix
