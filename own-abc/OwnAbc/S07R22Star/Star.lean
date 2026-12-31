import OwnAbc.Audit
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower

/-!
# Step 7 round 22: the domination step under `castGtNeSec` — the star collapse and the star calculus

Plain math: `research/step7-core/round22/star-memo.md`.

* (A) `Star.hLMono_of` (`HLFacts`), `Star.hLMonoFibreGt_of`: a weighted star of a top-place family collapses onto one
  point. Glue: representation families are exact (`rangeConditionGt`), atomless families are `p^{-j}`-limits of
  representation families (`stepLePow`), general families are limits of atomless ones (`existsSub_4`). Ours (no release
  theorem): `fibreData_mono`, `fibreData_of_approx` (the `ε → 0` limit), `nonpos_of_forall`.
* (B) `Star.cardIdentity65_of` (`Card65Facts`): for a weighted projective model, `ω·F(v) ⊞ y_v` splits as the
  top-place "setoid" part plus `½V`; the setoid star collapses (A), `V` leaves with weight `|N|ω/2`.
* (C) `Star.h0SmulApply_of` (`StepFacts`), `Star.toNNRealGt2_of` (`StepsFacts`), `Star.realUniv_of`
  (`DensityFacts`; `measurableLtMul'` ours, Mathlib only): indicator step → step weights → all bounded weights.
* (D) `Star.spanUnivGtAdd_of` (`SpanFacts`), `Star.distCardLeAntisymmGt_of` (`LaxFacts`).
* (E) `Call.constCountableGe'`: the call-function inversion, **Mathlib only** (0 release theorems).
* (F) `Star.stepEqOnePoint_of` (`RealizeFacts`): the realization step (no classical source) — three opposite
  filtrations plus the Frobenius place condition give an `SL₂(K)`-representation; `emb_zero`, `emb_one` ours.
* `Plug`: Facts discharged by release leaves (every field listed), drop-ins `hLMonoFibreGt'`, `cardIdentity65'`,
  `cardIdentity65Deep`, `h0SmulApply'`, `toNNRealGt2'`, `realUniv'`, `spanUnivGtAdd'`, `distCardLeAntisymmGt'`,
  `constCountableGe''`, `stepEqOnePoint'`.
Every `*_of` cites 0 release theorems (strict check) — `audit-output.txt`. Tools copied from round 21 (`#r22*`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Measurement tools (rounds 18–21, copied) -/
set_option linter.unusedVariables false

/-! ## Measurement tools (rounds 18–20, copied) -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
open Lean Meta Elab Command

namespace OwnAbc.S07R22Star.Tools

/-- Release or local constant (Mathlib/core are pruned: they never mention release constants). -/
def walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

/-- Round-3 counting convention: repository theorems, projections / internal / equation lemmas excluded. -/
def isRepoThm (env : Environment) (n : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? n | return false
  unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do return false
  match env.find? n with
  | some (.thmInfo _) =>
    return !(n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
      env.isProjectionFn n)
  | _ => return false

/-- Bundles walked projection-aware: bundle constant ↦ its field proofs (constructor arguments). -/
def bundleFields (env : Environment) (b : Name) : Array Name := Id.run do
  let some ci := env.find? b | return #[]
  let some v := ci.value? (allowOpaque := true) | return #[]
  let args := v.getAppArgs
  let some (.ctorInfo cv) := (v.getAppFn.constName?).bind env.find? | return #[]
  let mut out : Array Name := #[]
  for a in args[cv.numParams:] do
    out := out.push (a.getAppFn.constName?.getD `_nonconst)
  return out

/-- Constants of `e`, except that `S.fᵢ b` (projection function or primitive projection) for a bundle `b` contributes
the field proof `fᵢ` instead of `b`. Memoized on visited subterms. -/
partial def awareConsts (env : Environment) (bundles : NameMap (Array Name)) (e : Expr) :
    StateM (Std.HashSet Expr × NameSet) Unit := do
  if (← get).1.contains e then return
  modify fun (v, s) => (v.insert e, s)
  match e with
  | .const n _ => modify fun (v, s) => (v, s.insert n)
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if let .const f _ := fn then
      if let some info := env.getProjectionFnInfo? f then
        if h : info.numParams < args.size then
          if let .const b _ := args[info.numParams] then
            if let some fs := bundles.find? b then
              if h2 : info.i < fs.size then
                modify fun (v, s) => (v, (s.insert f).insert fs[info.i])
                for j in [0:args.size] do
                  if j != info.numParams then awareConsts env bundles args[j]!
                return
    awareConsts env bundles fn
    for a in args do awareConsts env bundles a
  | .proj _ i b =>
    if let .const bn _ := b then
      if let some fs := bundles.find? bn then
        if h : i < fs.size then
          modify fun (v, s) => (v, s.insert fs[i])
          return
    awareConsts env bundles b
  | .lam _ t b _ => awareConsts env bundles t; awareConsts env bundles b
  | .forallE _ t b _ => awareConsts env bundles t; awareConsts env bundles b
  | .letE _ t v b _ => awareConsts env bundles t; awareConsts env bundles v; awareConsts env bundles b
  | .mdata _ b => awareConsts env bundles b
  | _ => pure ()

def childrenOf (env : Environment) (bundles : NameMap (Array Name)) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then
    let vs := v.getUsedConstants
    if !bundles.isEmpty && vs.any (bundles.contains ·) then
      let ((), (_, s)) := (awareConsts env bundles v).run ({}, {})
      out := out ++ s.toArray
    else out := out ++ vs
  return out

/-- Closure with substitution (`a` walked as `a'`), blocking, and projection-aware bundles; children cached. -/
def closure (env : Environment) (cache : NameMap (Array Name)) (bundles : NameMap (Array Name))
    (subst : NameMap Name) (block : NameSet) (roots : Array Name) : NameSet × NameMap (Array Name) := Id.run do
  let mut cache := cache
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n0 := stack.back!
    stack := stack.pop
    let n := (subst.find? n0).getD n0
    if seen.contains n || block.contains n then continue
    seen := seen.insert n
    unless walkable env n do continue
    let cs ← match cache.find? n with
      | some v => pure v
      | none => pure (childrenOf env bundles n)
    cache := cache.insert n cs
    for d in cs do
      unless seen.contains d do stack := stack.push d
  return (seen, cache)

/-- Statement vocabulary (plain closure of the type's constants, constructors included). -/
def vocab (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  let mut seen : NameSet := {}
  let mut stack : Array Name := ci.type.getUsedConstants
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless walkable env n do continue
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
      if let .inductInfo iv := ci then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return seen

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

end OwnAbc.S07R22Star.Tools

open OwnAbc.S07R22Star.Tools in
syntax r22Pair := ident " => " ident

open OwnAbc.S07R22Star.Tools in
/-- `#b18[!] targets with a => a', … block b … bundle B … watch x … [add r …]`: (`add`: extra roots, the parts
of a blocked bundle that the target reads) for each target, the closure (substituted, blocked,
projection-aware through the `bundle`s), its size beyond the target's statement vocabulary, the readers of each bundle
with the fields they read, and (with `!`) how many of the beyond-vocabulary theorems each direct constituent of the
target's proof reaches (private helpers expanded one level). Substitutions are type-checked (`isDefEq`). -/
elab "#r22" att:("!")? ppSpace ts:ident* " with " ps:r22Pair,* " block " bs:ident* " bundle " bus:ident*
    " watch " ws:ident* xs:(" add " ident*)? : command => do
  let env ← getEnv
  let mut sm : NameMap Name := {}
  for p in ps.getElems do
    let a ← resolve p.raw[0]
    let a' ← resolve p.raw[2]
    let some ca := env.find? a | throwError "?"
    let some ca' := env.find? a' | throwError "?"
    unless ← liftTermElabM (Meta.isDefEq ca.type ca'.type) do
      throwError "substitution {a} => {a'}: types differ"
    sm := sm.insert a a'
  let mut bl : NameSet := {}
  for b in bs do bl := bl.insert (← resolve b)
  let mut bun : NameMap (Array Name) := {}
  for b in bus do
    let bn ← resolve b
    bun := bun.insert bn (bundleFields env bn)
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for t in ts do
    let cn ← resolve t
    let mut rts : Array Name := #[cn]
    if let some xs := xs then
      for x in xs.raw[1].getArgs do rts := rts.push (← resolve x)
    let (cl, c1) := closure env cache bun sm bl rts
    cache := c1
    let all := thmsOf env cl
    let V := vocab env cn
    let mut ex : NameSet := {}
    for n in all do
      unless V.contains n do ex := ex.insert n
    lines := lines.push s!"{cn}: closure {all.size}; beyond vocabulary {ex.size}"
    -- bundle readers
    for (b, fs) in bun do
      let mut rd : Array String := #[]
      for m in cl do
        if let some ci := env.find? m then
          if let some v := ci.value? (allowOpaque := true) then
            if v.getUsedConstants.contains b then
              let ((), (_, s)) := (awareConsts env bun v).run ({}, {})
              let read := fs.filter (s.contains ·)
              rd := rd.push s!"{m} reads {read.toList}{if s.contains b then " +WHOLE" else ""}"
      lines := lines.push s!"  readers of {b}: {rd.toList}"
      lines := lines.push s!"  {b} in closure: {cl.contains b}; fields in closure: {(fs.filter (cl.contains ·)).toList}"
    for w in ws do
      let wn ← resolve w
      let mut rd : Array Name := #[]
      for m in cl do
        if (childrenOf env bun m).contains wn then rd := rd.push m
      lines := lines.push s!"  {wn} in closure: {cl.contains wn}; named by: {rd.toList}"
    if att.isSome then
      let some ci := env.find? cn | continue
      let direct := ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let mut roots : Array Name := #[]
      for x in direct do
        let x' := (sm.find? x).getD x
        if (x'.toString.splitOn "_private").length > 1 then
          for y in childrenOf env bun x' do roots := roots.push y
        roots := roots.push x
      let mut rows : Array (Nat × Name) := #[]
      let mut done : NameSet := {}
      for x in roots do
        if done.contains x || x == cn then continue
        done := done.insert x
        let (clx, c2) := closure env cache bun sm bl #[x]
        cache := c2
        let mut k := 0
        for m in thmsOf env clx do
          if ex.contains m then k := k + 1
        if k ≥ 15 then rows := rows.push (k, (sm.find? x).getD x)
      let sorted := rows.qsort (fun a b => a.1 > b.1)
      lines := lines.push s!"  constituents (beyond-vocabulary theorems reached, ≥ 15): {(sorted.toList.take 16).map fun r => s!"{r.2} {r.1}"}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open OwnAbc.S07R22Star.Tools in
/-- `#r22_p c …`: plain closure / beyond vocabulary, with the first beyond-vocabulary names. -/
elab "#r22_p " ts:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for t in ts do
    let cn ← resolve t
    let (cl, c1) := closure env cache {} {} {} #[cn]
    cache := c1
    let all := thmsOf env cl
    let V := vocab env cn
    let ex := (all.toArray.filter (!V.contains ·)).qsort (·.toString < ·.toString)
    lines := lines.push s!"{cn}: closure {all.size}; vocabulary {(thmsOf env V).size}; beyond {ex.size}: {ex.toList.take 30}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

/-- `#r22_direct2 c …`: release theorems cited directly by the local closure of `c` (strict check of round 17:
equation lemmas, projections, instances and internal names skipped). Ours = the empty list. -/
elab "#r22_direct2 " ids:ident* : command => do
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
    logInfo m!"{c}: release theorems cited directly (strict) {thms.size}: {(thms.qsort (·.toString < ·.toString)).toList}"


open OwnAbc.S07R22Star.Tools in
/-- `#r22_deps c | core₁ …`: the repository theorems cited directly by `c` (private helpers of `c` expanded one level),
each with its closure, its part outside the core C, and its own part (outside C and the other citations); then
`c` outside C ∪ (all citations). -/
elab "#r22_deps " c:ident " | " cs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut C : NameSet := {}
  for x in cs do
    let (cl, c1) := closure env cache {} {} {} #[← resolve x]
    cache := c1
    for n in thmsOf env cl do C := C.insert n
  let cn ← resolve c
  let (clc, c0) := closure env cache {} {} {} #[cn]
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
      for e in childrenOf env {} d do todo := todo.push e
      continue
    if let some (.thmInfo _) := env.find? d then
      unless env.isProjectionFn d do deps := deps.push d
  let mut sets : Array NameSet := #[]
  let mut full : Array Nat := #[]
  for d in deps do
    let (cl, c1) := closure env cache {} {} {} #[d]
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

open OwnAbc.S07R22Star.Tools in
/-- `#r22_block core₁ … | t₁ …`: with C = ∪ closure(coreᵢ): each target's closure and its part outside C; the
union and pairwise intersections outside C; the part shared by ≥ 2 targets; each target's own part (outside C and the
other targets). -/
elab "#r22_block " cs:ident* " | " ts:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut C : NameSet := {}
  let mut cn : Array Name := #[]
  for c in cs do
    let c' ← resolve c
    cn := cn.push c'
    let (cl, c1) := closure env cache {} {} {} #[c']
    cache := c1
    for n in thmsOf env cl do C := C.insert n
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  let mut lines : Array String := #[s!"core ∪{cn.toList}: {C.size}"]
  for t in ts do
    let t' ← resolve t
    let (cl, c1) := closure env cache {} {} {} #[t']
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

open OwnAbc.S07R22Star.Tools in
end

/-! ## (A) `hLMono`: the star of a top-place family collapses onto one point -/
namespace OwnAbc.S07R22Star.Star
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open OnePointFlagTheory

/-- Inputs of the private release lemma `hLMono` (`SL2Representations/HLMonoFibreGt.lean`). -/
structure HLFacts : Prop where
  /-- (ultraproduct) a top-place family of mass 1 is, up to a rank-preserving embedding, `ε`-close to an
  atomless top-place family; the `∞`-condition is transported -/
  existsSub : type_of% @OnePointTopPlaceData.existsSub_4
  /-- (realization) an atomless top-place family is `(3/2)√mass/p^j`-close on `P¹(F_p)` to `p^{-j}` times the
  weight-filtration family `s ↦ ρ(g_s)·W` of an `SL₂(K)`-representation `S`, which preserves every `∞`-admissible `y` -/
  realize : type_of% @OnePointTopPlaceData.stepLePow
  /-- (representations) for an `SL₂(K)`-representation family the star identity is exact -/
  rep : type_of% @SpecialLinearGroupSubalgebraEndOne.rangeConditionGt
  repPar : type_of% @SpecialLinearGroupSubalgebraEndOne.matrixIdentityStab
  repOpp : type_of% @SpecialLinearGroupSubalgebraEndOne.valuationSub
  oppIff : type_of% @L2Filtration.IsOpposite.iffStepAddComm.{0}
  /-- Lipschitz bookkeeping: an exact identity for `L'` gives an `ε`-identity for an `ε`-close `L` -/
  approx : type_of% @OnePointFibreZModFibreData.approx
  /-- rescaling by `p^{-j}` (Frobenius homogeneity of `onePointZMod_7`, `onePointZMod_14`) -/
  rescale : type_of% @OnePointFibreZModFibreData.smulSmulMulInv
  /-- transport along a rank-preserving embedding (isometry of the filtration cones) -/
  transport : type_of% @IsHomogeneousSubalgebraCondition.appOnePoint_2

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

/-- `OnePointFibreZModFibreData.mono` (ours, structure projections only). -/
theorem fibreData_mono {L : OnePoint K → OneCoordFiltration M} {Y Y' : Set (OneCoordFiltration M)}
    (h : OnePointFibreZModFibreData p L Y) (le : Y' ⊆ Y) : OnePointFibreZModFibreData p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v hv => le (hy v hv), fun y hy => h.par y (le hy)⟩

theorem nonpos_of_forall {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)

/-- `OnePointFibreZModFibreData.algebraMapIdentity_20` (ours, Mathlib only): `ε`-identities for all `ε` give the
exact identity. -/
theorem fibreData_of_approx {L : OnePoint K → OneCoordFiltration M} {Y : Set (OneCoordFiltration M)}
    (h : ∀ ε > 0, IsHomogeneousSubalgebraCondition p L Y ε) : OnePointFibreZModFibreData p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (nonpos_of_forall fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' ne => abs_nonpos_iff.1 (nonpos_of_forall fun ε hε => (h ε hε).par y hy s s' ne)⟩

/-- **`hLMono`** (release proof, inputs as hypotheses): for a top-place family `L` of mass 1, the star identity
holds for every family `y` of `∞`-admissible filtrations. -/
theorem hLMono_of (F : HLFacts) (hM : M.mass = 1) {L : OnePoint K → OneCoordFiltration M}
    (hL : OnePointTopPlaceData p L) : OnePointFibreZModFibreData p L {y | OnePointInftyCondition L y} := by
  -- (i) representation families: the identity is exact
  have rep : ∀ {M' : FiniteMassSubmoduleSystem.{0} K} (S : SpecialLinearGroupSubalgebraEndOne M'),
      OnePointFibreZModFibreData p S.isWeightedHomogeneousIffFilter
        {y | ∀ a, S.DerivationIntermediateFieldCondition (y.step a)} := fun S =>
    ⟨F.rep p S, fun _ hy _ _ ne => have ne' := (onePointEmbedding p).injective.ne ne
      (F.oppIff (F.repOpp S ne')).1 fun a => F.repPar S (hy a) ne'⟩
  -- (ii) atomless top-place families: `p^{-j}`-approximation by representation families, `j → ∞`
  have atomless : ∀ {M' : FiniteMassSubmoduleSystem.{0} K} {L' : OnePoint K → OneCoordFiltration M'},
      OnePointTopPlaceData p L' → OnePointCondition_2 p L' →
        OnePointFibreZModFibreData p L' {y | OnePointInftyCondition L' y} := by
    intro M' L' hL' ha
    refine fibreData_of_approx fun ε hε => ?_
    have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have lim := (tendsto_pow_atTop_atTop_of_one_lt one_lt).const_div_atTop (3 / 2 * √M'.mass)
    obtain ⟨j, hj⟩ := (lim.eventually_le_const hε).exists
    obtain ⟨S, hS, close⟩ := F.realize p hL' ha j
    exact F.approx (F.rescale (fibreData_mono (rep S) hS) j) fun s => (close s).trans hj
  -- (iii) general `L`: pass to an atomless family in a bigger system, and back
  refine fibreData_of_approx fun ε hε => ?_
  obtain ⟨M', φ, hφ, L', hL', ha, close, keep⟩ := F.existsSub p hM hL hε
  have h' : OnePointFibreZModFibreData p L'
      (FiniteMassSubmoduleSystem.mapFiltration φ hφ '' {y | OnePointInftyCondition L y}) :=
    fibreData_mono (atomless hL' ha) (Set.forall_mem_image.2 keep)
  exact F.transport (F.approx (L := fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (L v)) h' close)

/-- **`hLMonoFibreGt`** (release statement): a weighted star of a top-place family plus `∞`-admissible
filtrations collapses onto the single point `onePointZMod_14 C ω s` with weight `onePointZMod_7 C ω`. -/
theorem hLMonoFibreGt_of (F : HLFacts) (hM : M.mass = 1) {L : OnePoint K → OneCoordFiltration M}
    (hL : OnePointTopPlaceData p L) (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → OneCoordFiltration M)
    (hy : ∀ v ∈ C, OnePointInftyCondition L (y (onePointEmbedding p v))) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (onePointEmbedding p v) = ω v) (s : OnePoint (ZMod p)) :
    frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • L v ⊞₂ y v) (onePointEmbedding p s) =
      onePointZMod_7 C ω • L (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂
        frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s) :=
  (hLMono_of F hM hL).fibre C y hy ω w hw s

end OwnAbc.S07R22Star.Star

/-! ## (B) `cardIdentity_65`: the star of point filtrations of a model collapses onto the trace point -/
namespace OwnAbc.S07R22Star.Star
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open OnePointMeasurableRealToNNRealTheory

/-- Inputs of `OnePointMeasurableRealToNNRealTheory.cardIdentity_65`. -/
structure Card65Facts : Prop where
  /-- the collapse for top-place families (§A) -/
  collapse : type_of% @hLMonoFibreGt
  mass1 : type_of% @OnePointMeasurableRealToNNRealTheory.matrixIdentity_7
  /-- the "setoid" (trace-free) parts `½(F(s) ⊞ H(s))` of an indicator weight form a top-place family -/
  topPlace : type_of% @OnePointMeasurableRealToNNRealTheory.setoidGt
  inftyCond : type_of% @OnePointMeasurableRealToNNRealTheory.ElimInrCondition_2.setoidGt_2
  /-- the common part `V = F(e₀) ⊞ F(e₁)` and its opposite `V'` -/
  opp : type_of% @OnePointMeasurableRealToNNRealTheory.zeroNeOneSub
  halves : type_of% @OnePointMeasurableRealToNNRealTheory.setoidIdentity_2
  parCommon : type_of% @OnePointMeasurableRealToNNRealTheory.ElimInrCondition_2.setoidInProof_7
  parSetoid : type_of% @OnePointMeasurableRealToNNRealTheory.setoidInProof_7
  parFib : type_of% @OnePointMeasurableRealToNNRealTheory.invFunCard
  parBox : type_of% @IdealIndRenameBindData.box.{0}
  parSmul : type_of% @IdealIndRenameBindData.smul.{0}
  /-- the common part leaves the star with total weight `|N|·c` -/
  commonOut : type_of% @OnePointMeasurableRealToNNRealTheory.cardIdentity_36
  swap : type_of% @OnePointMeasurableRealToNNRealTheory.elimHyEq
  traceLe : type_of% @sumBound_6
  congrFib : type_of% @OnePointMeasurableRealToNNRealTheory.memMapInvFunEq
  invFun : type_of% @OnePointMeasurableRealToNNRealTheory.invFunEqU
  smulBox : type_of% @boxIdentity.{0}
  boxComm : type_of% @boxMidIdentityEq.{0}
  addSmul : type_of% @addIdentity_28

/-- **`cardIdentity_65`** (release proof, inputs as hypotheses). -/
theorem cardIdentity65_of (F : Card65Facts) {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}
    {B : WeightedProjectiveModel p M} {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) {I : Set ℝ}
    (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ElimInrCondition_2 B γ (y v)) (s : OnePoint (ZMod p)) :
    fibZMod p N (fun v => ω • natDegreeNeEval B γ v ⊞₂ y v) s =
      ((N.card * ω - onePointZMod_10 N ω) / 2) • V B γ ⊞₂
        onePointZMod_10 N ω • natDegreeNeEval B γ (existsMatrixTrace N ω s) ⊞₂ fibZMod p N y s := by
  have o := F.opp B hγ
  have par := fun v => (F.parSetoid B hγ hγ v).1
  have parY := fun v hv => F.parCommon hγ (hy v hv)
  have split : ∀ (c : ℝ≥0) v, c • natDegreeNeEval B γ v = c • setoidInProof B γ v ⊞₂ (c / 2) • V B γ :=
    fun c v => by rw [← (F.halves B hγ v).1, F.smulBox, ← mul_smul, mul_one_div]
  have sep : ∀ v ∈ N, ω • natDegreeNeEval B γ v ⊞₂ y v = ω • setoidInProof B γ v ⊞₂ y v ⊞₂ (ω / 2) • V B γ :=
    fun v hv => by rw [split, F.swap o (F.parSmul (par v) ω) (parY v hv)]
  have S : fibZMod p N (fun v => ω • setoidInProof B γ v ⊞₂ y v) s =
      onePointZMod_10 N ω • setoidInProof B γ (existsMatrixTrace N ω s) ⊞₂ fibZMod p N y s := by
    have := F.collapse p (F.mass1 B) (F.topPlace hγ hI) N (fun v => y (Function.invFun (onePointEmbedding p) v))
      (fun v hv => by
        show OnePointInftyCondition _ (y (Function.invFun (onePointEmbedding p) (onePointEmbedding p v)))
        rw [F.invFun]
        exact F.inftyCond hγ (hy v hv)) (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
    beta_reduce at this
    rw [F.invFun] at this
    exact this
  have weights : onePointZMod_10 N ω / 2 + (N.card * ω - onePointZMod_10 N ω) / 2 = N.card * (ω / 2) := by
    rw [← add_div, add_tsub_cancel_of_le ((F.traceLe N fun _ => ω).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])),
      mul_div_assoc]
  rw [F.congrFib N s sep, F.commonOut N s o fun v hv => F.parBox o (F.parSmul (par v) ω) (parY v hv), S,
    ← F.swap o (F.parSmul (par _) _) (F.parFib N s o parY), split, F.boxComm (_ • V B γ), F.addSmul, weights]

end OwnAbc.S07R22Star.Star

/-! ## (C) the star calculus: indicator steps, step weights, all bounded weights -/
namespace OwnAbc.S07R22Star.Star
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open OnePointMeasurableRealToNNRealTheory

/-- Inputs of `AevalIdentityCondition_3.h0SmulApply` (adding one indicator step `ω·1_I·μ` to a weight `γ'` with
disjoint support for which the star identity holds). -/
structure StepFacts : Prop where
  /-- the indicator step: collapse onto the trace point (§B) -/
  card65 : type_of% @OnePointMeasurableRealToNNRealTheory.cardIdentity_65
  /-- the explicit right-hand side for an indicator step -/
  indicatorRhs : type_of% @aevalIdentityIdentity_90
  /-- the right-hand side is additive on disjoint supports -/
  rhsAdd : type_of% @mulEqSubringIdentity
  rhsParts : type_of% @completionIdentityGt_2
  rhsMem : type_of% @SignIdentityWittVectorCondition.zModIff
  /-- point filtrations of a model: additive and homogeneous in the weight -/
  fAdd : type_of% @WeightedProjectiveModel.addIdentity_13
  fSmul : type_of% @WeightedProjectiveModel.smulEq
  /-- the commuting family of `onePointZMod_30 B σ` and its associativity for `⊞₂` -/
  commute : type_of% @topExacts
  commuteMem : type_of% @RadialMetricAction.CommuteMvPolynomialCondition.zModIff
  assoc : type_of% @AlgebraMapCondition_3.elimInProof
  atTop : type_of% @AlgebraMapCondition_3.comapBoundZeroLeOneLe
  succAtTop : type_of% @exactsInProof_2
  succFib : type_of% @WeightedProjectiveModel.succCondition
  /-- positivity of pairings (the successor cone is on the positive side of every `F`, `H`) -/
  disjPos : type_of% @matrixIdentityBox_2
  succPos : type_of% @matrixIdentityBox
  posBox : type_of% @OnePointMeasurableRealToNNRealTheory.ElimInrCondition_2.box
  congrFib : type_of% @OnePointMeasurableRealToNNRealTheory.memMapInvFunEq
  bddSmul : type_of% @IsBoundedWeight.smul
  pointNe : type_of% @valueNeZero_5

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}
  (B : WeightedProjectiveModel p M) (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}
  {y : OnePoint (ZMod p) → M.F}

/-- **`AevalIdentityCondition_3.h0SmulApply`** (release proof, inputs as hypotheses). -/
theorem h0SmulApply_of (F : StepFacts) (hy : ∀ v ∈ N, B.SuccCondition (y v)) {I : Set ℝ} (hγ : IsBoundedWeight p γ)
    (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) (hγ' : IsBoundedWeight p γ') (h0 : ∀ μ, γ' μ * γ μ = 0)
    (h : AevalIdentityCondition_3 B N s y γ') : AevalIdentityCondition_3 B N s y (ω • γ + γ') := by
  have h0' : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (γ μ), h0, mul_zero]
  have sep : ∀ v ∈ N, natDegreeNeEval B (ω • γ + γ') v ⊞₂ y v =
      ω • natDegreeNeEval B γ v ⊞₂ (natDegreeNeEval B γ' v ⊞₂ y v) := fun v hv => by
    have mem : ∀ β, IsBoundedWeight p β →
        natDegreeNeEval B β v ∈ AlgebraMapCondition_3 (onePointZMod_30 B fun _ => v) := fun β hβ =>
      F.commuteMem (F.commute B _) (.inr ⟨β, v, hβ, fun _ _ => rfl, rfl⟩)
    rw [OnePointMeasurableRealToNNRealTheory.natDegreeNeEval, F.fAdd B (F.bddSmul hγ ω) hγ' (F.pointNe v), ← F.fSmul B hγ ω (F.pointNe v)]
    exact F.assoc (mem _ (F.bddSmul hγ ω)) (F.atTop (mem _ hγ')) (F.succAtTop (hy v hv) _)
  have parts := F.rhsParts N s (F.bddSmul hγ ω) hγ' h0'
  rw [AevalIdentityCondition_3, F.congrFib N s sep,
    F.card65 hγ hI ω N fun v hv => F.posBox (F.disjPos hγ' hγ h0 v) (F.succPos hγ (hy v hv)), h,
    F.rhsAdd B N s (F.bddSmul hγ ω) hγ' h0', ← algebraMapIdentity, ← F.indicatorRhs B N s hγ hI]
  exact (F.assoc (F.rhsMem B parts.1) (F.atTop (F.rhsMem B parts.2))
    (F.succAtTop ((F.succFib B).fib N y s hy) _)).symm

/-- Inputs of `toNNRealGt_2` (induction over the steps of a step weight). -/
structure StepsFacts : Prop where
  step : type_of% @AevalIdentityCondition_3.h0SmulApply
  base : type_of% @constIndicatorIdentity
  bddId : type_of% @IsBoundedWeight.idImpl
  bddInd : type_of% @IsBoundedWeight.indicatorInProof
  bddSmul : type_of% @IsBoundedWeight.smul
  bddAdd : type_of% @IsBoundedWeight.add
  bddConst : type_of% @IsBoundedWeight.const

/-- **`toNNRealGt_2`** (release proof, inputs as hypotheses): step weights `Σ_{k<n} c_k 1_{κ=k} μ`. -/
theorem toNNRealGt2_of (F : StepsFacts) (hy : ∀ v ∈ N, B.SuccCondition (y v)) {κ : ℝ → ℕ} (hκ : Measurable κ)
    (c : ℕ → ℝ≥0) (n : ℕ) :
    IsBoundedWeight p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      AevalIdentityCondition_3 B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero => simpa using ⟨F.bddConst 0, F.base B N s⟩
  | succ n ih =>
    have ind : IsBoundedWeight p ((κ ⁻¹' {n}).indicator Real.toNNReal) :=
      F.bddInd F.bddId (hκ (measurableSet_singleton n))
    have split : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal + fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    rw [split]
    refine ⟨F.bddAdd (F.bddSmul ind _) ih.1, F.step B N s hy ind rfl _ ih.1 (fun μ => ?_) ih.2⟩
    by_cases h : κ μ < n <;> simp [h, Nat.ne_of_lt]

/-- `measurableLtMul` (ours, Mathlib only): a bounded weight is uniformly `δp`-close on `[1,p)` to a step weight
`κ(μ)·δ·μ` with finitely many steps. -/
theorem measurableLtMul' {p : ℕ} {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
      ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have hδ' : (0 : ℝ) < δ := hδ
  refine ⟨fun μ => ⌊γ μ / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    (hγ.1.coe_nnreal_real.div (measurable_id.const_mul _)).nat_floor, fun μ hμ => ⟨?_, ?_⟩⟩
  · refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    have : (γ μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    gcongr
    exact le_mul_of_one_le_right hδ'.le hμ.1
  · have pos : 0 < δ * μ := mul_pos hδ' (zero_lt_one.trans_le hμ.1)
    have h₁ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (γ μ).coe_nonneg pos.le))
    have h₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ)))
    have h₃ := mul_le_mul_of_nonneg_left hμ.2.le hδ'.le
    beta_reduce
    rw [abs_le]
    constructor <;> linarith

/-- Inputs of `realUniv` (density of step weights; both sides Lipschitz in the weight). -/
structure DensityFacts : Prop where
  steps : type_of% @OnePointMeasurableRealToNNRealTheory.toNNRealGt_2
  lhsLip : type_of% @OnePointMeasurableRealToNNRealTheory.distLeReal
  rhsLip : type_of% @OnePointMeasurableRealToNNRealTheory.distLeCard_10
  fibLip : type_of% @OnePointMeasurableRealToNNRealTheory.distBound_33
  boxLip : type_of% @RadialMetricAction.distBound.{0}
  pointNe : type_of% @valueNeZero_5

/-- **`realUniv`** (release proof, inputs as hypotheses; the step-weight approximation ours). -/
theorem realUniv_of (F : DensityFacts) (hy : ∀ v ∈ N, B.SuccCondition (y v)) (hγ : IsBoundedWeight p γ) :
    AevalIdentityCondition_3 B N s y γ := by
  set R := √(B.m.real Set.univ)
  set C : ℝ := (3 + Fintype.card (OnePoint (ZMod p))) * (N.card * p * R)
  have close : ∀ δ : ℝ≥0, 0 < δ → dist (fibZMod p N (fun v => natDegreeNeEval B γ v ⊞₂ y v) s)
      (aevalIdentity_3 B N s γ ⊞₂ fibZMod p N y s) ≤ δ * C := fun δ hδ => by
    obtain ⟨κ, n, hκ, h⟩ := measurableLtMul' hγ hδ
    obtain ⟨hγ', e⟩ := F.steps B N s hy hκ (fun j => j * δ) n
    set γ' := fun μ : ℝ => if κ μ < n then (κ μ : ℝ≥0) * δ * μ.toNNReal else 0
    have near : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      simpa [γ', (h μ hμ).1, zero_le_one.trans hμ.1] using (h μ hμ).2
    have h₁ : dist (fibZMod p N (fun v => natDegreeNeEval B γ v ⊞₂ y v) s)
        (fibZMod p N (fun v => natDegreeNeEval B γ' v ⊞₂ y v) s) ≤ N.card * (δ * p * R) := by
      rw [← nsmul_eq_mul]
      refine (F.fibLip N s).trans (Finset.sum_le_card_nsmul _ _ _ fun v _ => (F.boxLip _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      exact F.lhsLip B hγ hγ' (F.pointNe v) (by positivity) near
    have h₂ := (F.boxLip (aevalIdentity_3 B N s γ) (fibZMod p N y s) (aevalIdentity_3 B N s γ')
      (fibZMod p N y s)).trans_eq (by rw [dist_self, add_zero])
    have h₃ := F.rhsLip B N s hγ hγ' (by positivity) near
    rw [e] at h₁
    refine (dist_triangle_right _ _ _).trans ((add_le_add h₁ (h₂.trans h₃)).trans_eq ?_)
    simp only [C, R]
    ring
  have lim : Tendsto (fun δ : ℝ≥0 => (δ : ℝ) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.mul_const C).tendsto 0).mono_left nhdsWithin_le_nhds
  exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall close))

end OwnAbc.S07R22Star.Star

/-! ## (D) `spanUnivGeMatrixCondition_3`'s own part: `spanUnivGtAdd`, `distCardLeAntisymmGt` -/
namespace OwnAbc.S07R22Star.Star
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

/-- Inputs of `spanUnivGtAdd` (asymptotics of the explicit digit configuration under a change of basis `g`). -/
structure SpanFacts : Prop where
  /-- uniform + jointly independent ⇔ each uniform and mutually independent -/
  indep : type_of% @iffCardSubmoduleIndep
  /-- the rows `g α · E` of an invertible `g` are a change of coordinates -/
  rows : type_of% @mapSumMapMulGt
  /-- asymptotic to a digit filtration ⇒ the box with the entropy filtration is polar-to-invariants -/
  polar : type_of% @IsAsymptotic.zMod_3
  refl : type_of% @IsAsymptotic.reflImpl
  /-- boxSum of asymptotic families over independent coordinates is asymptotic -/
  boxSum : type_of% @spanUniv_16
  centered : type_of% @spanRange_5
  entropy : type_of% @matrixConditionMatrix_2
  trans : type_of% @IsAsymptotic.trans
  /-- the digit configuration in the coordinates `g α · E` vs `submoduleZMod_33 (g α) E` -/
  change : type_of% @spanUnivGtSpan
  spanEq : type_of% @PolynomialIdentityCondition_2.subgroupInProof_22
  aeval : type_of% @Eqv.aevalEqU
  zeroSmul : type_of% @RadialMetricAction.valueEqZero_3.{0}
  boxZero : type_of% @RadialMetricAction.boxEqTop.{0}
  rowsUnif : type_of% @PolynomialIdentityCondition_2.valuationIdentity_2

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {σ : Type}
  [Fintype σ] [DecidableEq σ] {n : ℕ}

/-- **`spanUnivGtAdd`** (release proof, inputs as hypotheses). -/
theorem spanUnivGtAdd_of (F : SpanFacts) {E : σ → MixedSampleSpace → ZMod (p ^ (n + 1))}
    (hE : IsUniformLocal fun ω α => E α ω) {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g)
    {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, IsBoundedWeight p (γ α i)) {x : σ → W.M.F}
    (hx : ∀ α, IsFixedByStabilizer (ResidueGeometry.natDegreeNeEval (g α) E) (x α))
    (h : ∀ α, IsAsymptotic (truncEntropySum W (n + 1) (ResidueGeometry.natDegreeNeEval (g α) E)) (x α)
      (digitFiltration D (n + 1) (γ α) (ResidueGeometry.natDegreeNeEval (g α) E))) (hp : 3 ≤ p) :
    IsAsymptotic (spanUniv_4 W (n + 1) E) (boxSum Finset.univ x)
      (boxSum Finset.univ fun α => digitFiltration D (n + 1) (γ α) (submoduleZMod_33 (g α) E)) := by
  obtain ⟨unif, ind⟩ := (F.indep).1 (F.rowsUnif (F.rows E hg) hE)
  have casesZero := fun α => (F.polar (unif α) hp (hγ α) (h α)).1
  have ny := fun α => (F.polar (unif α) hp (hγ α)
    (F.refl _ (digitFiltration D (n + 1) (γ α) (ResidueGeometry.natDegreeNeEval (g α) E)))).1
  have zero : ∀ {z T : W.M.F}, (∀ t : ℝ≥0, IsPolarToInvariants (z ⊞₂ t • T)) → IsPolarToInvariants z :=
    fun hz => by have := hz 0; rwa [F.zeroSmul, F.boxZero] at this
  have one : ∀ {z T : W.M.F}, (∀ t : ℝ≥0, IsPolarToInvariants (z ⊞₂ t • T)) → IsPolarToInvariants (z ⊞₂ T) :=
    fun hz => by have := hz 1; rwa [one_smul] at this
  have := F.boxSum ind (fun α => ⟨zero (casesZero α), hx α⟩)
    (fun α => ⟨zero (ny α), F.aeval (F.centered (hγ α)).eqv (unif α)⟩) (fun α => F.entropy (unif α))
    (fun α => one (casesZero α)) (fun α => one (ny α)) h
  refine F.trans ?_ (F.change hE hg hγ)
  rwa [← F.spanEq (F.rows E hg) hE]

/-- Inputs of `distCardLeAntisymmGt` (rigidity of the Frobenius limit under a lax morphism). -/
structure LaxFacts : Prop where
  /-- `dist(d(lim z), lim d z) ≤ √(2(|N|−2) S (S'−S)) + √(S'² − S²)` with `S, S'` the radii -/
  distBound : type_of% @distCard_2
  /-- the radius can only grow under a lax morphism -/
  radiusLe : type_of% @smulContLe

/-- **`distCardLeAntisymmGt`** (release proof, inputs as hypotheses). -/
theorem distCardLeAntisymmGt_of (F : LaxFacts) {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))
    (z : OnePoint K → OneCoordFiltration M) {M' : FiniteMassSubmoduleSystem.{0} K}
    (d : FiniteMassSubmoduleSystem.LaxHom M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : radius (frobeniusLimit p N (fun v => d.mapFiltration (z v)) s) ≤ radius (frobeniusLimit p N z s)) :
    d.mapFiltration (frobeniusLimit p N z s) = frobeniusLimit p N (fun v => d.mapFiltration (z v)) s := by
  have h₁ := F.distBound p N z d h3 hs
  have h₂ := le_antisymm h (F.radiusLe p N z s d s)
  simp only [h₂, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h₁
  exact dist_le_zero.1 h₁

end OwnAbc.S07R22Star.Star

/-! ## (E) `constCountableGe` from Mathlib: the star integrals at all scales determine the measure -/
namespace OwnAbc.S07R22Star.Call
open Filter Topology MeasureTheory Set
open scoped NNReal
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

/-- The call function's left difference quotient converges to the tail `ν[b, ∞)` (dominated convergence). -/
theorem call_deriv {ν : Measure ℝ} [IsFiniteMeasure ν] (int : Integrable (fun a => a) ν) (b : ℝ) :
    Tendsto (fun ξ : ℝ => ξ * (∫ a, max (a - (b - ξ⁻¹)) 0 ∂ν - ∫ a, max (a - b) 0 ∂ν)) atTop
      (𝓝 (ν.real (Ici b))) := by
  have ic : ∀ c : ℝ, Integrable (fun a : ℝ => max (a - c) 0) ν := fun c =>
    (int.sub (integrable_const c)).sup (integrable_const 0)
  simp only [← integral_sub (ic _) (ic _), ← integral_const_mul]
  rw [← integral_indicator_one measurableSet_Ici]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun ξ => ?_) ?_
    (integrable_const 1) (.of_forall fun a => ?_)
  · exact (((ic _).sub (ic _)).const_mul ξ).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    refine .of_forall fun a => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hξ, ← mul_inv_cancel₀ hξ.ne']
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans_eq ?_) hξ.le
    rw [show a - (b - ξ⁻¹) - (a - b) = ξ⁻¹ by ring, abs_of_pos (inv_pos.2 hξ)]
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : b ≤ a
    · filter_upwards [eventually_gt_atTop 0] with ξ hξ
      have := inv_pos.2 hξ
      rw [indicator_of_mem (mem_Ici.2 h), max_eq_left (by linarith), max_eq_left (by linarith),
        show a - (b - ξ⁻¹) - (a - b) = ξ⁻¹ by ring, mul_inv_cancel₀ hξ.ne', Pi.one_apply]
    · have hb : 0 < b - a := sub_pos.2 (not_le.1 h)
      filter_upwards [tendsto_inv_atTop_zero.eventually (gt_mem_nhds hb)] with ξ hξ
      rw [indicator_of_notMem (mem_Ici.not.2 h), max_eq_right (by linarith), max_eq_right (by linarith), sub_self,
        mul_zero]

section Tails
variable {q : ℝ} {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']

/-- Call functions differing by a quadratic on `[1, q]` have tails differing by an affine function. -/
theorem tail_affine (hν : Integrable (fun a => a) ν) (hν' : Integrable (fun a => a) ν') {α β γ : ℝ}
    (e : ∀ l ∈ Icc 1 q, ∫ a, max (a - l) 0 ∂ν - ∫ a, max (a - l) 0 ∂ν' = α * l ^ 2 + β * l + γ) {b : ℝ}
    (hb : b ∈ Ioc 1 q) : ν.real (Ici b) - ν'.real (Ici b) = -(2 * α * b + β) := by
  have lim : Tendsto (fun ξ : ℝ => α * ξ⁻¹ - (2 * α * b + β)) atTop (𝓝 (α * 0 - (2 * α * b + β))) :=
    (tendsto_inv_atTop_zero.const_mul α).sub_const _
  rw [mul_zero, zero_sub] at lim
  refine tendsto_nhds_unique ((call_deriv hν b).sub (call_deriv hν' b)) (lim.congr' ?_)
  filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually (gt_mem_nhds (sub_pos.2 hb.1))] with ξ hξ h
  have h₁ := e b ⟨hb.1.le, hb.2⟩
  have h₂ := e (b - ξ⁻¹) ⟨by linarith, by linarith [hb.2, inv_pos.2 hξ]⟩
  have h₃ : ξ * ξ⁻¹ = 1 := mul_inv_cancel₀ hξ.ne'
  linear_combination ξ * h₁ - ξ * h₂ - (α * ξ⁻¹ - (2 * α * b + β)) * h₃

omit [IsFiniteMeasure ν] in
theorem tail_low (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : b ≤ 1) : ν.real (Ici b) = ν.real univ :=
  measureReal_congr ((show ∀ᵐ a ∂ν, a ∈ Ico 1 q from h).mono fun _ ha => eq_true (hb.trans ha.1))

omit [IsFiniteMeasure ν] in
theorem tail_high (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : q ≤ b) : ν.real (Ici b) = 0 := by
  have sub : Ici b ⊆ (Ico 1 q)ᶜ := fun a ha ha' => (hb.trans ha).not_gt ha'.2
  rw [measureReal_def, measure_mono_null sub h, ENNReal.toReal_zero]

/-- Tails differing by `c(q − b)` on `[1, q]`: the measures differ by `c·Lebesgue|[1,q)`. -/
theorem measure_of_tails (hq : 1 ≤ q) (h : ν (Ico 1 q)ᶜ = 0) (h' : ν' (Ico 1 q)ᶜ = 0) (c : ℝ≥0)
    (e : ∀ b ∈ Icc 1 q, ν.real (Ici b) = ν'.real (Ici b) + c * (q - b)) :
    ν = ν' + c • volume.restrict (Ico 1 q) := by
  refine Measure.ext_of_Ici _ _ fun b => (measureReal_eq_measureReal_iff).1 ?_
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_restrict_apply measurableSet_Ici, inter_comm,
    Ico_inter_Ici, Real.volume_real_Ico]
  rcases le_total b 1 with hb | hb
  · rw [tail_low h hb, tail_low h' hb, ← tail_low h le_rfl, ← tail_low h' le_rfl,
      e 1 ⟨le_rfl, hq⟩, max_eq_left hb, max_eq_left (sub_nonneg.2 hq)]
  rw [max_eq_right hb]
  rcases le_total b q with hb' | hb'
  · rw [e b ⟨hb, hb'⟩, max_eq_left (sub_nonneg.2 hb')]
  · rw [tail_high h hb', tail_high h' hb', max_eq_right (sub_nonpos.2 hb'), mul_zero, add_zero]
end Tails

/-- The measure with density `a`. -/
noncomputable def wt (m : Measure ℝ) : Measure ℝ := m.withDensity fun a => ENNReal.ofReal a

variable {p : ℕ} [Fact p.Prime] {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']

theorem one_lt_p : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] in
theorem integrable_of_bdd {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ν (Ico 1 (p : ℝ))ᶜ = 0) {f : ℝ → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C
    ((show ∀ᵐ a ∂ν, a ∈ Ico (1 : ℝ) p from h).mono fun a ha => by rw [Real.norm_eq_abs]; exact hC a ha)

omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem wt_null (h : m (Ico 1 (p : ℝ))ᶜ = 0) : wt m (Ico 1 (p : ℝ))ᶜ = 0 := withDensity_absolutelyContinuous _ _ h

theorem integrable_id (h : m (Ico 1 (p : ℝ))ᶜ = 0) : Integrable (fun a => a) m :=
  integrable_of_bdd h measurable_id p fun _ ha => (abs_of_pos (one_pos.trans_le ha.1)).trans_le ha.2.le

theorem integrable_inv (h : m (Ico 1 (p : ℝ))ᶜ = 0) : Integrable (fun a => a⁻¹) m :=
  integrable_of_bdd h measurable_inv 1 fun _ ha =>
    (abs_of_pos (inv_pos.2 (one_pos.trans_le ha.1))).trans_le (inv_le_one_of_one_le₀ ha.1)

theorem wt_finite (h : m (Ico 1 (p : ℝ))ᶜ = 0) : IsFiniteMeasure (wt m) :=
  isFiniteMeasure_withDensity_ofReal (integrable_id h).2

omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem integral_wt (h : m (Ico 1 (p : ℝ))ᶜ = 0) (f : ℝ → ℝ) : ∫ a, f a ∂wt m = ∫ a, a * f a ∂m := by
  rw [wt, integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun a ha => ?_)
  simp only [ENNReal.toReal_ofReal (zero_le_one.trans ha.1), smul_eq_mul]

omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem integral_wt_inv (h : m (Ico 1 (p : ℝ))ᶜ = 0) : ∫ a, a⁻¹ ∂wt m = m.real univ := by
  rw [integral_wt h, ← mul_one (m.real univ), ← smul_eq_mul, ← integral_const]
  exact integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun a ha =>
    mul_inv_cancel₀ (one_pos.trans_le ha.1).ne')

omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem wt_inv (h : m (Ico 1 (p : ℝ))ᶜ = 0) : (wt m).withDensity (fun a => (ENNReal.ofReal a)⁻¹) = m :=
  withDensity_inv_same ENNReal.measurable_ofReal
    ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun _ ha => (ENNReal.ofReal_pos.2 (one_pos.trans_le ha.1)).ne')
    (.of_forall fun _ => ENNReal.ofReal_ne_top)

/-- The star kernel at a scale `l ∈ [1, p]` on `[1, p)`: the rounding `μ p^⌈log_p(l/μ)⌉` is `μ` for `μ ≥ l` and
`pμ` for `μ < l`. -/
theorem kernel_on {l μ : ℝ} (hl : l ∈ Icc (1 : ℝ) p) (hμ : μ ∈ Ico (1 : ℝ) p) :
    2 * ((p + 1) * l / 2 - BoundedWeight.logbPrime_2 p l μ) ^ 2 =
      2 * (((p + 1) * l / 2 - p * μ) ^ 2 - (p + 1) * (p - 1) * (μ * max (μ - l) 0)) := by
  have hp := one_lt_p (p := p)
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp
  have hl₀ : 0 < l := one_pos.trans_le hl.1
  have hμ₀ : 0 < μ := one_pos.trans_le hμ.1
  have hq : 0 < l / μ := div_pos hl₀ hμ₀
  rw [BoundedWeight.logbPrime_2, ite_eq_right_of_eq_false _ _ (eq_false hl₀.ne')]
  rcases le_or_gt l μ with hle | hlt
  · have c0 : ⌈Real.logb p (l / μ)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_zero, zero_sub, Real.lt_logb_iff_rpow_lt hp hq, Real.rpow_neg_one, lt_div_iff₀ hμ₀,
          inv_mul_lt_iff₀ hp₀]
        nlinarith [hμ.2, hl.1]
      · rw [Int.cast_zero]
        exact Real.logb_nonpos hp hq.le ((div_le_one hμ₀).2 hle)
    rw [c0, zpow_zero, mul_one, max_eq_left (sub_nonneg.2 hle)]
    ring
  · have c1 : ⌈Real.logb p (l / μ)⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_one, sub_self]
        exact Real.logb_pos hp ((one_lt_div hμ₀).2 hlt)
      · rw [Int.cast_one, Real.logb_le_iff_le_rpow hp hq, Real.rpow_one, div_le_iff₀ hμ₀]
        nlinarith [hl.2, hμ.1]
    rw [c1, zpow_one, max_eq_right (sub_nonpos.2 hlt.le)]
    ring

/-- The star integral at scale `l ∈ [1, p]` as a quadratic in `l` minus the call function of `a·m`. -/
theorem star_formula (h : m (Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ≥0} (hl : (l : ℝ) ∈ Icc (1 : ℝ) p) :
    (BoundedWeight.const (p := p) l).measureLogbPrime m =
      (p + 1) ^ 2 / 2 * m.real univ * l ^ 2 - 2 * (p + 1) * p * (wt m).real univ * l + 2 * p ^ 2 * ∫ a, a ∂wt m -
        2 * (p + 1) * (p - 1) * ∫ a, max (a - l) 0 ∂wt m := by
  have := wt_finite h
  have i₁ := integrable_inv (wt_null h)
  have i₂ := integrable_id (wt_null h)
  have i₃ : Integrable (fun a : ℝ => max (a - l) 0) (wt m) := (i₂.sub (integrable_const _)).sup (integrable_const 0)
  have e : ∫ a, ((p + 1) ^ 2 / 2 * l ^ 2 * a⁻¹ - 2 * (p + 1) * p * l + 2 * p ^ 2 * a -
      2 * (p + 1) * (p - 1) * max (a - l) 0 : ℝ) ∂wt m = (BoundedWeight.const (p := p) l).measureLogbPrime m := by
    rw [integral_wt h]
    change _ = ∫ μ, 2 * ((p + 1) * (l : ℝ) / 2 - BoundedWeight.logbPrime_2 p l μ) ^ 2 ∂m
    refine integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun a ha => ?_)
    have ha₀ : a ≠ 0 := (one_pos.trans_le ha.1).ne'
    beta_reduce
    rw [kernel_on hl ha]
    field_simp
    ring
  rw [← e, integral_sub, integral_add, integral_sub, integral_const, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_wt_inv h, smul_eq_mul]
  · ring
  exacts [i₁.const_mul _, integrable_const _, (i₁.const_mul _).sub (integrable_const _), i₂.const_mul _,
    ((i₁.const_mul _).sub (integrable_const _)).add (i₂.const_mul _), i₃.const_mul _]

theorem tails_eq (h : m (Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (BoundedWeight.const (p := p) l).measureLogbPrime m =
      (BoundedWeight.const (p := p) l).measureLogbPrime m') {b : ℝ} (hb : b ∈ Icc (1 : ℝ) p) :
    (wt m).real (Ici b) =
      (wt m').real (Ici b) + (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) * (p - b) := by
  have := wt_finite h
  have := wt_finite h'
  have hp : (0 : ℝ) < p - 1 := sub_pos.2 one_lt_p
  have key := fun b hb => tail_affine (q := p) (b := b) (integrable_id (wt_null h)) (integrable_id (wt_null h'))
    (α := (p + 1) * (m.real univ - m'.real univ) / (4 * (p - 1)))
    (β := -(p * ((wt m).real univ - (wt m').real univ) / (p - 1)))
    (γ := p ^ 2 * (∫ a, a ∂wt m - ∫ a, a ∂wt m') / ((p + 1) * (p - 1))) (fun l hl => by
      lift l to ℝ≥0 using zero_le_one.trans hl.1
      have h₁ := e l (NNReal.coe_pos.1 (one_pos.trans_le hl.1))
      rw [star_formula h hl, star_formula h' hl] at h₁
      field_simp
      linear_combination -2 * h₁) hb
  have h₁ := key p ⟨one_lt_p, le_rfl⟩
  rw [tail_high (wt_null h) le_rfl, tail_high (wt_null h') le_rfl] at h₁
  have h₂ : (wt m).real univ - (wt m').real univ = (p + 1) * (m.real univ - m'.real univ) / 2 := by
    have hp₀ : (p : ℝ) ≠ 0 := by linarith
    field_simp at h₁
    exact mul_left_cancel₀ hp₀ (by linear_combination -h₁ / 4)
  rcases hb.1.eq_or_lt with rfl | hb₁
  · rw [tail_low (wt_null h) le_rfl, tail_low (wt_null h') le_rfl, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hp.ne', ← h₂, add_sub_cancel]
  · have h₃ := key b ⟨hb₁, hb.2⟩
    rw [h₂] at h₃
    rw [← sub_eq_iff_eq_add', h₃]
    field_simp
    ring

theorem eq_of_mass_le (h : m (Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (BoundedWeight.const (p := p) l).measureLogbPrime m =
      (BoundedWeight.const (p := p) l).measureLogbPrime m') (hle : m'.real univ ≤ m.real univ) : m = m' := by
  have := wt_finite h
  have := wt_finite h'
  have hp : (0 : ℝ) < p - 1 := sub_pos.2 one_lt_p
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) :=
    ⟨⟨_, div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hle)) (by positivity)⟩, rfl⟩
  have hν := measure_of_tails (one_lt_p (p := p)).le (wt_null h) (wt_null h') c fun b hb => hc ▸ tails_eq h h' e hb
  have hL : volume.restrict (Ico (1 : ℝ) p) (Ico 1 (p : ℝ))ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty]
  have log : ∫ a in Ico (1 : ℝ) p, a⁻¹ = Real.log p := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le one_lt_p.le, integral_inv, div_one]
    rw [uIcc_of_le one_lt_p.le]
    exact fun h₀ => zero_lt_one.not_ge h₀.1
  have hΔ : m.real univ = m'.real univ + c * Real.log p := by
    rw [← integral_wt_inv h, hν,
      integral_add_measure (integrable_inv (wt_null h')) (integrable_inv hL).smul_measure_nnreal, integral_wt_inv h',
      integral_smul_nnreal_measure, log, NNReal.smul_def, smul_eq_mul]
  have hlt := Real.lt_log_one_add_of_pos hp
  rw [add_sub_cancel, div_lt_iff₀ (by linarith)] at hlt
  have hc₀ : c = 0 := by
    by_contra hne
    have hpos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hne)
    rw [eq_div_iff (by positivity), hΔ] at hc
    nlinarith [mul_lt_mul_of_pos_left hlt hpos]
  rw [hc₀, zero_smul, add_zero] at hν
  rw [← wt_inv h, hν, wt_inv h']

/-- **`constCountableGe`** (ours, Mathlib only): two finite measures on `[1, p)` with equal star integrals at
every scale are equal (call-function inversion: second derivative in `l`, then the mass comparison
`log p > 2(p−1)/(p+1)` kills the Lebesgue ambiguity). -/
theorem constCountableGe' (h : m (Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (BoundedWeight.const (p := p) l).measureLogbPrime m =
      (BoundedWeight.const (p := p) l).measureLogbPrime m') : m = m' :=
  (le_total (m'.real univ) (m.real univ)).elim (eq_of_mass_le h h' e)
    fun hle => (eq_of_mass_le h' h (fun l hl => (e l hl).symm) hle).symm

end OwnAbc.S07R22Star.Call

/-! ## (F) the realization step `stepEqOnePoint` (no classical source): three opposite filtrations → `SL₂` -/
namespace OwnAbc.S07R22Star.Star
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open OnePointFlagTheory

/-- Inputs of `OnePointFlagTheory.stepEqOnePoint`. -/
structure RealizeFacts : Prop where
  /-- (apartment) two opposite filtrations give a grading `π_i` with `n = ⊕_{≥ i}` at the steps `iδ` -/
  grading : type_of% @existsStepStab
  /-- (integrality, from the place condition at every Frobenius power) the operators
  `(−i−1 choose n)` on the grading move `L(1)` down by `n/p^j` -/
  integral : type_of% @OnePointTopPlaceData.stepBoundInProof_2
  /-- the two other binomial families follow -/
  integral' : type_of% @subBound_24
  /-- (unipotents) build `U_l`, `V_l`, `u`, `v` (divided powers) with `L(1) = u(1)·L(0)` -/
  unipotent : type_of% @existsStab
  /-- extend to an `SL₂(K)`-representation -/
  extend : type_of% @SubalgebraEndUZeroStabData.stepLePow
  oppSteps : type_of% @L2Filtration.IsOpposite.sEqStep_2.{0}
  oppCompl : type_of% @L2Filtration.IsOpposite.isComplLinearMap.{0}
  cancelSymm : type_of% @L2Filtration.PairingsCancelAt.symm.{0}

theorem emb_zero {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] :
    onePointEmbedding (K := K) p (0 : ZMod p) = (0 : K) :=
  congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))

theorem emb_one {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] :
    onePointEmbedding (K := K) p (1 : ZMod p) = (1 : K) :=
  congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

/-- **`OnePointFlagTheory.stepEqOnePoint`** (release proof, inputs as hypotheses): an atomless top-place family is,
at the scale `p^{-j}`, the weight-filtration family of an `SL₂(K)`-representation on `{0, 1, ∞}`. -/
theorem stepEqOnePoint_of (F : RealizeFacts) {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L)
    (ha : OnePointCondition_2 p L) (j : ℕ) :
    ∃ S : SpecialLinearGroupSubalgebraEndOne M,
      (∀ y, OnePointInftyCondition L y → ∀ a, S.DerivationIntermediateFieldCondition (y.step a)) ∧
      (∀ i : ℤ, S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i).subInProof_3 (S.u 1) =
        (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 i =
        (L OnePoint.infty).step (-(i / p ^ j)) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have o₀ : L2Filtration.IsOpposite (L (0 : K)) (L OnePoint.infty) :=
    emb_zero (K := K) (p := p) ▸ hL.topInProof (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ : L2Filtration.IsOpposite (L (1 : K)) (L OnePoint.infty) :=
    emb_one (K := K) (p := p) ▸ hL.topInProof (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₂ : L2Filtration.IsOpposite (L (1 : K)) (L (0 : K)) :=
    emb_one (K := K) (p := p) ▸ emb_zero (K := K) (p := p) ▸ hL.topInProof (1 : ZMod p) (0 : ZMod p) (by simp)
  have a₀ : ∀ a, (L (0 : K)).rankMeasure {a} = 0 := emb_zero (K := K) (p := p) ▸ ha (0 : ZMod p)
  have a₁ : ∀ a, (L (1 : K)).rankMeasure {a} = 0 := emb_one (K := K) (p := p) ▸ ha (1 : ZMod p)
  obtain ⟨G, ge, lt, stab⟩ := F.grading o₀ (inv_pos.2 pos)
  simp only [← div_eq_mul_inv, a₀, forall_const] at ge lt
  have ge' : ∀ i : ℤ, G.oneLeFinrank (-i) = (L (0 : K)).step (-(i / p ^ j)) := fun i => by
    rw [ge, Int.cast_neg, neg_div]
  let P : ℤ → OneCoordSub M := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := fun i i' h => (L (1 : K)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)
  obtain ⟨k₁, k₂⟩ := F.integral' G P anti fun n i => by
    simpa only [P, Int.cast_sub, Int.cast_natCast, sub_div] using
      F.integral p hL ha j G (fun i => ⟨ge i, lt i⟩) n (i / p ^ j)
  obtain ⟨S, rfl, flag, stab'⟩ := F.unipotent G P anti (fun i => lt i ▸ F.oppCompl o₁ (a₁ _))
    (fun i => ge' i ▸ F.oppCompl o₂ (a₁ _)) k₁ k₂
  obtain ⟨S, rfl⟩ := F.extend S
  refine ⟨S, fun y hy a => stab' _ (stab _ (hy.2.1 a)) (fun i => ?_) fun i => ?_, ge, flag, lt⟩
  · rw [lt]
    exact (F.oppSteps o₁ _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge']
    exact (F.oppSteps o₂ _).1 (F.cancelSymm (hy.1 a)) _ (a₁ _)

end OwnAbc.S07R22Star.Star

/-! ## Plugs (every field explicit) and drop-ins -/
namespace OwnAbc.S07R22Star.Plug
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open OnePointFlagTheory OnePointMeasurableRealToNNRealTheory OwnAbc.S07R22Star.Star

theorem hlFacts : HLFacts :=
  { existsSub := @OnePointTopPlaceData.existsSub_4
    realize := @OnePointTopPlaceData.stepLePow
    rep := @SpecialLinearGroupSubalgebraEndOne.rangeConditionGt
    repPar := @SpecialLinearGroupSubalgebraEndOne.matrixIdentityStab
    repOpp := @SpecialLinearGroupSubalgebraEndOne.valuationSub
    oppIff := @L2Filtration.IsOpposite.iffStepAddComm
    approx := @OnePointFibreZModFibreData.approx
    rescale := @OnePointFibreZModFibreData.smulSmulMulInv
    transport := @IsHomogeneousSubalgebraCondition.appOnePoint_2 }

/-- Drop-in for `hLMonoFibreGt` (`hLMono`'s glue, `mono` and the `ε → 0` limit ours). -/
theorem hLMonoFibreGt' : type_of% @hLMonoFibreGt :=
  @fun _ _ _ _ _ _ _ _ hM _ hL C y hy ω w hw s => hLMonoFibreGt_of hlFacts hM hL C y hy ω w hw s

/-- `cardIdentity_65`'s inputs, with a given collapse lemma. -/
theorem card65FactsWith (collapse : type_of% @hLMonoFibreGt) : Card65Facts :=
  { collapse := collapse
    mass1 := OnePointMeasurableRealToNNRealTheory.matrixIdentity_7
    topPlace := OnePointMeasurableRealToNNRealTheory.setoidGt
    inftyCond := OnePointMeasurableRealToNNRealTheory.ElimInrCondition_2.setoidGt_2
    opp := OnePointMeasurableRealToNNRealTheory.zeroNeOneSub
    halves := OnePointMeasurableRealToNNRealTheory.setoidIdentity_2
    parCommon := OnePointMeasurableRealToNNRealTheory.ElimInrCondition_2.setoidInProof_7
    parSetoid := OnePointMeasurableRealToNNRealTheory.setoidInProof_7
    parFib := OnePointMeasurableRealToNNRealTheory.invFunCard
    parBox := IdealIndRenameBindData.box
    parSmul := IdealIndRenameBindData.smul
    commonOut := OnePointMeasurableRealToNNRealTheory.cardIdentity_36
    swap := OnePointMeasurableRealToNNRealTheory.elimHyEq
    traceLe := sumBound_6
    congrFib := OnePointMeasurableRealToNNRealTheory.memMapInvFunEq
    invFun := OnePointMeasurableRealToNNRealTheory.invFunEqU
    smulBox := boxIdentity
    boxComm := boxMidIdentityEq
    addSmul := addIdentity_28 }

theorem card65Facts : Card65Facts := card65FactsWith hLMonoFibreGt

theorem card65FactsDeep : Card65Facts := card65FactsWith hLMonoFibreGt'

/-- Drop-in for `cardIdentity_65`, top layer only. -/
theorem cardIdentity65' : type_of% @OnePointMeasurableRealToNNRealTheory.cardIdentity_65 :=
  @fun _ _ _ _ _ hγ _ hI ω N _ hy s => cardIdentity65_of card65Facts hγ hI ω N hy s

/-- Drop-in for `cardIdentity_65`, with `hLMonoFibreGt'`. -/
theorem cardIdentity65Deep : type_of% @OnePointMeasurableRealToNNRealTheory.cardIdentity_65 :=
  @fun _ _ _ _ _ hγ _ hI ω N _ hy s => cardIdentity65_of card65FactsDeep hγ hI ω N hy s

theorem stepFacts : StepFacts :=
  { card65 := cardIdentity65Deep
    indicatorRhs := aevalIdentityIdentity_90
    rhsAdd := mulEqSubringIdentity
    rhsParts := completionIdentityGt_2
    rhsMem := SignIdentityWittVectorCondition.zModIff
    fAdd := WeightedProjectiveModel.addIdentity_13
    fSmul := WeightedProjectiveModel.smulEq
    commute := topExacts
    commuteMem := RadialMetricAction.CommuteMvPolynomialCondition.zModIff
    assoc := AlgebraMapCondition_3.elimInProof
    atTop := AlgebraMapCondition_3.comapBoundZeroLeOneLe
    succAtTop := exactsInProof_2
    succFib := WeightedProjectiveModel.succCondition
    disjPos := matrixIdentityBox_2
    succPos := matrixIdentityBox
    posBox := OnePointMeasurableRealToNNRealTheory.ElimInrCondition_2.box
    congrFib := OnePointMeasurableRealToNNRealTheory.memMapInvFunEq
    bddSmul := IsBoundedWeight.smul
    pointNe := valueNeZero_5 }

/-- Drop-in for `AevalIdentityCondition_3.h0SmulApply` (with `cardIdentity65Deep`). -/
theorem h0SmulApply' : type_of% @AevalIdentityCondition_3.h0SmulApply :=
  @fun _ _ _ B N s _ _ _ hy _ hγ hI ω hγ' h0 h => h0SmulApply_of B N s stepFacts hy hγ hI ω hγ' h0 h

theorem stepsFacts : StepsFacts :=
  { step := h0SmulApply'
    base := constIndicatorIdentity
    bddId := IsBoundedWeight.idImpl
    bddInd := IsBoundedWeight.indicatorInProof
    bddSmul := IsBoundedWeight.smul
    bddAdd := IsBoundedWeight.add
    bddConst := IsBoundedWeight.const }

/-- Drop-in for `toNNRealGt_2`. -/
theorem toNNRealGt2' : type_of% @OnePointMeasurableRealToNNRealTheory.toNNRealGt_2 :=
  @fun _ _ _ B N s _ hy _ hκ c n => toNNRealGt2_of B N s stepsFacts hy hκ c n

theorem densityFacts : DensityFacts :=
  { steps := toNNRealGt2'
    lhsLip := OnePointMeasurableRealToNNRealTheory.distLeReal
    rhsLip := OnePointMeasurableRealToNNRealTheory.distLeCard_10
    fibLip := OnePointMeasurableRealToNNRealTheory.distBound_33
    boxLip := RadialMetricAction.distBound
    pointNe := valueNeZero_5 }

/-- Drop-in for `realUniv` (the whole star calculus chain ours down to `hLMono`'s leaves). -/
theorem realUniv' : type_of% @OnePointMeasurableRealToNNRealTheory.realUniv :=
  @fun _ _ _ B N s _ _ hy hγ => realUniv_of B N s densityFacts hy hγ

theorem spanFacts : SpanFacts :=
  { indep := iffCardSubmoduleIndep
    rows := mapSumMapMulGt
    polar := IsAsymptotic.zMod_3
    refl := IsAsymptotic.reflImpl
    boxSum := spanUniv_16
    centered := spanRange_5
    entropy := matrixConditionMatrix_2
    trans := IsAsymptotic.trans
    change := spanUnivGtSpan
    spanEq := PolynomialIdentityCondition_2.subgroupInProof_22
    aeval := Eqv.aevalEqU
    zeroSmul := RadialMetricAction.valueEqZero_3
    boxZero := RadialMetricAction.boxEqTop
    rowsUnif := PolynomialIdentityCondition_2.valuationIdentity_2 }

/-- Drop-in for `spanUnivGtAdd`. -/
theorem spanUnivGtAdd' : type_of% @spanUnivGtAdd :=
  @fun _ _ _ _ _ _ _ _ _ _ hE _ hg _ hγ _ hx h hp => spanUnivGtAdd_of spanFacts hE hg hγ hx h hp

theorem laxFacts : LaxFacts := { distBound := distCard_2, radiusLe := smulContLe }

/-- Drop-in for `distCardLeAntisymmGt`. -/
theorem distCardLeAntisymmGt' : type_of% @distCardLeAntisymmGt :=
  @fun _ _ _ _ p _ _ _ N z _ d h3 _ hs h => distCardLeAntisymmGt_of laxFacts p N z d h3 hs h

/-- Drop-in for `constCountableGe` (Mathlib only). -/
theorem constCountableGe'' : type_of% @constCountableGe :=
  @fun _ _ _ _ _ _ h h' e => OwnAbc.S07R22Star.Call.constCountableGe' h h' e

theorem realizeFacts : RealizeFacts :=
  { grading := existsStepStab
    integral := OnePointTopPlaceData.stepBoundInProof_2
    integral' := subBound_24
    unipotent := existsStab
    extend := SubalgebraEndUZeroStabData.stepLePow
    oppSteps := L2Filtration.IsOpposite.sEqStep_2
    oppCompl := L2Filtration.IsOpposite.isComplLinearMap
    cancelSymm := L2Filtration.PairingsCancelAt.symm }

/-- Drop-in for `OnePointFlagTheory.stepEqOnePoint` (the realization's glue ours). -/
theorem stepEqOnePoint' : type_of% @OnePointFlagTheory.stepEqOnePoint :=
  @fun _ _ _ p _ _ _ _ _ hL ha j => stepEqOnePoint_of (p := p) realizeFacts hL ha j

end OwnAbc.S07R22Star.Plug

/-! ## Audit (runs recorded in `audit-output.txt`; uncomment to rerun) -/
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
-- (run) #r22_deps hLMonoFibreGt | massSubgroupZMod
-- (run) #r22_deps hLMono | massSubgroupZMod
-- (run) #r22_deps OnePointMeasurableRealToNNRealTheory.cardIdentity_65 | massSubgroupZMod
-- (run) #r22_deps OnePointMeasurableRealToNNRealTheory.toNNRealGt_2 | massSubgroupZMod
-- (run) #r22_deps SpecialLinearGroupSubalgebraEndOne.rangeConditionGt | massSubgroupZMod
-- (run) #r22_deps MatrixNumberFieldCondition.evenTwoMulStarGt | massSubgroupZMod
-- (run) #r22_deps MatrixNumberFieldCondition.toNatIdentity | massSubgroupZMod
-- (run) #r22_deps SpecialLinearGroupSubalgebraEndOne.univIdentity_5 | massSubgroupZMod
-- (run) #r22_deps OnePointFlagTheory.stepLePow | massSubgroupZMod
-- (run) #r22_deps OnePointFlagTheory.stepEqOnePoint | massSubgroupZMod
-- (run) #r22_deps OnePointTopPlaceData.existsSub_4 | massSubgroupZMod
-- (run) #r22_deps existsOnePointZMod_2 | massSubgroupZMod
-- (run) #r22_block massSubgroupZMod | SpecialLinearGroupSubalgebraEndOne.rangeConditionGt OnePointFlagTheory.stepEqOnePoint OnePointTopPlaceData.existsSub_4 existsOnePointZMod_2
-- (run) #r22_direct2 OwnAbc.S07R22Star.Star.hLMono_of OwnAbc.S07R22Star.Star.hLMonoFibreGt_of OwnAbc.S07R22Star.Star.fibreData_mono OwnAbc.S07R22Star.Star.fibreData_of_approx OwnAbc.S07R22Star.Star.cardIdentity65_of OwnAbc.S07R22Star.Star.h0SmulApply_of OwnAbc.S07R22Star.Star.toNNRealGt2_of OwnAbc.S07R22Star.Star.measurableLtMul' OwnAbc.S07R22Star.Star.realUniv_of OwnAbc.S07R22Star.Star.spanUnivGtAdd_of OwnAbc.S07R22Star.Star.distCardLeAntisymmGt_of OwnAbc.S07R22Star.Call.constCountableGe'
-- (run) #r22_p OwnAbc.S07R22Star.Star.hLMono_of OwnAbc.S07R22Star.Star.hLMonoFibreGt_of OwnAbc.S07R22Star.Star.cardIdentity65_of OwnAbc.S07R22Star.Star.h0SmulApply_of OwnAbc.S07R22Star.Star.toNNRealGt2_of OwnAbc.S07R22Star.Star.realUniv_of OwnAbc.S07R22Star.Star.spanUnivGtAdd_of OwnAbc.S07R22Star.Star.distCardLeAntisymmGt_of OwnAbc.S07R22Star.Call.constCountableGe' OwnAbc.S07R22Star.Star.measurableLtMul'
-- (run) #r22_p OwnAbc.S07R22Star.Plug.hLMonoFibreGt' hLMonoFibreGt OwnAbc.S07R22Star.Plug.cardIdentity65' OwnAbc.S07R22Star.Plug.cardIdentity65Deep OnePointMeasurableRealToNNRealTheory.cardIdentity_65 OwnAbc.S07R22Star.Plug.h0SmulApply' OnePointMeasurableRealToNNRealTheory.AevalIdentityCondition_3.h0SmulApply OwnAbc.S07R22Star.Plug.toNNRealGt2' OnePointMeasurableRealToNNRealTheory.toNNRealGt_2 OwnAbc.S07R22Star.Plug.realUniv' OnePointMeasurableRealToNNRealTheory.realUniv OwnAbc.S07R22Star.Plug.spanUnivGtAdd' spanUnivGtAdd OwnAbc.S07R22Star.Plug.distCardLeAntisymmGt' distCardLeAntisymmGt OwnAbc.S07R22Star.Plug.constCountableGe'' constCountableGe
-- (run) #r22_deps AevalIdentityCondition_3.h0SmulApply | massSubgroupZMod
-- (run) #r22_deps spanUnivGtAdd | massSubgroupZMod
-- (run) #r22_deps distCardLeAntisymmGt | massSubgroupZMod
-- (run) #r22_deps distCard_2 | massSubgroupZMod
-- (run) #r22_block massSubgroupZMod | OnePointMeasurableRealToNNRealTheory.realUniv hLMonoFibreGt SpecialLinearGroupSubalgebraEndOne.rangeConditionGt OnePointFlagTheory.stepEqOnePoint OnePointTopPlaceData.existsSub_4
-- (run) #r22_direct2 OwnAbc.S07R22Star.Star.cardIdentity65_of OwnAbc.S07R22Star.Star.spanUnivGtAdd_of
-- (run) #r22_p OwnAbc.S07R22Star.Star.cardIdentity65_of OwnAbc.S07R22Star.Star.spanUnivGtAdd_of
-- (run) #r22_deps OnePointMeasurableRealToNNRealTheory.AevalIdentityCondition_3.h0SmulApply | massSubgroupZMod
-- (run) #r22_deps OnePointMeasurableRealToNNRealTheory.realUniv | massSubgroupZMod hLMonoFibreGt
-- (run) #r22 LiftingModel.castGtNeSec LiftingModel.liftEqLab LiftingModel.distLePow_6 LiftingModel.Lift.algebIdentity strictMonoEqUniv with hLMonoFibreGt => OwnAbc.S07R22Star.Plug.hLMonoFibreGt', OnePointMeasurableRealToNNRealTheory.cardIdentity_65 => OwnAbc.S07R22Star.Plug.cardIdentity65Deep, OnePointMeasurableRealToNNRealTheory.AevalIdentityCondition_3.h0SmulApply => OwnAbc.S07R22Star.Plug.h0SmulApply', OnePointMeasurableRealToNNRealTheory.toNNRealGt_2 => OwnAbc.S07R22Star.Plug.toNNRealGt2', OnePointMeasurableRealToNNRealTheory.realUniv => OwnAbc.S07R22Star.Plug.realUniv', spanUnivGtAdd => OwnAbc.S07R22Star.Plug.spanUnivGtAdd', distCardLeAntisymmGt => OwnAbc.S07R22Star.Plug.distCardLeAntisymmGt', constCountableGe => OwnAbc.S07R22Star.Plug.constCountableGe'' block bundle watch
-- (run) #r22 LiftingModel.castGtNeSec LiftingModel.liftEqLab LiftingModel.distLePow_6 LiftingModel.Lift.algebIdentity strictMonoEqUniv with hLMonoFibreGt => OwnAbc.S07R22Star.Plug.hLMonoFibreGt', OnePointMeasurableRealToNNRealTheory.cardIdentity_65 => OwnAbc.S07R22Star.Plug.cardIdentity65Deep, OnePointMeasurableRealToNNRealTheory.AevalIdentityCondition_3.h0SmulApply => OwnAbc.S07R22Star.Plug.h0SmulApply', OnePointMeasurableRealToNNRealTheory.toNNRealGt_2 => OwnAbc.S07R22Star.Plug.toNNRealGt2', OnePointMeasurableRealToNNRealTheory.realUniv => OwnAbc.S07R22Star.Plug.realUniv', spanUnivGtAdd => OwnAbc.S07R22Star.Plug.spanUnivGtAdd', distCardLeAntisymmGt => OwnAbc.S07R22Star.Plug.distCardLeAntisymmGt', constCountableGe => OwnAbc.S07R22Star.Plug.constCountableGe'' block SpecialLinearGroupSubalgebraEndOne.rangeConditionGt OnePointTopPlaceData.stepLePow OnePointTopPlaceData.existsSub_4 bundle watch
-- (run) #r22_direct2 OwnAbc.S07R22Star.Star.spanUnivGtAdd_of OwnAbc.S07R22Star.Star.stepEqOnePoint_of OwnAbc.S07R22Star.Star.emb_zero OwnAbc.S07R22Star.Star.emb_one OwnAbc.S07R22Star.Star.cardIdentity65_of
-- (run) #r22_p OwnAbc.S07R22Star.Star.spanUnivGtAdd_of OwnAbc.S07R22Star.Star.stepEqOnePoint_of OwnAbc.S07R22Star.Plug.stepEqOnePoint' OnePointFlagTheory.stepEqOnePoint OwnAbc.S07R22Star.Plug.spanUnivGtAdd'

-- final name checks (cheap)
#check @OwnAbc.S07R22Star.Star.hLMono_of
#check @OwnAbc.S07R22Star.Star.hLMonoFibreGt_of
#check @OwnAbc.S07R22Star.Star.cardIdentity65_of
#check @OwnAbc.S07R22Star.Star.h0SmulApply_of
#check @OwnAbc.S07R22Star.Star.toNNRealGt2_of
#check @OwnAbc.S07R22Star.Star.realUniv_of
#check @OwnAbc.S07R22Star.Star.spanUnivGtAdd_of
#check @OwnAbc.S07R22Star.Star.distCardLeAntisymmGt_of
#check @OwnAbc.S07R22Star.Call.constCountableGe'
#check @OwnAbc.S07R22Star.Star.stepEqOnePoint_of
#print axioms OwnAbc.S07R22Star.Plug.realUniv'
#print axioms OwnAbc.S07R22Star.Call.constCountableGe'
