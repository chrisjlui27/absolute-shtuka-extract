import OwnAbc.Audit
import P.LocalDegreesAtPrimes.LipschitzStepBounds.StepIdentityDeg
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.StepCondition
import P.GaussianGeometryEstimates.LevelPackages.FieldIdentity
import P.GaussianGeometryEstimates.LevelPackages.Level
import P.GaussianGeometryEstimates.LevelPackages.IdealBoundLevel

/-!
# Step 7 round 20: the window pigeonholes (bundle fields 1, 6) and the place point under `fieldIdentity_11`

Plain math: `research/step7-core/round20/pigeon-memo.md`.

* (a) `Window`: bundle field 1 `stepCondition_23` (`stepCondition23_of`, with the per-prime window bound
  `factorizationBound_of` and, one layer down, the global bound `rangeBound34_of`) and field 6 `stepIdentityDeg`
  (`stepIdentityDeg_of`, with the window-cut identity `cutIntegral_of`).
* (b) `Place`: `locCastNonneg_of`, `distLeLogFinrank_of`, `levelLevelCondition_of` (the place point `Λ = (m·y₀)_q`).
* `Plug`: Facts structures discharged by the release leaves, every field listed; drop-ins with the release statements.
Deeper pieces are hypothesis structures whose fields are typed `type_of% @releaseLemma`. Every `*_of` cites 0 release
theorems (strict check) and adds 0 beyond its statement's vocabulary. The (G)-state measurement of (b) (round 18's
setting, which needs round 3/18's drop-ins) is in `Measure.lean`; the lift family (c) is in `Lifts.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Measurement tools (rounds 18–19, copied: `#r20` = `#b18`, `#r20_deps`/`_block`/`_roots` = `#r19_…`) -/
section ToolsSec
open Lean Meta Elab Command

namespace OwnAbc.S07R20Pigeon.Tools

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

end OwnAbc.S07R20Pigeon.Tools

open OwnAbc.S07R20Pigeon.Tools in
syntax r20Pair := ident " => " ident

open OwnAbc.S07R20Pigeon.Tools in
/-- `#b18[!] targets with a => a', … block b … bundle B … watch x … [add r …]`: (`add`: extra roots, the parts
of a blocked bundle that the target reads) for each target, the closure (substituted, blocked,
projection-aware through the `bundle`s), its size beyond the target's statement vocabulary, the readers of each bundle
with the fields they read, and (with `!`) how many of the beyond-vocabulary theorems each direct constituent of the
target's proof reaches (private helpers expanded one level). Substitutions are type-checked (`isDefEq`). -/
elab "#r20" att:("!")? ppSpace ts:ident* " with " ps:r20Pair,* " block " bs:ident* " bundle " bus:ident*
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

open OwnAbc.S07R20Pigeon.Tools in
/-- `#r20_p c …`: plain closure / beyond vocabulary, with the first beyond-vocabulary names. -/
elab "#r20_p " ts:ident* : command => do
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

/-- `#r20_direct2 c …`: release theorems cited directly by the local closure of `c` (strict check of round 17:
equation lemmas, projections, instances and internal names skipped). Ours = the empty list. -/
elab "#r20_direct2 " ids:ident* : command => do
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


open OwnAbc.S07R20Pigeon.Tools in
/-- `#r20_deps c | core₁ …`: the repository theorems cited directly by `c` (private helpers of `c` expanded one level),
each with its closure, its part outside the core C, and its own part (outside C and the other citations); then
`c` outside C ∪ (all citations). -/
elab "#r20_deps " c:ident " | " cs:ident* : command => do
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

open OwnAbc.S07R20Pigeon.Tools in
/-- `#r20_block core₁ … | t₁ …`: with C = ∪ closure(coreᵢ): each target's closure and its part outside C; the
union and pairwise intersections outside C; the part shared by ≥ 2 targets; each target's own part (outside C and the
other targets). -/
elab "#r20_block " cs:ident* " | " ts:ident* : command => do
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

open OwnAbc.S07R20Pigeon.Tools in
/-- `#r20_roots core₁ … | t₁ … | k`: the theorems outside the core shared by ≥ 2 of the targets, ranked by how much of
that shared block their own closure covers (top `k`); for the top ones, which targets reach them. -/
elab "#r20_roots " cs:ident* " | " ts:ident* " | " k:num : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut C : NameSet := {}
  for c in cs do
    let (cl, c1) := closure env cache {} {} {} #[← resolve c]
    cache := c1
    for n in thmsOf env cl do C := C.insert n
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for t in ts do
    let t' ← resolve t
    let (cl, c1) := closure env cache {} {} {} #[t']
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
    let (cl, c1) := closure env cache {} {} {} #[n]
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


end ToolsSec

/-! ## (a) Field 1: `stepCondition_23` -/
namespace OwnAbc.S07R20Pigeon.Window
open scoped NNReal ENNReal BigOperators
open ExplicitBounds ExplicitBounds.PrimesStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

/-- The per-prime window bound (the release's private `factorizationBound_2`), stated. -/
def FactorizationBound : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {s : ℤ}
    {u G : ℕ}, 2 ≤ k → s ≠ 0 → (u : ℤ) ∣ s → E.subalgebraMvPolynomial (0, 1) →
    E.subalgebraMvPolynomial ((s : ℚ), 1) → ∀ (ℓ : Nat.Primes) (W : Finset ℤ),
    ∑ a ∈ W, AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.ringHomBound (0, 1)).step a)
      ((E.ringHomBound ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ PadicValIntPureTheory.rangeInProof_2 E ℓ

/-- The two inputs of the window pigeonhole `stepCondition_23`. -/
structure SC23Facts : Prop where
  /-- per prime: the window sum of relative positions is at most the prime's total section defect -/
  factBound : FactorizationBound
  /-- global: Σ_ℓ log ℓ · (section defects at ℓ) ≤ Σ_v D(z_v) − D(E(0,1)) + 186 R² log(2HR) -/
  rangeBound : type_of% @PrimesStepTheory.rangeBound_34

/-- **Field 1 of the bundle** (`stepCondition_23`): the window pigeonhole. Release proof, inputs as hypotheses. -/
theorem stepCondition23_of (F : SC23Facts) : StepCondition_10 := by
  intro A d k E s u G L a₀ hk hs hu h₀ hs' hL
  set f : ℤ → ℝ := fun a => AtomToRealNonnegTheory.logFactorization_2 A u G ((E.ringHomBound (0, 1)).step a)
    ((E.ringHomBound ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ logInProof_69 d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ Ultralimits.IndepCondition.valueEqZero_7 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.ringHomBound (0, 1)).step a)
              ((E.ringHomBound ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, AtomToRealNonnegTheory.logFactorization_2, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ Ultralimits.IndepCondition.valueEqZero_7 u, PadicValIntPureTheory.rangeInProof_2 E ℓ * Real.log ℓ :=
          Finset.sum_le_sum fun ℓ _ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (F.factBound d E hk hs hu h₀ hs' ℓ _)
              (Real.log_natCast_nonneg _)
      _ ≤ logInProof_69 d E := F.rangeBound d E h₀ _
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.Ioc a₀ (a₀ + L))
    ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩ (f := fun a => (L : ℝ) * f a)
    (g := fun _ => logInProof_69 d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L))
  exact ⟨a, (Finset.mem_Ioc.1 ha).1, (Finset.mem_Ioc.1 ha).2, hle⟩

/-- The inputs of the per-prime window bound. -/
structure FBFacts : Prop where
  /-- local step bound (Taylor shift by `s` at `ℓ`): relative position ≤ local image defect of the (j+1)-st sections -/
  relLeAdd : type_of% @PrimesStepTheory.relLeAdd_3
  fin : type_of% @ArithmeticGaussianGeometry.finInProof
  finite : type_of% @ArithmeticGaussianGeometry.matrixDistinct
  intStep : type_of% @BinaryForms.Data.onePointInfty
  fibre : type_of% @BinaryForms.Data.stepIdentityUnusedVariablesEq
  realizeBot : type_of% @ArithmeticGaussianGeometry.subEqBot
  toReal : type_of% @ArithmeticGaussianGeometry.toRealIdentity

theorem factorizationBound_of (F : FBFacts) : FactorizationBound := by
  intro A d k E s u G hk hs hu h₀ hs' ℓ W
  set f : ℤ → ℝ := fun a => AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ ((G : ℝ) * u.factorization ℓ)
    ((E.ringHomBound (0, 1)).step a) ((E.ringHomBound ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI₀ : BinaryForms.IsIntegerStepWithin (E.ringHomBound (0, 1)) E.sumR := by
    have h := F.intStep E.toData (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [F.fibre E.toData h₀] at h
  have hI₁ : BinaryForms.IsIntegerStepWithin (E.ringHomBound ((s : ℚ), 1)) E.sumR := by
    have h := F.intStep E.toData (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [F.fibre E.toData hs'] at h
  have hEBound_2 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.sumR)).image fun j : ℕ => (E.sumR : ℤ) - j with hI
  have hout : ∀ a ∉ I, f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.sumR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.sumR : ℝ) := by exact_mod_cast h
      have e₀ : (E.ringHomBound (0, 1)).step (a : ℝ) = ⊤ :=
        top_unique (hI₀.2.1 ▸ (E.ringHomBound (0, 1)).anti hc)
      have e₁ : (E.ringHomBound ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ :=
        top_unique (hI₁.2.1 ▸ (E.ringHomBound ((s : ℚ), 1)).anti (by linarith))
      simp only [hf, AddNeTopToRealLeAddTheory.relGrpOver_5, e₀, e₁, ClosedSubmoduleSystem.subInProof]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.sumR : ℤ) < a := by
        by_contra h'
        exact ha (Finset.mem_image.2 ⟨(E.sumR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
      have hc : (E.sumR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e₀ : (E.ringHomBound (0, 1)).step (a : ℝ) = ⊥ :=
        le_bot_iff.1 (hI₀.2.2 ▸ (E.ringHomBound (0, 1)).anti hc)
      simp only [hf, AddNeTopToRealLeAddTheory.relGrpOver_5, e₀, F.realizeBot]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]
  have hinImpl : ∀ j ∈ Finset.range (2 * E.sumR),
      f ((E.sumR : ℤ) - j) ≤ A.localImageDefect ℓ (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1)) := by
    intro j _
    have h := F.relLeAdd E ℓ s u j G hk hs hu h₀ hs'
    rw [padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2] at h
    simp only [hf, AddNeTopToRealLeAddTheory.relGrpOver_5, F.toReal]
    push_cast
    exact ENNReal.toReal_mono
      (F.finite ℓ (d.summable _ _ (F.fin E.toData E.fin (j + 1)))) h
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ PadicValIntPureTheory.rangeInProof_2 E ℓ := Finset.sum_le_sum hinImpl

end OwnAbc.S07R20Pigeon.Window

/-! ## (a) Field 6: `stepIdentityDeg` -/
namespace OwnAbc.S07R20Pigeon.Window
open scoped NNReal BigOperators
open ExplicitBounds ExplicitBounds.PrimesStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

/-- Splitting an `Ioc` sum (copy of the release's private `iocIdentity_7`; Mathlib only). -/
theorem iocSplit (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

/-- Shifting an `Ioc` sum (copy of the release's private `iocIdentity_8`; Mathlib only). -/
theorem iocShift (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

/-- The facts below the window-cut identity and the window pigeonhole of field 6. -/
structure CutFacts : Prop where
  /-- the cut `z = cut(a, L, y)`: `z_t = y_t` for `t ≤ a`, `z_t = y_{t+L}` for `t > a` (definition unfolding) -/
  cutStep : type_of% @Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10.{0}
  /-- cutting a window keeps integer steps, with range `R + L` -/
  cutInt : type_of% @Ultralimits.AddMonoidAlgebraCondition.supportMonomial_10
  /-- a step function with integer steps in `[−R, R]` integrates as an `Ioc` sum -/
  stepEqIoc : type_of% @BinaryForms.IsIntegerStepWithin.stepEqIoc
  intMono : type_of% @BinaryForms.IsIntegerStepWithin.lamInProof_2
  intData : type_of% @BinaryForms.IsIntegerStepWithin.existsComputableEffectiveCase

/-- The window-cut identity (release private `stepIdentity_58`): `∫ χ(y) = ∫ χ(cut y) + Σ_{i ∈ (a, a+L]} χ(y_i)`. -/
theorem cutIntegral_of (F : CutFacts) {A : ArithmeticGaussianGeometry} {y : A.M.F} {R : ℕ}
    (hy : BinaryForms.IsIntegerStepWithin y R) (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  set z := Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y
  have st : ∀ i : ℤ, z.step (i : ℝ) = if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
    intro i
    rw [F.cutStep]
    simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]
  set N := R + L + a.natAbs
  have hN : (N : ℤ) = R + L + |a| := by simp only [N, Nat.cast_add, Int.natCast_natAbs]
  have ha := abs_nonneg a
  have halImpl := neg_abs_le a
  have hau := le_abs_self a
  rw [F.stepEqIoc (F.intMono hy (by omega : R ≤ N)) χ h₀ h₁,
    F.stepEqIoc (F.intMono (F.cutInt a L hy) (by omega : R + L ≤ N)) χ h₀ h₁, hN]
  set M : ℤ := R + L + |a|
  have high : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℝ) < j := by exact_mod_cast (show (R : ℤ) < j by grind)
      rw [(F.intData hy).high _ hj, h₀]
  have below : ∑ i ∈ Finset.Ioc (-M) a, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by simp [st, (Finset.mem_Ioc.1 hi).2]
  have above : ∑ i ∈ Finset.Ioc a M, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by
      simp [st, not_le.2 (Finset.mem_Ioc.1 hi).1]
  have := iocShift (fun j => χ (y.step (j : ℝ))) a M L
  have := iocSplit (fun i => χ (y.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  have := iocSplit (fun i => χ (y.step (i : ℝ))) (by omega : a ≤ a + L) (by omega : a + L ≤ M)
  have := iocSplit (fun i => χ (y.step (i : ℝ))) (by omega : a + L ≤ M) (by omega : M ≤ M + L)
  have := iocSplit (fun i => χ (z.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  linarith

/-- The remaining inputs of field 6. -/
structure SIDFacts : Prop where
  cut : CutFacts
  /-- **layer cake**: `b_q(y, n) = Σ_steps grpOverPrimes_q(y_a, n)` (`stepIdentity_5`) -/
  layerCake : type_of% @ArithmeticGaussianGeometry.stepIdentity_5
  degBot : type_of% @ArakelovDegree.degEqZero
  degTop : type_of% @ArakelovDegree.degEqZero_2
  grpBot : type_of% @ArithmeticGaussianGeometry.subEqZero_5
  grpTop : type_of% @ArithmeticGaussianGeometry.subEqZero_4
  /-- `radius x ≤ dist(x, const c)` -/
  radiusMin : type_of% @L2Filtration.distBound_72.{0}
  /-- Pythagoras: `dist(x, const c)² = radius² + (firstMoment − c)²` -/
  pyth : type_of% @L2Filtration.distEqPow_3.{0}
  /-- cutting a window is 1-Lipschitz -/
  cutLip : type_of% @Ultralimits.AddMonoidAlgebraCondition.distBound_62.{0}
  cutRange : type_of% @Ultralimits.AddMonoidAlgebraCondition.stepCondition_5.{0}
  finGen : type_of% @ArithmeticGaussianGeometry.IsFiniteStepGenerated.subBound_6
  redStep : type_of% @ArithmeticGaussianGeometry.resEqRed
  ext : type_of% @L2Filtration.ext.{0}
  radNonneg : type_of% @RadialMetricAction.valueNonneg.{0}
  constStep : type_of% @L2Filtration.constEqBot.{0}

/-- Cutting a constant filtration (release private `constIdentity_7`). -/
theorem cutConst_of (F : SIDFacts) {A : ArithmeticGaussianGeometry} (a c : ℝ) (k : ℝ≥0) :
    Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 a k (L2Filtration.const c : A.M.F) =
      L2Filtration.const (max (min c a) (c - k)) := by
  apply F.ext
  funext t
  simp only [F.cut.cutStep, F.constStep]
  have hk : (0 : ℝ) ≤ k := k.coe_nonneg
  split_ifs <;> grind

/-- **Field 6 of the bundle** (`stepIdentityDeg`): the window cut and the window pigeonhole. Release proof, inputs as
hypotheses. -/
theorem stepIdentityDeg_of (F : SIDFacts) : PrimesIntegralIdentityCondition_8 := by
  intro A d q n y R L a hn hfin hlab hL
  have hStepIdentityIdentity := cutIntegral_of F.cut hlab a L d.deg (F.degBot d) (F.degTop d)
  have fEqSum := cutIntegral_of F.cut hlab a L (fun S => A.grpOverPrimes q S n)
    (F.grpBot q n) (F.grpTop q hn)
  set z := Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y
  have hz : A.IsFiniteStepGenerated z := F.finGen hfin F.cutRange
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have logPos : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨hz, F.cut.cutInt a L hlab, ?_, ?_, fun P => ?_, ?_⟩
  · simp only [ArakelovDegree.D]
    linarith
  · have center : dist y (L2Filtration.const (L2Filtration.firstMoment y)) = radius y.shiftByNegFirstMoment := by
      have e := F.pyth hm y (L2Filtration.firstMoment y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (F.radNonneg _) two_ne_zero).1 e
    calc radius z.shiftByNegFirstMoment
        ≤ dist z (L2Filtration.const (max (min (L2Filtration.firstMoment y) (a : ℝ)) (L2Filtration.firstMoment y - (L : ℝ≥0)))) :=
          F.radiusMin hm _ _
      _ = dist z (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) (L2Filtration.const (L2Filtration.firstMoment y) : A.M.F)) := by
          rw [cutConst_of F]
      _ ≤ dist y (L2Filtration.const (L2Filtration.firstMoment y)) := F.cutLip _ _
      _ = radius y.shiftByNegFirstMoment := center
  · apply F.ext
    funext c
    rw [F.redStep, F.cut.cutStep, F.cut.cutStep]
    split_ifs <;> rfl
  · obtain ⟨c, hc, powMemO⟩ := (Finset.Ioc a (a + L)).exists_max_image
      (fun j : ℤ => degLog d q n (y.step (j : ℝ))) ⟨a + L, by simp [hL]⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have total := Finset.sum_le_card_nsmul _ _ _ powMemO
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at total
    simp only [degLog, Finset.sum_add_distrib, ← Finset.mul_sum] at total
    simp only [logInProof_34, degLog, ArakelovDegree.D]
    rw [F.layerCake q hz.1 hn, F.layerCake q hfin.1 hn, fEqSum, mul_add]
    linarith

end OwnAbc.S07R20Pigeon.Window

/-! ## (a) Field 1, one layer down: the global bound `rangeBound_34` -/
namespace OwnAbc.S07R20Pigeon.Window
open scoped NNReal ENNReal BigOperators
open ExplicitBounds ExplicitBounds.PrimesStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

/-- The inputs of the global bound: exact-sequence degree bookkeeping for `ev₀` on the section spaces, the
Siegel-type lower bound for the last section space, and the entropy numerics. -/
structure RBFacts : Prop where
  /-- Siegel-type lower bound: `Σ_v −D(z_v) + Σ_P (local defects)·log P − 90 R² log(2HR) ≤ deg(sections_e)` -/
  siegel : type_of% @RedDisjointEmptyLeftTheory.logLeDeg
  /-- renaming the section space by the shift costs at most `2·lamBinEntropy(2e+1)` -/
  degShift : type_of% @PadicValIntPureTheory.degBoundInProof_5
  /-- the map-degree defect of `ev₀` is at most `2·lamBinEntropy(e+1)` -/
  evDefect : type_of% @PadicValIntPureTheory.integralIdentityLeAdd
  /-- kernel of `ev₀` on `sections_{e+1}` = shifted `sections_e` -/
  kernelEq : type_of% @PadicValIntPureTheory.addEqEvalDistinct_2
  /-- image of `ev₀` on `sections_{e+1}` = step of `E(0,1)` at `R − e` -/
  imageEq : type_of% @IsCoprimePadicValIntTheory.evalDistinctEqStep
  intStep : type_of% @IsCoprimePadicValIntTheory.onePointInfty
  /-- `D` as an `Ioc` sum of step degrees -/
  dIoc : type_of% @ArakelovDegree.iocIdentity_2
  trivD : type_of% @ArakelovDegree.trivIdentity
  trivDeg : type_of% @ArakelovDegree.trivEqDeg
  finGen : type_of% @ArithmeticGaussianGeometry.imageSubset
  fin : type_of% @ArithmeticGaussianGeometry.finInProof
  /-- finite sums of local defects ≤ the global defect -/
  localGlobal : type_of% @ArithmeticGaussianGeometry.summableGtLog
  dNonneg : type_of% @ArakelovDegree.valueNonneg_4
  entropy : type_of% @PadicValIntPureTheory.logBound_9
  heightPos : type_of% @PadicValIntPureTheory.oneBound_4
  entMono : type_of% @monotoneInProof_4

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ}

/-- (release private `rangeEqIoc`; Mathlib only) -/
theorem rangeEqIoc' (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range, Finset.mem_Ioc] at he ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro e _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro e _
    push_cast
    rfl

/-- One step of the telescope (release private `logLeDeg_2`): the local defects of `ev₀` on `sections_{e+1}` at the
primes of `s` are bounded by the degree drop plus the image's degree plus entropy. -/
theorem stepDefect_of (F : RBFacts) (E : SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1))
    (s : Finset Nat.Primes) (e : ℕ) :
    ∑ ℓ ∈ s, A.localImageDefect ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
      d.deg (E.sections e) - d.deg (E.sections (e + 1)) + d.deg ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e)) +
        4 * lamBinEntropy (2 * e + 2) := by
  have word := F.fin E.toData E.fin
  have part : ∑ ℓ ∈ s, A.localImageDefect ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
      A.globalImageDefect (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) := by
    simp only [mul_comm _ (Real.log _)]
    exact (F.localGlobal (d.summable _ _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
  have im : rationalImage (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) =
      (E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e) := by
    simpa [hq] using F.imageEq (p := (0, 1)) E (by rw [hq]; exact h₀) e
  have ev := F.evDefect d (word (e + 1))
  have mul := F.degShift d (word e)
  have h₁ : lamBinEntropy (e + 1 + 1) ≤ lamBinEntropy (2 * e + 2) := F.entMono (by omega)
  have h₂ : lamBinEntropy (2 * e + 1) ≤ lamBinEntropy (2 * e + 2) := F.entMono (by omega)
  rw [ArakelovDegree.integralMapDegreeDefect, F.kernelEq E h₀, im] at ev
  linarith

/-- **The global bound** `rangeBound_34` (release proof, inputs as hypotheses). -/
theorem rangeBound34_of (F : RBFacts) (E : SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, PadicValIntPureTheory.rangeInProof_2 E ℓ * Real.log ℓ ≤ logInProof_69 d E := by
  have word := F.fin E.toData E.fin
  have hq : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
  have lab : BinaryForms.IsIntegerStepWithin (E.ringHomBound (0, 1)) E.sumR := by
    simpa [hq] using F.intStep (p := (0, 1)) E (by rw [hq]; exact h₀)
  have hD := F.dIoc d (CharZeroInjectiveCondition.triv A) (F.finGen E.toData E.fin (0, 1)) lab
  simp only [F.trivD d, F.trivDeg d] at hD
  have lhs : ∑ ℓ ∈ s, PadicValIntPureTheory.rangeInProof_2 E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.sumR),
      ∑ ℓ ∈ s, A.localImageDefect ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ := by
    simp only [PadicValIntPureTheory.rangeInProof_2, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => F.dNonneg d (E.fin v)
  rw [logInProof_69, lhs]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hSLeUniv : d.D (E.ringHomBound (0, 1)) = 0 := by simp [hD, hR]
    simp only [hSLeUniv, hR, mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  have one : ∀ e ∈ Finset.range (2 * E.sumR),
      ∑ ℓ ∈ s, A.localImageDefect ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
        (d.deg (E.sections e) - d.deg (E.sections (e + 1))) +
          d.deg ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e)) + 4 * lamBinEntropy (4 * E.sumR) := fun e he => by
    have step := stepDefect_of d F E h₀ s e
    have matrixEqFinitePlace : lamBinEntropy (2 * e + 2) ≤ lamBinEntropy (4 * E.sumR) :=
      F.entMono (by have := Finset.mem_range.1 he; omega)
    linarith
  have steps : ∑ e ∈ Finset.range (2 * E.sumR), d.deg ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e)) =
      -d.D (E.ringHomBound (0, 1)) := by
    rw [rangeEqIoc', hD, neg_neg]
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub', steps,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  push_cast at sum
  have gam := F.siegel E d hR (e := 2 * E.sumR) (by omega) ∅
  simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at gam
  have top := d.nonpos _ (word 0)
  have powLeAdd := F.entropy hR (F.heightPos E hR)
  linarith

end OwnAbc.S07R20Pigeon.Window

/-! ## (b) `locCastNonneg`, `distLeLogFinrank`, `levelLevelCondition` (the place point `Λ = (m·y₀)_q`) -/
namespace OwnAbc.S07R20Pigeon.Place
open scoped NNReal BigOperators
open ExplicitBounds ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

/-- The level-condition core read by all three: the frame lemma, the distance estimate, and their side conditions. -/
structure CoreFacts : Prop where
  /-- the frame lemma (equidistribution of the renamed residue law; round 3's `levelInProof3'`) -/
  frame : type_of% @LevelLevelData.levelInProof_3
  /-- the level-condition distance estimate `|dist y y' − ext(a,b)| ≤ e + e' + 1`, … (round 3's `distLevel'`) -/
  distLevel : type_of% @LevelLevelData.LevelCondition.distLevel
  depBound : type_of% @depBound_10
  cardBound : type_of% @cardBound_13
  pow56 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_56

/-- The place map of a scaled filtration is Lipschitz. -/
structure ScaleFacts : Prop where
  /-- the place map is 1-Lipschitz on centred filtrations, lands on volume 0, … -/
  placeLip : type_of% @GeometryPlace.integralIdentityIdentity
  scaleShift : type_of% @L2Filtration.eqOrNeFieldSimpEq.{0}
  scaleDist : type_of% @RadialMetricAction.distIdentity.{0}
  /-- centring is 1-Lipschitz (rank 1) -/
  shiftDist : type_of% @L2Filtration.distBound_2.{0}

/-- The inputs of `locCastNonneg` beyond the core. -/
structure LocFacts : Prop where
  core : CoreFacts
  scale : ScaleFacts
  /-- composing the ≤ Q¹⁵ elementary column moves -/
  univDep : type_of% @univDep_3
  /-- moving the base point: `δ ↦ δ + 2 dist(pt, pt')` -/
  basept : type_of% @SubgroupEquivDistCondition.isTranscendenceBasisInProof
  sedMono : type_of% @SubgroupEquivDistCondition.mono
  levelLam4 : type_of% @levelLeLevelLam_4
  pow64 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.powIdentity_64
  pow37 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_37
  lfId : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankIdentity
  lfAnti : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankBound_2
  lfZero : type_of% @LevelLevelData.logFinrankEqLevelLam_2
  oneLeLam : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.oneLeLevelLam
  powPos : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.powStrictBound_3
  lfPos : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankPos

/-- The inputs of `distLeLogFinrank` beyond the core. -/
structure DistFacts : Prop where
  core : CoreFacts
  scale : ScaleFacts
  /-- the place map commutes with renamings -/
  renamePlace : type_of% @ArithmeticGaussianGeometry.placeEq
  renameScale : type_of% @GaussianGeometry.subgroupEquivNatAbsEq
  locMeasure : type_of% @submoduleConditionLocMeasure
  smul : type_of% @LevelLevelData.LevelCondition.smul
  valE : type_of% @LevelLevelData.LevelCondition.valEMembership
  oneLeLF : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.oneLeLogFinrank

/-- The inputs of `levelLevelCondition` beyond the core. -/
structure LDFacts : Prop where
  core : CoreFacts
  /-- `dist((y)_q, o) = radius(y)` -/
  radiusPlace : type_of% @GeometryPlace.distIdentity_5
  scaleShift : type_of% @L2Filtration.eqOrNeFieldSimpEq.{0}
  scaleRadius : type_of% @RadialMetricAction.valuationIdentity_3.{0}
  levelLam2 : type_of% @levelLeLevelLam_2
  lfAnti : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankBound_2
  pow37 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_37
  lfZero : type_of% @LevelLevelData.logFinrankEqLevelLam_2
  lamPos : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.levelLamPos
  pos3 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.valuePos_3
  pos36 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.valuePos_36
  lfId2 : type_of% @LevelLevelData.logFinrankIdentity_2

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

/-- (release private `distBound_95`) the place map of `m·y` is `m`-Lipschitz in `y`. -/
theorem placeScale_of (PF : ScaleFacts) (q : Nat.Primes) (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine (PF.placeLip (A.pl q) _ _).1.trans ?_
  rw [PF.scaleShift, PF.scaleShift, PF.scaleDist, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (PF.shiftDist (A.pl q).totalRank_eq_one y y') (Nat.cast_nonneg m)

/-- (release private `distBound_99`) a renaming moves the place point of `m·y` by at most `m · dist(g y, y)`. -/
theorem placeRename_of (PF : ScaleFacts) (renamePlace : type_of% @ArithmeticGaussianGeometry.placeEq)
    (renameScale : type_of% @GaussianGeometry.subgroupEquivNatAbsEq) (q : Nat.Primes) (g : subgroupEquiv) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ≤
      m * dist (g • y) y := by
  rw [← (renamePlace A q g _ y ((A.pl q).isUnitIffEval y)).1, renameScale A.toGaussianGeometry]
  exact placeScale_of PF q m (g • y) y

/-- (release private `addLePow_196`) -/
theorem twoLeQ59_of (pow56 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_56) (h : K.AddBoundPowBoundLevelLamLevelData) : 1 + 1 ≤ K.Q ^ 59 := by
  have := pow56 h (i := 0) (j := 59) (by norm_num)
  rw [pow_zero] at this
  omega

namespace ValuationCondition_4
variable {R : DepSubmoduleDisjointSpanDepData K dep τ} {q : Nat.Primes} {m : ℕ}

/-- `locCastNonneg`: the composite column move `univInProof(q^m)` moves the place point `Λ` little (release proof). -/
theorem locCastNonneg_of (F : LocFacts)
    (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m) :
    R.UnivDepCondition q m := by
  have hloc : ∀ α, ResidueGeometry.Loc (R.Z α) := R.hElimGt.1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hfam := (F.core.frame (K := K) h (Z' := R.Z) 1 R.hElimGt (fun α => (F.core.depBound h α).2)
    (F.core.cardBound h hs).1).2.1
  have hc := twoLeQ59_of F.core.pow56 h
  have hy := (F.core.distLevel h hfam R.depInProof_9 R.toPDet.2 (by norm_num) (by norm_num) hc).1
  have hd : dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (R.iffLinearIndependentSubmodule q m) ≤
      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.levelLam + (K.logFinrank_3 60 + K.logFinrank_3 60 + 1)) := by
    refine (placeScale_of F.scale q m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [dist_comm]
    linarith [(abs_le.1 hy).2, F.levelLam4 h hs]
  have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
    rw [F.pow64 h K.π (a := 15) (i := 5) (j := 20) rfl]
    have := F.pow37 h (i := 0) (j := 5) (by norm_num)
    rw [pow_zero] at this
    exact div_le_div_of_nonneg_left h.arithmeticOrder.1.le (by norm_num) (by linarith)
  have e1 : (K.Q : ℝ) ^ 15 * (m * K.logFinrank_3 59) = m * K.logFinrank_3 44 := by
    rw [mul_left_comm, F.lfId h (a := 15) (i := 44) rfl]
  have hQ2Impl := F.pow37 h (i := 0) (j := 2) (by norm_num)
  have hLogIdentity_13 := F.lfAnti h (i := 0) (j := 44) (by norm_num)
  have relIndexInProof_2 := F.lfAnti h (i := 0) (j := 60) (by norm_num)
  rw [F.lfZero K] at hLogIdentity_13 relIndexInProof_2
  have hunit : K.logFinrank_3 44 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.levelLam + (K.logFinrank_3 60 + K.logFinrank_3 60 + 1)) ≤
      2 * (K.Q : ℝ) ^ 2 * K.levelLam := by
    nlinarith [F.oneLeLam h]
  refine F.sedMono (F.basept (R.iffLinearIndependentSubmodule q m) (F.univDep h hs hloc
    (div_nonneg h.arithmeticOrder.1.le (F.powPos h 20).le) (mul_nonneg hm (F.lfPos h 59).le) hg.step)) hp ?_
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hunit hm]

/-- `distLeLogFinrank`: an off renaming moves `Λ` by at most `3m·logFinrank₆₀` (release proof). -/
theorem distLeLogFinrank_of (F : DistFacts)
    (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (hg : ValuationCondition_4 R q m) (g : subgroupEquiv) (hoff : ExplicitBoundsCondition (submoduleInProof_91 g (R.Z ∘
        Sum.inl)) (R.Z ∘ Sum.inl) K.π) :
    dist (g • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m) ≤ m * (3 * K.logFinrank_3 60) := by
  have elimInProof_171 : LocMeasureCondition_4 (R.Z ∘ Sum.inl) (depInProof_35 K dep ∘ Sum.inl) 0 :=
    F.locMeasure.1 R.Z (depInProof_35 K dep) 0 R.hElimGt ⟨Sum.inl, Sum.inl_injective⟩
  have hfam := (F.core.frame (K := K) h (Z' := R.Z ∘ Sum.inl) 1 elimInProof_171 (fun α => (F.core.depBound h _).2)
    (F.core.cardBound h hs).2.1).2.1
  have hc := twoLeQ59_of F.core.pow56 h
  have algebraMapInProof_147 := F.valE h (i := 99) hoff (F.smul h g (fun α => R.hElimGt.1 (Sum.inl α)) R.inlDep)
  have hy := (F.core.distLevel h hfam algebraMapInProof_147 R.inlDep (by norm_num) (by norm_num) hc)
  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.logFinrank_3 60 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, F.oneLeLF h (i := 60) le_rfl]
  exact (placeRename_of F.scale F.renamePlace F.renameScale q g m R.y₀).trans (mul_le_mul_of_nonneg_left this m.cast_nonneg)

/-- `levelLevelCondition`: `log q · dist(Λ, o) ≤ Q⁸ λ J` (release proof). -/
theorem levelLevelCondition_of (F : LDFacts)
    (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m) :
    LogDistCondition_2 K q (R.iffLinearIndependentSubmodule q m) := by
  have hfam := (F.core.frame (K := K) h (Z' := R.Z) 1 R.hElimGt (fun α => (F.core.depBound h α).2)
    (F.core.cardBound h hs).1).2.1
  have hc := twoLeQ59_of F.core.pow56 h
  have hy := (F.core.distLevel h hfam R.depInProof_9 R.depInProof_9 (by norm_num) (by norm_num)
    hc).2.2.1
  have hN : 0 ≤ radius R.y₀.shiftByNegFirstMoment := by
    rw [← F.radiusPlace (A.pl q)]
    exact dist_nonneg
  have hlu : m * Real.log (q : ℕ) ≤ K.levelInProof_2 := by linarith [hg.hi, h.powLeLog.1]
  have hLamIdentity_6 : K.logFinrank_3 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.levelLam / 2 * K.J := by
    have h1 := F.lfAnti h (i := 0) (j := 73) (by norm_num)
    have h2 := F.pow37 h (i := 0) (j := 8) (by norm_num)
    rw [F.lfZero K, pow_zero] at *
    exact mul_le_mul_of_nonneg_right (by nlinarith [F.lamPos h]) (F.pos3 h).le
  unfold LogDistCondition_2 DepSubmoduleDisjointSpanDepData.iffLinearIndependentSubmodule
  rw [F.radiusPlace, F.scaleShift, F.scaleRadius, NNReal.coe_natCast]
  calc Real.log (q : ℕ) * (m * radius R.y₀.shiftByNegFirstMoment) = (m * Real.log (q : ℕ)) * radius R.y₀.shiftByNegFirstMoment := by ring
    _ ≤ K.levelInProof_2 * (SubalgebraDifferentiableOnCondition.extIffInProof K.level (depInProof_32 K dep τ) 0 + K.logFinrank_3 60) :=
        by
        gcongr
        · exact (F.pos36 h).le
        · linarith [(abs_le.1 hy).2]
    _ = K.levelInProof_2 * SubalgebraDifferentiableOnCondition.extIffInProof K.level (depInProof_32 K dep τ) 0 + K.logFinrank_3 73 *
        K.J := by
        rw [mul_add, F.lfId2 K]
    _ ≤ (K.Q : ℝ) ^ 8 * K.levelLam * K.J := by
        linarith [F.levelLam2 h hs]

end ValuationCondition_4
end OwnAbc.S07R20Pigeon.Place

/-! ## Plugs: every field given explicitly by the release leaf (drop-ins with the release statements) -/
namespace OwnAbc.S07R20Pigeon.Plug
open ExplicitBounds ExplicitBounds.PrimesStepTheory ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction
open OwnAbc.S07R20Pigeon.Window OwnAbc.S07R20Pigeon.Place

theorem fbFacts : FBFacts :=
  { relLeAdd := PrimesStepTheory.relLeAdd_3
    fin := ArithmeticGaussianGeometry.finInProof
    finite := ArithmeticGaussianGeometry.matrixDistinct
    intStep := BinaryForms.Data.onePointInfty
    fibre := BinaryForms.Data.stepIdentityUnusedVariablesEq
    realizeBot := ArithmeticGaussianGeometry.subEqBot
    toReal := ArithmeticGaussianGeometry.toRealIdentity }

theorem factorizationBound' : FactorizationBound := factorizationBound_of fbFacts

theorem rbFacts : RBFacts :=
  { siegel := RedDisjointEmptyLeftTheory.logLeDeg
    degShift := PadicValIntPureTheory.degBoundInProof_5
    evDefect := PadicValIntPureTheory.integralIdentityLeAdd
    kernelEq := PadicValIntPureTheory.addEqEvalDistinct_2
    imageEq := IsCoprimePadicValIntTheory.evalDistinctEqStep
    intStep := IsCoprimePadicValIntTheory.onePointInfty
    dIoc := ArakelovDegree.iocIdentity_2
    trivD := ArakelovDegree.trivIdentity
    trivDeg := ArakelovDegree.trivEqDeg
    finGen := ArithmeticGaussianGeometry.imageSubset
    fin := ArithmeticGaussianGeometry.finInProof
    localGlobal := ArithmeticGaussianGeometry.summableGtLog
    dNonneg := ArakelovDegree.valueNonneg_4
    entropy := PadicValIntPureTheory.logBound_9
    heightPos := PadicValIntPureTheory.oneBound_4
    entMono := monotoneInProof_4 }

/-- Drop-in for the global bound `rangeBound_34`. -/
theorem rangeBound34' : type_of% @PrimesStepTheory.rangeBound_34 :=
  @fun _ d _ E h₀ s => rangeBound34_of d rbFacts E h₀ s

theorem sc23Facts : SC23Facts :=
  { factBound := factorizationBound'
    rangeBound := rangeBound34' }

/-- Drop-in for bundle field 1 (`stepCondition_23`). -/
theorem stepCondition23' : StepCondition_10 := stepCondition23_of sc23Facts

theorem cutFacts : CutFacts :=
  { cutStep := Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10
    cutInt := Ultralimits.AddMonoidAlgebraCondition.supportMonomial_10
    stepEqIoc := BinaryForms.IsIntegerStepWithin.stepEqIoc
    intMono := BinaryForms.IsIntegerStepWithin.lamInProof_2
    intData := BinaryForms.IsIntegerStepWithin.existsComputableEffectiveCase }

theorem sidFacts : SIDFacts :=
  { cut := cutFacts
    layerCake := ArithmeticGaussianGeometry.stepIdentity_5
    degBot := ArakelovDegree.degEqZero
    degTop := ArakelovDegree.degEqZero_2
    grpBot := ArithmeticGaussianGeometry.subEqZero_5
    grpTop := ArithmeticGaussianGeometry.subEqZero_4
    radiusMin := L2Filtration.distBound_72
    pyth := L2Filtration.distEqPow_3
    cutLip := Ultralimits.AddMonoidAlgebraCondition.distBound_62
    cutRange := Ultralimits.AddMonoidAlgebraCondition.stepCondition_5
    finGen := ArithmeticGaussianGeometry.IsFiniteStepGenerated.subBound_6
    redStep := ArithmeticGaussianGeometry.resEqRed
    ext := L2Filtration.ext
    radNonneg := RadialMetricAction.valueNonneg
    constStep := L2Filtration.constEqBot }

/-- Drop-in for bundle field 6 (`stepIdentityDeg`). -/
theorem stepIdentityDeg' : PrimesIntegralIdentityCondition_8 := stepIdentityDeg_of sidFacts

theorem coreFacts : CoreFacts :=
  { frame := LevelLevelData.levelInProof_3
    distLevel := LevelLevelData.LevelCondition.distLevel
    depBound := depBound_10
    cardBound := cardBound_13
    pow56 := LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_56 }

theorem scaleFacts : ScaleFacts :=
  { placeLip := GeometryPlace.integralIdentityIdentity
    scaleShift := L2Filtration.eqOrNeFieldSimpEq
    scaleDist := RadialMetricAction.distIdentity
    shiftDist := L2Filtration.distBound_2 }

theorem locFacts : LocFacts :=
  { core := coreFacts
    scale := scaleFacts
    univDep := univDep_3
    basept := SubgroupEquivDistCondition.isTranscendenceBasisInProof
    sedMono := SubgroupEquivDistCondition.mono
    levelLam4 := levelLeLevelLam_4
    pow64 := LevelLevelData.AddBoundPowBoundLevelLamLevelData.powIdentity_64
    pow37 := LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_37
    lfId := LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankIdentity
    lfAnti := LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankBound_2
    lfZero := LevelLevelData.logFinrankEqLevelLam_2
    oneLeLam := LevelLevelData.AddBoundPowBoundLevelLamLevelData.oneLeLevelLam
    powPos := LevelLevelData.AddBoundPowBoundLevelLamLevelData.powStrictBound_3
    lfPos := LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankPos }

theorem distFacts : DistFacts :=
  { core := coreFacts
    scale := scaleFacts
    renamePlace := ArithmeticGaussianGeometry.placeEq
    renameScale := GaussianGeometry.subgroupEquivNatAbsEq
    locMeasure := submoduleConditionLocMeasure
    smul := LevelLevelData.LevelCondition.smul
    valE := LevelLevelData.LevelCondition.valEMembership
    oneLeLF := LevelLevelData.AddBoundPowBoundLevelLamLevelData.oneLeLogFinrank }

theorem ldFacts : LDFacts :=
  { core := coreFacts
    radiusPlace := GeometryPlace.distIdentity_5
    scaleShift := L2Filtration.eqOrNeFieldSimpEq
    scaleRadius := RadialMetricAction.valuationIdentity_3
    levelLam2 := levelLeLevelLam_2
    lfAnti := LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankBound_2
    pow37 := LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_37
    lfZero := LevelLevelData.logFinrankEqLevelLam_2
    lamPos := LevelLevelData.AddBoundPowBoundLevelLamLevelData.levelLamPos
    pos3 := LevelLevelData.AddBoundPowBoundLevelLamLevelData.valuePos_3
    pos36 := LevelLevelData.AddBoundPowBoundLevelLamLevelData.valuePos_36
    lfId2 := LevelLevelData.logFinrankIdentity_2 }

theorem locCastNonneg' : type_of% @ValuationCondition_4.locCastNonneg :=
  @fun _ _ _ _ _ _ _ _ _ _ _ _ h hs hg =>
    Place.ValuationCondition_4.locCastNonneg_of locFacts h hs hg

theorem distLeLogFinrank' : type_of% @ValuationCondition_4.distLeLogFinrank :=
  @fun _ _ _ _ _ _ _ _ _ _ _ _ h hs hg g hoff =>
    Place.ValuationCondition_4.distLeLogFinrank_of distFacts h hs hg g hoff

theorem levelLevelCondition' : type_of% @ValuationCondition_4.levelLevelCondition :=
  @fun _ _ _ _ _ _ _ _ _ _ _ _ h hs hg =>
    Place.ValuationCondition_4.levelLevelCondition_of ldFacts h hs hg

end OwnAbc.S07R20Pigeon.Plug

/-! ## Audit (outputs in `audit-output.txt`) -/
open ExplicitBounds ExplicitBounds.PrimesStepTheory ExplicitBounds.PrimeLevels ExplicitBounds.PrimeLevels.ValuationCondition_4
-- (run 1) strict check and vocabulary of the layers
-- #r20_direct2 OwnAbc.S07R20Pigeon.Window.stepCondition23_of OwnAbc.S07R20Pigeon.Window.factorizationBound_of OwnAbc.S07R20Pigeon.Window.rangeBound34_of OwnAbc.S07R20Pigeon.Window.stepDefect_of OwnAbc.S07R20Pigeon.Window.cutIntegral_of OwnAbc.S07R20Pigeon.Window.cutConst_of OwnAbc.S07R20Pigeon.Window.stepIdentityDeg_of OwnAbc.S07R20Pigeon.Place.ValuationCondition_4.locCastNonneg_of OwnAbc.S07R20Pigeon.Place.ValuationCondition_4.distLeLogFinrank_of OwnAbc.S07R20Pigeon.Place.ValuationCondition_4.levelLevelCondition_of
-- #r20_p OwnAbc.S07R20Pigeon.Window.stepCondition23_of OwnAbc.S07R20Pigeon.Window.factorizationBound_of OwnAbc.S07R20Pigeon.Window.rangeBound34_of OwnAbc.S07R20Pigeon.Window.stepIdentityDeg_of OwnAbc.S07R20Pigeon.Place.ValuationCondition_4.locCastNonneg_of OwnAbc.S07R20Pigeon.Place.ValuationCondition_4.distLeLogFinrank_of OwnAbc.S07R20Pigeon.Place.ValuationCondition_4.levelLevelCondition_of
-- (run 2) drop-ins vs release
-- #r20_p OwnAbc.S07R20Pigeon.Plug.stepCondition23' stepCondition_23 OwnAbc.S07R20Pigeon.Plug.rangeBound34' rangeBound_34 OwnAbc.S07R20Pigeon.Plug.stepIdentityDeg' stepIdentityDeg OwnAbc.S07R20Pigeon.Plug.locCastNonneg' locCastNonneg OwnAbc.S07R20Pigeon.Plug.levelLevelCondition' levelLevelCondition OwnAbc.S07R20Pigeon.Plug.distLeLogFinrank' distLeLogFinrank
-- (run 3) consumers of fields 1 and 6, bundle-aware, release and with our drop-ins
-- #r20! NumFactorialBoundRootAckLevelData.levelInProof_10 DepPrimesMatrixDepData.bLeLogFinrank with block bundle sumCongrMatrixBound watch stepCondition_23 stepIdentityDeg
-- #r20 NumFactorialBoundRootAckLevelData.levelInProof_10 DepPrimesMatrixDepData.bLeLogFinrank with stepCondition_23 => OwnAbc.S07R20Pigeon.Plug.stepCondition23', stepIdentityDeg => OwnAbc.S07R20Pigeon.Plug.stepIdentityDeg' block bundle sumCongrMatrixBound watch stepCondition_23 stepIdentityDeg OwnAbc.S07R20Pigeon.Plug.stepCondition23' OwnAbc.S07R20Pigeon.Plug.stepIdentityDeg'
-- (run 4) one layer down: constituents of the field-1 leaves
-- #r20_deps stepCondition_23 |
-- #r20_deps rangeBound_34 |
-- #r20_deps relLeAdd_3 |
-- #r20_deps stepIdentityDeg |
-- #r20_deps ArithmeticProofFramework.ArithmeticGaussianGeometry.stepIdentity_5 |
-- final name checks (cheap)
#check @OwnAbc.S07R20Pigeon.Window.stepCondition23_of
#check @OwnAbc.S07R20Pigeon.Window.factorizationBound_of
#check @OwnAbc.S07R20Pigeon.Window.rangeBound34_of
#check @OwnAbc.S07R20Pigeon.Window.stepIdentityDeg_of
#check @OwnAbc.S07R20Pigeon.Place.ValuationCondition_4.locCastNonneg_of
#check @OwnAbc.S07R20Pigeon.Place.ValuationCondition_4.distLeLogFinrank_of
#check @OwnAbc.S07R20Pigeon.Place.ValuationCondition_4.levelLevelCondition_of
#check @OwnAbc.S07R20Pigeon.Plug.stepCondition23'
#check @OwnAbc.S07R20Pigeon.Plug.stepIdentityDeg'
#check @OwnAbc.S07R20Pigeon.Plug.locCastNonneg'
#print axioms OwnAbc.S07R20Pigeon.Plug.stepCondition23'
#print axioms OwnAbc.S07R20Pigeon.Plug.stepIdentityDeg'
#print axioms OwnAbc.S07R20Pigeon.Plug.locCastNonneg'
#print axioms OwnAbc.S07R20Pigeon.Plug.distLeLogFinrank'
#print axioms OwnAbc.S07R20Pigeon.Plug.levelLevelCondition'
