import OwnAbc.Audit
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower

/-!
# Step 7 round 20 (c): the lift family over a lifting model — tent lift (T3), rounding (T4), good-of-lift (T5)

Plain math: `research/step7-core/round20/pigeon-memo.md`, section (c).

* `Lift.liftGt_of` (`TruncFacts`), `Lift.distLePow6_of` (`RoundFacts`): T4 rounding `LiftingModel.distLePow_6`;
* `Lift.algebIdentity_of` (`GoodFacts`): T5 good-of-lift `LiftingModel.Lift.algebIdentity`;
* `Lift.liftEqLab_of` (`TentFacts`): T3 tent lift `LiftingModel.liftEqLab`;
* `Plug`: the Facts discharged by the release leaves (every field listed) and the drop-ins with the release statements.
Every `*_of` cites 0 release theorems (strict check); `liftEqLab_of` adds 10 beyond vocabulary, all instance proofs
(`IsIsometricSMul`/`SMulCommClass` of the renaming action, found by typeclass resolution), the others 0.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Measurement tools (rounds 18–19, copied) -/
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


/-! ## (c) The lift family over a lifting model: tent lift (T3), rounding (T4), good-of-lift (T5) -/
namespace OwnAbc.S07R20Pigeon.Lift
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ}
  {G : PrimePowerFiltrationRule W j} [W.IsDense]

/-! ### (T4) rounding -/

/-- Truncation of a lift (projection to the radius-`c` cone) is a lift with truncated weight. -/
structure TruncFacts : Prop where
  /-- `shiftProj_c x` is a lift with weight `c ⊓ β` (for `β ≤ ϱ` supported in the window) -/
  trunc : type_of% @IsDenseEqvTheory_2.liftGt_2
  /-- lifts scale: `c • q` is a lift with weight `c • γ` -/
  smul : type_of% @LiftingModel.Lift.smul
  /-- the tent is `≤ η l / 2` and positive exactly on the window -/
  tentSupp : type_of% @IsAdmissibleWindow.memLowLe

/-- `LiftingModel.liftGt`: the truncation of `ρ`·(tent lift) at radius `l` is a lift with weight `l ⊓ ρ·tent`. -/
theorem liftGt_of (F : TruncFacts) (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l)
    (hG : IsGoodRule D η l j G) {q : PrimePowerFiltrationRule W (j + 1)}
    (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • windowTent η l) (shiftProj W l.toNNReal fun E => ρ • q E) := by
  have hl : 0 < l := by linarith [h.two_le_l]
  have le : l ≤ hiEnd η l := by show l ≤ l * (1 + η / 2); nlinarith [h.eta_pos]
  refine F.trunc h hG (F.smul h hG hq ρ) (Real.toNNReal_pos.2 hl).ne'
    ((Real.toNNReal_le_toNNReal le).trans (le_mul_of_one_le_left' hρ)) (fun μ => mul_le_mul_right ?_ ρ) fun μ hμ => ?_
  · exact (Real.le_toNNReal_iff_coe_le (hl.le.trans le)).2 (by nlinarith [(F.tentSupp h μ).1, h.eta_lt])
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((F.tentSupp h μ).2.1 e)), smul_eq_mul, mul_zero]

/-- The inputs of the rounding step. -/
structure RoundFacts : Prop where
  trunc : TruncFacts
  /-- completeness: lifts whose weights converge in `L²(logMeasure)` have a limit lift -/
  complete : type_of% @LiftingModel.existsLift_2
  /-- `‖l ⊓ ρ·tent − l·1_window‖²_{L²} ≤ l²/ρ` -/
  l2err : type_of% @IsDenseEqvTheory_2.toNNRealLePow_2
  /-- isometry: `dist(x L, x' L)² = ‖β − β'‖²_{L²}` for lifts of equal radius -/
  isom : type_of% @IsDenseEqvTheory_2.distEqIntegral_2
  indBdd : type_of% @indicatorBase_2
  bddSmul : type_of% @IsBoundedWeight.smul

/-- **(T4) rounding** `LiftingModel.distLePow_6` (release proof, inputs as hypotheses). -/
theorem distLePow6_of (F : RoundFacts) (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l)
    (hG : IsGoodRule D η l j G) {q : PrimePowerFiltrationRule W (j + 1)}
    (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) :
    ∃ G', O.Lift 1 (windowIndicator η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, IsUniformLocal L →
      dist (shiftProj W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : l.toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by linarith [h.two_le_l])).ne'
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  obtain ⟨q', hq'⟩ := F.complete h hG (fun n => liftGt_of F.trunc O h hG hq (one_le n))
    (F.bddSmul (F.indBdd η l) l.toNNReal)
    (squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => F.l2err h (one_le n))
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l ^ 2)))
  have lift := F.trunc.smul h hG hq' l.toNNReal⁻¹
  rw [inv_mul_cancel₀ hl, inv_smul_smul₀ hl] at lift
  refine ⟨_, lift, fun ρ hρ L hL => ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hl, one_smul, F.isom h hG (liftGt_of F.trunc O h hG hq hρ) hq' hL]
  exact F.l2err h hρ

/-! ### (T5) good-of-lift -/

/-- The inputs of good-of-lift: unit invariance, monotonicity and the two base lifts, the weight identity, the mass
formula. -/
structure GoodFacts : Prop where
  unitInv : type_of% @LiftingModel.Lift.mvPolynomialIdentity
  /-- monotonicity of lifts in `(ϱ, γ)` -/
  mono : type_of% @LiftingModel.Lift.mono
  /-- `Le` with the low-digit extension, one level up -/
  lowExt : type_of% @IsGoodRule.eqvReflLeSucc
  /-- `G.up` is a lift with `(1, 0)` -/
  base0 : type_of% @LiftingModel.liftInProof_2
  /-- the low-digit extension is a lift with `(1, 1)` -/
  base1 : type_of% @LiftingModel.liftInProof_5
  boxCongr : type_of% @IsDenseEqvTheory_2.spanIdentity
  /-- `liftDigitWeight(ϱ, γ)` for `γ` supported in the window -/
  weightEq : type_of% @IsDenseEqvTheory_2.mulIdentity_128
  /-- **mass formula** `⟨entropy L, q L⟩ = ϱ j windowMass + ∫ γ` -/
  mass : type_of% @LiftingModel.Lift.eNNRealLeMetric
  /-- `∫ 1_window dlogMeasure = windowMass` -/
  indMass : type_of% @IsAdmissibleWindow.indicatorBaseIdentity

/-- **(T5) good-of-lift** `LiftingModel.Lift.algebIdentity` (release proof, inputs as hypotheses). -/
theorem algebIdentity_of (F : GoodFacts) {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l)
    (hG : IsGoodRule D η l j G) {G' : PrimePowerFiltrationRule W (j + 1)}
    (hG' : O.Lift 1 (windowIndicator η l) G') : IsGoodRule D η l (j + 1) G' := by
  refine ⟨hG'.isCenteredEquivariant, fun β E hE => F.unitInv h hG hG' β hE, F.mono h hG hG' hG' le_rfl fun _ _ => le_rfl,
    fun E hE => ?_, fun E hE => ?_, F.lowExt h hG hG'.isCenteredEquivariant (by simpa using hG'.le)
      (F.mono h hG (F.base0 O h hG) hG' le_rfl fun _ _ => zero_le)
      (F.mono h hG hG' (F.base1 O h hG) le_rfl fun μ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) μ)⟩
  · convert hG'.isAsymptotic_digitFiltration E hE using 1
    refine F.boxCongr fun i hi => congrArg (D.weightedFiltration · _) (funext fun μ => ?_)
    rw [F.weightEq (γ := windowIndicator η l) fun μ hμ => Set.indicator_of_notMem hμ _, one_mul]
    split_ifs with h₁ h₂
    exacts [rfl, rfl, absurd (Finset.mem_range.1 hi) (by omega)]
  · rw [F.mass h hG hG' hE, (F.indMass h).1]
    push_cast
    ring

/-! ### (T3) the tent lift via `lab` -/

/-- The inputs of the tent lift. -/
structure TentFacts : Prop where
  /-- two weights `a, a'` whose `S`-restrictions are linearly independent at the primes (the indicator split) -/
  existsInd : type_of% @LevelLift.existsIndicator
  /-- a base `g` of `GL` mod `p^j` in general position for the points `0, 2, 6` -/
  existsBase : type_of% @LevelLift.existsRangeAlgebraicIndependent
  /-- the fibre of `lab x` at the three nodes is a "ball datum" over the model -/
  ballData : type_of% @LevelLift.aevalEqAlgebraMap
  /-- **limit signature**: a ball datum has a limit `Φ` (the `subfieldInProof_3` package) -/
  existsLim : type_of% @LevelLift.existsLimSig
  /-- the limit gives a tent lift -/
  limLift : type_of% @LevelLift.subfieldInProof_3.lift
  limSplit : type_of% @LevelLift.subfieldInProof_3.split
  limFix : type_of% @LevelLift.subfieldInProof_3.aevalEqU
  pairUnif : type_of% @LevelLift.submoduleZModFinrankIdentity
  /-- a lift's `lab` at a point `s` is computed by any unit matrix sending `s` to `∞` -/
  labAt : type_of% @LiftingModel.Lift.onePointInfty_4
  unitMat : type_of% @LevelLift.isUnitMatrixZMod
  digitC : type_of% @LevelLift.zModEqC
  digitOne : type_of% @LevelLift.zModEqOne_2
  proj : type_of% @projIdentity
  fixClosed : type_of% @submoduleMatrixIsClosed
  base0 : type_of% @LevelLift.Base.lEqZero
  base1 : type_of% @LevelLift.Base.singleIdentity_11
  eqvEqY : type_of% @eqvEqY
  genPos2 : type_of% @LevelLift.generalPositionSubmoduleZMod_2
  genPos : type_of% @LevelLift.generalPositionSubmoduleZMod
  boxComm : type_of% @boxMidIdentityEq.{0}
  conj : type_of% @LevelLift.algebraicNumbersEqConj
  indep : type_of% @indepIff
  pointUnif : type_of% @zModInfty
  smulBox : type_of% @isometrySmulLipschitzWithEq
  eqvScale : type_of% @LevelLift.eqvSmulGt
  upEqv : type_of% @LevelLift.leSuccSubmoduleZMod
  smulCut : type_of% @monoSubsetUnionRightEq
  smulFib : type_of% @actSubmoduleGt
  fixLoc : type_of% @IsFixedByStabilizer.impMono

/-- **(T3) tent lift** `LiftingModel.liftEqLab` (release proof, inputs as hypotheses). -/
theorem liftEqLab_of (F : TentFacts) (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l)
    (hG : IsGoodRule D η l j G) {S : Set ℝ} (hS : MeasurableSet S)
    (hA : window η l ⊆ S) {x : PrimePowerFiltrationRule W (j + 1)} (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (hiEndNNReal η l) (windowTent η l) q ∧ ∀ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) →
      aevalEqRange W (aevalIdentity_4 η l) (fibZMod p (onePointZMod_5 p) (lab x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        lab q (fun E => hiEndNNReal η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨primeInProof_36, primeInProof_37, hb⟩ := F.existsInd h
  obtain ⟨g, hg⟩ := F.existsBase (j := j) h
  have hu := F.ballData h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := F.existsLim h hG hb hS hA hu
  have hq := F.limLift h hG hΦ hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have distInProof_12 := F.pairUnif g zero_ne_one
  have base := F.labAt h hG hq distInProof_12 _ (F.unitMat h) (6 : ZMod p)
    ((F.digitC 6).trans ((mul_one _).symm.trans (congrArg _ F.digitOne.symm)))
  have fix : IsFixedByStabilizer (LevelLift.submoduleZMod_6 p j 0)
      (projFixedByStabilizer (LevelLift.submoduleZMod_6 p j 0) Φ) :=
    (F.proj (F.fixClosed _).1 (F.fixClosed _).2 Φ).1
  rw [F.base0 hg, F.base1 hg, (F.eqvEqY (F.genPos2 0).valuationIdentity_2 fix).2, F.boxComm, ← F.limSplit h hG hΦ] at base
  obtain ⟨σ, hσ⟩ := F.conj distInProof_12 hE
  obtain rfl : moveVar σ (evenForm (column g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl : moveVar σ (evenForm (column g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move : ∀ {x : PrimePowerFiltrationRule W (j + 1)} (c : ℝ≥0), Eqv x → ∀ s : OnePoint (ZMod p),
      σ • lab x (fun E => c • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1)) s =
        lab x (fun E => c • G.up (j + 1) E) (moveVar σ (evenForm (column g 0))) (moveVar σ (evenForm (column g 1))) s :=
    fun c hx s => by
    obtain ⟨u, u', -⟩ := F.indep.1 (F.pointUnif distInProof_12 s).1
    rw [lab, F.smulBox, hx σ _ u, (F.eqvScale (F.upEqv h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.isCenteredEquivariant.eqv, ← (hΦ.cut (F.limFix h hG hΦ)).trans base,
    F.smulCut σ (F.fixLoc hu.fix (F.genPos zero_ne_one).valuationIdentity_2.1), F.smulFib]
  simp only [move _ hx.isCenteredEquivariant.eqv]

end OwnAbc.S07R20Pigeon.Lift

/-! ## Plugs (every field explicit) and drop-ins -/
namespace OwnAbc.S07R20Pigeon.Plug
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open OwnAbc.S07R20Pigeon.Lift

theorem truncFacts : TruncFacts :=
  { trunc := IsDenseEqvTheory_2.liftGt_2
    smul := LiftingModel.Lift.smul
    tentSupp := IsAdmissibleWindow.memLowLe }

theorem roundFacts : RoundFacts :=
  { trunc := truncFacts
    complete := LiftingModel.existsLift_2
    l2err := IsDenseEqvTheory_2.toNNRealLePow_2
    isom := IsDenseEqvTheory_2.distEqIntegral_2
    indBdd := indicatorBase_2
    bddSmul := IsBoundedWeight.smul }

theorem goodFacts : GoodFacts :=
  { unitInv := LiftingModel.Lift.mvPolynomialIdentity
    mono := LiftingModel.Lift.mono
    lowExt := IsGoodRule.eqvReflLeSucc
    base0 := LiftingModel.liftInProof_2
    base1 := LiftingModel.liftInProof_5
    boxCongr := IsDenseEqvTheory_2.spanIdentity
    weightEq := IsDenseEqvTheory_2.mulIdentity_128
    mass := LiftingModel.Lift.eNNRealLeMetric
    indMass := IsAdmissibleWindow.indicatorBaseIdentity }

theorem tentFacts : TentFacts :=
  { existsInd := LevelLift.existsIndicator
    existsBase := LevelLift.existsRangeAlgebraicIndependent
    ballData := LevelLift.aevalEqAlgebraMap
    existsLim := LevelLift.existsLimSig
    limLift := LevelLift.subfieldInProof_3.lift
    limSplit := LevelLift.subfieldInProof_3.split
    limFix := LevelLift.subfieldInProof_3.aevalEqU
    pairUnif := LevelLift.submoduleZModFinrankIdentity
    labAt := LiftingModel.Lift.onePointInfty_4
    unitMat := LevelLift.isUnitMatrixZMod
    digitC := LevelLift.zModEqC
    digitOne := LevelLift.zModEqOne_2
    proj := projIdentity
    fixClosed := submoduleMatrixIsClosed
    base0 := LevelLift.Base.lEqZero
    base1 := LevelLift.Base.singleIdentity_11
    eqvEqY := eqvEqY
    genPos2 := LevelLift.generalPositionSubmoduleZMod_2
    genPos := LevelLift.generalPositionSubmoduleZMod
    boxComm := boxMidIdentityEq
    conj := LevelLift.algebraicNumbersEqConj
    indep := indepIff
    pointUnif := zModInfty
    smulBox := isometrySmulLipschitzWithEq
    eqvScale := LevelLift.eqvSmulGt
    upEqv := LevelLift.leSuccSubmoduleZMod
    smulCut := monoSubsetUnionRightEq
    smulFib := actSubmoduleGt
    fixLoc := IsFixedByStabilizer.impMono }

/-- Drop-in for (T4) `LiftingModel.distLePow_6`. -/
theorem distLePow6' : type_of% @LiftingModel.distLePow_6 :=
  @fun _ _ _ _ _ _ _ _ _ O h hG _ hq => distLePow6_of roundFacts O h hG hq

/-- Drop-in for (T5) `LiftingModel.Lift.algebIdentity`. -/
theorem algebIdentity' : type_of% @LiftingModel.Lift.algebIdentity :=
  @fun _ _ _ _ _ _ _ _ _ _ h hG _ hG' => algebIdentity_of goodFacts h hG hG'

/-- Drop-in for (T3) `LiftingModel.liftEqLab`. -/
theorem liftEqLab' : type_of% @LiftingModel.liftEqLab :=
  @fun _ _ _ _ _ _ _ _ _ O h hG _ hS hA _ hx => liftEqLab_of tentFacts O h hG hS hA hx

end OwnAbc.S07R20Pigeon.Plug

/-! ## Audit -/
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
-- (run) #r20_direct2 OwnAbc.S07R20Pigeon.Lift.liftGt_of OwnAbc.S07R20Pigeon.Lift.distLePow6_of OwnAbc.S07R20Pigeon.Lift.algebIdentity_of OwnAbc.S07R20Pigeon.Lift.liftEqLab_of
-- (run) #r20_p OwnAbc.S07R20Pigeon.Lift.liftGt_of OwnAbc.S07R20Pigeon.Lift.distLePow6_of OwnAbc.S07R20Pigeon.Lift.algebIdentity_of OwnAbc.S07R20Pigeon.Lift.liftEqLab_of
-- (run) #r20_p OwnAbc.S07R20Pigeon.Plug.distLePow6' LiftingModel.distLePow_6 OwnAbc.S07R20Pigeon.Plug.algebIdentity' LiftingModel.Lift.algebIdentity OwnAbc.S07R20Pigeon.Plug.liftEqLab' LiftingModel.liftEqLab
-- (run) #r20_block massSubgroupZMod | LiftingModel.liftEqLab LiftingModel.distLePow_6 LiftingModel.Lift.algebIdentity
-- (run) #r20_roots massSubgroupZMod | LiftingModel.liftEqLab LiftingModel.distLePow_6 LiftingModel.Lift.algebIdentity | 15
-- (run) #r20 finrankEqSpan strictMonoEqUniv with LiftingModel.liftEqLab => OwnAbc.S07R20Pigeon.Plug.liftEqLab', LiftingModel.distLePow_6 => OwnAbc.S07R20Pigeon.Plug.distLePow6', LiftingModel.Lift.algebIdentity => OwnAbc.S07R20Pigeon.Plug.algebIdentity' block bundle watch
-- (run) #r20 finrankEqSpan with block bundle watch
-- (run) #r20_deps LiftingModel.Lift.eNNRealLeMetric | massSubgroupZMod
-- (run) #r20_deps IsDenseEqvTheory_2.liftGt_2 | massSubgroupZMod
-- (run) #r20_deps LevelLift.existsLimSig | massSubgroupZMod
-- (run) #r20_deps LevelLift.aevalEqAlgebraMap | massSubgroupZMod

-- final name checks (cheap)
#check @OwnAbc.S07R20Pigeon.Lift.liftGt_of
#check @OwnAbc.S07R20Pigeon.Lift.distLePow6_of
#check @OwnAbc.S07R20Pigeon.Lift.algebIdentity_of
#check @OwnAbc.S07R20Pigeon.Lift.liftEqLab_of
#print axioms OwnAbc.S07R20Pigeon.Plug.distLePow6'
#print axioms OwnAbc.S07R20Pigeon.Plug.algebIdentity'
#print axioms OwnAbc.S07R20Pigeon.Plug.liftEqLab'
