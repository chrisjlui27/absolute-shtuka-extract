import P.AbcPolynomialMethod.GradedOperatorSlices.ExistsAtTop
import P.ResidueGeometry.GroupActionModules.GroupWithZeroEqZeroOrUnit
import P.ResidueGeometry.GroupActionModules.TorEraseNe
import P.ResidueGeometry.GroupActionModules.MonoidAlgebraMapDomainAdd
import P.ResidueGeometry.GroupActionModules.SupportLeUniv
import OwnAbc.Audit

/-!
# Step 7 round 20: Witt-action nodes 11–14 and the atom calculus

Plain math: `research/step7-core/round20/witt-memo.md` (node numbers of `human-proof-6-11/resists/step7-pinches.md` §5).

* node 14 `gamGt_2_of`: the additivity defect of the conjugated shear fixes ζ of the plane, from node 11 (`N14Facts`);
* node 11 `subringBGtSubmodule_of` and below it the four-coordinate climb `isCMConditionSubmodule_of`,
  `isCMConditionSubmodule_2_of`, the cancellation of the auxiliary plane `subringBGt_of`;
* node 12 (`TorCondition` transport): `aevalIffGt_2_of`, `subringConditionFinsupp_2_of`, `subringConditionFinsupp_3_of`,
  `ofForallSubmoduleTor_of` (node 10 packaged);
* the atom calculus: `addGt_32_of`, `mvPolynomialGt_5_of`, `gamGt_3_of`, `gamGt_4_of`.
Each `*_of` states the release statement verbatim (`type_of% @release`); deeper pieces are `…Facts` structures whose
fields are release statements. `*_release` plugs the release lemmas in, `*_ours` plugs our layers in (every field
listed). Imports: release modules and `OwnAbc.Audit` only. Audit tools copied from `S07R19Opp/Opp.lean` (renamed).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
/-! ## Round 15 audit (strict direct-citation check `#w20_direct2`, copied from round 14) -/
open Lean Meta Elab Command in
/-- `#w20_direct2 c₁ …`: release theorems cited directly by the local closure of `c` (equation lemmas, projections,
instances and internal names skipped). -/
elab "#w20_direct2 " ids:ident* : command => do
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

section ToolsSec
open Lean Meta Elab Command

namespace OwnAbc.S07R20Witt.Tools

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

end OwnAbc.S07R20Witt.Tools

open OwnAbc.S07R20Witt.Tools in
syntax w20Pair := ident " => " ident

open OwnAbc.S07R20Witt.Tools in
/-- `#w20o[!] targets with a => a', … block b … bundle B … watch x … [add r …]`: (`add`: extra roots, the parts
of a blocked bundle that the target reads) for each target, the closure (substituted, blocked,
projection-aware through the `bundle`s), its size beyond the target's statement vocabulary, the readers of each bundle
with the fields they read, and (with `!`) how many of the beyond-vocabulary theorems each direct constituent of the
target's proof reaches (private helpers expanded one level). Substitutions are type-checked (`isDefEq`). -/
elab "#w20o" att:("!")? ppSpace ts:ident* " with " ps:w20Pair,* " block " bs:ident* " bundle " bus:ident*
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

open OwnAbc.S07R20Witt.Tools in
/-- `#w20o_p c …`: plain closure / beyond vocabulary, with the first beyond-vocabulary names. -/
elab "#w20o_p " ts:ident* : command => do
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

/-- `#w20o_direct2 c …`: release theorems cited directly by the local closure of `c` (strict check of round 17:
equation lemmas, projections, instances and internal names skipped). Ours = the empty list. -/
elab "#w20o_direct2 " ids:ident* : command => do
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

end ToolsSec

section ToolsExtra
open Lean Meta Elab Command
open OwnAbc.S07R20Witt.Tools

/-- `#w20o_deps c [with a => a', …]`: the repository theorems (or local constants) cited directly in the proof of `c`
(after substitution), each with its closure size and its own part (outside the union of the other citations);
then `c` minus the union. Substitutions apply inside every closure; children are cached. -/
elab "#w20o_deps " ts:ident* " with " ps:w20Pair,* : command => do
  let env ← getEnv
  let mut sm : NameMap Name := {}
  for p in ps.getElems do
    sm := sm.insert (← resolve p.raw[0]) (← resolve p.raw[2])
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for t in ts do
    let c ← resolve t
    let c' := (sm.find? c).getD c
    let (clc, c0) := closure env cache {} sm {} #[c']
    cache := c0
    let sa := thmsOf env clc
    let some ci := env.find? c' | continue
    let some v := ci.value? (allowOpaque := true) | continue
    let mut deps : Array Name := #[]
    for d0 in v.getUsedConstants do
      let d := (sm.find? d0).getD d0
      if deps.contains d || d == c' then continue
      if let some (.thmInfo _) := env.find? d then
        if walkable env d && !env.isProjectionFn d then deps := deps.push d
    let mut sets : Array NameSet := #[]
    for d in deps do
      let (cl, c1) := closure env cache {} sm {} #[d]
      cache := c1
      sets := sets.push (thmsOf env cl)
    let mut uni : NameSet := {}
    for s in sets do
      for n in s do uni := uni.insert n
    let mut k : Nat := 0
    for n in sa do
      unless uni.contains n do k := k + 1
    lines := lines.push s!"{c'}: {sa.size}; minus ∪ direct citations: {k}"
    let mut rows : Array (Nat × String) := #[]
    for i in [0:deps.size] do
      let mut others : NameSet := {}
      for j in [0:deps.size] do
        if j != i then
          for n in sets[j]! do others := others.insert n
      let mut own : Nat := 0
      for n in sets[i]! do
        unless others.contains n do own := own + 1
      rows := rows.push (sets[i]!.size, s!"  {deps[i]!}: {sets[i]!.size} (own {own})")
    for r in rows.qsort (fun a b => a.1 > b.1) do lines := lines.push r.2
  logInfo m!"{String.intercalate "\n" lines.toList}"

/-- `#w20o_sub a₁ … | b₁ … with x => x', …`: with U = ∪ closure(aᵢ) (plain), for each `b` its substituted closure size
and its size outside U. -/
elab "#w20o_sub " as:ident* " | " bs:ident* " with " ps:w20Pair,* : command => do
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
  let mut cache : NameMap (Array Name) := {}
  let mut U : NameSet := {}
  for a in as do
    let (cl, c1) := closure env cache {} {} {} #[← resolve a]
    cache := c1
    for n in thmsOf env cl do U := U.insert n
  let mut lines : Array String := #[s!"against ∪ ({U.size}):"]
  let mut cache2 : NameMap (Array Name) := {}
  for b in bs do
    let cb ← resolve b
    let (cl, c1) := closure env cache2 {} sm {} #[cb]
    cache2 := c1
    let s := thmsOf env cl
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

end ToolsExtra

open Lean Meta Elab Command in
/-- `#w20o_groups core… | g1… | g2…`: sizes outside ∪core of ∪g1, ∪g2, their intersection and union. -/
elab "#w20o_groups " cs:ident* " | " g1:ident* " | " g2:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut U : NameSet := {}
  for c in cs do
    let (cl, c1) := OwnAbc.S07R20Witt.Tools.closure env cache {} {} {} #[← OwnAbc.S07R20Witt.Tools.resolve c]
    cache := c1
    for n in OwnAbc.S07R20Witt.Tools.thmsOf env cl do U := U.insert n
  let mut A : NameSet := {}
  for c in g1 do
    let (cl, c1) := OwnAbc.S07R20Witt.Tools.closure env cache {} {} {} #[← OwnAbc.S07R20Witt.Tools.resolve c]
    cache := c1
    for n in OwnAbc.S07R20Witt.Tools.thmsOf env cl do
      unless U.contains n do A := A.insert n
  let mut B : NameSet := {}
  for c in g2 do
    let (cl, c1) := OwnAbc.S07R20Witt.Tools.closure env cache {} {} {} #[← OwnAbc.S07R20Witt.Tools.resolve c]
    cache := c1
    for n in OwnAbc.S07R20Witt.Tools.thmsOf env cl do
      unless U.contains n do B := B.insert n
  let mut i : Nat := 0
  let mut onlyA : Array Name := #[]
  for n in A do
    if B.contains n then i := i + 1 else onlyA := onlyA.push n
  let mut onlyB : Array Name := #[]
  for n in B do
    unless A.contains n do onlyB := onlyB.push n
  logInfo m!"core {U.size}; g1 outside {A.size}; g2 outside {B.size}; both {i}; union {A.size + B.size - i}\n only g1 sample: {(onlyA.qsort (·.toString < ·.toString)).toList.take 50}\n only g2 sample: {(onlyB.qsort (·.toString < ·.toString)).toList.take 50}"



namespace OwnAbc.S07R20Witt
open Filter
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry

/-! ## The comparison calculus (ours; copied from round 2 `S07R2Witt/WittAction.lean`) -/
section Calc
variable {L : Type} [CompleteRankLattice L]
namespace Cmp
variable {x y z : L2Filtration L} {c c' : ℝ}
theorem refl (x : L2Filtration L) (hc : 0 ≤ c) : CondSuccCondition x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩
theorem symm (h : CondSuccCondition x y c) : CondSuccCondition y x c := ⟨h.2, h.1⟩
theorem trans (h : CondSuccCondition x y c) (h' : CondSuccCondition y z c') : CondSuccCondition x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 _).trans_eq (by rw [sub_sub])),
    fun a => (h'.2 a).trans ((h.2 _).trans_eq (by rw [sub_sub, add_comm]))⟩
theorem mono (h : CondSuccCondition x y c) (hc : c ≤ c') : CondSuccCondition x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (sub_le_sub_left hc a)), fun a => (h.2 a).trans (x.anti (sub_le_sub_left hc a))⟩
theorem smul (e : subgroupInProof_17 L) (h : CondSuccCondition x y c) : CondSuccCondition (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
end Cmp
namespace AtTop
variable {p : ℕ} {ι ι' : Type} {x y z : ℕ → ι → L2Filtration L}
theorem refl (x : ℕ → ι → L2Filtration L) : AtTopCondition p x x :=
  ⟨0, .of_forall fun D i => Cmp.refl (x D i) (zero_div _).ge⟩
theorem of_eq (h : ∀ D i, x D i = y D i) : AtTopCondition p x y := by
  obtain rfl : x = y := funext₂ h
  exact refl x
theorem symm (h : AtTopCondition p x y) : AtTopCondition p y x := h.imp fun _ hc => hc.mono fun _ hD i => Cmp.symm (hD i)
theorem trans (h : AtTopCondition p x y) (h' : AtTopCondition p y z) : AtTopCondition p x z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ Cmp.trans (hD i) (hD' i)
theorem smul (e : ℕ → ι → subgroupInProof_17 L) (h : AtTopCondition p x y) :
    AtTopCondition p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => Cmp.smul (e D i) (hD i)
theorem comp (h : AtTopCondition p x y) (f : ℕ → ι' → ι) : AtTopCondition p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem finite_partition {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, AtTopCondition p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : AtTopCondition p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, (eventually_all.2 hc).mono fun D hD i => Cmp.mono (hD (f i) ⟨i, rfl⟩) ?_⟩
  exact div_le_div_of_nonneg_right (hC (Set.mem_range_self _)) (by positivity)
end AtTop
end Calc

open ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData

/-! ## Node 14 (`gamGt_2`): the additivity defect of the conjugated shear, from node 11

Plain math (memo §2). `γ(t) = tor_a(t)⁻¹·g_{ab}·tor_a(t)` (`gam a e_b D t`, `γ(0) = 1`). For `s, t` with `s+t = r ≠ 0`:
rescale `σ = s/r, τ = t/r` (`σ+τ = 1`), apply node 11 to `(σ, τ)`, act by `tor_a(r)⁻¹` then by `γ(t)⁻¹`, and rewrite with
`γ(q)·ζ(P_0) = tor_a(q)⁻¹ζ(P_{+1})` (`gamIdentity_35'`) and `tor_a(qr) = tor_a(r)·tor_a(q)` (`mulEqTor_2'`). The cases
`s = 0` or `t = 0` are exact (`γ(0) = 1`); the two cases form a finite partition. -/
structure N14Facts : Prop where
  n11 : type_of% @SubfieldActSubgroupZModModulesData.subringBGtSubmodule
  gamOne : type_of% @SubfieldActSubgroupZModModulesData.gamEqOne
  gamOne2 : type_of% @SubfieldActSubgroupZModModulesData.gamEqOne_2
  gamAdd : type_of% @SubfieldActSubgroupZModModulesData.gamIdentity_7
  torFix : type_of% @DisjointEraseApplyTheory.torEqY
  powFix : type_of% @SubfieldActSubgroupZModModulesData.powBoundInProof_24
  actZeta : type_of% @SubfieldActSubgroupZModModulesData.zModSubfieldEq
  shearPlane : type_of% @DisjointEraseApplyTheory.submoduleEqAdd
  planeFG : type_of% @DisjointEraseApplyTheory.aevalIdentitySup
  planeOff : type_of% @DisjointEraseApplyTheory.zMod_93

section N14
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}
  (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

theorem gamEqTor_2' (a : ℕ) (u : VectorModPow p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.gam a u D t = subgroupSub ((X.nlImpl a).tor p D t)⁻¹ * X.a (submoduleInProof_42 a u) * subgroupSub ((X.nlImpl a).tor p D t) := by
  rw [gam, dite_eq_right t.ne_zero, Units.mk0_val]

theorem gamEqTor' (F : N14Facts) (a : ℕ) (u : VectorModPow p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) {N : subringInProof_5 p m}
    (h : ModulesCondition N) (hN : ConstantHAbcStatementCondition (Finsupp.single a 1) N) :
    X.gam a u D t • X.ζ N = subgroupSub ((X.nlImpl a).tor p D t)⁻¹ • X.ζ (valuationStrictBound (submoduleInProof_42 a u) N) := by
  rw [gamEqTor_2' X, mul_smul, mul_smul, F.torFix (n := X.nlImpl a) (F.powFix X h hN), F.actZeta X _ h]

theorem gamIdentity_35' (F : N14Facts) {i a b : ℕ} (h : a ≠ b) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.gam a (basisVec b) D t • X.ζ (primrecGtUnpair_2 i a b 0) = X.argInProof_4 i a b 1 D t ∧
    (X.gam a (basisVec b) D t)⁻¹ • X.ζ (primrecGtUnpair_2 i a b 0) = X.argInProof_4 i a b (-1) D t := by
  have key : ∀ q, X.gam a (q • basisVec b) D t • X.ζ (primrecGtUnpair_2 i a b 0) = X.argInProof_4 i a b q D t := fun q => by
    rw [gamEqTor' X F _ _ _ _ (.inl (F.planeFG _ _ _ _)) (F.planeOff _), F.shearPlane h, zero_add, argInProof_4]
  refine ⟨by simpa only [one_smul] using key 1, ?_⟩
  rw [← key, neg_smul, one_smul, inv_eq_of_mul_eq_one_right]
  rw [← F.gamAdd, add_neg_cancel, F.gamOne2]

theorem mulEqTor_2' {i a b : ℕ} (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (PrimeFieldClosure p)ˣ) :
    X.argInProof_4 i a b s D (t * r) = subgroupSub ((X.nlImpl a).tor p D r)⁻¹ • X.argInProof_4 i a b s D t := by
  simp only [argInProof_4, map_mul, mul_inv_rev, mul_smul]

theorem gamGt_5' (F : N14Facts) {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b) (s t r : ι → (PrimeFieldClosure p)ˣ)
    (hr : ∀ x, (s x : PrimeFieldClosure p) + t x = r x) :
    AtTopCondition p (fun D x => ((X.gam a (basisVec b) D (t x))⁻¹ * X.gam a (basisVec b) D (r x) * (X.gam a (basisVec b) D (s x))⁻¹) •
      X.ζ (primrecGtUnpair_2 i a b 0)) fun _ _ => X.ζ (primrecGtUnpair_2 i a b 0) := by
  have one : ∀ x, ((s x / r x : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) + (t x / r x : (PrimeFieldClosure p)ˣ) = 1 := fun x => by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hr, div_self (r x).ne_zero]
  have base := AtTop.smul (fun D x => (X.gam a (basisVec b) D (t x))⁻¹)
    (AtTop.smul (fun D x => subgroupSub ((X.nlImpl a).tor p D (r x))⁻¹)
      (AtTop.comp (F.n11 X hi h) fun _ x => ⟨(s x / r x, t x / r x), one x⟩))
  refine AtTop.trans (AtTop.of_eq fun D x => ?_) (AtTop.trans base (AtTop.of_eq fun D x => ?_))
  · have e := mulEqTor_2' X (i := i) (a := a) (b := b) (-1) D (r x) (s x / r x)
    rw [div_mul_cancel] at e
    rw [mul_smul, mul_smul, (gamIdentity_35' X F h D (s x)).2, e, gamEqTor_2' X a _ D (r x), mul_smul, mul_smul,
      map_inv subgroupSub, smul_inv_smul]
  · rw [← mulEqTor_2', div_mul_cancel, ← (gamIdentity_35' X F h D (t x)).1, inv_smul_smul]
end N14

/-- **Ours** [`SubfieldActSubgroupZModModulesData.gamGt_2`, node 14]. -/
theorem gamGt_2_of (F : N14Facts) : type_of% @SubfieldActSubgroupZModModulesData.gamGt_2 := by
  intro p m _ Ω κ X ι i a b hi h s t hst
  refine AtTop.finite_partition (fun x => s x = 0 ∨ t x = 0) fun J => ?_
  by_cases hJImpl : J
  · refine AtTop.of_eq fun D x => ?_
    rcases x.2.mpr hJImpl with e | e <;>
      simp only [e, zero_add, add_zero, F.gamOne, inv_one, one_mul, mul_one, inv_mul_cancel, mul_inv_cancel, one_smul]
  · have ne : ∀ x : {x // (s x = 0 ∨ t x = 0) = J}, s x ≠ 0 ∧ t x ≠ 0 := fun x => not_or.1 fun e => hJImpl (x.2.mp e)
    exact gamGt_5' X F hi h (fun x => .mk0 _ (ne x).1) (fun x => .mk0 _ (ne x).2) (fun x => .mk0 _ (hst x)) fun _ => rfl

/-! ## Node 11 (`subringBGtSubmodule`): node 10 climbed to level `i` through four coordinates

Plain math (memo §3). Given the plane `(a, b)` at level `i`, pick two fresh coordinates `c, d` (`existsEraseOfNotMemSupport`).
(1) node 10 on the auxiliary plane `(c, d)` at level 0; (2) move it by the `GL₄` element `g = subgroupZMod_16 (p^i) a b c d`,
which sends the level-0 plane `(c, d)` to the level-`i` plane `(a, b)` plus an auxiliary summand `p^{m+1-i}(c, d)`, and
commutes with the torus `tor_{a}·tor_{c}` (`isCMConditionSubmodule_2`, `aevalIffIdentity_9`); (3) compare the torus factors
`tor_{a+c}` vs `tor_a` (node 12 at level `i`: `aevalIffGt_2`); (4) cancel the auxiliary summands (`subringBGt`). -/
structure N11Facts : Prop where
  split : type_of% @DisjointEraseApplyTheory.existsEraseOfNotMemSupport
  cancel : type_of% @DisjointEraseApplyTheory.subringBGt
  moved : type_of% @DisjointEraseApplyTheory.submoduleInProof_409
  plain : type_of% @DisjointEraseApplyTheory.leInfInProof
  climb4 : type_of% @DisjointEraseApplyTheory.isCMConditionSubmodule

/-- **Ours** [`DisjointEraseApplyTheory.subringBGtSubmodule`, node 11]. -/
theorem subringBGtSubmodule_of (F : N11Facts) : type_of% @DisjointEraseApplyTheory.subringBGtSubmodule := by
  intro p m _ Ω κ X a b i hi h
  obtain ⟨c, d, h⟩ := F.split h
  exact F.cancel h hi (fun _ _ => F.moved X h _) (fun _ _ => F.plain X h _) (F.climb4 X h hi)

/-- **Ours** [`SubfieldActSubgroupZModModulesData.subringBGtSubmodule`]: the re-export. -/
theorem subringBGtSubmodule'_of (h11 : type_of% @DisjointEraseApplyTheory.subringBGtSubmodule) :
    type_of% @SubfieldActSubgroupZModModulesData.subringBGtSubmodule := by
  intro p m _ Ω κ X i a b hi h
  exact h11 X hi h

/-- Step (2)+(3) at the boxed level: the four-coordinate comparison, auxiliary summands still attached. -/
structure CMFacts : Prop where
  base : type_of% @DisjointEraseApplyTheory.isCMConditionSubmodule_2
  boxEq : type_of% @DisjointEraseApplyTheory.aevalIffIdentity_9
  shearFix : type_of% @DisjointEraseApplyTheory.submoduleIdentity_117
  torMove : type_of% @DisjointEraseApplyTheory.aevalIffGt_2
  shearDrop : type_of% @DisjointEraseApplyTheory.submoduleIdentity_173
  boxAct : type_of% @subgroupInProof_17.boxIdentity.{0}
  atBox : type_of% @AtTopCondition.box.{0}

/-- **Ours** [`DisjointEraseApplyTheory.isCMConditionSubmodule`]. -/
theorem isCMConditionSubmodule_of (F : CMFacts) : type_of% @DisjointEraseApplyTheory.isCMConditionSubmodule := by
  intro p m _ Ω κ X a b c d i h hi
  have r := F.atBox (F.base X (q := (p : ZMod (p ^ (m + 1))) ^ i) h) (AtTop.refl fun _ _ => X.ζ (DisjointEraseApplyTheory.natDegreeNeEval_2 1 c d))
  conv at r => enter [2, D, x]; rw [← F.shearFix X h, ← F.boxAct, F.boxEq X h hi, F.boxAct, F.boxAct, F.shearFix X h,
    F.shearFix X h]
  conv at r => enter [3, D, x]; rw [F.boxEq X h hi]
  have l := AtTop.smul (fun _ _ => X.a (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d)))
    (F.torMove X (i := i) h isUnit_one.neg fun x : DisjointEraseApplyTheory.IsCMCondition p => x.1.1)
  simp only [F.shearDrop X h] at l
  exact AtTop.trans (F.atBox (F.atBox (AtTop.symm l) (AtTop.refl _)) (AtTop.refl _))
    (AtTop.trans r (F.atBox (F.atBox (F.torMove X h isUnit_one _) (AtTop.refl _)) (AtTop.refl _)))

/-- Step (1)+(2): node 10 on `(c, d)` moved by `g`, before the torus comparison. -/
structure CM2Facts : Prop where
  node10 : type_of% @SubfieldActSubgroupZModModulesData.ofForallSubmoduleTor
  torMove : type_of% @DisjointEraseApplyTheory.aevalIffGt_2
  shearDrop : type_of% @DisjointEraseApplyTheory.submoduleIdentity_173
  commTor : type_of% @DisjointEraseApplyTheory.powBoundIdentity_8
  starFix : type_of% @DisjointEraseApplyTheory.starIdentity_31
  actZeta : type_of% @SubfieldActSubgroupZModModulesData.zModSubfieldEq
  planeFG : type_of% @DisjointEraseApplyTheory.aevalIdentitySup
  gl4 : type_of% @DisjointEraseApplyTheory.submoduleEqSubgroupZMod
  mulApply : type_of% @DisjointEraseApplyTheory.mulIdentity_106
  shearApply : type_of% @ArithmeticProofFramework.PrimePowerModules.submoduleEqErase
  symm : type_of% @DisjointEraseApplyTheory.SubIffFamCondition.symm

/-- **Ours** [`DisjointEraseApplyTheory.isCMConditionSubmodule_2`]. -/
theorem isCMConditionSubmodule_2_of (F : CM2Facts) : type_of% @DisjointEraseApplyTheory.isCMConditionSubmodule_2 := by
  intro p m _ Ω κ X a b c d q h
  have comm : submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d) =
      submoduleInProof_42 c (basisVec d) * submoduleInProof_42 a (basisVec b : VectorModPow p m) := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    simp only [F.mulApply, F.shearApply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.erase_ne h.ac, Finsupp.erase_ne h.ac.symm, Finsupp.single_eq_of_ne h.ad,
      Finsupp.single_eq_of_ne h.toAffinePoint.symm, smul_eq_mul, mul_zero, add_zero]
    abel
  have base : AtTopCondition p (ι := DisjointEraseApplyTheory.IsCMCondition p)
      (fun D x => X.a (submoduleInProof_42 c (basisVec d) * submoduleInProof_42 a (basisVec b)) •
        DisjointEraseApplyTheory.aevalIff_5 X c a (primrecGtUnpair_2 0 c d (-1)) D x.1.1)
      fun D x => DisjointEraseApplyTheory.aevalIff_5 X c a (primrecGtUnpair_2 0 c d 1) D x.1.2 := by
    refine AtTop.trans (AtTop.smul _ (F.torMove X (F.symm h) isUnit_one.neg _)) ?_
    simp only [F.shearDrop X (F.symm h)]
    exact AtTop.trans (F.node10 X h.cd) (AtTop.symm (F.torMove X (F.symm h) isUnit_one _))
  have move : ∀ s D t, DisjointEraseApplyTheory.aevalIff_5 X a c
      (valuationStrictBound (DisjointEraseApplyTheory.subgroupZMod_16 q a b c d) (primrecGtUnpair_2 0 c d s)) D t =
      X.a (DisjointEraseApplyTheory.subgroupZMod_16 q a b c d) • DisjointEraseApplyTheory.aevalIff_5 X c a (primrecGtUnpair_2 0 c d s) D t :=
    fun s D t => by
      rw [DisjointEraseApplyTheory.aevalIff_5, DisjointEraseApplyTheory.aevalIff_5,
        show DisjointEraseApplyTheory.starIdentity c a = DisjointEraseApplyTheory.starIdentity a c from add_comm _ _,
        F.commTor X (F.starFix h), F.actZeta X _ (.inl (F.planeFG _ _ _ _))]
  simp only [move, smul_smul, ← map_mul, F.gl4 h]
  simp only [map_mul X.a (DisjointEraseApplyTheory.subgroupZMod_16 q a b c d), mul_smul, comm]
  exact AtTop.smul (fun _ _ => X.a (DisjointEraseApplyTheory.subgroupZMod_16 q a b c d)) base

/-- Step (4): cancel the auxiliary summands `ζ(p^{m+1-i}(c,d)) ⊞ ζ((c,d))` (the opposite pair `n`), then the scratch
coordinates `c, d` one by one. -/
structure CancelFacts : Prop where
  cancel : type_of% @AtTopCondition.equivEqZero.{0}
  /-- `SubringSubfieldCondition_2.comapBound`, stated for any proofs of its three side conditions (equal to the release
  statement by proof irrelevance), so that the release proofs inside the release statement are not cited. -/
  comap : ∀ {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}
    {X : SubfieldActSubgroupZModModulesData m Ω κ} {a b c d : ℕ} {x : Ω.F}
    (hA : (DisjointEraseApplyTheory.natDegreeNeEval_2 (1 : ZMod (p ^ (m + 1))) c d).FG)
    (hA' : AtTopCondition_4 (hyp 1 c ⊓ hyp 1 d : subringInProof_5 p m))
    (hc : IsCompl (DisjointEraseApplyTheory.natDegreeNeEval_2 (1 : ZMod (p ^ (m + 1))) c d) (hyp 1 c ⊓ hyp 1 d)),
    DisjointEraseApplyTheory.SubIffFamCondition a b c d → DisjointEraseApplyTheory.SubringSubfieldCondition_2 X a c d x →
      (X.oneLtLog hA hA' hc).DifferentiableOnIccCondition x
  overL : type_of% @DisjointEraseApplyTheory.SubringSubfieldCondition_2.over
  drop : type_of% @SubfieldActSubgroupZModModulesData.inductionOnEmpty
  fixAux : type_of% @SubfieldSubringMassModulesData.comapBoundHA
  oppStep : type_of% @L2Filtration.IsOpposite.stepInProof.{0}
  auxFG : type_of% @DisjointEraseApplyTheory.aevalIdentitySup_2
  top263 : type_of% @DisjointEraseApplyTheory.subringInProof_263
  compl : type_of% @DisjointEraseApplyTheory.isComplSubring
  auxLe : type_of% @DisjointEraseApplyTheory.oneSmulSupLeSupLe
  levelEq : type_of% @DisjointEraseApplyTheory.zModEqFinrankIdentity

/-- **Ours** [`DisjointEraseApplyTheory.subringBGt`]. -/
theorem subringBGt_of (F : CancelFacts) : type_of% @DisjointEraseApplyTheory.subringBGt := by
  intro p m _ Ω κ X ι a b c d i h hi x y hx hy r
  let n := X.oneLtLog F.auxFG F.top263 (F.compl h.cd)
  have z : n.DifferentiableOnIccCondition (X.ζ (DisjointEraseApplyTheory.natDegreeNeEval_2 (p ^ (m + 1 - i)) c d)) :=
    F.fixAux X.bGt.toSubfieldSubringMassModulesData F.auxFG F.top263 (F.compl h.cd) (.inl F.auxFG) (.inl F.auxLe)
  obtain ⟨e, he⟩ := F.cancel n.topInProof (fun D l => F.oppStep n.topInProof (F.comap F.auxFG F.top263 (F.compl h.cd) h (hx D l)) z)
    (fun D l => F.oppStep n.topInProof (F.comap F.auxFG F.top263 (F.compl h.cd) h (hy D l)) z) r
  refine ⟨e, he.mono fun D hD l => ?_⟩
  refine F.drop 1 {c, d} (j := fun _ => i) (fun _ _ => hi.trans m.le_succ) (F.overL h (hx D l)) (F.overL h (hy D l)) ?_
  exact F.levelEq (p := p) (m := m) c d i ▸ hD l

/-! ## Node 12 (`TorCondition` transport) -/

/-- Step (3): comparing the torus factors `tor_{a+c}` and `tor_a` on the level-`i` plane. -/
structure TorFacts : Prop where
  trans12 : type_of% @DisjointEraseApplyTheory.subringConditionFinsupp_2
  torMul : type_of% @SubfieldActSubgroupZModModulesData.powBoundGt
  evalAll : type_of% @SubfieldActSubgroupZModModulesData.SubringCondition_6.evalEqZero_3
  powFix : type_of% @SubfieldActSubgroupZModModulesData.powBoundInProof_24
  stabAll : type_of% @AtTopOfForallCondition.zeroDivStab
  torFix : type_of% @DisjointEraseApplyTheory.torEqY
  planeFG : type_of% @DisjointEraseApplyTheory.aevalIdentitySup
  offLine : type_of% @DisjointEraseApplyTheory.finsuppSingle_15
  planeOff : type_of% @DisjointEraseApplyTheory.supLeLe_2

/-- **Ours** [`DisjointEraseApplyTheory.aevalIffGt_2`]. -/
theorem aevalIffGt_2_of (F : TorFacts) : type_of% @DisjointEraseApplyTheory.aevalIffGt_2 := by
  intro p m _ Ω κ X ι a b c d i s h hs t
  have k : (X.powBoundInProof_16 (Finsupp.single c 1)).DifferentiableOnIccCondition (X.ζ (primrecGtUnpair_2 i a b s)) :=
    F.powFix X (.inl (F.planeFG _ _ _ _)) (F.offLine (F.planeOff h.ac.symm h.toAffinePoint.symm))
  have := F.torMul (F.evalAll (F.trans12 X (i := i) h.differentiableOnIdentity hs) ι) (F.stabAll fun _ _ => k) fun x => (t x)⁻¹
  simp only [map_mul, mul_smul, F.torFix k] at this
  simp only [map_inv (MatrixZModCondition.tor _ _ _)] at this
  exact this

/-- `TorCondition` of the line lattice at level `i`, transported from level 0 by `g` and two projections. -/
structure TransFacts : Prop where
  line0 : type_of% @SubfieldActSubgroupZModModulesData.subringConditionFinsupp_3
  split : type_of% @DisjointEraseApplyTheory.existsEraseOfNotMemSupport
  addT : type_of% @SubfieldActSubgroupZModModulesData.SubringCondition_6.add
  triv : type_of% @SubfieldActSubgroupZModModulesData.SubringCondition_6.subringCondition_2
  map : type_of% @SubfieldActSubgroupZModModulesData.SubringCondition_6.map
  proj : type_of% @SubfieldActSubgroupZModModulesData.SubringCondition_6.proj
  starFix : type_of% @DisjointEraseApplyTheory.starIdentity_31
  fgMap : type_of% @iffNIdentityInvMulCancel
  planeMove : type_of% @DisjointEraseApplyTheory.subgroupZModIdentity_2
  planeFG : type_of% @DisjointEraseApplyTheory.aevalIdentitySup
  offLine : type_of% @DisjointEraseApplyTheory.finsuppSingle_15
  planeOff : type_of% @DisjointEraseApplyTheory.supLeLe_2

/-- **Ours** [`DisjointEraseApplyTheory.subringConditionFinsupp_2`]. -/
theorem subringConditionFinsupp_2_of (F : TransFacts) : type_of% @DisjointEraseApplyTheory.subringConditionFinsupp_2 := by
  intro p m _ Ω κ X a b i s h hs
  obtain ⟨c, d, h⟩ := F.split h
  have f₀ : X.SubringCondition_6 (DisjointEraseApplyTheory.starIdentity a c) (primrecGtUnpair_2 0 c d s) :=
    F.addT (F.triv (.inl (F.planeFG _ _ _ _)) (F.offLine (F.planeOff h.ac h.ad))) (F.line0 X h.cd hs)
  have f₁ := F.map (F.starFix (q := (p : ZMod (p ^ (m + 1))) ^ i) h) (.inl (F.planeFG _ _ _ _)) f₀
  have fg := (F.fgMap (g := DisjointEraseApplyTheory.subgroupZMod_16 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d)).2 (F.planeFG 0 c d s)
  have f₂ := F.proj (fg.map _) d (F.proj fg c f₁)
  have e : ((DisjointEraseApplyTheory.starIdentity a c).erase c).erase d = Finsupp.single a 1 := by
    simp only [DisjointEraseApplyTheory.starIdentity, Finsupp.erase_add, Finsupp.erase_single, Finsupp.erase_single_ne h.ac.symm,
      Finsupp.erase_single_ne h.ad.symm, add_zero]
  rwa [F.planeMove h, e] at f₂

/-- `TorCondition` of the level-0 line lattice from node 8, transported by a unit scaling. -/
structure LineFacts : Prop where
  node8 : type_of% @ValNegFgSpanSingletonTheory.polynomialInProof_29
  map : type_of% @SubfieldActSubgroupZModModulesData.SubringCondition_6.map
  lapply : type_of% @finsuppLapply_5
  lapplyEq : type_of% @ValNegFgSpanSingletonTheory.finsuppLapplyEqMul
  lineFG : type_of% @ValNegFgSpanSingletonTheory.aevalIdentitySup

/-- **Ours** [`SubfieldActSubgroupZModModulesData.subringConditionFinsupp_3`]. -/
theorem subringConditionFinsupp_3_of (F : LineFacts) : type_of% @SubfieldActSubgroupZModModulesData.subringConditionFinsupp_3 := by
  intro p m _ Ω κ X a b h s hs
  obtain ⟨u, rfl⟩ := hs
  have one : X.SubringCondition_6 (Finsupp.single a 1) (primrecGtUnpair_2 0 a b 1) := ⟨1, .of_forall fun D _ => F.node8 X h D⟩
  have e := F.map (F.lapply u b _) (.inl (F.lineFG 0 1)) one
  rwa [F.lapplyEq h, one_mul] at e

/-- **Ours** [`SubfieldActSubgroupZModModulesData.ofForallSubmoduleTor`]: node 10 packaged (constant 6). -/
theorem ofForallSubmoduleTor_of (h10 : type_of% @ValNegFgSpanSingletonTheory.submoduleTor) :
    type_of% @SubfieldActSubgroupZModModulesData.ofForallSubmoduleTor := by
  intro p m _ Ω κ X a b h
  exact ⟨6, .of_forall fun D q => h10 X h D q.2⟩

end OwnAbc.S07R20Witt

namespace OwnAbc.S07R20Witt
open Filter
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData

/-! ## The atom calculus (`addGt_32` and corollaries)

Plain math (memo §5). A list of atoms `𝔴 = [(w₁, τ₁), …]` acts by `∏ gam(0, w_k, τ_k)` (`subInProof_11`) and moves the base
line to `P(𝔴) = ∏ gam(0,w_k,τ_k)·ζ(⟨e₀⟩)` (`valuationBound_13`). (1) Up to `O(1/p^D)`, `P(𝔴)` depends only on the formal sum
`Σ w_k·[τ_k]` (`finiteDimensionalAdjoin`): reordering is free (`valuationBound_47`, the deep input), and two atoms at the
same point merge (`gam(0,w)gam(0,w') = gam(0,w+w')`, `gamIdentity_7`), an atom with value 0 is 1 (`gamEqOne_2`). So
`P(𝔴) ≈ P(normal form of Σ w_k[τ_k])` by induction on `𝔴` (`valuationBound_92'`). (2) `addGt_32`: acting by the atoms of
`𝔴` on `P(x)` gives `P(𝔴 ++ atoms of x) ≈ P(Σ𝔴 + x)`. -/
structure AtomFacts : Prop where
  perm : type_of% @SubfieldActSubgroupZModModulesData.valuationBound_47
  append : type_of% @SubfieldActSubgroupZModModulesData.valuationBoundIdentity_23
  cons : type_of% @SubfieldActSubgroupZModModulesData.valuationBoundEqGam
  gamAdd : type_of% @SubfieldActSubgroupZModModulesData.gamIdentity_7
  gamZero : type_of% @SubfieldActSubgroupZModModulesData.gamEqOne_2
  roundtrip : type_of% @xIdentity_44
  adjAppend : type_of% @addIdentity_112
  adjCons : type_of% @finsuppIdentity_17

section Atoms
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}
  (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

theorem valuationBoundErase' (F : AtomFacts) (x : toAffinePoint_9 p m ι) (t : ι → PrimeFieldClosure p) :
    AtTopCondition p (X.valuationBound_13 (derivMemW x)) (X.valuationBound_13 ((x t, t) :: derivMemW (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · refine AtTop.of_eq fun D i => ?_
    rw [F.cons, ht, F.gamZero, one_smul, Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.2 ht)]
  · have h : derivMemW (x.erase t) = (x.support.erase t).toList.map fun s => (x s, s) := by
      rw [derivMemW, Finsupp.support_erase]
      refine List.map_congr_left fun s hs => ?_
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hs))]
    rw [h, derivMemW]
    refine F.perm X (List.Perm.map (fun s => (x s, s)) (l₂ := t :: (x.support.erase t).toList) ?_)
    have h' := Finset.toList_insert (Finset.notMem_erase t x.support)
    rwa [Finset.insert_erase (Finsupp.mem_support_iff.2 ht)] at h'

theorem valuationBound_92' (F : AtomFacts) (𝔴 : submoduleSubfieldSubfield_2 p m ι) :
    AtTopCondition p (X.valuationBound_13 𝔴) (X.valuationBound_13 (derivMemW (finiteDimensionalAdjoin 𝔴))) := by
  induction 𝔴 with
  | nil =>
    refine AtTop.of_eq fun D i => ?_
    simp only [finiteDimensionalAdjoin, derivMemW, List.map_nil, List.sum_nil, Finsupp.support_zero, Finset.toList_empty]
  | cons l 𝔴 ih =>
    have h := AtTop.smul (fun D i => X.gam 0 l.1 D (l.2 i)) (AtTop.trans ih (valuationBoundErase' X F (finiteDimensionalAdjoin 𝔴) l.2))
    refine AtTop.trans (AtTop.trans (AtTop.of_eq fun D i => F.cons X l 𝔴 D i) h)
      (AtTop.trans (AtTop.of_eq fun D i => ?_) (AtTop.symm (valuationBoundErase' X F (finiteDimensionalAdjoin (l :: 𝔴)) l.2)))
    rw [F.adjCons, F.cons, F.cons, Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.add_apply,
      Finsupp.single_eq_same, F.gamAdd, mul_smul]

theorem valuationBound_147' (F : AtomFacts) {𝔴 𝔴' : submoduleSubfieldSubfield_2 p m ι}
    (h : finiteDimensionalAdjoin 𝔴 = finiteDimensionalAdjoin 𝔴') : AtTopCondition p (X.valuationBound_13 𝔴) (X.valuationBound_13 𝔴') :=
  AtTop.trans (valuationBound_92' X F 𝔴) (h ▸ AtTop.symm (valuationBound_92' X F 𝔴'))

theorem valuationBound_35' (F : AtomFacts) (𝔴 : submoduleSubfieldSubfield_2 p m ι) :
    AtTopCondition p (X.valuationBound_13 𝔴) (X.pxImpl (finiteDimensionalAdjoin 𝔴)) :=
  valuationBound_147' X F (F.roundtrip _).symm
end Atoms

/-- **Ours** [`SubfieldActSubgroupZModModulesData.addGt_32`]. -/
theorem addGt_32_of (F : AtomFacts) : type_of% @SubfieldActSubgroupZModModulesData.addGt_32 := by
  intro p m _ Ω κ X ι 𝔴 x
  exact AtTop.trans (AtTop.of_eq fun D i => (F.append X 𝔴 (derivMemW x) D i).symm)
    (valuationBound_147' X F (by rw [F.adjAppend, F.roundtrip, F.roundtrip]))

/-- **Ours** [`SubfieldActSubgroupZModModulesData.valuationBound_35`]. -/
theorem valuationBound_35_of (F : AtomFacts) : type_of% @SubfieldActSubgroupZModModulesData.valuationBound_35 := by
  intro p m _ Ω κ X ι 𝔴
  exact valuationBound_35' X F 𝔴

/-- **Ours** [`SubfieldActSubgroupZModModulesData.mvPolynomialGt_5`]: translation by a group-ring element. -/
theorem mvPolynomialGt_5_of (h32 : type_of% @SubfieldActSubgroupZModModulesData.addGt_32) (hrt : type_of% @xIdentity_44) :
    type_of% @SubfieldActSubgroupZModModulesData.mvPolynomialGt_5 := by
  intro p m _ Ω κ X ι x y
  simpa only [hrt, mvPolynomialInProof_10] using h32 X (derivMemW x) y

/-- The coordinate map `x ↦ (x · a)·e_b` (copy of the release's private `aevalIff_3`). -/
noncomputable def aevalIff3 {p m : ℕ} [Fact p.Prime] {ι : Type} (a b : ℕ) : toAffinePoint_9 p m ι →+ toAffinePoint_9 p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (basisVec b : VectorModPow p m)).toAddMonoidHom

theorem aevalIff3_apply {p m : ℕ} [Fact p.Prime] {ι : Type} (a b : ℕ) (x : toAffinePoint_9 p m ι) (t : ι → PrimeFieldClosure p) :
    aevalIff3 a b x t = x t a • basisVec b := rfl

theorem flatMapEqAevalIff' (F : AtomFacts) {p m : ℕ} [Fact p.Prime] {ι : Type} (a b : ℕ) (s : ι → PrimeFieldClosure p)
    (𝔴 : submoduleSubfieldSubfield_2 p m ι) :
    finiteDimensionalAdjoin (𝔴.flatMap fun l => [l, (l.1 a • basisVec b, s * l.2)]) =
      finiteDimensionalAdjoin 𝔴 + (aevalIff3 a b (finiteDimensionalAdjoin 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [finiteDimensionalAdjoin]
  | cons l 𝔴 ih =>
    have h : aevalIff3 a b (Finsupp.single l.2 l.1 : toAffinePoint_9 p m ι) = Finsupp.single l.2 (l.1 a • basisVec b) :=
      Finsupp.mapRange_single (hf := map_zero _)
    rw [List.flatMap_cons, F.adjAppend, ih, F.adjCons, F.adjCons, F.adjCons, map_add, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, show finiteDimensionalAdjoin ([] : submoduleSubfieldSubfield_2 p m ι) = 0 from rfl]
    abel

/-- The shear `gam a e_b` adds the `b`-shadow of the `a`-coordinate: facts beyond the atom calculus. -/
structure ShearFacts : Prop where
  atoms : AtomFacts
  torAct : type_of% @SubfieldActSubgroupZModModulesData.torGt
  shearList : type_of% @SubfieldActSubgroupZModModulesData.submoduleEqValuationBound
  smMap : type_of% @colIdentityEqMapDomain
  smOff : type_of% @submoduleSubfieldEqZero_2
  smCoeff : type_of% @coeffIdentity_20
  smNeg : type_of% @submoduleSubfieldSubfieldEq

/-- **Ours** [`SubfieldActSubgroupZModModulesData.gamGt_3`]. -/
theorem gamGt_3_of (F : ShearFacts) : type_of% @SubfieldActSubgroupZModModulesData.gamGt_3 := by
  intro p m _ Ω κ X ι a b ha χ y hy hb hab s
  classical
  let r : ι → (PrimeFieldClosure p)ˣ := fun i => if h : s i = 0 then 1 else Units.mk0 _ h
  let ε : ι → PrimeFieldClosure p := fun i => if s i = 0 then 0 else 1
  let g : ι → subgroupInProof_17 (Ω.Sub Unit) := fun i => if s i = 0 then 1 else X.a (submoduleInProof_42 a (basisVec b))
  have hs : colIdentity ε * colIdentity (fun i => (r i : PrimeFieldClosure p)) = colIdentity s := by
    rw [colIdentity, colIdentity, MonoidAlgebra.single_mul_single, one_mul, colIdentity]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [ε, r, h]
  have hγ : ∀ D i, X.gam a (basisVec b) D (s i) =
      (subgroupSub ((X.nlImpl a).tor p D (r i)))⁻¹ * g i * subgroupSub ((X.nlImpl a).tor p D (r i)) := fun D i => by
    by_cases h : s i = 0 <;> simp [gam, r, g, h]
  have hy' := F.smOff hab (colIdentity s * χ) hy
  set χ' := colIdentity (fun i => (r i : PrimeFieldClosure p)) * χ with hχ'
  have hc : aevalIff3 a b (smImpl χ' (basisVec a) + y) = smImpl χ' (basisVec b) := by
    ext1 t
    rw [aevalIff3_apply, Finsupp.add_apply, Finsupp.add_apply, hy, add_zero, F.smCoeff, F.smCoeff, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_assoc, one_smul]
  have s₁ := AtTop.smul (fun _ i => g i) (F.torAct X ha χ hy r)
  have s₂ := valuationBound_35' X F.atoms ((derivMemW (smImpl χ' (basisVec a) + y)).flatMap fun l => [l, (l.1 a • basisVec b, ε * l.2)])
  rw [flatMapEqAevalIff' F.atoms, F.atoms.roundtrip, hc, ← F.smMap, hχ', ← mul_assoc, hs, add_assoc, add_comm y] at s₂
  have s₃ := AtTop.trans (AtTop.trans s₁ (AtTop.trans (AtTop.of_eq fun D i => F.shearList X ha hb hab s _ D i) s₂))
    (AtTop.symm (F.torAct X ha χ hy' r))
  refine AtTop.trans (AtTop.of_eq fun D i => ?_) (AtTop.trans (AtTop.smul (fun D i => (subgroupSub ((X.nlImpl a).tor p D (r i)))⁻¹) s₃)
    (AtTop.of_eq fun D i => inv_smul_smul _ _))
  rw [hγ, mul_smul, mul_smul]

/-- **Ours** [`SubfieldActSubgroupZModModulesData.gamGt_4`] (the inverse shear), from `gamGt_3`. -/
theorem gamGt_4_of (h3 : type_of% @SubfieldActSubgroupZModModulesData.gamGt_3) (hOff : type_of% @submoduleSubfieldEqZero_2)
    (hNeg : type_of% @submoduleSubfieldSubfieldEq) : type_of% @SubfieldActSubgroupZModModulesData.gamGt_4 := by
  intro p m _ Ω κ X ι a b ha χ y hy hb hab s
  have hy' := hOff hab (-(colIdentity s * χ)) hy
  have h := h3 X ha χ hy' hb hab s
  have e : (smImpl (colIdentity s * χ) (basisVec b) + (smImpl (-(colIdentity s * χ)) (basisVec b) + y) :
      toAffinePoint_9 p m ι) = y := by
    rw [hNeg]; exact add_neg_cancel_left (G := toAffinePoint_9 p m ι) _ _
  rw [e] at h
  exact AtTop.trans (AtTop.symm (AtTop.smul (fun D i => (X.gam a (basisVec b) D (s i))⁻¹) h)) (AtTop.of_eq fun D i => inv_smul_smul _ _)

end OwnAbc.S07R20Witt

/-! # Plugs: release leaves (`*_release`), our layers (`*_ours`, every field listed), drop-ins (`*_imp`) -/
namespace OwnAbc.S07R20Witt
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules RadialMetricAction
open ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData

theorem lineFacts_release : LineFacts where
  node8 := @ValNegFgSpanSingletonTheory.polynomialInProof_29
  map := @SubfieldActSubgroupZModModulesData.SubringCondition_6.map
  lapply := @finsuppLapply_5
  lapplyEq := @ValNegFgSpanSingletonTheory.finsuppLapplyEqMul
  lineFG := @ValNegFgSpanSingletonTheory.aevalIdentitySup
theorem subringConditionFinsupp_3_imp : type_of% @SubfieldActSubgroupZModModulesData.subringConditionFinsupp_3 :=
  subringConditionFinsupp_3_of lineFacts_release

theorem transFacts_release : TransFacts where
  line0 := @SubfieldActSubgroupZModModulesData.subringConditionFinsupp_3
  split := @DisjointEraseApplyTheory.existsEraseOfNotMemSupport
  addT := @SubfieldActSubgroupZModModulesData.SubringCondition_6.add
  triv := @SubfieldActSubgroupZModModulesData.SubringCondition_6.subringCondition_2
  map := @SubfieldActSubgroupZModModulesData.SubringCondition_6.map
  proj := @SubfieldActSubgroupZModModulesData.SubringCondition_6.proj
  starFix := @DisjointEraseApplyTheory.starIdentity_31
  fgMap := @iffNIdentityInvMulCancel
  planeMove := @DisjointEraseApplyTheory.subgroupZModIdentity_2
  planeFG := @DisjointEraseApplyTheory.aevalIdentitySup
  offLine := @DisjointEraseApplyTheory.finsuppSingle_15
  planeOff := @DisjointEraseApplyTheory.supLeLe_2
theorem transFacts_ours : TransFacts where
  line0 := subringConditionFinsupp_3_imp
  split := @DisjointEraseApplyTheory.existsEraseOfNotMemSupport
  addT := @SubfieldActSubgroupZModModulesData.SubringCondition_6.add
  triv := @SubfieldActSubgroupZModModulesData.SubringCondition_6.subringCondition_2
  map := @SubfieldActSubgroupZModModulesData.SubringCondition_6.map
  proj := @SubfieldActSubgroupZModModulesData.SubringCondition_6.proj
  starFix := @DisjointEraseApplyTheory.starIdentity_31
  fgMap := @iffNIdentityInvMulCancel
  planeMove := @DisjointEraseApplyTheory.subgroupZModIdentity_2
  planeFG := @DisjointEraseApplyTheory.aevalIdentitySup
  offLine := @DisjointEraseApplyTheory.finsuppSingle_15
  planeOff := @DisjointEraseApplyTheory.supLeLe_2
theorem subringConditionFinsupp_2_imp : type_of% @DisjointEraseApplyTheory.subringConditionFinsupp_2 :=
  subringConditionFinsupp_2_of transFacts_ours

theorem torFacts_release : TorFacts where
  trans12 := @DisjointEraseApplyTheory.subringConditionFinsupp_2
  torMul := @SubfieldActSubgroupZModModulesData.powBoundGt
  evalAll := @SubfieldActSubgroupZModModulesData.SubringCondition_6.evalEqZero_3
  powFix := @SubfieldActSubgroupZModModulesData.powBoundInProof_24
  stabAll := @AtTopOfForallCondition.zeroDivStab
  torFix := @DisjointEraseApplyTheory.torEqY
  planeFG := @DisjointEraseApplyTheory.aevalIdentitySup
  offLine := @DisjointEraseApplyTheory.finsuppSingle_15
  planeOff := @DisjointEraseApplyTheory.supLeLe_2
theorem torFacts_ours : TorFacts where
  trans12 := subringConditionFinsupp_2_imp
  torMul := @SubfieldActSubgroupZModModulesData.powBoundGt
  evalAll := @SubfieldActSubgroupZModModulesData.SubringCondition_6.evalEqZero_3
  powFix := @SubfieldActSubgroupZModModulesData.powBoundInProof_24
  stabAll := @AtTopOfForallCondition.zeroDivStab
  torFix := @DisjointEraseApplyTheory.torEqY
  planeFG := @DisjointEraseApplyTheory.aevalIdentitySup
  offLine := @DisjointEraseApplyTheory.finsuppSingle_15
  planeOff := @DisjointEraseApplyTheory.supLeLe_2
theorem aevalIffGt_2_imp : type_of% @DisjointEraseApplyTheory.aevalIffGt_2 := aevalIffGt_2_of torFacts_ours

theorem ofForallSubmoduleTor_imp : type_of% @SubfieldActSubgroupZModModulesData.ofForallSubmoduleTor :=
  ofForallSubmoduleTor_of @ValNegFgSpanSingletonTheory.submoduleTor

theorem cm2Facts_release : CM2Facts where
  node10 := @SubfieldActSubgroupZModModulesData.ofForallSubmoduleTor
  torMove := @DisjointEraseApplyTheory.aevalIffGt_2
  shearDrop := @DisjointEraseApplyTheory.submoduleIdentity_173
  commTor := @DisjointEraseApplyTheory.powBoundIdentity_8
  starFix := @DisjointEraseApplyTheory.starIdentity_31
  actZeta := @SubfieldActSubgroupZModModulesData.zModSubfieldEq
  planeFG := @DisjointEraseApplyTheory.aevalIdentitySup
  gl4 := @DisjointEraseApplyTheory.submoduleEqSubgroupZMod
  mulApply := @DisjointEraseApplyTheory.mulIdentity_106
  shearApply := @ArithmeticProofFramework.PrimePowerModules.submoduleEqErase
  symm := @DisjointEraseApplyTheory.SubIffFamCondition.symm
theorem cm2Facts_ours : CM2Facts where
  node10 := ofForallSubmoduleTor_imp
  torMove := aevalIffGt_2_imp
  shearDrop := @DisjointEraseApplyTheory.submoduleIdentity_173
  commTor := @DisjointEraseApplyTheory.powBoundIdentity_8
  starFix := @DisjointEraseApplyTheory.starIdentity_31
  actZeta := @SubfieldActSubgroupZModModulesData.zModSubfieldEq
  planeFG := @DisjointEraseApplyTheory.aevalIdentitySup
  gl4 := @DisjointEraseApplyTheory.submoduleEqSubgroupZMod
  mulApply := @DisjointEraseApplyTheory.mulIdentity_106
  shearApply := @ArithmeticProofFramework.PrimePowerModules.submoduleEqErase
  symm := @DisjointEraseApplyTheory.SubIffFamCondition.symm
theorem isCMConditionSubmodule_2_imp : type_of% @DisjointEraseApplyTheory.isCMConditionSubmodule_2 :=
  isCMConditionSubmodule_2_of cm2Facts_ours

theorem cmFacts_release : CMFacts where
  base := @DisjointEraseApplyTheory.isCMConditionSubmodule_2
  boxEq := @DisjointEraseApplyTheory.aevalIffIdentity_9
  shearFix := @DisjointEraseApplyTheory.submoduleIdentity_117
  torMove := @DisjointEraseApplyTheory.aevalIffGt_2
  shearDrop := @DisjointEraseApplyTheory.submoduleIdentity_173
  boxAct := @subgroupInProof_17.boxIdentity.{0}
  atBox := @AtTopCondition.box.{0}
theorem cmFacts_ours : CMFacts where
  base := isCMConditionSubmodule_2_imp
  boxEq := @DisjointEraseApplyTheory.aevalIffIdentity_9
  shearFix := @DisjointEraseApplyTheory.submoduleIdentity_117
  torMove := aevalIffGt_2_imp
  shearDrop := @DisjointEraseApplyTheory.submoduleIdentity_173
  boxAct := @subgroupInProof_17.boxIdentity.{0}
  atBox := @AtTopCondition.box.{0}
theorem isCMConditionSubmodule_imp : type_of% @DisjointEraseApplyTheory.isCMConditionSubmodule :=
  isCMConditionSubmodule_of cmFacts_ours

theorem cancelFacts_release : CancelFacts where
  cancel := @AtTopCondition.equivEqZero.{0}
  comap := fun _ _ _ h hx => DisjointEraseApplyTheory.SubringSubfieldCondition_2.comapBound h hx
  overL := @DisjointEraseApplyTheory.SubringSubfieldCondition_2.over
  drop := @SubfieldActSubgroupZModModulesData.inductionOnEmpty
  fixAux := @SubfieldSubringMassModulesData.comapBoundHA
  oppStep := @L2Filtration.IsOpposite.stepInProof.{0}
  auxFG := @DisjointEraseApplyTheory.aevalIdentitySup_2
  top263 := @DisjointEraseApplyTheory.subringInProof_263
  compl := @DisjointEraseApplyTheory.isComplSubring
  auxLe := @DisjointEraseApplyTheory.oneSmulSupLeSupLe
  levelEq := @DisjointEraseApplyTheory.zModEqFinrankIdentity
theorem subringBGt_imp : type_of% @DisjointEraseApplyTheory.subringBGt := subringBGt_of cancelFacts_release

theorem n11Facts_release : N11Facts where
  split := @DisjointEraseApplyTheory.existsEraseOfNotMemSupport
  cancel := @DisjointEraseApplyTheory.subringBGt
  moved := @DisjointEraseApplyTheory.submoduleInProof_409
  plain := @DisjointEraseApplyTheory.leInfInProof
  climb4 := @DisjointEraseApplyTheory.isCMConditionSubmodule
theorem n11Facts_ours : N11Facts where
  split := @DisjointEraseApplyTheory.existsEraseOfNotMemSupport
  cancel := subringBGt_imp
  moved := @DisjointEraseApplyTheory.submoduleInProof_409
  plain := @DisjointEraseApplyTheory.leInfInProof
  climb4 := isCMConditionSubmodule_imp
theorem subringBGtSubmodule_imp1 : type_of% @DisjointEraseApplyTheory.subringBGtSubmodule := subringBGtSubmodule_of n11Facts_release
theorem subringBGtSubmodule_imp : type_of% @DisjointEraseApplyTheory.subringBGtSubmodule := subringBGtSubmodule_of n11Facts_ours
theorem subringBGtSubmodule'_imp : type_of% @SubfieldActSubgroupZModModulesData.subringBGtSubmodule :=
  subringBGtSubmodule'_of subringBGtSubmodule_imp

theorem n14Facts_release : N14Facts where
  n11 := @SubfieldActSubgroupZModModulesData.subringBGtSubmodule
  gamOne := @SubfieldActSubgroupZModModulesData.gamEqOne
  gamOne2 := @SubfieldActSubgroupZModModulesData.gamEqOne_2
  gamAdd := @SubfieldActSubgroupZModModulesData.gamIdentity_7
  torFix := @DisjointEraseApplyTheory.torEqY
  powFix := @SubfieldActSubgroupZModModulesData.powBoundInProof_24
  actZeta := @SubfieldActSubgroupZModModulesData.zModSubfieldEq
  shearPlane := @DisjointEraseApplyTheory.submoduleEqAdd
  planeFG := @DisjointEraseApplyTheory.aevalIdentitySup
  planeOff := @DisjointEraseApplyTheory.zMod_93
theorem n14Facts_ours : N14Facts where
  n11 := subringBGtSubmodule'_imp
  gamOne := @SubfieldActSubgroupZModModulesData.gamEqOne
  gamOne2 := @SubfieldActSubgroupZModModulesData.gamEqOne_2
  gamAdd := @SubfieldActSubgroupZModModulesData.gamIdentity_7
  torFix := @DisjointEraseApplyTheory.torEqY
  powFix := @SubfieldActSubgroupZModModulesData.powBoundInProof_24
  actZeta := @SubfieldActSubgroupZModModulesData.zModSubfieldEq
  shearPlane := @DisjointEraseApplyTheory.submoduleEqAdd
  planeFG := @DisjointEraseApplyTheory.aevalIdentitySup
  planeOff := @DisjointEraseApplyTheory.zMod_93
/-- Node 14, one layer ours. -/
theorem gamGt_2_imp1 : type_of% @SubfieldActSubgroupZModModulesData.gamGt_2 := gamGt_2_of n14Facts_release
/-- Node 14 with nodes 11, 12 (all layers of this file) ours; leaves: node 10, node 8 and the transport facts. -/
theorem gamGt_2_imp : type_of% @SubfieldActSubgroupZModModulesData.gamGt_2 := gamGt_2_of n14Facts_ours

theorem atomFacts_release : AtomFacts where
  perm := @SubfieldActSubgroupZModModulesData.valuationBound_47
  append := @SubfieldActSubgroupZModModulesData.valuationBoundIdentity_23
  cons := @SubfieldActSubgroupZModModulesData.valuationBoundEqGam
  gamAdd := @SubfieldActSubgroupZModModulesData.gamIdentity_7
  gamZero := @SubfieldActSubgroupZModModulesData.gamEqOne_2
  roundtrip := @xIdentity_44
  adjAppend := @addIdentity_112
  adjCons := @finsuppIdentity_17
theorem addGt_32_imp : type_of% @SubfieldActSubgroupZModModulesData.addGt_32 := addGt_32_of atomFacts_release
theorem valuationBound_35_imp : type_of% @SubfieldActSubgroupZModModulesData.valuationBound_35 :=
  valuationBound_35_of atomFacts_release
theorem mvPolynomialGt_5_imp : type_of% @SubfieldActSubgroupZModModulesData.mvPolynomialGt_5 :=
  mvPolynomialGt_5_of addGt_32_imp @xIdentity_44
theorem shearFacts_release : ShearFacts where
  atoms := atomFacts_release
  torAct := @SubfieldActSubgroupZModModulesData.torGt
  shearList := @SubfieldActSubgroupZModModulesData.submoduleEqValuationBound
  smMap := @colIdentityEqMapDomain
  smOff := @submoduleSubfieldEqZero_2
  smCoeff := @coeffIdentity_20
  smNeg := @submoduleSubfieldSubfieldEq
theorem gamGt_3_imp : type_of% @SubfieldActSubgroupZModModulesData.gamGt_3 := gamGt_3_of shearFacts_release
theorem gamGt_4_imp : type_of% @SubfieldActSubgroupZModModulesData.gamGt_4 :=
  gamGt_4_of gamGt_3_imp @submoduleSubfieldEqZero_2 @submoduleSubfieldSubfieldEq

end OwnAbc.S07R20Witt

/-! # Audit -/
open OwnAbc.S07R20Witt
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry

-- strict check: release theorems cited directly by our layers (ours = 0)
#w20o_direct2 gamGt_2_of subringBGtSubmodule_of subringBGtSubmodule'_of isCMConditionSubmodule_of isCMConditionSubmodule_2_of
  subringBGt_of aevalIffGt_2_of subringConditionFinsupp_2_of subringConditionFinsupp_3_of ofForallSubmoduleTor_of
  addGt_32_of valuationBound_35_of mvPolynomialGt_5_of gamGt_3_of gamGt_4_of

-- closure / statement vocabulary / beyond (ours = 0 beyond)
#w20o_p gamGt_2_of subringBGtSubmodule_of subringBGtSubmodule'_of isCMConditionSubmodule_of isCMConditionSubmodule_2_of
  subringBGt_of aevalIffGt_2_of subringConditionFinsupp_2_of subringConditionFinsupp_3_of ofForallSubmoduleTor_of
  addGt_32_of valuationBound_35_of mvPolynomialGt_5_of gamGt_3_of gamGt_4_of

-- release node / drop-in: closure and beyond vocabulary
#w20o_p SubfieldActSubgroupZModModulesData.gamGt_2 gamGt_2_imp1 gamGt_2_imp DisjointEraseApplyTheory.subringBGtSubmodule
  subringBGtSubmodule_imp DisjointEraseApplyTheory.isCMConditionSubmodule isCMConditionSubmodule_imp
  DisjointEraseApplyTheory.aevalIffGt_2 aevalIffGt_2_imp DisjointEraseApplyTheory.subringConditionFinsupp_2 subringConditionFinsupp_2_imp
  SubfieldActSubgroupZModModulesData.addGt_32 addGt_32_imp SubfieldActSubgroupZModModulesData.gamGt_3 gamGt_3_imp
  SubfieldActSubgroupZModModulesData.gamGt_4 gamGt_4_imp

-- outside nodes 8 ∪ 10 (`polynomialInProof_29` ∪ `submoduleTor`): release (no substitution), then with our drop-ins
#w20o_sub ValNegFgSpanSingletonTheory.submoduleTor ValNegFgSpanSingletonTheory.polynomialInProof_29 |
  SubfieldActSubgroupZModModulesData.gamGt_2 DisjointEraseApplyTheory.subringBGtSubmodule DisjointEraseApplyTheory.isCMConditionSubmodule
  DisjointEraseApplyTheory.subringBGt DisjointEraseApplyTheory.aevalIffGt_2 DisjointEraseApplyTheory.subringConditionFinsupp_2
  SubfieldActSubgroupZModModulesData.addGt_32 SubfieldActSubgroupZModModulesData.gamGt_3 SubfieldActSubgroupZModModulesData.gamGt_4
  SubfieldActSubgroupZModModulesData.matrixSubmoduleSubfield CardSubMembershipCondition.existsAtTop with
#w20o_sub ValNegFgSpanSingletonTheory.submoduleTor ValNegFgSpanSingletonTheory.polynomialInProof_29 |
  SubfieldActSubgroupZModModulesData.gamGt_2 DisjointEraseApplyTheory.subringBGtSubmodule DisjointEraseApplyTheory.isCMConditionSubmodule
  DisjointEraseApplyTheory.subringBGt DisjointEraseApplyTheory.aevalIffGt_2 DisjointEraseApplyTheory.subringConditionFinsupp_2
  SubfieldActSubgroupZModModulesData.addGt_32 SubfieldActSubgroupZModModulesData.gamGt_3 SubfieldActSubgroupZModModulesData.gamGt_4
  SubfieldActSubgroupZModModulesData.matrixSubmoduleSubfield CardSubMembershipCondition.existsAtTop with
  SubfieldActSubgroupZModModulesData.gamGt_2 => gamGt_2_imp,
  SubfieldActSubgroupZModModulesData.subringBGtSubmodule => subringBGtSubmodule'_imp,
  DisjointEraseApplyTheory.subringBGtSubmodule => subringBGtSubmodule_imp,
  DisjointEraseApplyTheory.isCMConditionSubmodule => isCMConditionSubmodule_imp,
  DisjointEraseApplyTheory.isCMConditionSubmodule_2 => isCMConditionSubmodule_2_imp,
  DisjointEraseApplyTheory.subringBGt => subringBGt_imp,
  DisjointEraseApplyTheory.aevalIffGt_2 => aevalIffGt_2_imp,
  DisjointEraseApplyTheory.subringConditionFinsupp_2 => subringConditionFinsupp_2_imp,
  SubfieldActSubgroupZModModulesData.subringConditionFinsupp_3 => subringConditionFinsupp_3_imp,
  SubfieldActSubgroupZModModulesData.ofForallSubmoduleTor => ofForallSubmoduleTor_imp,
  SubfieldActSubgroupZModModulesData.addGt_32 => addGt_32_imp,
  SubfieldActSubgroupZModModulesData.valuationBound_35 => valuationBound_35_imp,
  SubfieldActSubgroupZModModulesData.mvPolynomialGt_5 => mvPolynomialGt_5_imp,
  SubfieldActSubgroupZModModulesData.gamGt_3 => gamGt_3_imp,
  SubfieldActSubgroupZModModulesData.gamGt_4 => gamGt_4_imp

-- the leaves left below our layers, outside nodes 8 ∪ 10
#w20o_sub ValNegFgSpanSingletonTheory.submoduleTor ValNegFgSpanSingletonTheory.polynomialInProof_29 |
  SubfieldActSubgroupZModModulesData.valuationBound_47 SubfieldActSubgroupZModModulesData.torGt
  SubfieldActSubgroupZModModulesData.submoduleEqValuationBound SubfieldActSubgroupZModModulesData.subringConditionFinsupp
  SubfieldActSubgroupZModModulesData.SubringCondition_6.map SubfieldActSubgroupZModModulesData.SubringCondition_6.proj
  SubfieldActSubgroupZModModulesData.SubringCondition_6.add SubfieldActSubgroupZModModulesData.powBoundGt
  AtTopCondition.box AtTopCondition.equivEqZero DisjointEraseApplyTheory.aevalIffIdentity_9
  DisjointEraseApplyTheory.SubringSubfieldCondition_2.over SubfieldActSubgroupZModModulesData.inductionOnEmpty
  DisjointEraseApplyTheory.submoduleInProof_409 DisjointEraseApplyTheory.leInfInProof DisjointEraseApplyTheory.powBoundIdentity_8
  DisjointEraseApplyTheory.submoduleIdentity_173 DisjointEraseApplyTheory.submoduleIdentity_117 DisjointEraseApplyTheory.torEqY
  SubfieldActSubgroupZModModulesData.valuationBoundEqGam SubfieldActSubgroupZModModulesData.gamIdentity_7 with
#w20o_groups ValNegFgSpanSingletonTheory.submoduleTor ValNegFgSpanSingletonTheory.polynomialInProof_29 |
  SubfieldActSubgroupZModModulesData.valuationBound_47 | SubfieldActSubgroupZModModulesData.torGt
  SubfieldActSubgroupZModModulesData.submoduleEqValuationBound

#print axioms gamGt_2_imp
#print axioms addGt_32_imp
#print axioms gamGt_4_imp
