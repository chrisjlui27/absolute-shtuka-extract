import P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit
import OwnAbc.Audit

/-! # Step 7 round 19: the residual blocks under the round-19 layers (nothing ours in this file) -/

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

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry in
#r19_roots tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54 FiniteMassSubmoduleSystem.existsSub existsSubGtCls |
  Top.TowerConstantsImpl.matrixEqLinearMap_3 Top.TowerConstantsImpl.hyperfilterLowSignIdentityEq
  Top.TowerConstantsImpl.topInProof Top.TowerConstantsImpl.comapBound Top.toLinearMapIdentity_3 | 25
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry in
#r19_deps Top.matrixEqLinearMap_3 | tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54 FiniteMassSubmoduleSystem.existsSub existsSubGtCls
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry in
#r19_deps FiniteMassSubmoduleSystem.toRingHomEqAlgebraMap | tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54 FiniteMassSubmoduleSystem.existsSub existsSubGtCls
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry in
#r19_deps eqvEqUniv | tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54 FiniteMassSubmoduleSystem.existsSub existsSubGtCls
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry in
#r19_deps PerfectRingInfiniteTheory.outPrimeEq_2 | tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54 FiniteMassSubmoduleSystem.existsSub existsSubGtCls
