import P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import OwnAbc.Audit

/-!
# Step 7 round 24 (definitions): the metric quotient `surjectiveEqRel`

Plain math: `research/step7-core/round24/defs-memo.md`, part (b).

This file is the round-19 file `S07R19Opp/Opp.lean` (its round-19 audit section dropped), followed by
* `OwnAbc.S07R24Defs.surjEqRelJ`: own proof of the metric quotient of a complete measured system by `rel = 0`
  (pseudo-metric bookkeeping `relSupJ … relComapLeJ`, the congruence `congrJ`, the transported relation `quotRelJ`,
  completeness of a surjective isometric image `completeImageJ`, measured/complete structures listed field by field)
  over the lattice quotient `LatQuotJ` as hypothesis; `surjEqRel_imp` plugs the release lattice quotient;
* the round-24 audit: the opposite-construction consumers `existsSub`, `powBoundInProof_565`, `algebraMapEqIsUnit`
  with `surjEqRel_imp` substituted (round-19 substitutions kept), and the cut test for the graded system.
-/

/-!
# Step 7 round 19: the opposite construction `FiniteMassSubmoduleSystem.existsSub`

Plain math: `research/step7-core/round19/opposite-memo.md`.

*Every filtration `V` of a finite-mass system acquires an opposite `V'` after a rank-preserving extension `d`*, which
moreover is the asymptotic map `dist (d x) (d y) = lim_{r→∞} dist (r V ⊞ x) (r V ⊞ y)`, keeps the pairing with `V`, is
equivariant for every group fixing `V`, and keeps opposites split by `V`.

* (1) `existsSub_of` from the ultralimit construction (`OppFacts`), and its two direct consumers
  `existsExistsSubTriv_of`, `existsZModFix_of`;
* (2) `ultrafilterLeAtTop_2_of`: discretize (`stepStrictBound`), take the associated graded with its split filtration
  and the reversed one, pass to the ultraproduct (`UltraFacts`);
* (3) the limit layer below it, all ours: the split/limit lemmas `lamGtTopGt_of`, `topGtClsGt_of`, `appGtGt_2_of`,
  `powGt_52_of`, `topGt_4_of`, `matrixIdentity_124_of`, the lattice ultralimit facts `limOpp_of`, `limCancel_of`,
  `limEq_of`, `tightOpp_of`, `tightNear_of`, `oppTail_of`, and the CAT(0) facts `distBound_241_of`,
  `tendstoGeDist_3_of` (`LimitFacts`).
Each hypothesis structure has fields typed `type_of% @releaseLemma` (the statement only); `*_release` plugs the
release lemmas in, `*_imp` / `*_imp_all` are the drop-in versions (their statements are checked against the release ones
by `type_of%`). Imports: release modules and `OwnAbc.Audit` only.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
/-! ## Audit commands (copied from `S07R17Cone/Cone.lean`, renamed `#r19_*`) -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R19Opp.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R19Opp.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R19Opp.walkable env n do continue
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
def OwnAbc.S07R19Opp.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R19Opp.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R19Opp.repoThmsOf env (OwnAbc.S07R19Opp.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R19Opp.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R19Opp.repoThmsOf env (OwnAbc.S07R19Opp.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r19_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r19_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R19Opp.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r19_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r19_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R19Opp.repoThms env c
    let sb := OwnAbc.S07R19Opp.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r19_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r19_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R19Opp.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r19_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r19_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R19Opp.repoThms env ca
  let sb := OwnAbc.S07R19Opp.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r19_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r19_direct " ids:ident* : command => do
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
/-- `#r19_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r19_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R19Opp.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R19Opp.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R19Opp.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r19_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r19_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R19Opp.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R19Opp.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"





open Lean Meta Elab Command in
/-- `#r19_table main leaf₁ leaf₂ …`: closure sizes (w/o projections) of `main` and each leaf, `main` minus the union
of the leaves, and each leaf outside the union of the other leaves. Each closure is computed once. -/
elab "#r19_table " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R19Opp.repoThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R19Opp.repoThms env cb)
  let mut uni : NameSet := {}
  for s in sets do
    for n in s do uni := uni.insert n
  let mut k : Nat := 0
  let mut rest : Array Name := #[]
  for n in sa do
    unless uni.contains n do
      k := k + 1
      rest := rest.push n
  let mut lines : Array String := #[s!"{ca}: {sa.size}; minus ∪ leaves: {k}"]
  for i in [0:names.size] do
    let mut others : NameSet := {}
    for j in [0:names.size] do
      if j != i then
        for n in sets[j]! do others := others.insert n
    let mut own : Nat := 0
    for n in sets[i]! do
      unless others.contains n do own := own + 1
    lines := lines.push s!"  {names[i]!}: {sets[i]!.size} (own outside other leaves: {own})"
  logInfo m!"{String.intercalate "\n" lines.toList}\n  main-only sample: {((rest.qsort (·.toString < ·.toString)).toList.take 60)}"



open Lean Meta Elab Command in
/-- `#r19_deps c`: the repository theorems cited directly in the proof of `c` (private ones included), each with its
closure size (w/o projections) and its own part (outside the union of the other direct citations); then `c` minus the
union. Closures are computed once per citation. -/
elab "#r19_deps " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R19Opp.repoThms env c
    let some ci := env.find? c | continue
    let some v := ci.value? (allowOpaque := true) | continue
    let mut deps : Array Name := #[]
    for d in v.getUsedConstants do
      if deps.contains d || d == c then continue
      let some idx := env.getModuleIdxFor? d | continue
      unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do continue
      if let some (.thmInfo _) := env.find? d then
        unless env.isProjectionFn d do deps := deps.push d
    let mut sets : Array NameSet := #[]
    for d in deps do
      sets := sets.push (OwnAbc.S07R19Opp.repoThmsOf env (OwnAbc.S07R19Opp.closureFrom env #[d] false))
    let mut uni : NameSet := {}
    for s in sets do
      for n in s do uni := uni.insert n
    let mut k : Nat := 0
    for n in sa do
      unless uni.contains n do k := k + 1
    let mut lines : Array String := #[s!"{c}: {sa.size}; minus ∪ direct citations: {k}"]
    for i in [0:deps.size] do
      let mut others : NameSet := {}
      for j in [0:deps.size] do
        if j != i then
          for n in sets[j]! do others := others.insert n
      let mut own : Nat := 0
      for n in sets[i]! do
        unless others.contains n do own := own + 1
      lines := lines.push s!"  {deps[i]!}: {sets[i]!.size} (own {own})"
    logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r19_beyond main leaf₁ …`: with V = the repository theorems reached by `main`'s statement vocabulary, the size of
closure(main) \ V, and for each leaf its size outside V and its own part outside V ∪ (the other leaves). -/
elab "#r19_beyond " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R19Opp.repoThms env ca
  let V := OwnAbc.S07R19Opp.vocabThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R19Opp.repoThms env cb)
  let mut k : Nat := 0
  for n in sa do
    unless V.contains n do k := k + 1
  let mut lines : Array String := #[s!"{ca}: {sa.size}; vocabulary {V.size}; beyond vocabulary {k}"]
  for i in [0:names.size] do
    let mut others : NameSet := V
    for j in [0:names.size] do
      if j != i then
        for n in sets[j]! do others := others.insert n
    let mut own : Nat := 0
    let mut out : Nat := 0
    for n in sets[i]! do
      unless V.contains n do out := out + 1
      unless others.contains n do own := own + 1
    lines := lines.push s!"  {names[i]!}: {sets[i]!.size}; outside vocabulary {out}; own outside vocabulary and other leaves {own}"
  logInfo m!"{String.intercalate "\n" lines.toList}"


open Lean Meta Elab Command in
/-- `#r19_against a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size and its size outside U.
Each closure is computed once (cached in a local map). -/
elab "#r19_against " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap NameSet := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let s := OwnAbc.S07R19Opp.repoThms env ca
    cache := cache.insert ca s
    for n in s do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let s := match cache.find? cb with
      | some s => s
      | none => OwnAbc.S07R19Opp.repoThms env cb
    cache := cache.insert cb s
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- Children of a constant in the closure walk (type and value constants; constructors are added by the caller). -/
def OwnAbc.S07R19Opp.childrenOf (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  return out

open Lean Meta Elab Command in
/-- `closureFrom` with a cache of the children of every constant visited (shared across the closures of one command). -/
def OwnAbc.S07R19Opp.closureC (env : Environment) (cache : NameMap (Array Name)) (start : Array Name) (ctors : Bool) :
    NameSet × NameMap (Array Name) := Id.run do
  let mut cache := cache
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R19Opp.walkable env n do continue
    let mut cs : Array Name := #[]
    match cache.find? n with
    | some v => cs := v
    | none =>
      cs := OwnAbc.S07R19Opp.childrenOf env n
      cache := cache.insert n cs
    for d in cs do
      unless seen.contains d do stack := stack.push d
    if ctors then
      if let some (.inductInfo iv) := env.find? n then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return (seen, cache)

open Lean Meta Elab Command in
/-- `#r19_rows c₁ c₂ …`: for each, closure size (w/o projections), the statement-vocabulary size, and the number beyond the
vocabulary; children are cached across the whole list. -/
elab "#r19_rows " ids:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let (cl, c1) := OwnAbc.S07R19Opp.closureC env cache #[c] false
    cache := c1
    let sa := OwnAbc.S07R19Opp.repoThmsOf env cl
    let some ci := env.find? c | continue
    let (vl, c2) := OwnAbc.S07R19Opp.closureC env cache ci.type.getUsedConstants true
    cache := c2
    let sb := OwnAbc.S07R19Opp.repoThmsOf env vl
    let mut k : Nat := 0
    for n in sa do
      unless sb.contains n do k := k + 1
    lines := lines.push s!"{c}: closure {sa.size}; vocabulary {sb.size}; beyond vocabulary {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r19_out a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size, its size outside U, and its vocabulary
size outside U (cached). -/
elab "#r19_out " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let (cl, c1) := OwnAbc.S07R19Opp.closureC env cache #[ca] false
    cache := c1
    for n in OwnAbc.S07R19Opp.repoThmsOf env cl do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let (cl, c1) := OwnAbc.S07R19Opp.closureC env cache #[cb] false
    cache := c1
    let s := OwnAbc.S07R19Opp.repoThmsOf env cl
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"


/-! ## `#r19_list`: names outside a reference closure -/
open Lean Meta Elab Command in
elab "#r19_list " a:ident " | " bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let U := OwnAbc.S07R19Opp.repoThms env ca
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let s := OwnAbc.S07R19Opp.repoThms env cb
    let mut out : Array Name := #[]
    for n in s do
      unless U.contains n do out := out.push n
    logInfo m!"{cb}: outside {out.size}: {(out.qsort (·.toString < ·.toString)).toList}"

set_option autoImplicit false
/-! ## Round 15 audit (strict direct-citation check `#r19_direct2`, copied from round 14) -/
open Lean Meta Elab Command in
/-- `#r19_direct2 c₁ …`: release theorems cited directly by the local closure of `c` (equation lemmas, projections,
instances and internal names skipped). -/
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
    logInfo m!"{c}: release theorems cited directly (strict) {thms.size}: {(thms.qsort (·.toString < ·.toString)).toList}"

section ToolsSec
open Lean Meta Elab Command

namespace OwnAbc.S07R19Opp.Tools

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

end OwnAbc.S07R19Opp.Tools

open OwnAbc.S07R19Opp.Tools in
syntax o19Pair := ident " => " ident

open OwnAbc.S07R19Opp.Tools in
/-- `#o19[!] targets with a => a', … block b … bundle B … watch x … [add r …]`: (`add`: extra roots, the parts
of a blocked bundle that the target reads) for each target, the closure (substituted, blocked,
projection-aware through the `bundle`s), its size beyond the target's statement vocabulary, the readers of each bundle
with the fields they read, and (with `!`) how many of the beyond-vocabulary theorems each direct constituent of the
target's proof reaches (private helpers expanded one level). Substitutions are type-checked (`isDefEq`). -/
elab "#o19" att:("!")? ppSpace ts:ident* " with " ps:o19Pair,* " block " bs:ident* " bundle " bus:ident*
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

open OwnAbc.S07R19Opp.Tools in
/-- `#o19_p c …`: plain closure / beyond vocabulary, with the first beyond-vocabulary names. -/
elab "#o19_p " ts:ident* : command => do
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

/-- `#o19_direct2 c …`: release theorems cited directly by the local closure of `c` (strict check of round 17:
equation lemmas, projections, instances and internal names skipped). Ours = the empty list. -/
elab "#o19_direct2 " ids:ident* : command => do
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
open OwnAbc.S07R19Opp.Tools

/-- `#o19_deps c [with a => a', …]`: the repository theorems (or local constants) cited directly in the proof of `c`
(after substitution), each with its closure size and its own part (outside the union of the other citations);
then `c` minus the union. Substitutions apply inside every closure; children are cached. -/
elab "#o19_deps " ts:ident* " with " ps:o19Pair,* : command => do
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

/-- `#o19_sub a₁ … | b₁ … with x => x', …`: with U = ∪ closure(aᵢ) (plain), for each `b` its substituted closure size
and its size outside U. -/
elab "#o19_sub " as:ident* " | " bs:ident* " with " ps:o19Pair,* : command => do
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
/-- `#o19_groups core… | g1… | g2…`: sizes outside ∪core of ∪g1, ∪g2, their intersection and union. -/
elab "#o19_groups " cs:ident* " | " g1:ident* " | " g2:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut U : NameSet := {}
  for c in cs do
    let (cl, c1) := OwnAbc.S07R19Opp.Tools.closure env cache {} {} {} #[← OwnAbc.S07R19Opp.Tools.resolve c]
    cache := c1
    for n in OwnAbc.S07R19Opp.Tools.thmsOf env cl do U := U.insert n
  let mut A : NameSet := {}
  for c in g1 do
    let (cl, c1) := OwnAbc.S07R19Opp.Tools.closure env cache {} {} {} #[← OwnAbc.S07R19Opp.Tools.resolve c]
    cache := c1
    for n in OwnAbc.S07R19Opp.Tools.thmsOf env cl do
      unless U.contains n do A := A.insert n
  let mut B : NameSet := {}
  for c in g2 do
    let (cl, c1) := OwnAbc.S07R19Opp.Tools.closure env cache {} {} {} #[← OwnAbc.S07R19Opp.Tools.resolve c]
    cache := c1
    for n in OwnAbc.S07R19Opp.Tools.thmsOf env cl do
      unless U.contains n do B := B.insert n
  let mut i : Nat := 0
  let mut onlyA : Array Name := #[]
  for n in A do
    if B.contains n then i := i + 1 else onlyA := onlyA.push n
  let mut onlyB : Array Name := #[]
  for n in B do
    unless A.contains n do onlyB := onlyB.push n
  logInfo m!"core {U.size}; g1 outside {A.size}; g2 outside {B.size}; both {i}; union {A.size + B.size - i}\n only g1 sample: {(onlyA.qsort (·.toString < ·.toString)).toList.take 50}\n only g2 sample: {(onlyB.qsort (·.toString < ·.toString)).toList.take 50}"


namespace OwnAbc.S07R19Opp
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework RadialMetricAction
universe u

/-! # (1) the opposite construction from the ultralimit -/

/-- The facts below `FiniteMassSubmoduleSystem.existsSub`. -/
structure OppFacts : Prop where
  /-- `FiniteMassSubmoduleSystem.ultrafilterLeAtTop_2`: the ultralimit of discretized splittings. -/
  ultra : type_of% @FiniteMassSubmoduleSystem.ultrafilterLeAtTop_2.{u}
  /-- `UltrafilterSubmoduleSystemProduct.matrixIdentity_124`: opposites that are eventually opposite stay opposite in
  the ultraproduct. -/
  oppLim : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.matrixIdentity_124.{u}
  /-- `SubAntiAntitoneCastSuccLeSuccData.stepCondition_8`: an opposite pair split by every member of a chain stays
  opposite in the associated graded. -/
  oppGr : type_of% @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.stepCondition_8.{u}
  /-- `L2Filtration.IsOpposite.supClosedInclusion`: `⊥`, `⊤` are split by every opposite pair. -/
  supCl : type_of% @L2Filtration.IsOpposite.supClosedInclusion.{u}

/-- **Ours** [`FiniteMassSubmoduleSystem.existsSub`]. Every filtration acquires an opposite after a rank-preserving
extension; the extension keeps the opposites split by `V` (a chain made of `⊤`, `⊥` and steps of `V` splits them). -/
theorem existsSub_of (F : OppFacts.{u}) : type_of% @FiniteMassSubmoduleSystem.existsSub.{u} := by
  intro R _ M V G _ a hV
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, h₁, h₂, h₃, h₄⟩ := F.ultra M V a hV
  refine ⟨N, _, V', b, h₁, h₂, h₃, fun n n' h hk => F.oppLim U _ (.of_forall fun i => ?_), h₄⟩
  refine F.oppGr (C i) h fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [(F.supCl h).2.1, (F.supCl h).1, hk t]

/-- **Ours** [`FiniteMassSubmoduleSystem.existsExistsSubTriv`]: the trivial-group case. -/
theorem existsExistsSubTriv_of (hSub : type_of% @FiniteMassSubmoduleSystem.existsSub.{u}) :
    type_of% @FiniteMassSubmoduleSystem.existsExistsSubTriv.{u} := by
  intro R _ M V
  obtain ⟨N, d, V', _, h, _⟩ := hSub M V (FiniteMassSubmoduleSystem.ClosedAppSubAppData.triv Unit M) fun _ => rfl
  exact ⟨N, d, V', h⟩

/-- **Ours** [`ResidueGeometry.existsZModFix`]: a fixed vector acquires a fixed opposite (mass is kept by lax maps). -/
theorem existsZModFix_of (hSub : type_of% @FiniteMassSubmoduleSystem.existsSub.{0})
    (hMass : type_of% @FiniteMassSubmoduleSystem.LaxHom.eNNRealLeMetric.{0}) :
    type_of% @ResidueGeometry.existsZModFix := by
  intro K _ G _ O V hV
  obtain ⟨N, d, V', a', grImpl, zMod_5, fix, -⟩ := hSub O.M V ⟨O.a.toAction, O.a.rank_hom_app⟩ hV
  exact ⟨⟨N, ⟨a'.toAction, a'.logLeNatAbs⟩, (hMass d).trans O.one⟩, ⟨d, zMod_5⟩, V', grImpl, fix⟩

/-! # (2) the ultralimit of discretized splittings -/

/-- The facts below `FiniteMassSubmoduleSystem.ultrafilterLeAtTop_2`. -/
structure UltraFacts : Prop where
  /-- `stepStrictBound`: a chain of `⊤`, `⊥` and steps of `V` whose graded split filtration is `ε`-close to `gr V`. -/
  strict : type_of% @FiniteMassSubmoduleSystem.stepStrictBound.{u}
  /-- `subGt`: the ultraproduct of systems of bounded mass exists. -/
  prod : type_of% @FiniteMassSubmoduleSystem.subGt.{u}
  /-- `LaxHom.eNNRealLeMetric`: lax maps keep the mass. -/
  mass : type_of% @FiniteMassSubmoduleSystem.LaxHom.eNNRealLeMetric.{u}
  /-- `SubmoduleSystem.Hom.appEqTop`. -/
  top : type_of% @SubmoduleSystem.Hom.appEqTop.{u}
  /-- `SubmoduleSystem.Hom.appEqBot`. -/
  bot : type_of% @SubmoduleSystem.Hom.appEqBot.{u}
  /-- `SubAntiAntitoneCastSuccLeSuccData.subEqApp`: a group fixing the chain acts on the graded. -/
  grAct : type_of% @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.subEqApp.{u}
  /-- `UltrafilterSubmoduleSystemProduct.appEqIdealInclusion`: actions pass to the ultraproduct. -/
  prodAct : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.appEqIdealInclusion.{u}
  /-- `UltrafilterSubmoduleSystemProduct.idealInclusionSubmoduleSystem`: equivariance passes to the ultraproduct. -/
  prodEquiv : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionSubmoduleSystem.{u}
  /-- `UltrafilterSubmoduleSystemProduct.srcEqLim`: the action commutes with ultralimits. -/
  limAct : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.srcEqLim.{u}
  /-- `SubAntiAntitoneCastSuccLeSuccData.injectiveSubAppEq`: split filtrations of the graded are fixed. -/
  grFix : type_of% @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.injectiveSubAppEq.{u}
  /-- `ClosedAppSubAppData.coneStep`. -/
  step : type_of% @FiniteMassSubmoduleSystem.ClosedAppSubAppData.coneStep.{u}
  /-- `UltrafilterSubmoduleSystemProduct.lamGtTopGt` (ours below: `lamGtTopGt_of`). -/
  split : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.lamGtTopGt.{u}
  /-- `UltrafilterSubmoduleSystemProduct.topGtClsGt` (ours below: `topGtClsGt_of`). -/
  splitPow : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.topGtClsGt.{u}
  /-- `topGt_4` (ours below: `topGt_4_of`). -/
  tightOpp : type_of% @FiniteMassSubmoduleSystem.topGt_4.{u}

/-- **Ours** [`FiniteMassSubmoduleSystem.ultrafilterLeAtTop_2`]. Discretize `V` at scale `1/(i+1)` (chain `C i`, weights
`v i`), take the ultraproduct `N` of the associated gradeds along a free ultrafilter, and let `V'` be the ultralimit of
the reversed split filtrations `split(-v i)`. -/
theorem ultrafilterLeAtTop_2_of (F : UltraFacts.{u}) : type_of% @FiniteMassSubmoduleSystem.ultrafilterLeAtTop_2.{u} := by
  intro R _ M V G _ a hV
  choose C v hC lt using fun i : ℕ => F.strict V (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  have le : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have isOpenMemTarget : Tendsto (fun i => dist ((C i).stepCondition_4 V) ((C i).univTopIdentity (v i))) (hyperfilter ℕ) (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (lt i).le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left le
  obtain ⟨N, ⟨U⟩⟩ := F.prod (hyperfilter ℕ) (fun i => (C i).grImpl) M.mass fun i => (F.mass (C i).valueNonnegPolynomialLe).le
  have fix : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [F.top (a.hom g), F.bot (a.hom g), congrArg (·.step t) (hV g)]
  choose b zMod_5 lift using fun i => F.grAct (C i) a (fix i)
  obtain ⟨β, hβ⟩ := F.prodAct U b
  refine ⟨C, hyperfilter ℕ, N, U, _, β, hC, le, F.split U isOpenMemTarget hC, F.prodEquiv U _ zMod_5 hβ, fun g => ?_,
    fun ι _ => F.splitPow U isOpenMemTarget⟩
  rw [F.limAct U (fun i => F.step (b i) g) (hβ g Unit) (F.tightOpp isOpenMemTarget)]
  exact congrArg U.mvPolynomialIffHyperfilter (funext fun i => F.grFix (C i) (fix i) (lift i) g _)

/-! # (3) the limit layer -/

/-- The facts below the limit layer (lattice ultralimits, the associated graded, CAT(0) box sums). -/
structure LimitFacts : Prop where
  /-- `L2Filtration.distEqMax`: distance to the truncation. -/
  distMax : type_of% @L2Filtration.distEqMax.{u}
  /-- `L2Filtration.IsOpposite.castGtNeSec`: an opposite has the reflected rank measure. -/
  oppMeas : type_of% @L2Filtration.IsOpposite.castGtNeSec.{u}
  /-- `L2Filtration.FilterDistCondition.rootFilter`: tightness is closed under uniform approximation. -/
  root : type_of% @L2Filtration.FilterDistCondition.rootFilter.{u}
  /-- `CompleteRankLattice.UltrafilterSubmoduleSystemProduct.tendstoGtDist`: distances pass to ultralimits. -/
  ldist : type_of% @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.tendstoGtDist.{u}
  /-- `…tendstoGtLim`: pairings pass to ultralimits. -/
  lpair : type_of% @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.tendstoGtLim.{u}
  /-- `…limIdentity`: ultralimits commute with box sums. -/
  lbox : type_of% @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.limIdentity.{u}
  /-- `…limsupCongrMonoEq`: ultralimits depend only on eventual values. -/
  lcongr : type_of% @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.limsupCongrMonoEq.{u}
  /-- `…constIdentity_4`: the ultralimit of a constant. -/
  lconst : type_of% @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.constIdentity_4.{u}
  /-- `…clsIdentity_3`: the ultralimit of lattice elements is the class. -/
  lcls : type_of% @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.clsIdentity_3.{u}
  /-- `L2Filtration.constIdentity_2` (`0 = const 0`, by `rfl`). -/
  zeroConst : type_of% @L2Filtration.constIdentity_2.{u}
  /-- `UltrafilterSubmoduleSystemProduct.ofForallGt`: images under lax maps are tight. -/
  forall' : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.ofForallGt.{u}
  /-- `UltrafilterSubmoduleSystemProduct.appGt`: the ultraproduct map is the ultralimit of the images. -/
  appLim : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.appGt.{u}
  /-- `SubAntiAntitoneCastSuccLeSuccData.matrixFiniteRangeGt`: `split(v)` and `split(-v)` are opposite. -/
  grOpp : type_of% @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.matrixFiniteRangeGt.{u}
  /-- `…stepIdentityLeTotalGt`: `split(v)`, `split(-v)` split every graded image. -/
  grCancel : type_of% @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.stepIdentityLeTotalGt.{u}
  /-- `…stepIdentityLeTotalGt_2`: the same for powers. -/
  grCancelPow : type_of% @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.stepIdentityLeTotalGt_2.{u}
  /-- `…matrixIdentity_371`: the graded map keeps the pairing with `V`. -/
  grPair : type_of% @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.matrixIdentity_371.{u}
  /-- `…distGe`: the graded map is no shorter than the asymptotic distance. -/
  grDist : type_of% @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.distGe.{u}
  /-- `UltrafilterSubmoduleSystemProduct.subIdentityPowGt`: powers commute with ultralimits. -/
  powLim : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.subIdentityPowGt.{u}
  /-- `posCardGt`: powers of tight sequences are tight. -/
  powTight : type_of% @FiniteMassSubmoduleSystem.posCardGt.{u}
  /-- `L2Filtration.IsOpposite.smul`. -/
  oppSmul : type_of% @L2Filtration.IsOpposite.smul.{u}
  /-- `L2Filtration.IsOpposite.distBound`: adding one half of a split pair is an isometry on what it splits. -/
  oppDist : type_of% @L2Filtration.IsOpposite.distBound.{u}
  /-- `L2Filtration.IsOpposite.smulStepCondition`. -/
  oppSmulStep : type_of% @L2Filtration.IsOpposite.smulStepCondition.{u}
  /-- `LaxHom.continuousContinuousEq`: lax maps keep box sums of pairs whose pairing they keep. -/
  boxMap : type_of% @FiniteMassSubmoduleSystem.LaxHom.continuousContinuousEq.{u}
  /-- `LaxHom.continuousContinuousEq_2`: lax maps commute with scaling. -/
  smulMap : type_of% @FiniteMassSubmoduleSystem.LaxHom.continuousContinuousEq_2.{u}
  /-- `RadialMetricAction.matrixIdentity_2`: pairing is homogeneous. -/
  pairSmul : type_of% @RadialMetricAction.matrixIdentity_2.{u}
  /-- `LaxHom.lipschitzWithInProof_2`: lax maps are 1-Lipschitz. -/
  lip : type_of% @FiniteMassSubmoduleSystem.LaxHom.lipschitzWithInProof_2.{u}
  /-- `RadialMetricAction.boxMidIdentityEq`: box sum is commutative. -/
  boxComm : type_of% @RadialMetricAction.boxMidIdentityEq.{u}
  /-- `RadialMetricAction.antitoneGeDist`: `t ↦ dist (x ⊞ tV) (y ⊞ tV)` is antitone. -/
  anti : type_of% @RadialMetricAction.antitoneGeDist.{u}

section Lattice
variable (F : LimitFacts.{u})
include F

/-- **Ours** [`L2Filtration.IsOpposite.distIdentity_15`]: opposites have the same tails. -/
theorem oppTail_of : type_of% @L2Filtration.IsOpposite.distIdentity_15.{u} := by
  intro L _ x x' h A
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [F.distMax, F.distMax, F.oppMeas h, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]

/-- **Ours** [`L2Filtration.FilterDistCondition.topInProof`]: opposites of a tight sequence are tight. -/
theorem tightOpp_of : type_of% @L2Filtration.FilterDistCondition.topInProof.{u} := by
  intro I 𝒰 L _ x x' hx h ε hε
  exact (hx ε hε).imp fun A e => e.mono fun i hi => (oppTail_of F (h i) A).trans_le hi

/-- **Ours** [`L2Filtration.FilterDistCondition.rootFilterEventuallyLeConst`]. -/
theorem tightNear_of : type_of% @L2Filtration.FilterDistCondition.rootFilterEventuallyLeConst.{u} := by
  intro I 𝒰 L _ x x' hx h
  exact F.root fun _ hε => ⟨x, hx, (h.eventually_le_const hε).mono fun _ hi => (dist_comm _ _).trans_le hi⟩

/-- **Ours** [`CompleteRankLattice.UltrafilterSubmoduleSystemProduct.distEqZeroTendstoNhdsUniqueEq`]. -/
theorem limEq_of : type_of% @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.distEqZeroTendstoNhdsUniqueEq.{u} := by
  intro I 𝒰 L _ N _ x x' U hx h
  exact dist_eq_zero.1 (tendsto_nhds_unique (F.ldist U hx (tightNear_of F hx h)) h)

/-- **Ours** [`CompleteRankLattice.UltrafilterSubmoduleSystemProduct.limIdentityConstIdentity`]: ultralimits of
opposites are opposite. -/
theorem limOpp_of : type_of% @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.limIdentityConstIdentity.{u} := by
  intro I 𝒰 L _ N _ x x' U hx h
  delta L2Filtration.IsOpposite
  rw [← (F.lbox U hx (tightOpp_of F hx h)).2, F.lcongr U (y := fun _ => L2Filtration.const 0) (.of_forall h),
    (F.lconst U 0).2]
  exact F.zeroConst.symm

/-- **Ours** [`CompleteRankLattice.UltrafilterSubmoduleSystemProduct.clsInProof_6`]: splitting passes to ultralimits. -/
theorem limCancel_of : type_of% @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.clsInProof_6.{u} := by
  intro I 𝒰 L _ N _ x x' U hx hx' S h
  delta L2Filtration.PairingsCancelAt
  rw [← (F.lcls U S).2]
  exact tendsto_nhds_unique ((F.lpair U (F.lcls U S).1 hx).add (F.lpair U (F.lcls U S).1 hx'))
    (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end Lattice

section Limit
variable (F : LimitFacts.{u})
include F

/-- **Ours** [`FiniteMassSubmoduleSystem.tendstoGeDist_3`]. -/
theorem tendstoGeDist_3_of : type_of% @FiniteMassSubmoduleSystem.tendstoGeDist_3.{u} := by
  intro R _ M V x y
  simp only [F.boxComm _ x, F.boxComm _ y]
  exact tendsto_atTop_ciInf (F.anti V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

/-- **Ours** [`FiniteMassSubmoduleSystem.LaxHom.distBound_241`]: a lax map carrying `V` to one half of a split pair
is no longer than `x, y ↦ dist (x ⊞ tV) (y ⊞ tV)`. -/
theorem distBound_241_of : type_of% @FiniteMassSubmoduleSystem.LaxHom.distBound_241.{u} := by
  intro R _ M N d V V' topInProof comapBound lowIdentity x y t
  have box : ∀ z, d.mapFiltration (z ⊞₂ t • V) = d.mapFiltration z ⊞₂ t • d.mapFiltration V := fun z => by
    rw [F.boxMap d, F.smulMap d]
    rw [F.smulMap d, F.pairSmul, F.pairSmul, lowIdentity]
  rw [← F.oppDist (F.oppSmul topInProof t) (F.oppSmulStep topInProof (comapBound x) t)
    (F.oppSmulStep topInProof (comapBound y) t), ← box, ← box]
  simpa using (F.lip d).dist_le_mul _ _

/-- **Ours** [`FiniteMassSubmoduleSystem.powGt_52`]. -/
theorem powGt_52_of : type_of% @FiniteMassSubmoduleSystem.powGt_52.{u} := by
  intro R _ M I 𝒰 C V v hv
  exact tightNear_of F (F.forall' (fun i => (C i).valueNonnegPolynomialLe) V) hv

/-- **Ours** [`FiniteMassSubmoduleSystem.topGt_4`]. -/
theorem topGt_4_of : type_of% @FiniteMassSubmoduleSystem.topGt_4.{u} := by
  intro R _ M I 𝒰 C V v hv
  exact tightOpp_of F (powGt_52_of F hv) fun i => F.grOpp (C i) (v i)

/-- **Ours** [`UltrafilterSubmoduleSystemProduct.appGtGt_2`]: the ultraproduct map sends `V` to the ultralimit of the
split filtrations. -/
theorem appGtGt_2_of : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.appGtGt_2.{u} := by
  intro R _ M N I 𝒰 C U V v hv
  exact (F.appLim U _ V).trans (limEq_of F (U.subInProof_35 Unit) (F.forall' _ V) hv)

/-- **Ours** [`UltrafilterSubmoduleSystemProduct.topGtClsGt`]. -/
theorem topGtClsGt_of : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.topGtClsGt.{u} := by
  intro R _ ι _ M N I 𝒰 C U V v hv S
  rw [appGtGt_2_of F U hv, F.powLim U (powGt_52_of F hv), F.powLim U (topGt_4_of F hv)]
  exact limCancel_of F (U.subInProof_35 ι) (F.powTight (powGt_52_of F hv)) (F.powTight (topGt_4_of F hv))
    fun i => F.grCancelPow (C i) (v i) S

/-- **Ours** [`UltrafilterSubmoduleSystemProduct.lamGtTopGt`]: the ultralimit `V'` of the reversed split filtrations is
an opposite of the image of `V`, splitting every image, the map keeps the pairing with `V`, and it is the asymptotic
map in the direction `V`. -/
theorem lamGtTopGt_of : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.lamGtTopGt.{u} := by
  intro R _ M N I 𝒰 C U V v hv hC
  have lamGt := F.forall' (𝒰 := 𝒰) fun i => (C i).valueNonnegPolynomialLe
  have topInProof : L2Filtration.IsOpposite ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V)
      (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j) := by
    rw [appGtGt_2_of F U hv]
    exact limOpp_of F (U.subInProof_35 Unit) (powGt_52_of F hv) fun i => F.grOpp (C i) (v i)
  have comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps
      ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V)
      (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j)
      ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration x) := fun x a => by
    rw [appGtGt_2_of F U hv]
    exact limCancel_of F (U.subInProof_35 Unit) (powGt_52_of F hv) (topGt_4_of F hv)
      fun i => F.grCancel (C i) (v i) (x.step a)
  have lowIdentity : ∀ x, conePairing ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration x)
      ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V) = conePairing x V := fun x => by
    rw [F.appLim U, F.appLim U]
    exact tendsto_nhds_unique (F.lpair (U.subInProof_35 Unit) (lamGt x) (lamGt V))
      (tendsto_const_nhds.congr fun i => (F.grPair (C i) (hC i) x).symm)
  refine ⟨topInProof, comapBound, lowIdentity, fun x y => ?_⟩
  convert tendstoGeDist_3_of F V x y using 2
  refine le_antisymm (le_ciInf (distBound_241_of F topInProof comapBound lowIdentity x y)) ?_
  rw [F.appLim U, F.appLim U]
  exact ge_of_tendsto' (F.ldist (U.subInProof_35 Unit) (lamGt x) (lamGt y)) fun i => F.grDist (C i) (hC i) x y

/-- **Ours** [`UltrafilterSubmoduleSystemProduct.matrixIdentity_124`]: eventually opposite images stay opposite. -/
theorem matrixIdentity_124_of : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.matrixIdentity_124.{u} := by
  intro R _ M N I 𝒰 P U d n n' h
  delta L2Filtration.IsOpposite
  rw [F.appLim U, F.appLim U, ← (F.lbox (U.subInProof_35 Unit) (F.forall' d n) (F.forall' d n')).2,
    F.lcongr (U.subInProof_35 Unit) (y := fun _ => L2Filtration.const 0) h, (F.lconst (U.subInProof_35 Unit) 0).2]
  exact F.zeroConst.symm
end Limit


/-! # (4) the ultraproduct: existence `subGt` / `existsLimUniv` and its repackaging `existsSubGtCls` -/

/-- The facts below the ultraproduct existence `FiniteMassSubmoduleSystem.existsLimUniv`. -/
structure ProdFacts : Prop where
  /-- `UltrafilterLeNhdsLimTheory.surjectiveEqRel`: the ultraproduct of measured systems (relative ranks converge). -/
  build : type_of% @UltrafilterLeNhdsLimTheory.surjectiveEqRel.{u}
  /-- `SubmoduleSystem.subEqBot_11`. -/
  botRel : type_of% @SubmoduleSystem.subEqBot_11.{u}
  /-- `SubmoduleSystem.Hom.appEqBot`. -/
  appBot : type_of% @SubmoduleSystem.Hom.appEqBot.{u}
  /-- `SubmoduleSystem.Hom.appEqTop`. -/
  appTop : type_of% @SubmoduleSystem.Hom.appEqTop.{u}
  /-- `SubmoduleSystem.subEqTop_8`. -/
  topRel : type_of% @SubmoduleSystem.subEqTop_8.{u}
  /-- `subEqZeroAbsNonposIffGt`: an ultrafilter limit of a convergent sequence. -/
  ulim : type_of% @subEqZeroAbsNonposIffGt.{0}
  /-- `FiniteMassSubmoduleSystem.relDistinct`: relative ranks are finite. -/
  relFin : type_of% @FiniteMassSubmoduleSystem.relDistinct.{u}
  /-- `SubmoduleSystem.Sub.ext`. -/
  ext : type_of% @SubmoduleSystem.Sub.ext.{u}
  /-- `SubmoduleSystem.iffSubmoduleMemIInf_2`. -/
  memInf : type_of% @SubmoduleSystem.iffSubmoduleMemIInf_2.{u}

/-- **Ours** [`FiniteMassSubmoduleSystem.existsLimUniv`]: the ultraproduct of eventually bounded-mass systems is a
finite-mass system whose ranks are the ultralimits of ranks. -/
theorem existsLimUniv_of (F : ProdFacts.{u}) : type_of% @FiniteMassSubmoduleSystem.existsLimUniv.{u} := by
  intro R _ I 𝒰 M C h
  obtain ⟨N, φ, hs, lim⟩ := F.build 𝒰 (fun i => (M i).toMeasuredSubmoduleSystem)
    ⟨fun _ => Set.univ, fun _ => univ_mem, fun i _ => (M i).complete⟩
  have hSubInProof_7 : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι),
      Tendsto (fun i => (M i).rel (S i) ⊥) 𝒰 (𝓝 (N.rel (φ.app ι (SubmoduleSystem.productSubmodulesSub S)) ⊥)) :=
    fun ι _ S => by simpa only [F.botRel, F.appBot φ, Pi.bot_apply] using lim ι S ⊥
  have fin : N.rel (⊤ : N.toSubmoduleSystem.Sub Unit) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [← F.appTop φ, ← F.topRel]
    exact le_of_tendsto (hSubInProof_7 Unit ⊤) (h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).ge.trans (ENNReal.ofReal_le_ofReal hi))
  refine ⟨⟨N, fin⟩, ⟨φ, hs, fun ι _ S A hA => ?_, C, h⟩⟩
  obtain rfl : A = SubmoduleSystem.productSubmodulesSub S := F.ext fun x => (hA x).trans F.memInf.symm
  exact (F.ulim ((ENNReal.tendsto_toReal (F.relFin (M := ⟨N, fin⟩) _ _)).comp (hSubInProof_7 ι S))).symm

/-- **Ours** [`FiniteMassSubmoduleSystem.subGt`]. -/
theorem subGt_of (F : ProdFacts.{u}) : type_of% @FiniteMassSubmoduleSystem.subGt.{u} := by
  intro R _ I 𝒰 M C h
  exact existsLimUniv_of F 𝒰 M C (.of_forall h)

/-- The ultraproduct structure lemmas repackaged by `existsSubGtCls`. -/
structure ClsFacts : Prop where
  /-- `FiniteMassSubmoduleSystem.subGt` (ours above: `subGt_of`). -/
  prod : type_of% @FiniteMassSubmoduleSystem.subGt.{0}
  surj : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.surjectiveComap.{0}
  inf : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity_2.{0}
  sup : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity.{0}
  map : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity_4.{0}
  comap : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity_6.{0}
  top : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionEqTop.{0}
  rank : type_of% @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity_3.{0}
  step : type_of% @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.stepEqIio.{0}

/-- **Ours** [`ResidueGeometry.existsSubGtCls`]: the ultraproduct of mass-1 systems, as a `LieFinrankCondition`. -/
theorem existsSubGtCls_of (F : ClsFacts) : type_of% @ResidueGeometry.existsSubGtCls := by
  intro K _ I 𝒰 N h
  obtain ⟨Ω, ⟨V⟩⟩ := F.prod 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨{
    cls _ _ := V.idealInclusion
    surj _ _ := F.surj V
    idealInclusionIdentity_2 _ _ := F.inf V
    idealInclusionIdentity _ _ := F.sup V
    idealInclusionIdentity_4 := F.map V
    idealInclusionIdentity_6 := F.comap V
    idealInclusionEqTop _ _ := F.top V
    idealInclusionIdentity_3 _ _ := F.rank V
    lim := V.mvPolynomialIffHyperfilter
    stepEqIio _ hx := F.step (V.subInProof_35 Unit) hx }⟩⟩

/-! # (5) the Gram bound: erasing a split point `eraseBound_2`, `powBoundInProof_325`, `matrixLePow_8` -/

/-- The facts below `ResidueGeometry.eraseBound_2`. -/
structure EraseFacts : Prop where
  /-- `ResidueGeometry.iffStepAddComm`. -/
  iff : type_of% @ResidueGeometry.iffStepAddComm
  /-- `RadialMetricAction.evalIff_2`: `0` is split. -/
  zeroSplit : type_of% @RadialMetricAction.evalIff_2.{0}
  /-- `IdealIndRenameBindData.box`: split vectors are closed under box sums. -/
  boxSplit : type_of% @RadialMetricAction.IdealIndRenameBindData.box.{0}
  /-- `IdealIndRenameBindData.smul`. -/
  smulSplit : type_of% @RadialMetricAction.IdealIndRenameBindData.smul.{0}
  /-- `matrixIdentitySmul`: `n` is split by `(n, n')`. -/
  selfSplit : type_of% @RadialMetricAction.matrixIdentitySmul.{0}
  /-- `IdealIndRenameBindData.equivEqZero`: `x ⊞ n ⊞ n' = x` for split `x`. -/
  cancel : type_of% @RadialMetricAction.IdealIndRenameBindData.equivEqZero.{0}
  /-- `valueEqZero_12`: scaled opposites are opposite. -/
  oppScale : type_of% @RadialMetricAction.valueEqZero_12.{0}
  /-- `IdealIndRenameBindData.stepCondition`: splitting by a scaled pair. -/
  splitScale : type_of% @RadialMetricAction.IdealIndRenameBindData.stepCondition.{0}
  /-- `ResidueGeometry.powEqMatrix_6`: the star after adding multiples of a split pair. -/
  starShift : type_of% @ResidueGeometry.powEqMatrix_6
  /-- `ResidueGeometry.rangeConditionOnePointEq`: the star depends only on the values on `N`. -/
  starCongr : type_of% @ResidueGeometry.rangeConditionOnePointEq
  /-- `ResidueGeometry.sumBound_5`: triangle inequality for the Frobenius-limit star. -/
  starTri : type_of% @ResidueGeometry.sumBound_5
  /-- `RadialMetricAction.valueNonneg`. -/
  nonneg : type_of% @RadialMetricAction.valueNonneg.{0}
  /-- `RadialMetricAction.valueEqZero_8`: `|0| = 0`. -/
  radZero : type_of% @RadialMetricAction.valueEqZero_8.{0}
  /-- `RadialMetricAction.xIdentity`: `0 ⊞ x = x`. -/
  zeroBox : type_of% @RadialMetricAction.xIdentity.{0}
  /-- `RadialMetricAction.valueEqZero_3`: `0 • x = 0`. -/
  zeroSmul : type_of% @RadialMetricAction.valueEqZero_3.{0}
  /-- `RadialMetricAction.boxEqTop`: `x ⊞ 0 = x`. -/
  boxZero : type_of% @RadialMetricAction.boxEqTop.{0}

section Erase
open Classical
variable {K : Type} {N : Finset (OnePoint K)} {a : OnePoint K}

/-- **Ours** (Finset arithmetic, the private `sumEqOne_6`). -/
theorem sumOne_of (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]

/-- **Ours** (Finset arithmetic, the private `onePointEqSum`). -/
theorem sumErase_of (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase _ _ ha, ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl (g := fun _ => c) fun v hvImpl => ite_eq_right (Finset.ne_of_mem_erase hvImpl), Finset.sum_const,
    Finset.card_erase_of_mem ha, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩), Nat.cast_one]

/-- **Ours** [`ResidueGeometry.eraseBound_2`]. Erasing a split point: if `z a = n` is split by `(n, n')` together with
all `z v`, then `|ξ(z)| ≤ Σ_{v ≠ a} |z v ⊞ c n|` where `(|N| - 1) c = 1`. (Move `z a` to `0` and each other value to
`z v ⊞ c n`: the star changes by `(Σ a_v - Σ b_v) = 0` multiples of the split pair, so its radius is unchanged; then the
triangle inequality.) -/
theorem eraseBound_2_of (F : EraseFacts) : type_of% @ResidueGeometry.eraseBound_2 := by
  intro K _ _ M p _ _ _ N z n n' a h hk ha hza c hc s
  set u : OnePoint K → ResidueGeometry.OneCoordFiltration M := fun v => if v = a then 0 else z v ⊞₂ c • n with hu
  have hku : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (u v) := fun v hvImpl => (F.iff h).2 <| by
    show RadialMetricAction.IdealIndRenameBindData n n' (if v = a then 0 else z v ⊞₂ c • n)
    split_ifs
    exacts [F.zeroSplit _ _, F.boxSplit h ((F.iff h).1 (hk v hvImpl)) (F.smulSplit (F.selfSplit h) _)]
  have e : ∀ v ∈ N, z v = u v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else c) • n' := by
    intro v hvImpl
    show z v = (if v = a then 0 else z v ⊞₂ c • n) ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else c) • n'
    by_cases hva : v = a
    · rw [ite_eq_left hva, ite_eq_left hva, ite_eq_left hva, one_smul, F.zeroSmul, F.boxZero, F.zeroBox, hva, hza]
    · rw [ite_eq_right hva, ite_eq_right hva, ite_eq_right hva, F.zeroSmul, F.boxZero]
      exact (F.cancel (F.oppScale h c) (x := z v) (F.splitScale ((F.iff h).1 (hk v hvImpl)) c)).symm
  have h₁ := F.starShift (p := p) h hku (fun v => if v = a then 1 else 0) (fun v => if v = a then 0 else c) s
  rw [← F.starCongr p N z _ s e, sumOne_of ha, sumErase_of ha, hc] at h₁
  have h₂ : radius (ResidueGeometry.frobeniusLimit p N z s) = radius (ResidueGeometry.frobeniusLimit p N u s) :=
    (sq_eq_sq₀ (F.nonneg _) (F.nonneg _)).1 (by
      rw [NNReal.coe_one, sub_self, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, zero_mul, add_zero] at h₁
      exact h₁)
  refine h₂.trans_le ((F.starTri p N u s).trans_eq ?_)
  rw [← Finset.add_sum_erase _ _ ha, show u a = 0 from ite_eq_left rfl, F.radZero, zero_add]
  exact Finset.sum_congr rfl fun v hvImpl => congrArg radius (ite_eq_right (Finset.ne_of_mem_erase hvImpl))
end Erase

/-- The facts below the Gram bound `ResidueGeometry.powBoundInProof_325`. -/
structure GramFacts : Prop where
  /-- `FiniteMassSubmoduleSystem.existsExistsSubTriv` (ours: `existsExistsSubTriv_of`). -/
  triv : type_of% @FiniteMassSubmoduleSystem.existsExistsSubTriv.{0}
  /-- `ResidueGeometry.eraseBound_2` (ours: `eraseBound_2_of`). -/
  erase : type_of% @ResidueGeometry.eraseBound_2
  /-- `RadialMetricAction.powEqMatrix`: `|x ⊞ y|²` expanded. -/
  sqBox : type_of% @RadialMetricAction.powEqMatrix.{0}
  /-- `RadialMetricAction.valuationIdentity_3`: `|a x| = a |x|`. -/
  radSmul : type_of% @RadialMetricAction.valuationIdentity_3.{0}
  /-- `RadialMetricAction.matrixIdentity_2`: pairing is homogeneous. -/
  pairSmul : type_of% @RadialMetricAction.matrixIdentity_2.{0}
  /-- `ResidueGeometry.matrixIdentityLipschitzWithEq`: lax maps keep radii. -/
  radMap : type_of% @ResidueGeometry.matrixIdentityLipschitzWithEq
  /-- `RadialMetricAction.valueNonneg`. -/
  nonneg : type_of% @RadialMetricAction.valueNonneg.{0}
  /-- `ResidueGeometry.smulContLe`: the star does not shrink under lax maps. -/
  lax : type_of% @ResidueGeometry.smulContLe

/-- **Ours** [`ResidueGeometry.powBoundInProof_325`]. Gram bound: `q+1` filtrations of equal radius² `m` with common
pairwise pairing `t` have star radius² `≤ (q²+1) m + 2 q t`. (Give `z a` an opposite by `existsExistsSubTriv`, erase it,
and use `|z v ⊞ z a/q|² = m + m/q² + 2t/q`.) -/
theorem powBoundInProof_325_of (F : GramFacts) : type_of% @ResidueGeometry.powBoundInProof_325 := by
  classical
  intro K _ _ M p _ _ _ N z q hq h0 m t hm ht s
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  obtain ⟨M', d, V', hd⟩ := F.triv M (z a)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have h₁ := F.erase (p := p) (z := fun v => d.mapFiltration (z v)) hd.topInProof (fun v _ => hd.comapBound _) ha rfl
    (c := (q : ℝ≥0)⁻¹) (by rw [hq]; push_cast; field_simp; ring) s
  set r := √(m + m / q ^ 2 + 2 * t / q) with hr
  have powNeZero : ∀ v ∈ N.erase a, radius (d.mapFiltration (z v) ⊞₂ (q : ℝ≥0)⁻¹ • d.mapFiltration (z a)) ^ 2 =
      m + m / q ^ 2 + 2 * t / q := by
    intro v hvImpl
    have hNMembership := Finset.mem_of_mem_erase hvImpl
    rw [F.sqBox, F.radSmul, F.pairSmul, hd.lowIdentity, F.radMap, F.radMap, mul_pow, hm v hNMembership, hm a ha,
      ht v hNMembership a ha (Finset.ne_of_mem_erase hvImpl)]
    push_cast
    ring
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < (N.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
  have hr2Impl : r ^ 2 = m + m / q ^ 2 + 2 * t / q := Real.sq_sqrt (powNeZero b hb ▸ sq_nonneg _)
  rw [Finset.sum_congr rfl (g := fun _ => r) fun v hvImpl => by rw [hr, ← powNeZero v hvImpl, Real.sqrt_sq (F.nonneg _)],
    Finset.sum_const, Finset.card_erase_of_mem ha, hq, Nat.add_sub_cancel, nsmul_eq_mul] at h₁
  calc radius (ResidueGeometry.frobeniusLimit p N z s) ^ 2 ≤ (q * r) ^ 2 :=
        pow_le_pow_left₀ (F.nonneg _) ((F.lax p N z s d s).trans h₁) 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by rw [mul_pow, hr2Impl]; field_simp

/-- **Ours** [`ResidueGeometry.matrixLePow_8`]: the Gram bound for the `p+1` points of `P¹(F_p)`. -/
theorem matrixLePow_8_of (h325 : type_of% @ResidueGeometry.powBoundInProof_325)
    (hU : type_of% @ResidueGeometry.univInProof_11) (hInv : type_of% @ResidueGeometry.invFunEqU) :
    type_of% @ResidueGeometry.matrixLePow_8 := by
  intro K _ p _ _ _ _ _ M _ hM z n t hn ht
  refine h325 hU (Fact.out : p.Prime).pos (fun _ _ => hn _) (fun v hvImpl v' hv' h => ht _ _ ?_) _
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hvImpl
  obtain ⟨s', -, rfl⟩ := Finset.mem_map.1 hv'
  rw [hInv, hInv]
  exact fun e => h (congrArg _ e)

/-! # Release plugs and drop-ins -/

theorem oppFacts_release : OppFacts.{u} where
  ultra := @FiniteMassSubmoduleSystem.ultrafilterLeAtTop_2.{u}
  oppLim := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.matrixIdentity_124.{u}
  oppGr := @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.stepCondition_8.{u}
  supCl := @L2Filtration.IsOpposite.supClosedInclusion.{u}

theorem ultraFacts_release : UltraFacts.{u} where
  strict := @FiniteMassSubmoduleSystem.stepStrictBound.{u}
  prod := @FiniteMassSubmoduleSystem.subGt.{u}
  mass := @FiniteMassSubmoduleSystem.LaxHom.eNNRealLeMetric.{u}
  top := @SubmoduleSystem.Hom.appEqTop.{u}
  bot := @SubmoduleSystem.Hom.appEqBot.{u}
  grAct := @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.subEqApp.{u}
  prodAct := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.appEqIdealInclusion.{u}
  prodEquiv := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionSubmoduleSystem.{u}
  limAct := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.srcEqLim.{u}
  grFix := @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.injectiveSubAppEq.{u}
  step := @FiniteMassSubmoduleSystem.ClosedAppSubAppData.coneStep.{u}
  split := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.lamGtTopGt.{u}
  splitPow := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.topGtClsGt.{u}
  tightOpp := @FiniteMassSubmoduleSystem.topGt_4.{u}

theorem limitFacts_release : LimitFacts.{u} where
  distMax := @L2Filtration.distEqMax.{u}
  oppMeas := @L2Filtration.IsOpposite.castGtNeSec.{u}
  root := @L2Filtration.FilterDistCondition.rootFilter.{u}
  ldist := @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.tendstoGtDist.{u}
  lpair := @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.tendstoGtLim.{u}
  lbox := @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.limIdentity.{u}
  lcongr := @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.limsupCongrMonoEq.{u}
  lconst := @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.constIdentity_4.{u}
  lcls := @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.clsIdentity_3.{u}
  zeroConst := @L2Filtration.constIdentity_2.{u}
  forall' := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.ofForallGt.{u}
  appLim := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.appGt.{u}
  grOpp := @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.matrixFiniteRangeGt.{u}
  grCancel := @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.stepIdentityLeTotalGt.{u}
  grCancelPow := @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.stepIdentityLeTotalGt_2.{u}
  grPair := @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.matrixIdentity_371.{u}
  grDist := @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.distGe.{u}
  powLim := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.subIdentityPowGt.{u}
  powTight := @FiniteMassSubmoduleSystem.posCardGt.{u}
  oppSmul := @L2Filtration.IsOpposite.smul.{u}
  oppDist := @L2Filtration.IsOpposite.distBound.{u}
  oppSmulStep := @L2Filtration.IsOpposite.smulStepCondition.{u}
  boxMap := @FiniteMassSubmoduleSystem.LaxHom.continuousContinuousEq.{u}
  smulMap := @FiniteMassSubmoduleSystem.LaxHom.continuousContinuousEq_2.{u}
  pairSmul := @RadialMetricAction.matrixIdentity_2.{u}
  lip := @FiniteMassSubmoduleSystem.LaxHom.lipschitzWithInProof_2.{u}
  boxComm := @RadialMetricAction.boxMidIdentityEq.{u}
  anti := @RadialMetricAction.antitoneGeDist.{u}

theorem prodFacts_release : ProdFacts.{u} where
  build := @UltrafilterLeNhdsLimTheory.surjectiveEqRel.{u}
  botRel := @SubmoduleSystem.subEqBot_11.{u}
  appBot := @SubmoduleSystem.Hom.appEqBot.{u}
  appTop := @SubmoduleSystem.Hom.appEqTop.{u}
  topRel := @SubmoduleSystem.subEqTop_8.{u}
  ulim := @subEqZeroAbsNonposIffGt.{0}
  relFin := @FiniteMassSubmoduleSystem.relDistinct.{u}
  ext := @SubmoduleSystem.Sub.ext.{u}
  memInf := @SubmoduleSystem.iffSubmoduleMemIInf_2.{u}

theorem clsFacts_release : ClsFacts where
  prod := @FiniteMassSubmoduleSystem.subGt.{0}
  surj := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.surjectiveComap.{0}
  inf := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity_2.{0}
  sup := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity.{0}
  map := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity_4.{0}
  comap := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity_6.{0}
  top := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionEqTop.{0}
  rank := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity_3.{0}
  step := @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.stepEqIio.{0}

theorem eraseFacts_release : EraseFacts where
  iff := @ResidueGeometry.iffStepAddComm
  zeroSplit := @RadialMetricAction.evalIff_2.{0}
  boxSplit := @RadialMetricAction.IdealIndRenameBindData.box.{0}
  smulSplit := @RadialMetricAction.IdealIndRenameBindData.smul.{0}
  selfSplit := @RadialMetricAction.matrixIdentitySmul.{0}
  cancel := @RadialMetricAction.IdealIndRenameBindData.equivEqZero.{0}
  oppScale := @RadialMetricAction.valueEqZero_12.{0}
  splitScale := @RadialMetricAction.IdealIndRenameBindData.stepCondition.{0}
  starShift := @ResidueGeometry.powEqMatrix_6
  starCongr := @ResidueGeometry.rangeConditionOnePointEq
  starTri := @ResidueGeometry.sumBound_5
  nonneg := @RadialMetricAction.valueNonneg.{0}
  radZero := @RadialMetricAction.valueEqZero_8.{0}
  zeroBox := @RadialMetricAction.xIdentity.{0}
  zeroSmul := @RadialMetricAction.valueEqZero_3.{0}
  boxZero := @RadialMetricAction.boxEqTop.{0}

theorem gramFacts_release : GramFacts where
  triv := @FiniteMassSubmoduleSystem.existsExistsSubTriv.{0}
  erase := @ResidueGeometry.eraseBound_2
  sqBox := @RadialMetricAction.powEqMatrix.{0}
  radSmul := @RadialMetricAction.valuationIdentity_3.{0}
  pairSmul := @RadialMetricAction.matrixIdentity_2.{0}
  radMap := @ResidueGeometry.matrixIdentityLipschitzWithEq
  nonneg := @RadialMetricAction.valueNonneg.{0}
  lax := @ResidueGeometry.smulContLe

/-- Layers (2), (3), (4) plugged in. (Fields listed one by one: `{ ultraFacts_release with … }` would keep the
replaced release lemmas in the closure through `ultraFacts_release`.) -/
theorem ultraFacts_ours : UltraFacts.{u} where
  strict := @FiniteMassSubmoduleSystem.stepStrictBound.{u}
  prod := subGt_of prodFacts_release
  mass := @FiniteMassSubmoduleSystem.LaxHom.eNNRealLeMetric.{u}
  top := @SubmoduleSystem.Hom.appEqTop.{u}
  bot := @SubmoduleSystem.Hom.appEqBot.{u}
  grAct := @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.subEqApp.{u}
  prodAct := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.appEqIdealInclusion.{u}
  prodEquiv := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionSubmoduleSystem.{u}
  limAct := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.srcEqLim.{u}
  grFix := @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.injectiveSubAppEq.{u}
  step := @FiniteMassSubmoduleSystem.ClosedAppSubAppData.coneStep.{u}
  split := lamGtTopGt_of limitFacts_release
  splitPow := topGtClsGt_of limitFacts_release
  tightOpp := topGt_4_of limitFacts_release

/-- Layer (1) with (2)–(4) plugged in. -/
theorem oppFacts_ours : OppFacts.{u} where
  ultra := ultrafilterLeAtTop_2_of ultraFacts_ours
  oppLim := matrixIdentity_124_of limitFacts_release
  oppGr := @FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.stepCondition_8.{u}
  supCl := @L2Filtration.IsOpposite.supClosedInclusion.{u}

/-- Drop-in for `existsSub`, one layer ours. -/
theorem existsSub_imp : type_of% @FiniteMassSubmoduleSystem.existsSub.{u} := existsSub_of oppFacts_release
/-- Drop-in for `ultrafilterLeAtTop_2`, layers (2) and (3) ours. -/
theorem ultrafilterLeAtTop_2_imp_all : type_of% @FiniteMassSubmoduleSystem.ultrafilterLeAtTop_2.{u} :=
  ultrafilterLeAtTop_2_of ultraFacts_ours
/-- Drop-in for `existsSub`, layers (1)–(3) ours. -/
theorem existsSub_imp_all : type_of% @FiniteMassSubmoduleSystem.existsSub.{u} := existsSub_of oppFacts_ours
theorem existsExistsSubTriv_imp_all : type_of% @FiniteMassSubmoduleSystem.existsExistsSubTriv.{u} :=
  existsExistsSubTriv_of existsSub_imp_all
theorem existsZModFix_imp_all : type_of% @ResidueGeometry.existsZModFix :=
  existsZModFix_of existsSub_imp_all @FiniteMassSubmoduleSystem.LaxHom.eNNRealLeMetric.{0}
theorem subGt_imp : type_of% @FiniteMassSubmoduleSystem.subGt.{u} := subGt_of prodFacts_release
theorem existsSubGtCls_imp : type_of% @ResidueGeometry.existsSubGtCls := existsSubGtCls_of clsFacts_release
/-- Drop-in for `existsSubGtCls` with `subGt` ours. -/
theorem existsSubGtCls_imp_all : type_of% @ResidueGeometry.existsSubGtCls :=
  existsSubGtCls_of
    { prod := subGt_imp
      surj := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.surjectiveComap.{0}
      inf := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity_2.{0}
      sup := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity.{0}
      map := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity_4.{0}
      comap := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity_6.{0}
      top := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionEqTop.{0}
      rank := @FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusionIdentity_3.{0}
      step := @CompleteRankLattice.UltrafilterSubmoduleSystemProduct.stepEqIio.{0} }
theorem eraseBound_2_imp : type_of% @ResidueGeometry.eraseBound_2 := eraseBound_2_of eraseFacts_release
theorem powBoundInProof_325_imp : type_of% @ResidueGeometry.powBoundInProof_325 := powBoundInProof_325_of gramFacts_release
/-- Drop-in for the Gram bound with the opposite construction and the erasure ours. -/
theorem powBoundInProof_325_imp_all : type_of% @ResidueGeometry.powBoundInProof_325 :=
  powBoundInProof_325_of
    { triv := existsExistsSubTriv_imp_all
      erase := eraseBound_2_imp
      sqBox := @RadialMetricAction.powEqMatrix.{0}
      radSmul := @RadialMetricAction.valuationIdentity_3.{0}
      pairSmul := @RadialMetricAction.matrixIdentity_2.{0}
      radMap := @ResidueGeometry.matrixIdentityLipschitzWithEq
      nonneg := @RadialMetricAction.valueNonneg.{0}
      lax := @ResidueGeometry.smulContLe }
theorem matrixLePow_8_imp_all : type_of% @ResidueGeometry.matrixLePow_8 :=
  matrixLePow_8_of powBoundInProof_325_imp_all @ResidueGeometry.univInProof_11 @ResidueGeometry.invFunEqU

end OwnAbc.S07R19Opp

open Lean Meta Elab Command in
/-- Walk release constants, constants of this file, and (for scratch only) constants of imported `OwnAbc` modules. -/
def OwnAbc.S07R24Defs.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    OwnAbc.Audit.isRepoModule m || (m.getRoot == `OwnAbc && m != `OwnAbc.Audit)
  | none => true

open Lean Meta Elab Command in
/-- Closure, pruned at non-repository modules and at the `cuts` (not entered, not counted). -/
def OwnAbc.S07R24Defs.closureCut (env : Environment) (start : Array Name) (cuts : NameSet) (ctors : Bool) :
    NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n || cuts.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R24Defs.walkable env n do continue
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
def OwnAbc.S07R24Defs.repoThmsOf (env : Environment) (cl : NameSet) : NameSet := Id.run do
  let mut out : NameSet := {}
  for n in cl do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
def OwnAbc.S07R24Defs.thms (env : Environment) (c : Name) (cuts : NameSet := {}) : NameSet :=
  OwnAbc.S07R24Defs.repoThmsOf env (OwnAbc.S07R24Defs.closureCut env #[c] cuts false)

open Lean Meta Elab Command in
def OwnAbc.S07R24Defs.vocab (env : Environment) (c : Name) (cuts : NameSet := {}) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R24Defs.repoThmsOf env (OwnAbc.S07R24Defs.closureCut env ci.type.getUsedConstants cuts true)

open Lean Meta Elab Command in
def OwnAbc.S07R24Defs.nSize (s t : NameSet) : Nat := Id.run do
  let mut k := 0
  for n in s do
    unless t.contains n do k := k + 1
  return k

open Lean Meta Elab Command in
/-- `#r24d_rows c₁ …`: closure / vocabulary / beyond vocabulary. -/
elab "#r24d_rows " ids:ident* : command => do
  let env ← getEnv
  let mut lines : Array String := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R24Defs.thms env c
    let sb := OwnAbc.S07R24Defs.vocab env c
    lines := lines.push s!"{c}: closure {sa.size}; vocabulary {sb.size}; beyond vocabulary {OwnAbc.S07R24Defs.nSize sa sb}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r24d_cut a₁ … | x₁ …`: for each `a`, closure / beyond vocabulary, then the same with the `x`'s not entered
(the upper bound of what replacing the `x`'s by own constants with 0-cost proofs could remove), and the names removed. -/
elab "#r24d_cut " as:ident* " | " xs:ident* : command => do
  let env ← getEnv
  let mut cuts : NameSet := {}
  for x in xs do
    let cx ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo x
    cuts := cuts.insert cx
  let mut lines : Array String := #[]
  for a in as do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    let sa := OwnAbc.S07R24Defs.thms env c
    let va := OwnAbc.S07R24Defs.vocab env c
    let sc := OwnAbc.S07R24Defs.thms env c cuts
    let vc := OwnAbc.S07R24Defs.vocab env c cuts
    let mut gone : Array Name := #[]
    for n in sa do
      unless sc.contains n do gone := gone.push n
    lines := lines.push s!"{c}: {sa.size} / {OwnAbc.S07R24Defs.nSize sa va} beyond → cut {sc.size} / {OwnAbc.S07R24Defs.nSize sc vc} beyond; removed {gone.size}: {(gone.qsort (·.toString < ·.toString)).toList.take 150}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r24d_direct c₁ …`: release theorems cited directly by `c` or by local / own constants it reaches (strict check:
equation lemmas, projections, instances and `eq_*` skipped). -/
elab "#r24d_direct " ids:ident* : command => do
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
      let isRepo := match env.getModuleIdxFor? n with
        | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
        | none => false
      if isRepo then
        if let some (.thmInfo _) := env.find? n then
          let last := match n with | .str _ s => s | _ => ""
          unless env.isProjectionFn n || n.isInternal || (n.toString.splitOn "_eq_").length > 1 ||
              n.toString.endsWith ".eq_def" || last.startsWith "eq_" || Lean.Meta.isInstanceCore env n do
            thms := thms.push n
        continue
      unless OwnAbc.S07R24Defs.walkable env n do continue
      if let some ci := env.find? n then
        for d in ci.type.getUsedConstants do
          unless seen.contains d do stack := stack.push d
        if let some v := ci.value? (allowOpaque := true) then
          for d in v.getUsedConstants do
            unless seen.contains d do stack := stack.push d
    logInfo m!"{c}: release theorems cited directly {thms.size}: {(thms.qsort (·.toString < ·.toString)).toList}"

open Lean Meta Elab Command in
/-- `#r24d_minus a | b₁ …`: theorems in closure(a) outside ∪ closure(b), listed. -/
elab "#r24d_minus " a:ident " | " bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R24Defs.thms env ca
  let mut U : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07R24Defs.thms env cb do U := U.insert n
  let mut out : Array Name := #[]
  for n in sa do
    unless U.contains n do out := out.push n
  logInfo m!"{ca}: {sa.size}; outside ∪: {out.size}: {(out.qsort (·.toString < ·.toString)).toList.take 200}"

open Lean Meta Elab Command in
/-- `#r24d_users a₁ … | x₁ …`: the constants in closure(aᵢ) whose type or value mentions one of the `x`'s directly;
release ones marked `R`, own/local ones `O`, with `T` if the mention is in the type. -/
elab "#r24d_users " as:ident* " | " xs:ident* : command => do
  let env ← getEnv
  let mut xset : NameSet := {}
  for x in xs do
    let cx ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo x
    xset := xset.insert cx
  let mut cl : NameSet := {}
  for a in as do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    for n in OwnAbc.S07R24Defs.closureCut env #[c] {} false do cl := cl.insert n
  let mut out : Array String := #[]
  for n in cl do
    unless OwnAbc.S07R24Defs.walkable env n do continue
    let some ci := env.find? n | continue
    let tyHit := ci.type.getUsedConstants.any xset.contains
    let vHit := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants.any xset.contains
      | none => false
    if tyHit || vHit then
      let isRepo := match env.getModuleIdxFor? n with
        | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
        | none => false
      out := out.push s!"{if isRepo then "R" else "O"}{if tyHit then "T" else "-"} {n}"
  logInfo m!"users ({out.size}):\n{"\n".intercalate (out.qsort (· < ·)).toList}"

open Lean Meta Elab Command in
/-- `#r24d_defdeps d …`: the release theorems (and release definitions) used directly in the value of each `d`. -/
elab "#r24d_defdeps " ids:ident* : command => do
  let env ← getEnv
  let mut lines : Array String := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let some ci := env.find? c | continue
    let some v := ci.value? (allowOpaque := true) | continue
    let mut th : Array Name := #[]
    let mut df : Array Name := #[]
    for d in v.getUsedConstants do
      let some idx := env.getModuleIdxFor? d | continue
      unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do continue
      match env.find? d with
      | some (.thmInfo _) => th := th.push d
      | some (.defnInfo _) => df := df.push d
      | _ => pure ()
    lines := lines.push s!"{c}: theorems {th.toList}; definitions {df.toList}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

syntax r24Pair := ident " => " ident

open Lean Meta Elab Command in
/-- Closure with substitution and blocking (blocked constants are not entered and not counted). -/
def OwnAbc.S07R24Defs.closureSB (env : Environment) (subst : NameMap Name) (blk : NameSet) (roots : Array Name) :
    NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n0 := stack.back!
    stack := stack.pop
    let n := (subst.find? n0).getD n0
    if seen.contains n || blk.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R24Defs.walkable env n do continue
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
  return seen

open Lean Meta Elab Command in
/-- `#r24o targets | core | block with a => a', …`: closure and size outside ∪closure(core), without and with
the block (cut), substitutions applied in both. -/
elab "#r24o " ts:ident* " | " cs:ident* " | " bs:ident* " subst " ps:r24Pair,* : command => do
  let env ← getEnv
  let mut sm : NameMap Name := {}
  for p in ps.getElems do
    let a ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo p.raw[0]
    let a' ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo p.raw[2]
    let some ca := env.find? a | throwError "?"
    let some ca' := env.find? a' | throwError "?"
    unless ← liftTermElabM (Meta.isDefEq ca.type ca'.type) do
      throwError "substitution {a} => {a'}: types differ"
    sm := sm.insert a a'
  let mut bl : NameSet := {}
  for b in bs do bl := bl.insert (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b)
  let mut U : NameSet := {}
  for c in cs do
    let cn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    for n in OwnAbc.S07R24Defs.repoThmsOf env (OwnAbc.S07R24Defs.closureSB env {} {} #[cn]) do U := U.insert n
  let mut lines : Array String := #[s!"core {U.size}"]
  for t in ts do
    let cn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
    let a := OwnAbc.S07R24Defs.repoThmsOf env (OwnAbc.S07R24Defs.closureSB env sm {} #[cn])
    let b := OwnAbc.S07R24Defs.repoThmsOf env (OwnAbc.S07R24Defs.closureSB env sm bl #[cn])
    let mut gone : Array Name := #[]
    for n in a do
      unless b.contains n do gone := gone.push n
    lines := lines.push s!"{cn}: {a.size} (outside core {OwnAbc.S07R24Defs.nSize a U}) → blocked {b.size} (outside core {OwnAbc.S07R24Defs.nSize b U}); removed {gone.size}: {(gone.qsort (·.toString < ·.toString)).toList.take 80}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

namespace OwnAbc.S07R24Defs
open ArithmeticProofFramework SubmoduleSystem
open Filter Topology
open scoped ENNReal
universe u

/-! ## (b) Metric quotient `surjectiveEqRel`, own proof over a lattice-quotient hypothesis -/

section MetricQuot
variable {R : Type} [CommRing R]

/-- The lattice quotient of a submodule system by a congruence (the release builds it by a
free-module construction, `ElimCompMapPullTheory.surjectiveIff`); here a hypothesis. -/
def LatQuotJ (R : Type) [CommRing R] : Prop :=
  ∀ (M : SubmoduleSystem.{u} R) (c : M.RealZMODCondition), ∃ (N : SubmoduleSystem.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B

theorem actOneJ (W : Type u) [AddCommGroup W] [Module R W] (ι : Type) [Fintype ι] [DecidableEq ι] :
    arithmeticAction (R := R) W (1 : Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmeticAction, Matrix.one_apply]

variable (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mapOneJ [DecidableEq ι] (A : M.toSubmoduleSystem.Sub ι) : A.map (1 : Matrix ι ι R) = A :=
  Subtype.ext (by show A.1.map _ = A.1; rw [actOneJ, Submodule.map_id])

theorem comapOneJ [DecidableEq ι] (A : M.toSubmoduleSystem.Sub ι) : A.comap (1 : Matrix ι ι R) = A :=
  Subtype.ext (by show A.1.comap _ = A.1; rw [actOneJ, Submodule.comap_id])

theorem relSupJ (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [mapOneJ, comapOneJ] using M.rel_map 1 A B

theorem relInfEqJ {A B B' : M.toSubmoduleSystem.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf, h, M.rel_inf]

theorem relMonoLJ {A A' : M.toSubmoduleSystem.Sub ι} (h : A ≤ A') (B : M.toSubmoduleSystem.Sub ι) :
    M.rel A B ≤ M.rel A' B :=
  calc M.rel A B = M.rel A (A' ⊓ B) := relInfEqJ M (by rw [← inf_assoc, inf_eq_left.2 h])
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (relSupJ M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B) + M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.rel_inf _ _

theorem relMonoRJ (A : M.toSubmoduleSystem.Sub ι) {B B' : M.toSubmoduleSystem.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf A B, ← M.rel_inf A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem relTriJ (A B C : M.toSubmoduleSystem.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := relMonoRJ M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_inf, M.rel_inf]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (relMonoLJ M inf_le_right C)

theorem relInfLeJ (A B C : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B :=
  (relInfEqJ M (B' := B) (by rw [← inf_inf_distrib_right, inf_right_comm])).trans_le (relMonoLJ M inf_le_left B)

theorem relSupLeJ (A B C : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (relMonoLJ M (sup_le_sup_left le_sup_right A) _).trans
    ((relSupJ M A (B ⊔ C)).trans_le (relMonoRJ M A le_sup_left))

theorem relMapEqJ (t : Matrix κ ι R) (A : M.toSubmoduleSystem.Sub ι) (B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap t) := by rw [← M.rel_map, relSupJ]

theorem relMapLeJ (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  (relMapEqJ M t A _).trans_le (relMonoRJ M A (show B.1 ≤ (B.1.map _).comap _ from Submodule.le_comap_map _ _))

theorem relComapLeJ (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub κ) : M.rel (A.comap t) (B.comap t) ≤ M.rel A B :=
  (relMapEqJ M t _ B).ge.trans (relMonoLJ M (show (A.1.comap _).map _ ≤ A.1 from Submodule.map_comap_le _ _) B)

/-- The congruence `rel A B = 0`, fields listed explicitly. -/
def congrJ : M.toSubmoduleSystem.RealZMODCondition where
  le A B := M.rel A B = 0
  of_le := M.rel_eq_zero_of_le
  trans {_ _ A B C} h h' := le_zero_iff.1 ((relTriJ M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((relInfLeJ M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((relSupLeJ M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((relMapLeJ M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((relComapLeJ M t _ _).trans h.le)

variable {M}

theorem relSqueezeJ {A A' B B' : M.toSubmoduleSystem.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (relTriJ M A A' B).trans (add_le_add le_rfl (relTriJ M A' B' B))

theorem quotRelJ {N : SubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : SubmoduleSystemRelSubRelMapData_2 N r where
  relEqZero {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← InfHomClass.map_inf, hr, M.rel_eq_zero_of_le inf_le_right]
  hRelIdentity {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← InfHomClass.map_inf, hr, hr, M.rel_inf]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← InfHomClass.map_inf, ← InfHomClass.map_inf, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.app_map, ← SupHomClass.map_sup, ← φ.app_comap, hr, hr, M.rel_map]

/-- Completeness passes to a surjective isometric image (own proof: lift by partial sups/infs). -/
theorem completeImageJ (hM : M.IsComplete) {P : MeasuredSubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom P.toSubmoduleSystem)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, P.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : P.IsComplete where
  up {ι _} X hX hb := by
    choose A hA using fun n => hs ι (X n)
    let A' : ℕ → M.toSubmoduleSystem.Sub ι := fun n => (Finset.range (n + 1)).sup A
    have hA' : ∀ n, φ.app ι (A' n) = X n := fun n => by
      rw [map_finset_sup]
      refine le_antisymm (Finset.sup_le fun k hk => ?_) ?_
      · rw [Function.comp_apply, hA]
        exact hX (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      · have := Finset.le_sup (f := (φ.app ι) ∘ A) (Finset.self_mem_range_succ n)
        rwa [Function.comp_apply, hA] at this
    have mono : Monotone A' := fun m n h => Finset.sup_mono (Finset.range_mono (by omega))
    have hb' : (⨆ n, M.rel (A' n) (A' 0)) ≠ ∞ := by
      simpa only [← hr, hA'] using hb
    obtain ⟨B, h₀, lim⟩ := hM.up A' mono hb'
    refine ⟨φ.app ι B, fun n => ?_, ?_⟩
    · rw [← hA' n, hr]; exact h₀ n
    · simpa only [← hA', hr] using lim
  down {ι _} X hX hb := by
    choose A hA using fun n => hs ι (X n)
    let A' : ℕ → M.toSubmoduleSystem.Sub ι := fun n => (Finset.range (n + 1)).inf A
    have hA' : ∀ n, φ.app ι (A' n) = X n := fun n => by
      rw [map_finset_inf]
      refine le_antisymm ?_ (Finset.le_inf fun k hk => ?_)
      · have := Finset.inf_le (f := (φ.app ι) ∘ A) (Finset.self_mem_range_succ n)
        rwa [Function.comp_apply, hA] at this
      · rw [Function.comp_apply, hA]
        exact hX (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have anti : Antitone A' := fun m n h => Finset.inf_mono (Finset.range_mono (by omega))
    have hb' : (⨆ n, M.rel (A' 0) (A' n)) ≠ ∞ := by
      simpa only [← hr, hA'] using hb
    obtain ⟨B, h₀, lim⟩ := hM.down A' anti hb'
    refine ⟨φ.app ι B, fun n => ?_, ?_⟩
    · rw [← hA' n, hr]; exact h₀ n
    · simpa only [← hA', hr] using lim

/-- Own `surjectiveEqRel`: the metric quotient of a complete measured system by `rel = 0`,
given the lattice quotient.  The measured and complete structures are listed field by field. -/
theorem surjEqRelJ (lq : LatQuotJ.{u} R) (M : MeasuredSubmoduleSystem.{u} R) (h : M.IsComplete) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := lq M.toSubmoduleSystem (congrJ M)
  choose σ hσ using hs
  have hr : ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (relSqueezeJ ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (relSqueezeJ ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  have hq := quotRelJ (r := fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) φ hs hr
  let P : MeasuredSubmoduleSystem.{u} R :=
    { toSubmoduleSystem := N
      rel := fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)
      rel_eq_zero_of_le := hq.relEqZero
      rel_inf := hq.hRelIdentity
      rel_add := hq.rel_add
      rel_map := hq.rel_map }
  refine ⟨{ toMeasuredSubmoduleSystem := P
            strict := fun {ι _ X Y} h₀ => ?_
            complete := completeImageJ (P := P) h φ hs hr }, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀

/-- Plug: the release lattice quotient as the leaf. -/
theorem latQuot_imported : LatQuotJ.{u} R := fun M c => SubmoduleSystem.surjectiveIff M c

theorem surjEqRel_imp (M : MeasuredSubmoduleSystem.{u} R) (h : M.IsComplete) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  surjEqRelJ latQuot_imported M h

end MetricQuot
end OwnAbc.S07R24Defs

/-! ## Audit (round 24, opposite construction) -/
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry FiniteMassSubmoduleSystem OwnAbc.S07R19Opp
#r24o FiniteMassSubmoduleSystem.existsSub existsSub_imp_all powBoundInProof_565 algebraMapEqIsUnit | tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54 | subst FiniteMassSubmoduleSystem.existsSub => existsSub_imp_all, ResidueGeometry.existsSubGtCls => existsSubGtCls_imp_all, FiniteMassSubmoduleSystem.subGt => subGt_imp, ResidueGeometry.eraseBound_2 => eraseBound_2_imp, ResidueGeometry.powBoundInProof_325 => powBoundInProof_325_imp_all, ResidueGeometry.matrixLePow_8 => matrixLePow_8_imp_all, ResidueGeometry.existsZModFix => existsZModFix_imp_all
#r24o FiniteMassSubmoduleSystem.existsSub existsSub_imp_all powBoundInProof_565 algebraMapEqIsUnit | tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54 | subst FiniteMassSubmoduleSystem.existsSub => existsSub_imp_all, ResidueGeometry.existsSubGtCls => existsSubGtCls_imp_all, FiniteMassSubmoduleSystem.subGt => subGt_imp, ResidueGeometry.eraseBound_2 => eraseBound_2_imp, ResidueGeometry.powBoundInProof_325 => powBoundInProof_325_imp_all, ResidueGeometry.matrixLePow_8 => matrixLePow_8_imp_all, ResidueGeometry.existsZModFix => existsZModFix_imp_all, MeasuredSubmoduleSystem.surjectiveEqRel => OwnAbc.S07R24Defs.surjEqRel_imp, RelAddEdistTheory.surjectiveEqRel => OwnAbc.S07R24Defs.surjEqRel_imp
#r24d_direct OwnAbc.S07R24Defs.surjEqRelJ OwnAbc.S07R24Defs.completeImageJ OwnAbc.S07R24Defs.quotRelJ OwnAbc.S07R24Defs.congrJ OwnAbc.S07R24Defs.relSqueezeJ
#r24d_rows OwnAbc.S07R24Defs.surjEqRelJ OwnAbc.S07R24Defs.surjEqRel_imp RelAddEdistTheory.surjectiveEqRel MeasuredSubmoduleSystem.surjectiveEqRel SubmoduleSystem.surjectiveIff
#r24o FiniteMassSubmoduleSystem.existsSub existsSub_imp_all powBoundInProof_565 algebraMapEqIsUnit | tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54 | SubmoduleSystem.surjectiveIff ElimCompMapPullTheory.surjectiveIff subst FiniteMassSubmoduleSystem.existsSub => existsSub_imp_all, ResidueGeometry.existsSubGtCls => existsSubGtCls_imp_all, FiniteMassSubmoduleSystem.subGt => subGt_imp, ResidueGeometry.eraseBound_2 => eraseBound_2_imp, ResidueGeometry.powBoundInProof_325 => powBoundInProof_325_imp_all, ResidueGeometry.matrixLePow_8 => matrixLePow_8_imp_all, ResidueGeometry.existsZModFix => existsZModFix_imp_all
#r24o FiniteMassSubmoduleSystem.existsSub existsSub_imp_all powBoundInProof_565 algebraMapEqIsUnit | tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54 | SubAntiAntitoneCastSuccLeSuccData.grImpl._proof_1 SubAntiAntitoneCastSuccLeSuccData.submoduleSystemBound CompleteMeasuredSubmoduleSystem.sNeMass._proof_1 CompleteMeasuredSubmoduleSystem.submoduleSystemGtRel_3 CompleteMeasuredSubmoduleSystem.submoduleSystemGtRel_4 SubmoduleSystem.comapGtSubmodule SubAntiAntitoneCastSuccLeSuccData.univTopIdentity._proof_1 SubAntiAntitoneCastSuccLeSuccData.valueNonnegPolynomialLe._proof_1 SubAntiAntitoneCastSuccLeSuccData.valueNonnegPolynomialLe._proof_2 SubAntiAntitoneCastSuccLeSuccData.liftIffLiftIdentityLe SubAntiAntitoneCastSuccLeSuccData.comapSubmoduleBound_4 SubAntiAntitoneCastSuccLeSuccData.directSumSubmodulesIdentity_12 SubAntiAntitoneCastSuccLeSuccData.stepCondition_4._proof_1 SubAntiAntitoneCastSuccLeSuccData.stepCondition_4._proof_2 SubAntiAntitoneCastSuccLeSuccData.submoduleSystemIff_2 subst FiniteMassSubmoduleSystem.existsSub => existsSub_imp_all, ResidueGeometry.existsSubGtCls => existsSubGtCls_imp_all, FiniteMassSubmoduleSystem.subGt => subGt_imp, ResidueGeometry.eraseBound_2 => eraseBound_2_imp, ResidueGeometry.powBoundInProof_325 => powBoundInProof_325_imp_all, ResidueGeometry.matrixLePow_8 => matrixLePow_8_imp_all, ResidueGeometry.existsZModFix => existsZModFix_imp_all
#print axioms OwnAbc.S07R24Defs.surjEqRelJ
#print axioms OwnAbc.S07R24Defs.surjEqRel_imp
