import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower
import OwnAbc.Audit

/-! # Step 7 round 4: audit commands for the rank-invariance piece (copied from `S07R3Model/Measure.lean`, renamed),
plus `#r4_table` and `#r4_split` (each closure computed once per command). Nothing here is a theorem. -/

set_option autoImplicit false

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R4Rank.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R4Rank.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R4Rank.walkable env n do continue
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
def OwnAbc.S07R4Rank.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R4Rank.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R4Rank.repoThmsOf env (OwnAbc.S07R4Rank.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R4Rank.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R4Rank.repoThmsOf env (OwnAbc.S07R4Rank.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r4_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r4_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R4Rank.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r4_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r4_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R4Rank.repoThms env c
    let sb := OwnAbc.S07R4Rank.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r4_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r4_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R4Rank.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r4_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r4_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R4Rank.repoThms env ca
  let sb := OwnAbc.S07R4Rank.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r4_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r4_direct " ids:ident* : command => do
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
/-- `#r4_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r4_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R4Rank.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R4Rank.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R4Rank.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r4_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r4_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R4Rank.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R4Rank.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"




open Lean Meta Elab Command in
/-- `#r4_table b₁ … ; c₁ …`: for each c, closure size and size outside the union of the closures of the b's
(each closure computed once). -/
elab "#r4_table " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let mut base : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07R4Rank.repoThms env cb do base := base.insert n
  let mut lines : Array String := #[]
  for c in cs do
    let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let s := OwnAbc.S07R4Rank.repoThms env cc
    let mut k : Nat := 0
    for n in s do
      unless base.contains n do k := k + 1
    lines := lines.push s!"{cc}: {s.size} | outside base {k}"
  logInfo m!"base size {base.size}\n{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r4_split R ; b₁ … ; c₁ …`: own part of R beyond (∪b ∪ ∪c), and for each c, its part outside (∪b ∪ other c's)
and outside ∪b. -/
elab "#r4_split " r:ident " ; " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let cr ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo r
  let sr := OwnAbc.S07R4Rank.repoThms env cr
  let mut base : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07R4Rank.repoThms env cb do base := base.insert n
  let mut sets : Array (Name × NameSet) := #[]
  for c in cs do
    let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    sets := sets.push (cc, OwnAbc.S07R4Rank.repoThms env cc)
  let mut uni : NameSet := base
  for (_, s) in sets do
    for n in s do uni := uni.insert n
  let mut rOwn : Array Name := #[]
  for n in sr do
    unless uni.contains n do rOwn := rOwn.push n
  let mut lines : Array String := #[]
  for i in [0:sets.size] do
    let (c, s) := sets[i]!
    let mut k : Nat := 0
    let mut kb : Nat := 0
    for n in s do
      unless base.contains n do
        kb := kb + 1
        let mut other := false
        for j in [0:sets.size] do
          if j != i && (sets[j]!).2.contains n then other := true
        unless other do k := k + 1
    lines := lines.push s!"{c}: {s.size} | outside base {kb} | own (outside base ∪ others) {k}"
  logInfo m!"{cr}: {sr.size}; outside base {(sr.toList.filter (fun n => !base.contains n)).length}; residue outside base ∪ leaves {rOwn.size}: {(rOwn.qsort (·.toString < ·.toString)).toList.take 60}\n{String.intercalate "\n" lines.toList}"

section M1
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
#r4_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  SupportedEqSpanSingleSupportSingleTheory.matrixConditionGtFinsuppSingle
  ArithmeticProofFramework.ResidueGeometry.stableGL.atTopSubgroup
  SupportedEqSpanSingleSupportSingleTheory.Tag.tagAtTop
  ArithmeticProofFramework.ResidueGeometry.subgroupIdentity
  SupportedEqSpanSingleSupportSingleTheory.toLinearMapIdentity_5
  SupportedEqSpanSingleSupportSingleTheory.Tag.moveEqToLinearMap
  SupportedEqSpanSingleSupportSingleTheory.moveSubgroupZModEq
  SupportedEqSpanSingleSupportSingleTheory.belowEqIsLeft
  SupportedEqSpanSingleSupportSingleTheory.linearMapIdentity_3
  SupportedEqSpanSingleSupportSingleTheory.leRfl_11
  SupportedEqSpanSingleSupportSingleTheory.eventuallyGeAtTopMono
  SupportedEqSpanSingleSupportSingleTheory.leRflEventuallyGeAtTop
  SupportedEqSpanSingleSupportSingleTheory.appCone_2
  ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory.submoduleSystemSub_7
  ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory.existsSub_8
  ArithmeticProofFramework.ResidueGeometry.matrixZModEqOnePoint
  ArithmeticProofFramework.ResidueGeometry.rangeRenamingOnePoint
  ArithmeticProofFramework.ResidueGeometry.subgroupZModEqMatrixZMod
  ArithmeticProofFramework.ResidueGeometry.DirectionalUltralimit.lowIdentity_2
  ArithmeticProofFramework.ResidueGeometry.DirectionalUltralimit.atTopLow
  SupportedEqSpanSingleSupportSingleTheory.onePointIdentity_31
  ArithmeticProofFramework.ResidueGeometry.finsuppSingleIdentity
  ArithmeticProofFramework.FiniteMassSubmoduleSystem.coneIff
  ArithmeticProofFramework.FiniteMassSubmoduleSystem.coneInProof_4
  SupportedEqSpanSingleSupportSingleTheory.appMatrix_2
  SupportedEqSpanSingleSupportSingleTheory.subSubmoduleSystemGt
#r4_split SupportedEqSpanSingleSupportSingleTheory.matrixConditionGtFinsuppSingle ;
  ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  ArithmeticProofFramework.ResidueGeometry.stableGL.atTopSubgroup
  SupportedEqSpanSingleSupportSingleTheory.Tag.tagAtTop
  ArithmeticProofFramework.ResidueGeometry.subgroupIdentity
  SupportedEqSpanSingleSupportSingleTheory.toLinearMapIdentity_5
  SupportedEqSpanSingleSupportSingleTheory.Tag.moveEqToLinearMap
  SupportedEqSpanSingleSupportSingleTheory.moveSubgroupZModEq
  SupportedEqSpanSingleSupportSingleTheory.belowEqIsLeft
  SupportedEqSpanSingleSupportSingleTheory.leRfl_11
  SupportedEqSpanSingleSupportSingleTheory.eventuallyGeAtTopMono
  SupportedEqSpanSingleSupportSingleTheory.leRflEventuallyGeAtTop
  SupportedEqSpanSingleSupportSingleTheory.appCone_2
end M1
