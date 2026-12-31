import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Approx
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import OwnAbc.Audit

/-! # Step 7 round 7: measurements under finite-level HN (nothing here is ours)

Audit commands copied from `S07R6Frob/Frob.lean` (renamed `#r6_*` → `#r7_*`), plus `#r7_against`. -/

set_option autoImplicit false
/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R7HN.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R7HN.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R7HN.walkable env n do continue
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
def OwnAbc.S07R7HN.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R7HN.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R7HN.repoThmsOf env (OwnAbc.S07R7HN.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R7HN.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R7HN.repoThmsOf env (OwnAbc.S07R7HN.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r7_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r7_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R7HN.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r7_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r7_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R7HN.repoThms env c
    let sb := OwnAbc.S07R7HN.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r7_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r7_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R7HN.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r7_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r7_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R7HN.repoThms env ca
  let sb := OwnAbc.S07R7HN.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r7_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r7_direct " ids:ident* : command => do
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
/-- `#r7_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r7_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R7HN.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R7HN.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R7HN.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r7_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r7_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R7HN.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R7HN.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"





open Lean Meta Elab Command in
/-- `#r7_table main leaf₁ leaf₂ …`: closure sizes (w/o projections) of `main` and each leaf, `main` minus the union
of the leaves, and each leaf outside the union of the other leaves. Each closure is computed once. -/
elab "#r7_table " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R7HN.repoThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R7HN.repoThms env cb)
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
/-- `#r7_deps c`: the repository theorems cited directly in the proof of `c` (private ones included), each with its
closure size (w/o projections) and its own part (outside the union of the other direct citations); then `c` minus the
union. Closures are computed once per citation. -/
elab "#r7_deps " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R7HN.repoThms env c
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
      sets := sets.push (OwnAbc.S07R7HN.repoThmsOf env (OwnAbc.S07R7HN.closureFrom env #[d] false))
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
/-- `#r7_beyond main leaf₁ …`: with V = the repository theorems reached by `main`'s statement vocabulary, the size of
closure(main) \ V, and for each leaf its size outside V and its own part outside V ∪ (the other leaves). -/
elab "#r7_beyond " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R7HN.repoThms env ca
  let V := OwnAbc.S07R7HN.vocabThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R7HN.repoThms env cb)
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
/-- `#r7_against b₁ … | a₁ …`: with U = the union of the closures of the b's (computed once), for each `a` its closure
size (w/o projections), its part outside U, and up to 25 names of that part. -/
elab "#r7_against " bs:ident* " | " as:ident* : command => do
  let env ← getEnv
  let mut U : NameSet := {}
  let mut bnames : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    bnames := bnames.push cb
    for n in OwnAbc.S07R7HN.repoThms env cb do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{bnames.toList} ({U.size}):"]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    let sa := OwnAbc.S07R7HN.repoThms env ca
    let mut out : Array Name := #[]
    for n in sa do
      unless U.contains n do out := out.push n
    lines := lines.push s!"  {ca}: {sa.size}; outside {out.size}: {((out.qsort (·.toString < ·.toString)).toList.take 25)}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

-- the four statements and one level down
#r7_deps Data.eRealSubmonoidEnd OfLeAddMulInfiniteTheory.matrixBound_85 OfLeAddMulInfiniteTheory.tendstoBound_9 OfLeAddMulInfiniteTheory.powBoundInProof_308 OfLeAddMulInfiniteTheory.matrixBound_183
#r7_deps Data.finrankPos Data.onePointInftyEq Data.leOfTendstoTendstoGtLe Data.antisymmGeOfTendstoEq Data.tendstoGt_34
#r7_deps AntiSumRangeSuccTheory.rangeIsSaturated AntiSumRangeSuccTheory.isSaturatedHs AntiSumRangeSuccTheory.matrixEqRange_5
#r7_deps submonoidEnd.distLeAdd_15 MonotoneOnToRealTheory.distLeAdd_24 OfLeAddMulInfiniteTheory.continuousGtSum
#r7_deps OfLeAddMulInfiniteTheory.dataImageIdentity OfLeAddMulInfiniteTheory.dataImageIdentity_2 OfLeAddMulInfiniteTheory.dataImageIdentity_3 SaturatedFiltration.matrixIdentity_123 SaturatedFiltration.tendstoGtMatrix_7
-- outside the cell half (round 6's measure)
#r7_against OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3 | Data.eRealSubmonoidEnd OfLeAddMulInfiniteTheory.tendstoBound_9 OfLeAddMulInfiniteTheory.powBoundInProof_308 OfLeAddMulInfiniteTheory.matrixBound_183 Data.finrankPos Data.onePointInftyEq Data.leOfTendstoTendstoGtLe Data.antisymmGeOfTendstoEq Data.tendstoGt_34 AntiSumRangeSuccTheory.rangeIsSaturated AntiSumRangeSuccTheory.matrixEqRange_5 submonoidEnd.distLeAdd_15 MonotoneOnToRealTheory.distLeAdd_24 OfLeAddMulInfiniteTheory.continuousGtSum OfLeAddMulInfiniteTheory.dataImageIdentity OfLeAddMulInfiniteTheory.dataImageIdentity_2 SaturatedFiltration.matrixIdentity_123
-- overlap with the other agent's Lipschitz calculus
#r7_against submonoidEnd.subLeDist_5 OfLeAddMulLipschitzWithTheory.subLeDist_14 submonoidEnd.isAdmissibleEqRange | Data.eRealSubmonoidEnd OfLeAddMulInfiniteTheory.tendstoBound_9 OfLeAddMulInfiniteTheory.powBoundInProof_308 OfLeAddMulInfiniteTheory.matrixBound_183 Data.finrankPos submonoidEnd.distLeAdd_15 OfLeAddMulInfiniteTheory.continuousGtSum
#r7_against OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3 submonoidEnd.subLeDist_5 OfLeAddMulLipschitzWithTheory.subLeDist_14 submonoidEnd.isAdmissibleEqRange | Data.eRealSubmonoidEnd OfLeAddMulInfiniteTheory.tendstoBound_9 OfLeAddMulInfiniteTheory.powBoundInProof_308 OfLeAddMulInfiniteTheory.matrixBound_183 Data.finrankPos submonoidEnd.distLeAdd_15
#r7_union OfLeAddMulInfiniteTheory.tendstoBound_9 OfLeAddMulInfiniteTheory.powBoundInProof_308 OfLeAddMulInfiniteTheory.matrixBound_183
