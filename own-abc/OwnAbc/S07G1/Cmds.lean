import OwnAbc.Audit

/-! # Audit commands for the Gaussian groundwork rounds (copied from `S07R5Pyth/Pyth.lean`) -/

set_option autoImplicit false

/-! ## Audit commands (copied from `S07R3Model/Measure.lean`, renamed `#g1_*`) -/
open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07G1.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    OwnAbc.Audit.isRepoModule m || m.getRoot == `OwnAbc
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07G1.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07G1.walkable env n do continue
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
def OwnAbc.S07G1.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07G1.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07G1.repoThmsOf env (OwnAbc.S07G1.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07G1.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07G1.repoThmsOf env (OwnAbc.S07G1.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#g1_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#g1_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07G1.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#g1_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#g1_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07G1.repoThms env c
    let sb := OwnAbc.S07G1.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#g1_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#g1_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07G1.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#g1_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#g1_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07G1.repoThms env ca
  let sb := OwnAbc.S07G1.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#g1_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#g1_direct " ids:ident* : command => do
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
/-- `#g1_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#g1_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07G1.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07G1.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07G1.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#g1_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#g1_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07G1.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07G1.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"




open Lean Meta Elab Command in
/-- `#g1_table b₁ … ; c₁ …`: for each c, closure size and size outside the union of the closures of the b's
(each closure computed once). -/
elab "#g1_table " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let mut base : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07G1.repoThms env cb do base := base.insert n
  let mut lines : Array String := #[]
  for c in cs do
    let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let s := OwnAbc.S07G1.repoThms env cc
    let mut k : Nat := 0
    for n in s do
      unless base.contains n do k := k + 1
    lines := lines.push s!"{cc}: {s.size} | outside base {k}"
  logInfo m!"base size {base.size}\n{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#g1_split R ; b₁ … ; c₁ …`: own part of R beyond (∪b ∪ ∪c), and for each c, its part outside (∪b ∪ other c's)
and outside ∪b. -/
elab "#g1_split " r:ident " ; " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let cr ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo r
  let sr := OwnAbc.S07G1.repoThms env cr
  let mut base : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07G1.repoThms env cb do base := base.insert n
  let mut sets : Array (Name × NameSet) := #[]
  for c in cs do
    let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    sets := sets.push (cc, OwnAbc.S07G1.repoThms env cc)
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


open Lean Meta Elab Command in
/-- `#g1_hist R ; b₁ … ; c₁ …`: module histogram of closure(R) outside ∪b, and of ∩c outside ∪b. -/
elab "#g1_hist " r:ident " ; " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let cr ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo r
  let sr := OwnAbc.S07G1.repoThms env cr
  let mut base : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07G1.repoThms env cb do base := base.insert n
  let mut inter : Option NameSet := none
  for c in cs do
    let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let s := OwnAbc.S07G1.repoThms env cc
    inter := match inter with
      | none => some s
      | some t => some (t.filter (fun n => s.contains n))
  let modOf : Name → String := fun n => match env.getModuleIdxFor? n with
    | some idx => (env.header.moduleNames[idx.toNat]!).toString
    | none => "local"
  let histo : List Name → String := fun l => Id.run do
    let mut m : Std.HashMap String Nat := {}
    for n in l do m := m.insert (modOf n) (m.getD (modOf n) 0 + 1)
    let arr := m.toArray.qsort (fun a b => a.2 > b.2)
    return String.intercalate "\n" (arr.toList.map fun (k, v) => s!"  {v} {k}")
  let rOut := sr.toList.filter (fun n => !base.contains n)
  logInfo m!"{cr} outside base: {rOut.length}\n{histo rOut}"
  if let some t := inter then
    let iOut := t.toList.filter (fun n => !base.contains n)
    logInfo m!"intersection of c's outside base: {iOut.length}\n{histo iOut}"



open Lean Meta Elab Command in
/-- `#g1_peel R ; b₁ … ; c₁ …`: budget of closure(R) outside ∪b, peeled in the order of the c's: for each c, the
number of theorems of closure(R) \ ∪b first reached by c (each closure computed once). -/
elab "#g1_peel " r:ident " ; " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let cr ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo r
  let sr := OwnAbc.S07G1.repoThms env cr
  let mut base : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07G1.repoThms env cb do base := base.insert n
  let mut seen : NameSet := base
  let total := (sr.toList.filter (fun n => !base.contains n)).length
  let mut lines : Array String := #[s!"{cr}: outside base {total}"]
  let mut acc : Nat := 0
  for c in cs do
    let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let s := OwnAbc.S07G1.repoThms env cc
    let mut k : Nat := 0
    for n in s do
      if sr.contains n && !seen.contains n then
        k := k + 1
        seen := seen.insert n
    acc := acc + k
    lines := lines.push s!"  + {cc}: {k} (cumulative {acc})"
  logInfo m!"{String.intercalate "\n" lines.toList}\n  rest: {total - acc}"


open Lean Meta Elab Command in
/-- `#g1_list R ; b₁ … ; c₁ …`: the theorems of closure(R) outside ∪b and outside ∪c, with their modules. -/
elab "#g1_list " r:ident " ; " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let cr ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo r
  let sr := OwnAbc.S07G1.repoThms env cr
  let mut base : NameSet := {}
  for b in (bs ++ cs) do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07G1.repoThms env cb do base := base.insert n
  let modOf : Name → String := fun n => match env.getModuleIdxFor? n with
    | some idx => (env.header.moduleNames[idx.toNat]!).toString
    | none => "local"
  let out := (sr.toList.filter (fun n => !base.contains n)).toArray.qsort
    (fun a b => modOf a < modOf b || (modOf a == modOf b && a.toString < b.toString))
  let lines := out.toList.map fun n => s!"{modOf n} :: {n}"
  logInfo m!"{cr}: {out.size} outside\n{String.intercalate "\n" lines}"
