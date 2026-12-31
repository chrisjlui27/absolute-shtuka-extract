import P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import OwnAbc.Audit

/-!
# Step 7 round 18: the other half of the tail signature `powBoundInProof_565`

Plain math: `research/step7-core/round18/sig-memo.md`.

Release route: spectral theorem `measurableSetEqIoc` → partner existence `algebraMapEqIsUnit` → tail signature
`powBoundInProof_565` = `matrixBound_54` (rounds 4–17) + the four pieces written here as ours:
* (A) near-orthogonality `ZModTailDistSigData.matrixLeMul_5` (`matrixLeMul_6_of`, `matrixLeMul_5_of`);
* (B) ultralimits of signatures `ZModTailDistSigData.existsLimSig` (`limSig_of`, `existsLimSig_of`, …);
* (C) the ultrapower `existsDiagAct` (`diagOne_of`, `existsDiagAct_of`);
* (E) the lower bound `ZModTailDistSigData.powBoundInProof_176` (`lowExtremal_of`, `lowGram_of`, `powBoundInProof_176_of`);
* (D) the assembly `powBoundInProof_565_of` (with `powLeNorm_of`).
Each hypothesis structure (`IndepFacts`, `LimFacts`, `DiagFacts`, `LowFacts`, `AsmFacts`) has fields whose types are,
verbatim, the statements of the release lemmas named in their docstrings (`type_of% @name` elaborates to the statement
only, so no release theorem enters the closure). Imported versions (`*_imp`) plug the release lemmas in.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Audit commands (copied from `S07R17Cone/Cone.lean`, renamed `#r18_*`) -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R18Sig.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R18Sig.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R18Sig.walkable env n do continue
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
def OwnAbc.S07R18Sig.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R18Sig.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R18Sig.repoThmsOf env (OwnAbc.S07R18Sig.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R18Sig.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R18Sig.repoThmsOf env (OwnAbc.S07R18Sig.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r18_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r18_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R18Sig.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r18_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r18_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R18Sig.repoThms env c
    let sb := OwnAbc.S07R18Sig.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r18_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r18_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R18Sig.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r18_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r18_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R18Sig.repoThms env ca
  let sb := OwnAbc.S07R18Sig.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r18_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r18_direct " ids:ident* : command => do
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
/-- `#r18_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r18_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R18Sig.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R18Sig.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R18Sig.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r18_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r18_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R18Sig.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R18Sig.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"





open Lean Meta Elab Command in
/-- `#r18_table main leaf₁ leaf₂ …`: closure sizes (w/o projections) of `main` and each leaf, `main` minus the union
of the leaves, and each leaf outside the union of the other leaves. Each closure is computed once. -/
elab "#r18_table " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R18Sig.repoThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R18Sig.repoThms env cb)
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
/-- `#r18_deps c`: the repository theorems cited directly in the proof of `c` (private ones included), each with its
closure size (w/o projections) and its own part (outside the union of the other direct citations); then `c` minus the
union. Closures are computed once per citation. -/
elab "#r18_deps " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R18Sig.repoThms env c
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
      sets := sets.push (OwnAbc.S07R18Sig.repoThmsOf env (OwnAbc.S07R18Sig.closureFrom env #[d] false))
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
/-- `#r18_beyond main leaf₁ …`: with V = the repository theorems reached by `main`'s statement vocabulary, the size of
closure(main) \ V, and for each leaf its size outside V and its own part outside V ∪ (the other leaves). -/
elab "#r18_beyond " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R18Sig.repoThms env ca
  let V := OwnAbc.S07R18Sig.vocabThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R18Sig.repoThms env cb)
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
/-- `#r18_against a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size and its size outside U.
Each closure is computed once (cached in a local map). -/
elab "#r18_against " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap NameSet := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let s := OwnAbc.S07R18Sig.repoThms env ca
    cache := cache.insert ca s
    for n in s do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let s := match cache.find? cb with
      | some s => s
      | none => OwnAbc.S07R18Sig.repoThms env cb
    cache := cache.insert cb s
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- Children of a constant in the closure walk (type and value constants; constructors are added by the caller). -/
def OwnAbc.S07R18Sig.childrenOf (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  return out

open Lean Meta Elab Command in
/-- `closureFrom` with a cache of the children of every constant visited (shared across the closures of one command). -/
def OwnAbc.S07R18Sig.closureC (env : Environment) (cache : NameMap (Array Name)) (start : Array Name) (ctors : Bool) :
    NameSet × NameMap (Array Name) := Id.run do
  let mut cache := cache
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R18Sig.walkable env n do continue
    let mut cs : Array Name := #[]
    match cache.find? n with
    | some v => cs := v
    | none =>
      cs := OwnAbc.S07R18Sig.childrenOf env n
      cache := cache.insert n cs
    for d in cs do
      unless seen.contains d do stack := stack.push d
    if ctors then
      if let some (.inductInfo iv) := env.find? n then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return (seen, cache)

open Lean Meta Elab Command in
/-- `#r18_rows c₁ c₂ …`: for each, closure size (w/o projections), the statement-vocabulary size, and the number beyond the
vocabulary; children are cached across the whole list. -/
elab "#r18_rows " ids:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let (cl, c1) := OwnAbc.S07R18Sig.closureC env cache #[c] false
    cache := c1
    let sa := OwnAbc.S07R18Sig.repoThmsOf env cl
    let some ci := env.find? c | continue
    let (vl, c2) := OwnAbc.S07R18Sig.closureC env cache ci.type.getUsedConstants true
    cache := c2
    let sb := OwnAbc.S07R18Sig.repoThmsOf env vl
    let mut k : Nat := 0
    for n in sa do
      unless sb.contains n do k := k + 1
    lines := lines.push s!"{c}: closure {sa.size}; vocabulary {sb.size}; beyond vocabulary {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r18_out a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size, its size outside U, and its vocabulary
size outside U (cached). -/
elab "#r18_out " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let (cl, c1) := OwnAbc.S07R18Sig.closureC env cache #[ca] false
    cache := c1
    for n in OwnAbc.S07R18Sig.repoThmsOf env cl do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let (cl, c1) := OwnAbc.S07R18Sig.closureC env cache #[cb] false
    cache := c1
    let s := OwnAbc.S07R18Sig.repoThmsOf env cl
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"


/-! ## `#r18_list`: names outside a reference closure -/
open Lean Meta Elab Command in
elab "#r18_list " a:ident " | " bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let U := OwnAbc.S07R18Sig.repoThms env ca
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let s := OwnAbc.S07R18Sig.repoThms env cb
    let mut out : Array Name := #[]
    for n in s do
      unless U.contains n do out := out.push n
    logInfo m!"{cb}: outside {out.size}: {(out.qsort (·.toString < ·.toString)).toList}"

set_option autoImplicit false
/-! ## Round 15 audit (strict direct-citation check `#r18_direct2`, copied from round 14) -/
open Lean Meta Elab Command in
/-- `#r18_direct2 c₁ …`: release theorems cited directly by the local closure of `c` (equation lemmas, projections,
instances and internal names skipped). -/
elab "#r18_direct2 " ids:ident* : command => do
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

/-! # Audit: strict direct citations (ours = empty list), beyond-vocabulary counts (ours = 0), axioms -/
open OwnAbc.S07R18Sig in
#r18_direct2 filt_ext matrixLeMul_6_of matrixLeMul_5_of diagLim_of diagOne_of existsDiagAct_of limPairConst_of
  limBoxConst_of limBal_of limTail_of rankH_of tightH_of limSig_of existsLimSig_of lowExtremal_of lowGram_of
  powBoundInProof_176_of powLeNorm_of powBoundInProof_565_of algebraMapEqIsUnit_of
open OwnAbc.S07R18Sig in
#r18_rows matrixLeMul_6_of matrixLeMul_5_of existsDiagAct_of limSig_of existsLimSig_of lowExtremal_of lowGram_of
  powBoundInProof_176_of powBoundInProof_565_of algebraMapEqIsUnit_of
open OwnAbc.S07R18Sig in
#r18_proof existsLimSig_of
#print axioms OwnAbc.S07R18Sig.powBoundInProof_565_of
#print axioms OwnAbc.S07R18Sig.powBoundInProof_565_imp_all
#print axioms OwnAbc.S07R18Sig.algebraMapEqIsUnit_of
#print axioms OwnAbc.S07R18Sig.algebraMapEqIsUnit_imp_all

/-! # Sizes: imported versions against the release (closures without projections) -/
open OwnAbc.S07R18Sig ArithmeticProofFramework.ResidueGeometry in
#r18_rows matrixLeMul_5_imp existsDiagAct_imp existsLimSig_imp powBoundInProof_176_imp powBoundInProof_565_imp
  powBoundInProof_565_imp_all algebraMapEqIsUnit_imp algebraMapEqIsUnit_imp_all

/-! # Leaves of each piece (own = outside the union of the other leaves) -/
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry PointHyperplaneModel PerfectRingInfiniteTheory in
#r18_table OwnAbc.S07R18Sig.matrixLeMul_5_imp SublatticeMemMemIsComplData.lamEqFinrankIdentity matrixNonpos_7
  SublatticeMemMemIsComplData.matrixBound_211 SublatticeMemMemIsComplData.matrixBound_140 IsometryEquivCondition.cMembership_2
  ZModTailDistSigData.elimNeZero ZModTailDistSigData.isAlgClosedUnusedSectionVarsEq ZModTailDistSigData.rangeEqEq
  matrixBound_99 filterUpwardsGt subgroupZModGt
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry in
#r18_table OwnAbc.S07R18Sig.existsDiagAct_imp existsSubGtCls LieFinrankCondition.subEqApp
  LieFinrankCondition.toRingHomEqAlgebraMap LieFinrankCondition.eNNRealLeMetric LieFinrankCondition.limIdentity_11
  valuationPrimes.const
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry in
#r18_table OwnAbc.S07R18Sig.existsLimSig_imp tendstoGtMatrix_25 LieFinrankCondition.valuationPrimesEqLim
  LieFinrankCondition.tendstoGtLim LieFinrankCondition.tendstoGtLam LieFinrankCondition.tendstoGtDist
  LieFinrankCondition.tendstoGtLim_2 LieFinrankCondition.limIdentity LieFinrankCondition.limIdentity_7
  UltrafilterExtSrcClsData.limIdentity_6 UltrafilterExtSrcClsData.srcEqLim valuationPrimes.valuationToNNRealCoe
  valuationPrimes.box ZModTailDistSigData.elimNeZero IsometryPerfectRingTheory.iffDistDistIdentity
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry PerfectRingInfiniteTheory in
#r18_table OwnAbc.S07R18Sig.powBoundInProof_176_imp existsZModFix matrixNonpos_4 matrixIdentity_274
  valuationSubringEqPow_2 PerfectRingInfiniteTheory.matrixBound_34 matrixLePow_8 ZModTailDistSigData.powIdentity_130
  ZModTailDistSigData.matrixEqPow_15 PointHyperplaneModel.redIdentity_5 ZModTailDistSigData.filterUpwardsIsAlgClosedEq
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry PointHyperplaneModel in
#r18_table OwnAbc.S07R18Sig.algebraMapEqIsUnit_imp powBoundInProof_565 logBound_8 existsNullCondition_5 existsZModFix
  ZModTailDistSigData.appBound SubDegLowFlagData.existsNullCondition_3 leAntisymmSqLeSq ArithmeticCondition_19.comapAlgebraMap_2
  matrixBound_16

/-! # Overlap with the core owned in rounds 4–17 -/
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry PerfectRingInfiniteTheory in
#r18_out tendstoGtValuationBound BinaryForms.OnePointHzTheory.existsSubmonoidEndSub matrixBound_54 |
  OwnAbc.S07R18Sig.matrixLeMul_5_imp OwnAbc.S07R18Sig.existsDiagAct_imp OwnAbc.S07R18Sig.existsLimSig_imp
  OwnAbc.S07R18Sig.powBoundInProof_176_imp OwnAbc.S07R18Sig.powBoundInProof_565_imp_all
  OwnAbc.S07R18Sig.algebraMapEqIsUnit_imp_all tendstoGtMatrix_25 existsSubGtCls LieFinrankCondition.subEqApp
  LieFinrankCondition.valuationPrimesEqLim existsZModFix matrixLePow_8 PerfectRingInfiniteTheory.matrixBound_34
  matrixNonpos_4 SublatticeMemMemIsComplData.lamEqFinrankIdentity logBound_8 existsNullCondition_5
  ZModTailDistSigData.appBound SubDegLowFlagData.existsNullCondition_3 leAntisymmSqLeSq
