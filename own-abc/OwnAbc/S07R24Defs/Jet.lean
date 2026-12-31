import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Approx
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
import OwnAbc.Audit

/-!
# Step 7 round 24 (definitions): our own jet filtration

Plain math: `research/step7-core/round24/defs-memo.md`, part (a).

This file is the round-17 file `S07R17Cone/Cone.lean` (rounds 8-17, its round-17 audit section dropped), followed by
* `OwnAbc.S07R24Port`: the round-17 sections `Eval17`, `NoCRL`, `Const17`, `OwnConst17` of `S07R17Eval/Eval.lean`
  (the merge of the two round-17 files asked for in STEP7.md);
* `OwnAbc.S07R24Defs` (jet part): `jetF`, the jet filtration built from our own field proofs (antitone, left
  continuous, top at low weights, bottom at high weights) through the L²-filtration constructor `LowInt`, which agrees
  with the release `SaturatedFiltration.supportMemIdeal` by `rfl`; `JetFacts`; the `J`-versions of
  `QLim`, `JetGram`, `JetNorm`, `FiltLim`, `JetGeneric`, `ConstGram`, `ConstJet` and the layers on them;
* the merged leaves `_m24` (release filtration) and `_j24` (own filtration) and the consumers
  `addBound_8`, `SaturatedFiltration.subLeDist`, `phi_subLeDist_5/7/14`, `tendstoGtAtTop_33`;
* the round-24 audit at the end.
-/

/-!
# Step 7 round 17: the CAT(0) cone leaves, the density chain, and the small leaves, on the merged round-16 base

Plain math: `research/step7-core/round17/cone-memo.md`.

Structure (imports restricted to release modules and `OwnAbc.Audit`):
* the merged round-16 base: `S07R16Meet/Meet.lean` (rounds 8-16, namespaces `S07R16Meet`, `S07R16Density`,
  `S07R16Gram`) followed by the round-16 part of `S07R16Upper/Upper.lean` (namespace `S07R16Upper`);
* (a) `Merge17`: the consumers with both round-16 halves plugged in at once (`*_r17m`);
* (b) the CAT(0) cone layers (`GeoSpec`, `jetSuper_of`, `jetBox_of`);
* (d) the small leaves (`oneStepInt_of`, `botZero_of`, `finTail_of`, `comapSym_of`, `jetCoord_of`);
* (c) the density chain (`finApprox_of`, `avgApprox_of`, `densePairs_r17`);
* the round-17 consumers (`*_r17`), then one audit section (strict `#r16_direct2`, sizes, name checks).
Every theorem with a later round-16 docstring keeps it; round-17 code lives in `OwnAbc.S07R17Cone`.
-/

/-!
# Step 7 round 16: the arithmetic meet-rank limit, the jet shift/increment, and the constant weights

Plain math: `research/step7-core/round16/meet-memo.md`.

Structure (imports restricted to release modules and `OwnAbc.Audit`):
* rounds 8-15 as copied in round 15's `S07R15Lattice/Lattice.lean` (base + round-14 density + the round-15 lattice
  properties of `phiLat`), namespace renamed `S07R16Meet`, commands `#r16_*`;
* round 15's jet-Gram part from `S07R15Gram/Gram.lean` (namespace `S07R16Gram`);
* the round-16 part: `MeetRankLim` (a), `JetShiftW` (b), `JetInc` (c), `ConstW` (d), then the composites and the
  consumers with both halves combined;
* audit (strict `#r16_direct2`) and sizes.
-/


/-!
# Step 7 round 15: the lattice properties of the McShane weight Φ' proved directly

Plain math: `research/step7-core/round15/lattice-memo.md`.

Imports are restricted to release modules and `OwnAbc.Audit`, so this file is
* a copy of round 14's `S07R14Level0/Level0.lean` up to its audit (which itself copies rounds 8–13; namespace renamed
  `S07R16Meet`, commands `#r16_*`),
* followed by the mathematics of round 14's `S07R14Density/Density.lean` (sections 1–7; namespace `S07R16Density`),
* followed by the new round-15 part (section headed "Round 15"): the seven lattice properties of `phiLat` proved from
  its formula — `latZero_of`, `zeroData_of` (no hypothesis), `top_of`, `bot_of`, `latEval_of`, `latConst_of`,
  `monoZ_of` — plus the family layer (`famZero_of`, `famMono_of`, `famShift_of`), `pairEq_of`, `cofLim_of`; the
  composites `*_r15` and the consumers `phi_subLeDist_5_r15`, `phi_subLeDist_7_r15`, `phi_subLeDist_14_r15`,
  `phi_isAdmissibleEqRange_r15`;
* audit (strict `#r16_direct2`) and sizes at the end.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R16Meet.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R16Meet.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R16Meet.walkable env n do continue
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
def OwnAbc.S07R16Meet.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R16Meet.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R16Meet.repoThmsOf env (OwnAbc.S07R16Meet.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R16Meet.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R16Meet.repoThmsOf env (OwnAbc.S07R16Meet.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r16_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r16_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R16Meet.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r16_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r16_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R16Meet.repoThms env c
    let sb := OwnAbc.S07R16Meet.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r16_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r16_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R16Meet.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r16_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r16_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R16Meet.repoThms env ca
  let sb := OwnAbc.S07R16Meet.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r16_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r16_direct " ids:ident* : command => do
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
/-- `#r16_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r16_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R16Meet.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R16Meet.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R16Meet.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r16_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r16_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R16Meet.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R16Meet.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"





open Lean Meta Elab Command in
/-- `#r16_table main leaf₁ leaf₂ …`: closure sizes (w/o projections) of `main` and each leaf, `main` minus the union
of the leaves, and each leaf outside the union of the other leaves. Each closure is computed once. -/
elab "#r16_table " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R16Meet.repoThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R16Meet.repoThms env cb)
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
/-- `#r16_deps c`: the repository theorems cited directly in the proof of `c` (private ones included), each with its
closure size (w/o projections) and its own part (outside the union of the other direct citations); then `c` minus the
union. Closures are computed once per citation. -/
elab "#r16_deps " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R16Meet.repoThms env c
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
      sets := sets.push (OwnAbc.S07R16Meet.repoThmsOf env (OwnAbc.S07R16Meet.closureFrom env #[d] false))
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
/-- `#r16_beyond main leaf₁ …`: with V = the repository theorems reached by `main`'s statement vocabulary, the size of
closure(main) \ V, and for each leaf its size outside V and its own part outside V ∪ (the other leaves). -/
elab "#r16_beyond " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R16Meet.repoThms env ca
  let V := OwnAbc.S07R16Meet.vocabThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R16Meet.repoThms env cb)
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
/-- `#r16_against a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size and its size outside U.
Each closure is computed once (cached in a local map). -/
elab "#r16_against " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap NameSet := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let s := OwnAbc.S07R16Meet.repoThms env ca
    cache := cache.insert ca s
    for n in s do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let s := match cache.find? cb with
      | some s => s
      | none => OwnAbc.S07R16Meet.repoThms env cb
    cache := cache.insert cb s
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- Children of a constant in the closure walk (type and value constants; constructors are added by the caller). -/
def OwnAbc.S07R16Meet.childrenOf (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  return out

open Lean Meta Elab Command in
/-- `closureFrom` with a cache of the children of every constant visited (shared across the closures of one command). -/
def OwnAbc.S07R16Meet.closureC (env : Environment) (cache : NameMap (Array Name)) (start : Array Name) (ctors : Bool) :
    NameSet × NameMap (Array Name) := Id.run do
  let mut cache := cache
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R16Meet.walkable env n do continue
    let mut cs : Array Name := #[]
    match cache.find? n with
    | some v => cs := v
    | none =>
      cs := OwnAbc.S07R16Meet.childrenOf env n
      cache := cache.insert n cs
    for d in cs do
      unless seen.contains d do stack := stack.push d
    if ctors then
      if let some (.inductInfo iv) := env.find? n then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return (seen, cache)

open Lean Meta Elab Command in
/-- `#r16_rows c₁ c₂ …`: for each, closure size (w/o projections), the statement-vocabulary size, and the number beyond the
vocabulary; children are cached across the whole list. -/
elab "#r16_rows " ids:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let (cl, c1) := OwnAbc.S07R16Meet.closureC env cache #[c] false
    cache := c1
    let sa := OwnAbc.S07R16Meet.repoThmsOf env cl
    let some ci := env.find? c | continue
    let (vl, c2) := OwnAbc.S07R16Meet.closureC env cache ci.type.getUsedConstants true
    cache := c2
    let sb := OwnAbc.S07R16Meet.repoThmsOf env vl
    let mut k : Nat := 0
    for n in sa do
      unless sb.contains n do k := k + 1
    lines := lines.push s!"{c}: closure {sa.size}; vocabulary {sb.size}; beyond vocabulary {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r16_out a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size, its size outside U, and its vocabulary
size outside U (cached). -/
elab "#r16_out " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let (cl, c1) := OwnAbc.S07R16Meet.closureC env cache #[ca] false
    cache := c1
    for n in OwnAbc.S07R16Meet.repoThmsOf env cl do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let (cl, c1) := OwnAbc.S07R16Meet.closureC env cache #[cb] false
    cache := c1
    let s := OwnAbc.S07R16Meet.repoThmsOf env cl
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"


namespace OwnAbc.S07R16Meet
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms RealValuedLattice
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
noncomputable def phiLat (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) : ℝ :=
  ⨅ i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree},
    i.2.1.submonoidEndSupportMonomial Λ i.1 s z + radius z * √(rankDistance x (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2))
noncomputable def phiCone (s : OnePoint K) (z : M.F) (ξ : submonoidEnd Λ M) : ℝ :=
  L2Filtration.integratedDegree (phiLat s z) ξ
end OwnAbc.S07R16Meet

namespace OwnAbc.S07R16Meet
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms RealValuedLattice

/-! ## Round 8 chain (copied from `S07R8Phi/Phi.lean`, for the composite measurement) -/
section Metric

/-- **Ours** [`BiSupAddNonemptyIoiTheory.subBound_37`]. McShane's extension: a function on a family of points that is
`ρ`-Lipschitz (one-sided) extends to all of `X`, by `c(x) = inf_i (v_i + ρ(x, g_i))`. -/
theorem mcshane_of {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (tri : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (hv : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x => by
    obtain ⟨j⟩ := ‹Nonempty I›
    refine ⟨v j - ρ (g j) x, ?_⟩
    rintro _ ⟨i, rfl⟩
    linarith [hv j i, tri (g j) x (g i)]
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ (le_ciInf fun i => by linarith [hv j i]),
    fun x y => sub_le_comm.1 (le_ciInf fun i => ?_)⟩
  · exact (ciInf_le (bdd _) j).trans_eq (by rw [self, add_zero])
  · linarith [ciInf_le (bdd x) i, tri x y (g i)]

variable {L : Type*} [Lattice L] [RealValuedLattice L]

theorem rank_self_of (a : L) : rankDistance a a = 0 := by simp [rankDistance]

theorem rank_comm_of (a b : L) : rankDistance a b = rankDistance b a := by
  unfold rankDistance; rw [sup_comm, inf_comm]

/-- **Ours** [`RealValuedLattice.relBound_4`]: the valuation metric of a modular valuation satisfies the triangle
inequality (Birkhoff), from modularity and monotonicity (class fields only). -/
theorem rank_tri_of (a b c : L) : rankDistance a c ≤ rankDistance a b + rankDistance b c := by
  have mono : Monotone (val : L → ℝ) := RealValuedLattice.strict.monotone
  have h1 := RealValuedLattice.val_sup_add_val_inf (a ⊔ b) (b ⊔ c)
  have h2 := RealValuedLattice.val_sup_add_val_inf (a ⊓ b) (b ⊓ c)
  have m1 : val (a ⊔ c) ≤ val ((a ⊔ b) ⊔ (b ⊔ c)) :=
    mono (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have m2 : val b ≤ val ((a ⊔ b) ⊓ (b ⊔ c)) := mono (le_inf le_sup_right le_sup_left)
  have m3 : val ((a ⊓ b) ⊔ (b ⊓ c)) ≤ val b := mono (sup_le inf_le_right inf_le_left)
  have m4 : val ((a ⊓ b) ⊓ (b ⊓ c)) ≤ val (a ⊓ c) :=
    mono (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  simp only [rankDistance]
  linarith

theorem rank_nonneg_of (a b : L) : 0 ≤ rankDistance a b := by
  have := rank_tri_of a b a
  rw [rank_self_of, rank_comm_of b a] at this
  linarith

/-- **Ours** [`BiSupAddNonemptyIoiTheory.addBound_372`]: `√rankDistance` is a pseudo-metric. -/
theorem sqrt_tri_of (a b c : L) : √(rankDistance a c) ≤ √(rankDistance a b) + √(rankDistance b c) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (rank_tri_of a b c).trans ?_⟩
  rw [add_sq, Real.sq_sqrt (rank_nonneg_of a b), Real.sq_sqrt (rank_nonneg_of b c)]
  nlinarith [Real.sqrt_nonneg (rankDistance a b), Real.sqrt_nonneg (rankDistance b c)]

/-- **Ours** [`RealValuedLattice.addIdentity_27`]. -/
theorem rank_eq_of (a b : L) : rankDistance a b = val a + val b - 2 * val (a ⊓ b) := by
  have := RealValuedLattice.val_sup_add_val_inf a b
  unfold rankDistance; linarith

variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

theorem smul_zero_of (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← RadialMetricAction.zero_smul' (0 : X), ← mul_smul, mul_zero]

/-- **Ours** [`RadialMetricAction.valuationIdentity_3`]. -/
theorem radius_smul_of (a : ℝ≥0) (x : X) : radius (a • x) = a * radius x := by
  unfold radius; rw [← RadialMetricAction.dist_smul_eq_mul, smul_zero_of]

theorem dist_sq_of (x y : X) : dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * conePairing x y := by
  unfold conePairing; ring

end Metric
section Gen
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

omit [Infinite K] in
/-- **Ours** [`Frobenius.starPos`] (Mathlib only). -/
theorem qpos_of (Λ : Frobenius K) (f : ℕ) : 0 < Λ.Q f := by
  unfold Frobenius.Q; exact_mod_cast pow_pos Λ.q_pos f

/-- Compatibility of the finite-level values with the pseudo-metric `|z|·√rankDistance` on the generators
[`BiSupAddNonemptyIoiTheory.subLeGen`]. -/
def GenCompat (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) (s : OnePoint K) (z : M.F) : Prop :=
  ∀ (f g : ℕ) (𝔞 𝔟 : SaturatedFamily M) (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree),
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb))
/-- Lifting a generator to a higher Frobenius level, keeping the lattice element and the weight
[`BiSupAddNonemptyIoiTheory.exists_liftImpl`, degree part dropped]. -/
def Lifts (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ {f g : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree), f ≤ g → ∃ 𝔠, ∃ hc : 𝔠.HasFiniteDegree,
    submonoidEnd_2.gen Λ g 𝔠 hc = submonoidEnd_2.gen Λ f 𝔟 h ∧
      ∀ (s : OnePoint K) (z : M.F), 𝔠.submonoidEndSupportMonomial Λ g s z = 𝔟.submonoidEndSupportMonomial Λ f s z

/-- The compatibility at one level. -/
def SameLevel (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) (s : OnePoint K) (z : M.F) : Prop :=
  ∀ (F : ℕ) (𝔞 𝔟 : SaturatedFamily M) (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree),
    𝔞.submonoidEndSupportMonomial Λ F s z - 𝔟.submonoidEndSupportMonomial Λ F s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ F 𝔞 ha) (submonoidEnd_2.gen Λ F 𝔟 hb))

/-- **Ours** [`BiSupAddNonemptyIoiTheory.subLeGen`]: lift both generators to the common level `max f g`. -/
theorem genCompat_of (s : OnePoint K) (z : M.F) (lift : Lifts Λ M) (same : SameLevel Λ M s z) : GenCompat Λ M s z := by
  intro f g 𝔞 𝔟 ha hb
  obtain ⟨𝔞', ha', e₁, w₁⟩ := lift ha (le_max_left f g)
  obtain ⟨𝔟', hb', e₂, w₂⟩ := lift hb (le_max_right f g)
  rw [← w₁, ← w₂, ← e₁, ← e₂]
  exact same _ _ _ ha' hb'

/-- The saturated-family weight is `|z|·√(rank distance)`-Lipschitz at the matrices `toZeroMatrix t`
[`SaturatedFamily.subLeMatrix`]. -/
def SatFamLip (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (t : OnePoint K) (𝔞 𝔟 : SaturatedFamily M), 𝔞.HasFiniteDegree → 𝔟.HasFiniteDegree → ∀ z : M.F,
    𝔞.isIntegralToSubring (toZeroMatrix t) z - 𝔟.isIntegralToSubring (toZeroMatrix t) z ≤
      radius z * √(𝔞.rank + 𝔟.rank - 2 * (𝔞.degreeOfLeN 𝔟).rank)

/-- The generators' rank and meet [`submonoidEnd_2.genIdentity_7`, `submonoidEnd_2.genIdentity_2`]. -/
def GenLattice (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (F : ℕ) (𝔞 𝔟 : SaturatedFamily M) (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree),
    val (submonoidEnd_2.gen Λ F 𝔞 ha) = 𝔞.rank ∧ val (submonoidEnd_2.gen Λ F 𝔟 hb) = 𝔟.rank ∧
      val (submonoidEnd_2.gen Λ F 𝔞 ha ⊓ submonoidEnd_2.gen Λ F 𝔟 hb) = (𝔞.degreeOfLeN 𝔟).rank

/-- **Ours** (the same-level step inside `subLeGen`): divide the level-0 bound for `p^F z` by `p^F`. -/
theorem sameLevel_of (s : OnePoint K) (z : M.F) (lip : SatFamLip M) (lat : GenLattice Λ M) : SameLevel Λ M s z := by
  intro F 𝔞 𝔟 ha hb
  obtain ⟨v₁, v₂, v₃⟩ := lat F 𝔞 𝔟 ha hb
  have Q : (0 : ℝ) < Λ.Q F := NNReal.coe_pos.2 (qpos_of Λ F)
  have h := lip (Λ.down F s) 𝔞 𝔟 ha hb (Λ.Q F • z)
  rw [radius_smul_of] at h
  simp only [SaturatedFamily.submonoidEndSupportMonomial, ← sub_div]
  rw [div_le_iff₀' Q, rank_eq_of, v₁, v₂, v₃, ← mul_assoc]
  exact h

end Gen

section R8Extra
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
omit [Infinite K] in
/-- **Ours** [`LeOfTendstoOfTendstoSqueezeZeroTheory.addEqMul_6`] (Mathlib only). -/
theorem q_succ_of (Λ : Frobenius K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [Frobenius.Q, pow_succ']

theorem radius_nonneg_of {X : Type*} [MetricSpace X] [RadialMetricAction X] (x : X) : 0 ≤ radius x := by
  unfold radius; exact dist_nonneg

theorem pairing_comm_of {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : conePairing x y = conePairing y x := by
  unfold conePairing; rw [dist_comm, add_comm]


/-- The CAT(0) quadrilateral inequality (Reshetnyak) on the jet cones [`RadialMetricAction.matrixLeDist_3`]. -/
def Quad (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ) (x x' y y' : L2Filtration (M.Sub (Fin q))),
    conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y'

/-- The diagonal shifted embedding scales distances by `√q` [`distIdentity_40`]. -/
def Scale (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (z z' : M.F) (q : ℕ), dist (subInProof_25 z q) (subInProof_25 z' q) = √q * dist z z'
end R8Extra

section SubLeGen
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

omit [Infinite K] in
/-- **Ours** [`Frobenius.addIdentity_84`] (Mathlib only): `up₁ ∘ down_{f+1} = down_f`. -/
theorem up_down_of (Λ : Frobenius K) (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.down (f + 1) s) = Λ.down f s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ ((congrArg Λ.φ (Function.iterate_succ_apply' _ f a)).trans (Λ.φ.apply_symm_apply _))

omit [Infinite K] in
/-- **Ours** [`BiSupAddNonemptyIoiTheory.valueNeZero_4`] (Mathlib only). -/
theorem coords_ne_of (s : OnePoint K) : homogeneousCoords s ≠ 0 := by
  cases s <;> simp [homogeneousCoords]

omit [Infinite K] in
/-- **Ours** [`Frobenius.supportMonomialEq_2`] (Mathlib only). -/
theorem coords_up_of (Λ : Frobenius K) (s : OnePoint K) :
    homogeneousCoords (Λ.up 1 s) = (Λ.φ (homogeneousCoords s).1, Λ.φ (homogeneousCoords s).2) := by
  cases s <;> simp [homogeneousCoords, Frobenius.up]

/-- One Frobenius pullback of a saturated family multiplies its weight [`SaturatedFamily.pullEqMul`]:
`Φ_{F*𝔟}(s, p·z) = p·Φ_𝔟(F(s), z)`. -/
def PullWeight (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) (s : OnePoint K) (z : M.F),
    (𝔟.pull Λ).isIntegralToSubring (toZeroMatrix s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.isIntegralToSubring (toZeroMatrix (Λ.up 1 s)) z

/-- The pullback keeps finite degree [`SaturatedFamily.pullIdentity_2`, middle clause]. -/
def PullFin (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ 𝔟 : SaturatedFamily M, 𝔟.HasFiniteDegree → (𝔟.pull Λ).HasFiniteDegree

/-- The fibre of the pullback is the fibre at the Frobenius-moved point [`SaturatedFamily.pullIdentity_3`]. -/
def PullFib (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) (p : K × K), p ≠ 0 → (𝔟.pull Λ).fiber p = 𝔟.fiber (Λ.φ p.1, Λ.φ p.2)

omit [Infinite K] in
/-- **Ours** [`CofiniteLatticeTheory.pullIdentity_14`]: `(F*𝔟)` at level `f+1` is `𝔟` at level `f`, pointwise. -/
theorem pullAt_of (fib : PullFib Λ M) (𝔟 : SaturatedFamily M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := funext fun s => by
  unfold SaturatedFamily.at
  rw [fib _ _ (coords_ne_of _), ← coords_up_of, up_down_of]

omit [Infinite K] in
/-- **Ours** [`BiSupAddNonemptyIoiTheory.pullIdentity_7`]: the generator weight is unchanged by one lift. -/
theorem pullWeight_of (pw : PullWeight Λ M) (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).submonoidEndSupportMonomial Λ (f + 1) s z = 𝔟.submonoidEndSupportMonomial Λ f s z := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  unfold SaturatedFamily.submonoidEndSupportMonomial
  rw [q_succ_of, mul_smul, pw,
    up_down_of, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

/-- **Ours** [`BiSupAddNonemptyIoiTheory.exists_liftImpl`, degree clause dropped]: lift a generator from level `f` to
any level `g ≥ f` by iterated Frobenius pullback, keeping the lattice element and the weight. -/
theorem lifts_of (fin : PullFin Λ M) (fib : PullFib Λ M) (pw : PullWeight Λ M) : Lifts Λ M := by
  intro f g 𝔟 h hfg
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl, fun _ _ => rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e, w⟩ := ih
    exact ⟨𝔠.pull Λ, fin 𝔠 hc, (Subtype.ext (pullAt_of fib 𝔠 _)).trans e, fun s z => (pullWeight_of pw 𝔠 _ s z).trans (w s z)⟩

/-- The `q`-jet approximation of a family weight [`SaturatedFamily.tendstoGtMatrix_3`]:
`Φ_𝔟(g, z) = lim_q (⟨Z_q z, 1_{S_q 𝔟}⟩ − ⟨Z_q 0, 1_{S_q 𝔟}⟩)/q`. -/
def FamQLim (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F),
    Tendsto (fun q : ℕ => 𝔟.matrixInProof_209 g z q / q) atTop (𝓝 (𝔟.isIntegralToSubring g z))

/-- One-step filtrations pair by the rank of the meet [`L2Filtration.matrixIdentity_29`], on the jet lattices. -/
def OneStepPair (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ) (S T : M.Sub (Fin q)),
    conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T)

/-- The jet module has rank `q·rank` and is monotone in the family [`(constIdentityMulIdentityGt hg q).val_eq`,
`.mono` ← `SaturatedFamily.mulIdentity_17`, `iSupMonoSubmoduleSystemLe_2`]. -/
def JetRank (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ),
    (∀ 𝔟 : SaturatedFamily M, val (𝔟.supportMemIdeal g q) = q * 𝔟.rank) ∧
      Monotone fun 𝔟 : SaturatedFamily M => 𝔟.supportMemIdeal g q

/-- The meet of two families lies below each [`SaturatedFamily.infLeLeftInfLeRightLe`, `infLeRightInfEqLeftLe`]. -/
def MeetLe (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ 𝔞 𝔟 : SaturatedFamily M, 𝔞.degreeOfLeN 𝔟 ≤ 𝔞 ∧ 𝔞.degreeOfLeN 𝔟 ≤ 𝔟

/-- **Ours** [`SaturatedFamily.subLeMatrix`]: the family weight is `|z|·√(rank distance)`-Lipschitz, as the `q → ∞`
limit of the CAT(0) quadrilateral inequality between the diagonal jets `Z_q z, Z_q 0` and the one-step jet filtrations
`1_{S_q 𝔞}, 1_{S_q 𝔟}`, whose distance is at most `√q·√(rk 𝔞 + rk 𝔟 − 2 rk(𝔞 ∧ 𝔟))`. -/
theorem famLip_of (lim : FamQLim M) (quad : Quad M) (scale : Scale M) (pair : OneStepPair M) (jet : JetRank M)
    (meet : MeetLe M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔞 𝔟 : SaturatedFamily M) (z : M.F) :
    𝔞.isIntegralToSubring g z - 𝔟.isIntegralToSubring g z ≤ radius z * √(𝔞.rank + 𝔟.rank - 2 * (𝔞.degreeOfLeN 𝔟).rank) := by
  set R := 𝔞.rank + 𝔟.rank - 2 * (𝔞.degreeOfLeN 𝔟).rank
  have lu : Tendsto (fun q : ℕ => (𝔞.matrixInProof_209 g z q - 𝔟.matrixInProof_209 g z q) / q) atTop
      (𝓝 (𝔞.isIntegralToSubring g z - 𝔟.isIntegralToSubring g z)) := by
    simpa only [sub_div] using (lim 𝔞 hg z).sub (lim 𝔟 hg z)
  have lv : Tendsto (fun q : ℕ => (q : ℝ) * (radius z * √R) / q) atTop (𝓝 (radius z * √R)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    rw [mul_div_cancel_left₀ _ (by positivity)]
  refine le_of_tendsto_of_tendsto' lu lv fun q => div_le_div_of_nonneg_right ?_ q.cast_nonneg
  obtain ⟨rk, mono⟩ := jet hg q
  have self : ∀ S : M.Sub (Fin q), radius (L2Filtration.ofLatticeElement S) ^ 2 = val S := fun S => by
    have := pair q S S
    rw [inf_idem] at this
    rw [← this]; simp [conePairing]
  have hmeet : (q : ℝ) * (𝔞.degreeOfLeN 𝔟).rank ≤ val (𝔞.supportMemIdeal g q ⊓ 𝔟.supportMemIdeal g q) := by
    rw [← rk]
    exact RealValuedLattice.strict.monotone (le_inf (mono (meet 𝔞 𝔟).1) (mono (meet 𝔞 𝔟).2))
  have d : dist (L2Filtration.ofLatticeElement (𝔞.supportMemIdeal g q)) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) ≤
      √q * √R := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_of, self, self, pair, rk, rk]
    linarith
  have h := quad q (subInProof_25 z q) (subInProof_25 0 q) (L2Filtration.ofLatticeElement (𝔞.supportMemIdeal g q))
    (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q))
  rw [scale] at h
  have hz : 0 ≤ √(q : ℝ) * dist z 0 := mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
  have h2 := h.trans (mul_le_mul_of_nonneg_left d hz)
  have sq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt q.cast_nonneg
  have e : √(q : ℝ) * dist z 0 * (√(q : ℝ) * √R) = q * (radius z * √R) := by
    unfold radius
    linear_combination (dist z 0 * √R) * sq
  simp only [SaturatedFamily.matrixInProof_209]
  linarith

/-- `toZeroMatrix t` is invertible [`BiSupAddNonemptyIoiTheory.matrixNeZero_4`]. -/
def ToZeroDet (K : Type) [Field K] : Prop := ∀ t : OnePoint K, (toZeroMatrix t).det ≠ 0

/-- **Ours**: the hypothesis `SatFamLip` of `sameLevel_of` from the jet layer. -/
theorem satFamLip_of (lim : FamQLim M) (quad : Quad M) (scale : Scale M) (pair : OneStepPair M) (jet : JetRank M)
    (meet : MeetLe M) (det : ToZeroDet K) : SatFamLip M := fun t 𝔞 𝔟 _ _ z =>
  famLip_of lim quad scale pair jet meet (det t) 𝔞 𝔟 z

/-- **Ours** [`BiSupAddNonemptyIoiTheory.subLeGen`], whole: lifting (`lifts_of`) + same level (`sameLevel_of`) + the
jet layer (`famLip_of`). -/
theorem subLeGen_of (fin : PullFin Λ M) (fib : PullFib Λ M) (pw : PullWeight Λ M) (lim : FamQLim M) (quad : Quad M)
    (scale : Scale M) (pair : OneStepPair M) (jet : JetRank M) (meet : MeetLe M) (det : ToZeroDet K) (lat : GenLattice Λ M)
    (s : OnePoint K) (z : M.F) : GenCompat Λ M s z :=
  genCompat_of s z (lifts_of fin fib pw) (sameLevel_of s z (satFamLip_of lim quad scale pair jet meet det) lat)

/-- Vocabulary anchors (for measurement only): the lattice of perfected subsheaves with its metric, the generators and
their weights, and the cone. -/
theorem voc_lattice (x y : submonoidEnd_2 Λ M) : rankDistance x y = rankDistance x y := rfl
theorem voc_gen (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : submonoidEnd_2.gen Λ f 𝔟 h = submonoidEnd_2.gen Λ f 𝔟 h := rfl
theorem voc_weight (f : ℕ) (𝔟 : SaturatedFamily M) (s : OnePoint K) (z : M.F) :
    𝔟.submonoidEndSupportMonomial Λ f s z = 𝔟.submonoidEndSupportMonomial Λ f s z := rfl
theorem voc_cone (ξ : submonoidEnd Λ M) : dist ξ ξ = dist ξ ξ := rfl
theorem voc_phi (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) : phiLat s z x = phiLat s z x := rfl
theorem voc_phiCone (s : OnePoint K) (z : M.F) (ξ : submonoidEnd Λ M) : phiCone s z ξ = phiCone s z ξ := rfl
theorem voc_release (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) :
    submonoidEnd_2.isIntegralToSubring s z x = submonoidEnd_2.isIntegralToSubring s z x := rfl
theorem voc_releaseCone (s : OnePoint K) (z : M.F) (ξ : submonoidEnd Λ M) :
    submonoidEnd.isIntegralToSubring s z ξ = submonoidEnd.isIntegralToSubring s z ξ := rfl

end SubLeGen

section JetLimit
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [release private `tendstoGtAtTop_71`] (Mathlib only): an eventually arithmetic sequence has `c_q/q → m`. -/
theorem arith_lim_of {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N - N * m + q * m := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => ring
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).add_const m
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with q hq h0
  have : (q : ℝ) ≠ 0 := by positivity
  rw [lin q hq]
  field_simp

/-- **Ours** [release private `existsTendstoAtTop_2`] (Mathlib only): uniformly approximable by convergent sequences
implies convergent. -/
theorem approx_lim_of {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, lim, app⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h₁ := abs_le.1 (app q)
  have h₂ := abs_le.1 (app N)
  have h₃ := abs_lt.1 (hN q hq)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

/-- Jet stabilisation [`SaturatedFamily.matrixIdentity_699`]: for data with steps in `[−R, R]`, the jet pairing
sequence is arithmetic from `q = 2R` on. -/
def JetArith (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ}, z.LowStepFtopData R →
    ∃ C : ℝ, ∀ q ≥ 2 * R, 𝔟.matrixInProof_209 g z (q + 1) = 𝔟.matrixInProof_209 g z q + C

/-- Truncations have bounded steps [`L2Filtration.lowIteEqLeft`] and converge [`L2Filtration.tendstoGtDist_2`]. -/
def TruncData (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ z : M.F, (∀ n : ℕ, (L2Filtration.truncate (n : ℝ≥0) z).LowStepFtopData (n : ℝ)) ∧
    Tendsto (fun n : ℕ => dist z (L2Filtration.truncate (n : ℝ≥0) z)) atTop (𝓝 0)

/-- **Ours** [`RadialMetricAction.matrixLeDist_2`, on the jet cones]: `|⟨x,y⟩ − ⟨x,y'⟩| ≤ |x|·d(y,y')`, from the
quadrilateral inequality with `x' = 0`. -/
theorem pairLip_of (quad : Quad M) (q : ℕ) (x y y' : L2Filtration (M.Sub (Fin q))) :
    |conePairing x y - conePairing x y'| ≤ radius x * dist y y' := by
  have z0 : ∀ w : L2Filtration (M.Sub (Fin q)), conePairing 0 w = 0 := fun w => by
    unfold conePairing radius; rw [dist_self, dist_comm]; ring
  have h₁ := quad q x 0 y y'
  have h₂ := quad q x 0 y' y
  rw [z0, z0] at h₁ h₂
  have r : dist x 0 = radius x := rfl
  rw [r] at h₁ h₂
  rw [dist_comm y' y] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **Ours** [`SaturatedFamily.matrixDist`]: the normalised jet pairing is `√rk`-Lipschitz in the data, uniformly in `q`. -/
theorem jetLip_of (quad : Quad M) (scale : Scale M) (pair : OneStepPair M) (jet : JetRank M)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (z z' : M.F) (q : ℕ) :
    |𝔟.matrixInProof_209 g z q / q - 𝔟.matrixInProof_209 g z' q / q| ≤ √𝔟.rank * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Nat.cast_zero, div_zero, sub_zero, abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := pairLip_of quad q (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) (subInProof_25 z q) (subInProof_25 z' q)
  have rad : radius (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) = √q * √𝔟.rank := by
    have := pair q (𝔟.supportMemIdeal g q) (𝔟.supportMemIdeal g q)
    rw [inf_idem, (jet hg q).1] at this
    have sq : radius (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) ^ 2 = q * 𝔟.rank := by
      rw [← this]; simp [conePairing]
    rw [← Real.sqrt_mul hq'.le, ← sq, Real.sqrt_sq (radius_nonneg_of _)]
  rw [rad, scale] at h
  have e : √(q : ℝ) * √𝔟.rank * (√q * dist z z') = q * (√𝔟.rank * dist z z') := by
    linear_combination (√𝔟.rank * dist z z') * Real.mul_self_sqrt hq'.le
  rw [e] at h
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀' hq']
  simp only [SaturatedFamily.matrixInProof_209, sub_sub_sub_cancel_right]
  rwa [pairing_comm_of (subInProof_25 z q), pairing_comm_of (subInProof_25 z' q)]

/-- **Ours** [`SaturatedFamily.tendstoGtMatrix_3`]: the jet limit defining the family weight exists. For truncated data
the jet sequence is eventually arithmetic; general data are uniformly approximated by truncations (`jetLip_of`). -/
theorem famQLim_of (arith : JetArith M) (trunc : TruncData M) (quad : Quad M) (scale : Scale M) (pair : OneStepPair M)
    (jet : JetRank M) : FamQLim M := by
  intro 𝔟 g hg z
  refine tendsto_nhds_limUnder (approx_lim_of fun ε hε => ?_)
  have lim := ((trunc z).2).const_mul √𝔟.rank
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  obtain ⟨C, hC⟩ := arith 𝔟 hg ((trunc z).1 n)
  exact ⟨_, _, arith_lim_of hC, fun q => (jetLip_of quad scale pair jet hg 𝔟 _ _ q).trans hn.le⟩

/-- Jets of the pullback at order `p·m` [`SaturatedFamily.pullEqMatrix`]. -/
def PullJet (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) (s : OnePoint K) (m : ℕ) (z : M.F),
    (𝔟.pull Λ).matrixInProof_209 (toZeroMatrix s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.matrixInProof_209 (toZeroMatrix (Λ.up 1 s)) z m)

/-- **Ours** [`SaturatedFamily.pullEqMul`]: the pullback weight, from the jets of the pullback and uniqueness of limits. -/
theorem pullWeight_of_jets (lim : FamQLim M) (pj : PullJet Λ M) (det : ToZeroDet K) : PullWeight Λ M := by
  intro 𝔟 s z
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((lim (𝔟.pull Λ) (det s) _).comp (tendsto_id.const_mul_atTop' Λ.q_pos)))
    (((lim 𝔟 (det _) z).const_mul _).congr fun m => ?_)
  rw [Function.comp_apply, id, pj, Nat.cast_mul, mul_div_mul_left _ _ hq, mul_div_assoc]

/-- **Ours** [`BiSupAddNonemptyIoiTheory.subLeGen`], deepest: the jet layer below `FamQLim` and `PullWeight`. -/
theorem subLeGen_deep_of (fin : PullFin Λ M) (fib : PullFib Λ M) (pj : PullJet Λ M) (arith : JetArith M) (trunc : TruncData M)
    (quad : Quad M) (scale : Scale M) (pair : OneStepPair M) (jet : JetRank M) (meet : MeetLe M) (det : ToZeroDet K)
    (lat : GenLattice Λ M) (s : OnePoint K) (z : M.F) : GenCompat Λ M s z :=
  have lim := famQLim_of arith trunc quad scale pair jet
  subLeGen_of fin fib (pullWeight_of_jets lim pj det) lim quad scale pair jet meet det lat s z

end JetLimit

section ImportedR8
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
theorem genLattice_imported : GenLattice Λ M := fun F 𝔞 𝔟 ha hb =>
  ⟨submonoidEnd_2.genIdentity_7 F 𝔞 ha, submonoidEnd_2.genIdentity_7 F 𝔟 hb, by
    rw [← submonoidEnd_2.genIdentity_2 F ha hb, submonoidEnd_2.genIdentity_7]⟩
theorem quad_imported : Quad M := fun _ x x' y y' => RadialMetricAction.matrixLeDist_3 x x' y y'
theorem scale_imported : Scale M := fun z z' q => distIdentity_40 z z' q
theorem pullFin_imported : PullFin Λ M := fun 𝔟 h => (𝔟.pullIdentity_2 Λ).2.1.2 h
theorem pullFib_imported : PullFib Λ M := fun 𝔟 p hp => 𝔟.pullIdentity_3 Λ p hp
theorem pullWeight_imported : PullWeight Λ M := fun 𝔟 s z => 𝔟.pullEqMul Λ s z
theorem famQLim_imported : FamQLim M := fun 𝔟 _ hg z => 𝔟.tendstoGtMatrix_3 hg z
theorem oneStepPair_imported : OneStepPair M := fun _ S T => L2Filtration.matrixIdentity_29 S T
theorem jetRank_imported : JetRank M := fun hg q =>
  ⟨(constIdentityMulIdentityGt hg q).val_eq, (constIdentityMulIdentityGt hg q).mono⟩
theorem meetLe_imported : MeetLe M := fun 𝔞 𝔟 => ⟨𝔞.infLeLeftInfLeRightLe 𝔟, 𝔞.infLeRightInfEqLeftLe 𝔟⟩
theorem toZeroDet_imported : ToZeroDet K := fun t => BiSupAddNonemptyIoiTheory.matrixNeZero_4 t
theorem jetArith_imported : JetArith M := fun 𝔟 _ hg _ _ hz => ⟨_, fun q hq => 𝔟.matrixIdentity_699 hg hz hq⟩
theorem truncData_imported : TruncData M := fun z => ⟨fun n => L2Filtration.lowIteEqLeft z n, L2Filtration.tendstoGtDist_2 z⟩
theorem pullJet_imported : PullJet Λ M := fun 𝔟 s m z => 𝔟.pullEqMatrix Λ s m z
theorem famQLim_deep : FamQLim M :=
  famQLim_of jetArith_imported truncData_imported quad_imported scale_imported oneStepPair_imported jetRank_imported
theorem compat_deep : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_deep_of pullFin_imported pullFib_imported pullJet_imported jetArith_imported truncData_imported quad_imported
    scale_imported oneStepPair_imported jetRank_imported meetLe_imported toZeroDet_imported genLattice_imported
theorem subLeGen_deep {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  compat_deep s z f g 𝔞 𝔟 ha hb
theorem famLip_deep {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔞 𝔟 : SaturatedFamily M) (z : M.F) :
    𝔞.isIntegralToSubring g z - 𝔟.isIntegralToSubring g z ≤ radius z * √(𝔞.rank + 𝔟.rank - 2 * (𝔞.degreeOfLeN 𝔟).rank) :=
  famLip_of famQLim_deep quad_imported scale_imported oneStepPair_imported jetRank_imported meetLe_imported hg 𝔞 𝔟 z
end ImportedR8

section Stab
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- One more jet order with the top constraint free adds one copy of the rank [`SaturatedFamily.addIdentity_212`]. -/
def TruncTop (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ {q : ℕ} {X : ℕ → M.Sub Unit},
    X q = ⊤ → 𝔟.truncInProof g (q + 1) X = 𝔟.truncInProof g q X + 𝔟.rank

/-- A zero constraint in order 0 shifts the jet count by one order [`SaturatedFamily.addIdentity_150`]. -/
def TruncShift (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ {q : ℕ} {X : ℕ → M.Sub Unit},
    X 0 = ⊥ → 𝔟.truncInProof g (q + 1) X = 𝔟.truncInProof g q fun i => X (i + 1)

/-- Order-0 jets are trivial [`SaturatedFamily.valueEqZero_173`]. -/
def TruncZero (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit), 𝔟.truncInProof g 0 X = 0

/-- The jet pairing as a step integral [`SaturatedFamily.integrableEqStep_2`]. -/
def JetIntForm (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ),
    𝔟.matrixInProof_209 g z q = ∫ a, (𝔟.stepInProof_5 g q z a - 𝔟.stepInProof_5 g q 0 a)

/-- Integrability of the step difference [`SaturatedFamily.integrableGtStep_11`]. -/
def JetIntegrable (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F),
    Integrable fun a => 𝔟.stepInProof_5 g q z a - 𝔟.stepInProof_5 g q z' a

/-- **Ours** [release private `integralIdentity_26`] (Mathlib only): inserting one unit interval into an integral. -/
theorem integral_shift_of {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := funext fun a => by
    rcases le_or_gt a R with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa using h), low a h, add_zero]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa using h), high a h, zero_add]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self ((Set.Ioi (R - 1)).indicator f) 1, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

/-- **Ours** [`SaturatedFamily.addIdentity_177`]: free top constraints add `n` copies of the rank. -/
theorem truncTopN_of (top : TruncTop M) (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.truncInProof g (q + n) X = 𝔟.truncInProof g q X + n * 𝔟.rank := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, top 𝔟 hg (h _ (by omega)), ih]; push_cast; ring

/-- **Ours** [`SaturatedFamily.addIdentity_246`]: `n` zero constraints at the bottom shift by `n` orders. -/
theorem truncShiftN_of (sh : TruncShift M) (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.truncInProof g (q + n) X = 𝔟.truncInProof g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, sh 𝔟 hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    rfl

/-- **Ours** [`SaturatedFamily.stepIdentity_78`]: in the top range every extra jet order adds the rank. -/
theorem stepHigh_of (top : TruncTop M) (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {z : M.F} {R : ℝ} (hz : z.LowStepFtopData R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.stepInProof_5 g (q + n) z a = 𝔟.stepInProof_5 g q z a + n * 𝔟.rank :=
  truncTopN_of top 𝔟 hg (fun i hi => hz.low _ (by linarith [(Nat.cast_le (α := ℝ)).2 hi])) n

/-- **Ours** [`SaturatedFamily.stepIdentity_72`]: in the bottom range one extra jet order is a unit shift. -/
theorem stepLow_of (sh : TruncShift M) (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {z : M.F} {R : ℝ} (hz : z.LowStepFtopData R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.stepInProof_5 g (q + 1) z a = 𝔟.stepInProof_5 g q z (a - 1) := by
  change 𝔟.truncInProof g (q + 1) (fun i => z.step (a - i)) = 𝔟.truncInProof g q (fun i => z.step (a - 1 - i))
  rw [sh 𝔟 hg (hz.high _ (by simpa using h))]
  simp only [Nat.cast_succ, sub_sub, add_comm]

/-- **Ours** (Mathlib only): the steps of the zero filtration. -/
theorem zero_top_of {a : ℝ} (h : a ≤ 0) : (0 : M.F).step a = ⊤ := ite_eq_left h
theorem zero_bot_of {a : ℝ} (h : 0 < a) : (0 : M.F).step a = ⊥ := ite_eq_right h.not_ge
theorem zero_low_of {R : ℝ} (hR : 0 ≤ R) : (0 : M.F).LowStepFtopData R :=
  ⟨fun _ ha => zero_top_of (by linarith), fun _ ha => zero_bot_of (by linarith)⟩

/-- **Ours** [`SaturatedFamily.stepEqMul`]: the zero datum at order `2R` on `(R−1, R]` counts `R` copies of the rank. -/
theorem stepZero_of (top : TruncTop M) (sh : TruncShift M) (zero : TruncZero M) (𝔟 : SaturatedFamily M)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) :
    𝔟.stepInProof_5 g (2 * R) 0 a = R * 𝔟.rank := by
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    have : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
    exact zero_bot_of (by linarith [h.1])
  have tp := truncTopN_of top 𝔟 hg (q := 0) (X := fun i => (0 : M.F).step (a - (i + R : ℕ)))
    (fun i _ => zero_top_of (by push_cast; linarith [h.2, i.cast_nonneg (α := ℝ)])) R
  rw [zero, zero_add, zero_add] at tp
  change 𝔟.truncInProof g (2 * R) (fun i => (0 : M.F).step (a - i)) = _
  rw [two_mul, truncShiftN_of sh 𝔟 hg R bot, tp]

/-- **Ours** [`SaturatedFamily.matrixIdentity_699`]: jet stabilisation. For data with steps in `[−R, R]` and `q ≥ 2R`, one
more jet order adds the fixed amount `∫_{R−1}^{R} (step_{2R}(z) − R·rk)`. -/
theorem matrixIdentity_699_of (top : TruncTop M) (sh : TruncShift M) (zero : TruncZero M) (intF : JetIntForm M)
    (integ : JetIntegrable M) (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ}
    (hz : z.LowStepFtopData R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.matrixInProof_209 g z (q + 1) =
      𝔟.matrixInProof_209 g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.stepInProof_5 g (2 * R) z a - R * 𝔟.rank) := by
  have h0 : (0 : M.F).LowStepFtopData R := zero_low_of R.cast_nonneg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [intF, intF, integral_shift_of (integ 𝔟 g (2 * R + n) z 0) R]
  · congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ha
    have le : a ≤ (2 * R : ℕ) - R := by push_cast; linarith [ha.2]
    rw [stepHigh_of top 𝔟 hg hz le, stepHigh_of top 𝔟 hg h0 le, stepZero_of top sh zero 𝔟 hg ha]
    ring
  · intro a ha
    have le : a ≤ (2 * R + n : ℕ) - R := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [stepHigh_of top 𝔟 hg hz le, stepHigh_of top 𝔟 hg h0 le]
    ring
  · intro a ha
    rw [stepLow_of sh 𝔟 hg hz _ ha, stepLow_of sh 𝔟 hg h0 _ ha]


/-- **Ours**: round 8's hypothesis `JetArith` from the jet-count recursions. -/
theorem jetArith_of (top : TruncTop M) (sh : TruncShift M) (zero : TruncZero M) (intF : JetIntForm M)
    (integ : JetIntegrable M) : JetArith M := fun 𝔟 _ hg _ _ hz =>
  ⟨_, fun _ hq => matrixIdentity_699_of top sh zero intF integ 𝔟 hg hz hq⟩

/-! ### The step integral (the L² calculus on the jet cones) -/

/-- The pairing with a one-step filtration is a step integral [`L2Filtration.stepIdentity_3`], on the jet lattices. -/
def PairStep (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ) (S : M.Sub (Fin q)) (x : L2Filtration (M.Sub (Fin q))),
    conePairing (L2Filtration.ofLatticeElement S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0)

/-- The step integrand of a jet module against a diagonal jet is integrable [`L2Filtration.integrableGtStep` at
`subInProof_25 z q`]. -/
def JetStepInt (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ) (S : M.Sub (Fin q)) (z : M.F),
    Integrable fun a => val (S ⊓ piSubspace fun i : Fin q => z.step (a - (i : ℕ))) - if a ≤ 0 then val S else 0

/-- **Ours** [`SaturatedFamily.integrableGtStep_11`]. -/
theorem jetIntegrable_of (si : JetStepInt M) : JetIntegrable M := fun 𝔟 g q z z' => by
  have := (si q (𝔟.supportMemIdeal g q) z).sub (si q (𝔟.supportMemIdeal g q) z')
  exact this.congr (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

/-- **Ours** [`SaturatedFamily.matrixEqStep`, `SaturatedFamily.integrableEqStep_2`]. -/
theorem jetIntForm_of (ps : PairStep M) (si : JetStepInt M) : JetIntForm M := fun 𝔟 g z q => by
  change conePairing (subInProof_25 z q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) -
    conePairing (subInProof_25 (0 : M.F) q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) = _
  rw [pairing_comm_of (subInProof_25 z q), pairing_comm_of (subInProof_25 (0 : M.F) q), ps, ps]
  refine (integral_sub (si _ _ z) (si _ _ 0)).symm.trans ?_
  exact integral_congr_ae (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

/-! ### The jet-count recursions from the jet modules -/

/-- Jet modules truncate onto lower orders [`SaturatedFamily.truncIdentity`]. -/
def JetTrunc (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ {q q' : ℕ}, q ≤ q' →
    (𝔟.supportMemIdeal g q').map (trunc K q q') = 𝔟.supportMemIdeal g q

/-- Multiplication by the local parameter: jets of order `q + i` divisible by `X^i` are `X^i` times jets of order `q`
[`SaturatedFamily.comapSubmoduleIdentity_12`]. -/
def JetShift (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ q i : ℕ,
    (𝔟.supportMemIdeal g (q + i)).comap (polyMulMatrix (Polynomial.X ^ i) q (q + i)) = 𝔟.supportMemIdeal g q

/-- The jet module has rank `q·rk` [`SaturatedFamily.mulIdentity_17`]. -/
def JetRk (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ q : ℕ,
    FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal g q) = q * 𝔟.rank

/-- Rank–nullity for the truncation `Fin (q+1) → Fin q` [`FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker`]. -/
def TruncNullity (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ) (A : M.Sub (Fin (q + 1))), FiniteMassSubmoduleSystem.rank A =
    FiniteMassSubmoduleSystem.rank (A.map (trunc K q (q + 1))) +
      FiniteMassSubmoduleSystem.rank (A ⊓ SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (trunc K q (q + 1)) ⊥)

/-- The projection formula `(A ⊓ t⁻¹B)·t = A·t ⊓ B` [`SubmoduleSystem.Sub.comapSubmoduleIdentity_2`]. -/
def ProjFormula (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q q' : ℕ) (t : Matrix (Fin q) (Fin q') K) (A : M.Sub (Fin q')) (B : M.Sub (Fin q)), (A ⊓ B.comap t).map t = A.map t ⊓ B

/-- Pull-back along a matrix is monotone [`SubmoduleSystem.Sub.monotoneSetoid`]. -/
def ComapMono (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q q' : ℕ) (t : Matrix (Fin q) (Fin q') K) {A B : M.Sub (Fin q)}, A ≤ B → A.comap t ≤ B.comap t

/-- A free top constraint is the truncation preimage (the membership computation in `addIdentity_212`). -/
def TruncPi (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ) (X : ℕ → M.Sub Unit), X q = ⊤ →
    (piSubspace fun i : Fin (q + 1) => X i) = (piSubspace fun i : Fin q => X i).comap (trunc K q (q + 1))

/-- A zero bottom constraint is the image of multiplication by `X` (the membership computation in `addIdentity_150`). -/
def ShiftPi (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ) (X : ℕ → M.Sub Unit), X 0 = ⊥ →
    (piSubspace fun i : Fin (q + 1) => X i) = (piSubspace fun i : Fin q => X (i + 1)).map (polyMulMatrix (Polynomial.X ^ 1) q (q + 1))

/-- Multiplication by `X` is injective on jets [`FiniteMassSubmoduleSystem.subInfBotEq` ∘ `submoduleSystemSub_5`]. -/
def MulRank (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ) (A : M.Sub (Fin q)),
    FiniteMassSubmoduleSystem.rank (A.map (polyMulMatrix (Polynomial.X ^ 1 : Polynomial K) q (q + 1))) = FiniteMassSubmoduleSystem.rank A

/-- Rank vanishes on order-0 jets [`SubmoduleSystem.sIdentity_2`, `rank_bot`]. -/
def RankZero (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ A : M.Sub (Fin 0), FiniteMassSubmoduleSystem.rank A = 0

/-- **Ours** [`SaturatedFamily.addIdentity_212`]: the kernel of truncation `S_{q+1} → S_q` has rank exactly `rk 𝔟`
(surjectivity + the rank count `(q+1)·rk − q·rk`), and it sits in the free top coordinate. -/
theorem truncTop_of (rk : JetRk M) (tr : JetTrunc M) (nul : TruncNullity M) (proj : ProjFormula M) (mono : ComapMono M)
    (pi : TruncPi M) : TruncTop M := by
  intro 𝔟 g hg q X h
  have k := nul q (𝔟.supportMemIdeal g (q + 1))
  rw [tr 𝔟 hg q.le_succ, rk 𝔟 hg, rk 𝔟 hg] at k
  change FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal g (q + 1) ⊓ piSubspace fun i : Fin (q + 1) => X i) =
    FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal g q ⊓ piSubspace fun i : Fin q => X i) + 𝔟.rank
  rw [nul q, pi q X h, proj, tr 𝔟 hg q.le_succ, inf_assoc, inf_eq_right.2 (mono _ _ _ bot_le)]
  push_cast at k
  linarith

/-- **Ours** [`SaturatedFamily.addIdentity_150`]: jets with vanishing constant term are `X` times jets of one order less. -/
theorem truncShift_of (sh : JetShift M) (proj : ProjFormula M) (mr : MulRank M) (pi : ShiftPi M) : TruncShift M := by
  intro 𝔟 g hg q X h
  change FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal g (q + 1) ⊓ piSubspace fun i : Fin (q + 1) => X i) =
    FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal g q ⊓ piSubspace fun i : Fin q => X (i + 1))
  rw [← mr q (𝔟.supportMemIdeal g q ⊓ _), ← sh 𝔟 hg q 1, inf_comm (SubmoduleSystem.Sub.comap _ _), proj, inf_comm,
    ← pi q X h]

/-- **Ours** [`SaturatedFamily.valueEqZero_173`]. -/
theorem truncZero_of (rz : RankZero M) : TruncZero M := fun 𝔟 g X => rz _

end Stab

/-! ## Part 2: the jet modules through the chart (jet rank, truncation, shift) -/
section Chart
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open ComapEqTruncTheory

/-- The chart: the jets of `𝔟` at `g` are the standard jets (at `x = 0`) of a saturated family of the same rank
[`ComapEqTruncTheory.chartImpl`, `elimIdentity_2` (rfl), `chartIdentity_4`]. -/
def ChartFam (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 →
    ∃ 𝔠 : SaturatedFamily M, 𝔠.rank = 𝔟.rank ∧ ∀ q, 𝔟.supportMemIdeal g q = evalEqZero_34 𝔠 q

/-- Standard jets have rank `q·rk` [`ComapEqTruncTheory.mulIdentity_670`]. -/
def StdRk (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔠 : SaturatedFamily M) (q : ℕ), FiniteMassSubmoduleSystem.rank (evalEqZero_34 𝔠 q) = q * 𝔠.rank

/-- Standard jets truncate onto lower orders [`ComapEqTruncTheory.truncIdentity_6`]. -/
def StdTrunc (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔠 : SaturatedFamily M) {q q' : ℕ}, q ≤ q' → (evalEqZero_34 𝔠 q').map (trunc K q q') = evalEqZero_34 𝔠 q

/-- Standard jets divisible by `X^i` [`ComapEqTruncTheory.comapSubmoduleIdentity_45`]. -/
def StdShift (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔠 : SaturatedFamily M) (q i : ℕ),
    (evalEqZero_34 𝔠 (q + i)).comap (polyMulMatrix (Polynomial.X ^ i) q (q + i)) = evalEqZero_34 𝔠 q

/-- **Ours** [`ComapEqTruncTheory.mulIdentity_17`]. -/
theorem jetRk_of (ch : ChartFam M) (sr : StdRk M) : JetRk M := fun 𝔟 _ hg q => by
  obtain ⟨𝔠, r, e⟩ := ch 𝔟 hg
  rw [e, sr, r]

/-- **Ours** [`SaturatedFamily.truncIdentity`]. -/
theorem jetTrunc_of (ch : ChartFam M) (st : StdTrunc M) : JetTrunc M := fun 𝔟 _ hg _ _ h => by
  obtain ⟨𝔠, -, e⟩ := ch 𝔟 hg
  rw [e, e, st 𝔠 h]

/-- **Ours** [`SaturatedFamily.comapSubmoduleIdentity_12`]. -/
theorem jetShift_of (ch : ChartFam M) (ss : StdShift M) : JetShift M := fun 𝔟 _ hg q i => by
  obtain ⟨𝔠, -, e⟩ := ch 𝔟 hg
  rw [e, e, ss]

/-- The truncations of the graded pieces increase with the degree [`ComapEqTruncTheory.monotoneGtTrunc`]. -/
def StdMono (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔠 : SaturatedFamily M) (q : ℕ), Monotone fun e => (𝔠.b e).map (trunc K q e)

/-- The rank of an increasing union is the limit of the ranks [`CompleteRankLattice.tendstoGtAtTop_7`], on jets. -/
def SupVal (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ) (a : ℕ → M.Sub (Fin q)), Monotone a → Tendsto (fun e => val (a e)) atTop (𝓝 (val (⨆ e, a e)))

/-- Exactness of `0 → W^e —X^q→ W^{e+q} —trunc→ W^q → 0`, as a rank count
[`ComapEqTruncTheory.comapSubmoduleInfCommEq` with `comapSubmoduleEqBot_5`, `comapSubmoduleEqSub_3`]. -/
def KerSplit (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (e q : ℕ) (B : M.Sub (Fin (e + q))), FiniteMassSubmoduleSystem.rank B =
    FiniteMassSubmoduleSystem.rank (B.map (trunc K q (e + q))) +
      FiniteMassSubmoduleSystem.rank (B.comap (polyMulMatrix (Polynomial.X ^ q) e (e + q)))

/-- Saturation: a form of degree `e + q` divisible by `X^q` lies in the family iff the quotient does
[`FamDegNatDegreeTruncData.polynomialMvPolynomial_16`]. -/
def SatDiv (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔠 : SaturatedFamily M) (q e : ℕ), (𝔠.b (e + q)).comap (polyMulMatrix (Polynomial.X ^ q) e (e + q)) = 𝔠.b e

/-- The Hilbert slope: `h(e+1) − h(e) → rk` [`SaturatedFamily.tendstoGtAtTop_21`]. -/
def HilbSlope (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ 𝔠 : SaturatedFamily M, Tendsto (fun e => FiniteMassSubmoduleSystem.rank (𝔠.b (e + 1)) -
    FiniteMassSubmoduleSystem.rank (𝔠.b e)) atTop (𝓝 𝔠.rank)

/-- **Ours** [`ComapEqTruncTheory.tendstoGtAtTop_23`] (Mathlib only, from the slope): `h(e+q) − h(e) → q·rk`. -/
theorem slopeQ_of (sl : HilbSlope M) (𝔠 : SaturatedFamily M) (q : ℕ) :
    Tendsto (fun e => FiniteMassSubmoduleSystem.rank (𝔠.b (e + q)) - FiniteMassSubmoduleSystem.rank (𝔠.b e)) atTop
      (𝓝 (q * 𝔠.rank)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := ((sl 𝔠).comp (Filter.tendsto_add_atTop_nat q)).add ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ 𝔠.rank]
    refine h.congr fun e => ?_
    simp only [Function.comp_apply, sub_add_sub_cancel]
    rfl

/-- **Ours** [`ComapEqTruncTheory.mulIdentity_670`]: standard q-jets of a saturated family of rank `r` have rank `q·r`.
The q-truncation of the degree-`(e+q)` piece has rank `h(e+q) − h(e)` (its kernel is `X^q` times the degree-`e` piece, by
saturation), the jets are the increasing union of these truncations, and `h(e+q) − h(e) → q·r`. -/
theorem stdRk_of (mono : StdMono M) (sup : SupVal M) (split : KerSplit M) (sat : SatDiv M) (sl : HilbSlope M) :
    StdRk M := fun 𝔠 q => by
  have h := (sup q _ (mono 𝔠 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique (h.congr fun e => ?_) (slopeQ_of sl 𝔠 q)
  have s := split e q (𝔠.b (e + q))
  rw [sat] at s
  change FiniteMassSubmoduleSystem.rank ((𝔠.b (e + q)).map (trunc K q (e + q))) = _
  linarith

/-- Multiplication by `X^i` maps standard q-jets into `(q+i)`-jets (the sections form a `K[x]`-module)
[`ComapEqTruncTheory.powBoundInProof_388` with `r = 1`]. -/
def StdMulInto (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔠 : SaturatedFamily M) (q i : ℕ),
    (evalEqZero_34 𝔠 q).map (polyMulMatrix (Polynomial.X ^ i) q (q + i)) ≤ evalEqZero_34 𝔠 (q + i)

/-- Image ≤ iff ≤ preimage [`SubmoduleSystem.Sub.comapSubmoduleIff`], on jets. -/
def MapLeIff (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q q' : ℕ) (t : Matrix (Fin q') (Fin q) K) (A : M.Sub (Fin q)) (B : M.Sub (Fin q')), A.map t ≤ B ↔ A ≤ B.comap t

/-- Equality from inclusion and rank [`ComapEqTruncTheory.aEqB_9`], on jets. -/
def EqOfLeRank (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ) {A B : M.Sub (Fin q)}, A ≤ B → FiniteMassSubmoduleSystem.rank B ≤ FiniteMassSubmoduleSystem.rank A → A = B

/-- **Ours** [`ComapEqTruncTheory.comapSubmoduleIdentity_45`]: `X^i·J_q ⊂ J_{q+i}`, and the `X^i`-divisible part of
`J_{q+i}` has rank `(q+i)r − ir = qr` (it is the kernel of truncation onto `J_i`), so the inclusion is an equality. -/
theorem stdShift_of (sr : StdRk M) (st : StdTrunc M) (into : StdMulInto M) (mle : MapLeIff M) (split : KerSplit M)
    (eq : EqOfLeRank M) : StdShift M := fun 𝔠 q i => by
  refine (eq q ((mle _ _ _ _ _).1 (into 𝔠 q i)) ?_).symm
  have h := split q i (evalEqZero_34 𝔠 (q + i))
  rw [st 𝔠 (Nat.le_add_left i q), sr, sr, Nat.cast_add] at h
  rw [sr]
  linarith

end Chart

/-! ## Part 3: the jets of a Frobenius pullback -/
section PullJets
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- The constrained jet count of `F*𝔟` at order `p·m` is the sum over residues `r mod p` of the counts of `𝔟` at order
`m` with the constraints of residue `r` [`SaturatedFamily.pullEqSum`]. -/
def PullSum (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit),
    (𝔟.pull Λ).truncInProof (toZeroMatrix s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.truncInProof (toZeroMatrix (Λ.up 1 s)) m fun j => X (Λ.q * j + r)

/-- **Ours** [`L2Filtration.stepBoundInProof`] (definitional): steps of a dilated filtration. -/
theorem smul_step_of {t : ℝ≥0} (ht : t ≠ 0) (z : M.F) (a : ℝ) : (t • z).step a = z.step (a / t) := ite_eq_right ht

/-- **Ours** [`SaturatedFamily.pullEqStep`]: the step count of `F*𝔟` for `p·z` at order `p·m` is the sum of the `p`
interleaved step counts of `𝔟` (change of variables `a ↦ (a − r)/p`). -/
theorem pullEqStep_of (ps : PullSum Λ M) (𝔟 : SaturatedFamily M) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).stepInProof_5 (toZeroMatrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.stepInProof_5 (toZeroMatrix (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  change (𝔟.pull Λ).truncInProof (toZeroMatrix s) (Λ.q * m) (fun i => ((Λ.q : ℝ≥0) • z).step (a - i)) = _
  rw [ps]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun j => ?_)
  rw [smul_step_of (by exact_mod_cast Λ.q_pos.ne')]
  congr 1
  push_cast
  field_simp
  ring

/-- **Ours** [`SaturatedFamily.pullEqMatrix`]: the jet pairing of `F*𝔟` at order `p·m` is `p²` times that of `𝔟` at
order `m` (integrate `pullEqStep_of`: `p` translates, each dilated by `p`). -/
theorem pullJet_of (ps : PullSum Λ M) (intF : JetIntForm M) (integ : JetIntegrable M) : PullJet Λ M := by
  intro 𝔟 s m z
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  have int := integ 𝔟 (toZeroMatrix (Λ.up 1 s)) m z 0
  rw [intF, ← smul_zero_of (X := M.F) (Λ.q : ℝ≥0)]
  simp only [pullEqStep_of ps, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r : Fin Λ.q) _ => (int.comp_div hq).comp_sub_right (r : ℕ),
    Finset.sum_congr rfl fun (r : Fin Λ.q) _ => (integral_sub_right_eq_self (fun a =>
      𝔟.stepInProof_5 (toZeroMatrix (Λ.up 1 s)) m z (a / Λ.q) - 𝔟.stepInProof_5 (toZeroMatrix (Λ.up 1 s)) m 0 (a / Λ.q)) (r : ℕ)),
    Measure.integral_comp_div fun a => 𝔟.stepInProof_5 (toZeroMatrix (Λ.up 1 s)) m z a - 𝔟.stepInProof_5 (toZeroMatrix (Λ.up 1 s)) m 0 a,
    ← intF]
  simp

end PullJets

/-! ## Part 4: truncations converge; the quadrilateral inequality -/
section TruncQuad
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- The distance to a truncation as a second moment of the rank measure [`L2Filtration.distEqMax`]. -/
def DistMax (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (A : ℝ≥0) (x : M.F), dist x (x.truncate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.rankMeasure

/-- The rank measure has a second moment [`L2Filtration.memLpInProof`]. -/
def SqInt (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ x : M.F, MeasureTheory.MemLp (fun a : ℝ => a) 2 x.rankMeasure

/-- **Ours** [`L2Filtration.lowIteEqLeft`] (definitional). -/
theorem truncLow_of (x : M.F) (R : ℝ≥0) : (x.truncate R).LowStepFtopData R where
  low a ha := ite_eq_left ha
  high a ha := by
    change (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then x.step a else ⊥) = ⊥
    rw [ite_eq_right_iff.2 fun h => absurd h (by linarith [R.coe_nonneg]), ite_eq_right_iff.2 fun h => absurd h (not_le.2 ha)]

/-- **Ours** [`L2Filtration.tendstoGtDist_2`]: `d(x, trunc_n x)² = ∫ (|a| − n)₊² dμ_x → 0` by dominated convergence
(dominated by `a²`, integrable since `μ_x` has a second moment). -/
theorem tendstoTrunc_of (dm : DistMax M) (sm : SqInt M) (x : M.F) :
    Tendsto (fun n : ℕ => dist x (x.truncate n)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => ∫ a, (max (|a| - n) 0) ^ 2 ∂x.rankMeasure) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.rankMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (sm x).integrable_sq (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [max_eq_right (sub_nonpos.2 hn), sq, mul_zero]
  rw [integral_zero] at lim
  have := lim.sqrt
  rw [Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  rw [← NNReal.coe_natCast n, ← dm, Real.sqrt_sq dist_nonneg]

/-- **Ours**: round 8's `TruncData` from the second moment. -/
theorem truncData_of (dm : DistMax M) (sm : SqInt M) : TruncData M := fun z =>
  ⟨fun n => truncLow_of z n, tendstoTrunc_of dm sm z⟩

/-- The CN inequality at every `t ∈ [0,1]` (the geodesic points of a CAT(0) space) [`IsCompleteCAT0.distBound_37`]. -/
def CNt (X : Type*) [MetricSpace X] : Prop :=
  ∀ (x y : X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∃ p : X, ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

/-- **Ours** [`IsCompleteCAT0.MetricSpaceMidTheory.distBound_190`] (Mathlib only, from `CNt`). -/
theorem quadT_of {X : Type*} [MetricSpace X] (cn : CNt X) (x x' y y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  obtain ⟨p, hp⟩ := cn x' y t ht
  have ht' := sub_nonneg.2 ht.2
  have h₁ := mul_le_mul_of_nonneg_left (hp x) ht'
  have h₂ := mul_le_mul_of_nonneg_left (hp y') ht.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' p) 2)
    (mul_nonneg ht.1 ht')
  rw [dist_comm y' x', dist_comm y' y] at h₂
  linarith [sq_nonneg ((1 - t) * dist x p - t * dist y' p)]

/-- **Ours** [`IsCompleteCAT0.MetricSpaceMidTheory.distBound_4`] (Reshetnyak / Berg–Nikolaev quadruple inequality):
optimise `t = a/(a+b)`. -/
theorem quad4_of {X : Type*} [MetricSpace X] (cn : CNt X) (x x' y y' : X) :
    dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2 ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hx
  · simp
  rcases eq_or_ne y y' with rfl | hy
  · simp
  have ha := dist_pos.2 hx
  have hb := dist_pos.2 hy
  have hab := add_pos ha hb
  have h := quadT_of cn x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hab).2 (by linarith)⟩
  rw [show 1 - dist x x' / (dist x x' + dist y y') = dist y y' / (dist x x' + dist y y') by field_simp; ring] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (mul_pos (div_pos ha hab) (div_pos hb hab))
  ring

/-- **Ours** [`RadialMetricAction.matrixLeDist_3`]: the quadrilateral inequality for the cone pairing. -/
theorem quadPair_of {X : Type*} [MetricSpace X] [RadialMetricAction X] (cn : CNt X) (x x' y y' : X) :
    conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y' := by
  have h := quad4_of cn x x' y y'
  have e : ∀ u v : X, dist u v ^ 2 = radius u ^ 2 + radius v ^ 2 - 2 * conePairing u v := fun u v => by
    unfold conePairing; ring
  rw [e, e, e, e] at h
  linarith

/-- The CN inequality on the jet cones. -/
def JetCN (M : FiniteMassSubmoduleSystem.{0} K) : Prop := ∀ q : ℕ, CNt (L2Filtration (M.Sub (Fin q)))

/-- **Ours**: round 8's `Quad` from the CN inequality. -/
theorem quad_of (cn : JetCN M) : Quad M := fun q x x' y y' => quadPair_of (cn q) x x' y y'

end TruncQuad

/-! ## Part 3': the jet modules of a Frobenius pullback; round 8's `JetRank` -/
section PullFam
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
open ComapEqTruncTheory

/-- Jet modules are monotone in the family [`SaturatedFamily.iSupMonoSubmoduleSystemLe_2`]. -/
def JetMono (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ), Monotone fun 𝔟 : SaturatedFamily M => 𝔟.supportMemIdeal g q

/-- **Ours** [`constIdentityMulIdentityGt`]: round 8's hypothesis `JetRank` from the jet rank and monotonicity. -/
theorem jetRank_of (rk : JetRk M) (mono : JetMono M) : JetRank M := fun hg q => ⟨fun 𝔟 => rk 𝔟 hg q, mono _ q⟩

/-- **Ours** [`ComapEqTruncTheory.finCasesEq_2`] (Mathlib only): the chart at `F(s)` is the Frobenius twist of the chart
at `s`. -/
theorem toZeroUp_of (s : OnePoint K) : toZeroMatrix (Λ.up 1 s) = (toZeroMatrix s).map Λ.φ := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [toZeroMatrix, Frobenius.up]

/-- The jets of `F*𝔟` lie in the Frobenius pull of the jets of `𝔟`: the order-`n` jet of `f(x^p, y^p)` only involves the
coefficients of `f` in degrees `≡ r mod p`, i.e. residue `r` contributes a jet of `𝔟` of order `⌈(n−r)/p⌉`
[the `≤` half of `ComapEqTruncTheory.pullEqFam`: `pullBound`, `truncEqCoeff`, `comapSubmoduleEqMatrix`]. -/
def PullJetLe (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) (s : OnePoint K) (n : ℕ),
    (𝔟.pull Λ).supportMemIdeal (toZeroMatrix s) n ≤ GradedFamily.pull Λ.q (𝔟.supportMemIdeal (toZeroMatrix (Λ.up 1 s))) n

/-- The rank of a Frobenius-pulled graded family splits over residues [`ComapEqTruncTheory.pullEqSum_2`]. -/
def PullLen (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (a : GradedFamily M) (e : ℕ),
    FiniteMassSubmoduleSystem.rank (a.pull q e) = ∑ r : Fin q, FiniteMassSubmoduleSystem.rank (a (lengthInProof q r e))

/-- The residue lengths add up [`ComapEqTruncTheory.icoEqExp`]. -/
def LenSum : Prop := ∀ (q : ℕ), 0 < q → ∀ e : ℕ, ∑ r : Fin q, lengthInProof q r e = e

/-- The pullback has the same rank [`ComapEqTruncTheory.pullIdentity_11`]. -/
def PullRank (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ 𝔟 : SaturatedFamily M, (𝔟.pull Λ).rank = 𝔟.rank

/-- The statement of [`SaturatedFamily.pullEqFam`]. -/
def PullFam (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) (s : OnePoint K) (n : ℕ),
    (𝔟.pull Λ).supportMemIdeal (toZeroMatrix s) n = GradedFamily.pull Λ.q (𝔟.supportMemIdeal (toZeroMatrix (Λ.up 1 s))) n

/-- **Ours** [`SaturatedFamily.pullEqFam`]: the jets of `F*𝔟` at order `n` *are* the Frobenius pull of the jets of `𝔟`:
inclusion (`PullJetLe`) plus equal ranks, `n·rk 𝔟 = Σ_r ⌈(n−r)/p⌉·rk 𝔟`. -/
theorem pullFam_of (le : PullJetLe Λ M) (rk : JetRk M) (len : PullLen M) (ls : LenSum) (prk : PullRank Λ M)
    (eq : EqOfLeRank M) (det : ToZeroDet K) : PullFam Λ M := fun 𝔟 s n => by
  refine eq n (le 𝔟 s n) ?_
  rw [len Λ.q Λ.q_pos, rk _ (det s), prk]
  simp only [rk 𝔟 (det (Λ.up 1 s)), ← Finset.sum_mul, ← Nat.cast_sum, ls Λ.q Λ.q_pos, le_refl]

/-- The interleaving: a constrained count on a Frobenius-pulled graded family splits over residues (the index
bookkeeping in `SaturatedFamily.pullEqSum`: `Fin (p·m) ≃ Fin m × Fin p`, `submoduleSystemEqSum`, `comapSubmoduleSel`). -/
def PullSplit (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (a : GradedFamily M) (m : ℕ) (X : ℕ → M.Sub Unit),
    FiniteMassSubmoduleSystem.rank (a.pull Λ.q (Λ.q * m) ⊓ piSubspace fun i : Fin (Λ.q * m) => X i) =
      ∑ r : Fin Λ.q, FiniteMassSubmoduleSystem.rank (a m ⊓ piSubspace fun j : Fin m => X (Λ.q * j + r))

/-- **Ours** [`SaturatedFamily.pullEqSum`]. -/
theorem pullSum_of (fam : PullFam Λ M) (split : PullSplit Λ M) : PullSum Λ M := fun 𝔟 s m X => by
  change FiniteMassSubmoduleSystem.rank ((𝔟.pull Λ).supportMemIdeal (toZeroMatrix s) (Λ.q * m) ⊓
    piSubspace fun i : Fin (Λ.q * m) => X i) = _
  rw [fam]
  exact split _ m X

/-- `GL₂` acts on binary forms preserving saturation [`ComapEqTruncTheory.famGtComapSubmodule_2`]. -/
def ChartSat (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 →
    GradedFamily.IsSaturated fun e => (𝔟.b e).comap (symPowMatrix g e)

/-- ... and ranks [`subInfBotEq`, `comapSubmoduleEqBot_2`, `matrixNeZero_2`, `comapSubmoduleEqA_2`]. -/
def ChartRkPieces (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ e : ℕ,
    FiniteMassSubmoduleSystem.rank ((𝔟.b e).comap (symPowMatrix g e)) = FiniteMassSubmoduleSystem.rank (𝔟.b e)

/-- **Ours** [`ComapEqTruncTheory.chartImpl`, `elimIdentity_2`, `chartIdentity_4`]: the chart family is the
`g`-translate of `𝔟`; its jets at `0` are `𝔟`'s jets at `g` by definition, and it has the same Hilbert function. -/
theorem chartFam_of (sat : ChartSat M) (rkp : ChartRkPieces M) : ChartFam M := fun 𝔟 _ hg =>
  ⟨⟨_, sat 𝔟 hg⟩, by unfold SaturatedFamily.rank; simp only [rkp 𝔟 hg], fun _ => rfl⟩

end PullFam

/-! ## The whole compatibility from the round-9 leaves -/
section Whole
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`BiSupAddNonemptyIoiTheory.subLeGen`], from the round-9 leaves. -/
theorem subLeGen_r9_of (fin : PullFin Λ M) (fib : PullFib Λ M) (pjle : PullJetLe Λ M) (len : PullLen M) (ls : LenSum)
    (prk : PullRank Λ M) (split : PullSplit Λ M) (ps : PairStep M) (si : JetStepInt M) (csat : ChartSat M)
    (crk : ChartRkPieces M) (strunc : StdTrunc M) (smono : StdMono M) (sup : SupVal M) (ks : KerSplit M) (sd : SatDiv M)
    (hs : HilbSlope M) (into : StdMulInto M) (mle : MapLeIff M) (eq : EqOfLeRank M) (nul : TruncNullity M)
    (proj : ProjFormula M) (cm : ComapMono M) (tpi : TruncPi M) (spi : ShiftPi M) (mr : MulRank M) (rz : RankZero M)
    (dm : DistMax M) (sm : SqInt M) (cn : JetCN M) (scale : Scale M) (pair : OneStepPair M) (jmono : JetMono M)
    (meet : MeetLe M) (det : ToZeroDet K) (lat : GenLattice Λ M) (s : OnePoint K) (z : M.F) : GenCompat Λ M s z :=
  have ch := chartFam_of csat crk
  have srk := stdRk_of smono sup ks sd hs
  have rk := jetRk_of ch srk
  have sh := jetShift_of ch (stdShift_of srk strunc into mle ks eq)
  have tr := jetTrunc_of ch strunc
  have intF := jetIntForm_of ps si
  have integ := jetIntegrable_of si
  subLeGen_deep_of fin fib (pullJet_of (pullSum_of (pullFam_of pjle rk len ls prk eq det) split) intF integ)
    (jetArith_of (truncTop_of rk tr nul proj cm tpi) (truncShift_of sh proj mr spi) (truncZero_of rz) intF integ)
    (truncData_of dm sm) (quad_of cn) scale pair (jetRank_of rk jmono) meet det lat s z

end Whole

/-! ## Release leaves plugged in -/
section ImportedR9
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
open SubmoduleSystem SubmoduleSystem.Sub

theorem truncTop_imported : TruncTop M := fun 𝔟 _ hg _ _ h => 𝔟.addIdentity_212 hg h
theorem truncShift_imported : TruncShift M := fun 𝔟 _ hg _ _ h => 𝔟.addIdentity_150 hg h
theorem truncZero_imported : TruncZero M := fun 𝔟 _ X => 𝔟.valueEqZero_173 X
theorem jetIntForm_imported : JetIntForm M := fun 𝔟 g z q => 𝔟.integrableEqStep_2 g z q
theorem jetIntegrable_imported : JetIntegrable M := fun 𝔟 g q z z' => 𝔟.integrableGtStep_11 g q z z'
theorem jetRk_imported : JetRk M := fun 𝔟 _ hg q => 𝔟.mulIdentity_17 hg q
theorem jetTrunc_imported : JetTrunc M := fun 𝔟 _ hg _ _ h => 𝔟.truncIdentity hg h
theorem jetShift_imported : JetShift M := fun 𝔟 _ hg q i => 𝔟.comapSubmoduleIdentity_12 hg q i
theorem truncNullity_imported : TruncNullity M := fun q A =>
  FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc K q (q + 1)) A
theorem projFormula_imported : ProjFormula M := fun _ _ t A B => comapSubmoduleIdentity_2 t A B
theorem comapMono_imported : ComapMono M := fun _ _ t _ _ h => monotoneSetoid t h
theorem truncPi_imported : TruncPi M := fun q X h => by
  refine aEqB fun x => ?_
  simp only [Sub.submoduleSystemIffArithmeticAction, iffEquivIdentity, arithmeticActionEqCastLE, Fin.forall_fin_succ',
    Fin.val_last, h, Sub.xMemSub, and_true]
  refine forall_congr' fun i => ?_
  rw [dite_eq_left (i.2.trans q.lt_succ_self)]
  rfl
theorem shiftPi_imported : ShiftPi M := fun q X h => by
  refine aEqB fun x => ?_
  simp only [Sub.specIffTop, iffEquivIdentity, arithmeticActionCons, Fin.forall_fin_succ, Fin.val_zero, h, Sub.subIff_3,
    Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩
theorem mulRank_imported : MulRank M := fun q A =>
  FiniteMassSubmoduleSystem.subInfBotEq (submoduleSystemSub_5 (pow_ne_zero 1 Polynomial.X_ne_zero) q 1 (by simp)) A
theorem rankZero_imported : RankZero M := fun A => by
  rw [sIdentity_2 A ⊥, FiniteMassSubmoduleSystem.rank_bot]
theorem pairStep_imported : PairStep M := fun _ S x => L2Filtration.stepIdentity_3 S x
theorem jetStepInt_imported : JetStepInt M := fun q S z => L2Filtration.integrableGtStep S (subInProof_25 z q)

theorem truncTop_r9 : TruncTop M :=
  truncTop_of jetRk_imported jetTrunc_imported truncNullity_imported projFormula_imported comapMono_imported truncPi_imported
theorem truncShift_r9 : TruncShift M := truncShift_of jetShift_imported projFormula_imported mulRank_imported shiftPi_imported
/-- Jet stabilisation, ours down to the jet modules (`JetRk`, `JetTrunc`, `JetShift`) and the submodule calculus. -/
theorem jetArith_r9 : JetArith M :=
  jetArith_of truncTop_r9 truncShift_r9 (truncZero_of rankZero_imported) (jetIntForm_of pairStep_imported jetStepInt_imported)
    (jetIntegrable_of jetStepInt_imported)
/-- Jet stabilisation with only the stabilisation bookkeeping ours (the recursions imported). -/
theorem jetArith_stab : JetArith M :=
  jetArith_of truncTop_imported truncShift_imported truncZero_imported jetIntForm_imported jetIntegrable_imported
theorem matrixIdentity_699_r9 (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ}
    (hz : z.LowStepFtopData R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.matrixInProof_209 g z (q + 1) =
      𝔟.matrixInProof_209 g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.stepInProof_5 g (2 * R) z a - R * 𝔟.rank) :=
  matrixIdentity_699_of truncTop_r9 truncShift_r9 (truncZero_of rankZero_imported)
    (jetIntForm_of pairStep_imported jetStepInt_imported) (jetIntegrable_of jetStepInt_imported) 𝔟 hg hz hq
theorem compat_r9 : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_deep_of pullFin_imported pullFib_imported pullJet_imported jetArith_r9 truncData_imported quad_imported
    scale_imported oneStepPair_imported jetRank_imported meetLe_imported toZeroDet_imported genLattice_imported
theorem subLeGen_r9 {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  compat_r9 s z f g 𝔞 𝔟 ha hb

theorem chartFam_imported : ChartFam M := fun 𝔟 _ hg =>
  ⟨ComapEqTruncTheory.chartImpl 𝔟 hg, ComapEqTruncTheory.chartIdentity_4 𝔟 hg, fun q => ComapEqTruncTheory.elimIdentity_2 𝔟 hg q⟩
theorem stdRk_imported : StdRk M := fun 𝔠 q => ComapEqTruncTheory.mulIdentity_670 𝔠 q
theorem stdTrunc_imported : StdTrunc M := fun 𝔠 _ _ h => ComapEqTruncTheory.truncIdentity_6 𝔠 h
theorem stdShift_imported : StdShift M := fun 𝔠 q i => ComapEqTruncTheory.comapSubmoduleIdentity_45 𝔠 q i
theorem stdMono_imported : StdMono M := fun 𝔠 q => ComapEqTruncTheory.monotoneGtTrunc 𝔠 q
theorem supVal_imported : SupVal M := fun _ _ h => CompleteRankLattice.tendstoGtAtTop_7 h
theorem kerSplit_imported : KerSplit M := fun e q B =>
  ComapEqTruncTheory.comapSubmoduleInfCommEq (ComapEqTruncTheory.comapSubmoduleEqBot_5 q e)
    (ComapEqTruncTheory.comapSubmoduleEqSub_3 q e) B
theorem satDiv_imported : SatDiv M := fun 𝔠 q e =>
  (ComapEqTruncTheory.FamDegNatDegreeTruncData.polynomialMvPolynomial_16 𝔠.sat q).comap_eq e _ rfl
theorem hilbSlope_imported : HilbSlope M := fun 𝔠 => 𝔠.tendstoGtAtTop_21
theorem stdMulInto_imported : StdMulInto M := fun 𝔠 q i => by
  simpa using ComapEqTruncTheory.powBoundInProof_388 𝔠 1 (i := i) (le_refl (q + i))
theorem mapLeIff_imported : MapLeIff M := fun _ _ _ _ _ => comapSubmoduleIff
theorem eqOfLeRank_imported : EqOfLeRank M := fun _ _ _ h h' => ComapEqTruncTheory.aEqB_9 h h'
theorem pullSum_imported : PullSum Λ M := fun 𝔟 s m X => 𝔟.pullEqSum Λ s m X
theorem distMax_imported : DistMax M := fun A x => L2Filtration.distEqMax A x
theorem sqInt_imported : SqInt M := fun x => L2Filtration.memLpInProof x
theorem jetCN_imported : JetCN M := fun _ x y t ht => by
  obtain ⟨p, hp⟩ := IsCompleteCAT0.distBound_37 x y t
  exact ⟨p, hp ht⟩

theorem chartSat_imported : ChartSat M := fun 𝔟 _ hg => ComapEqTruncTheory.famGtComapSubmodule_2 𝔟 hg
theorem chartRkPieces_imported : ChartRkPieces M := fun 𝔟 _ hg e =>
  (FiniteMassSubmoduleSystem.subInfBotEq (ComapEqTruncTheory.comapSubmoduleEqBot_2 (matrixNeZero_2 hg e)) _).symm.trans
    (congrArg FiniteMassSubmoduleSystem.rank (ComapEqTruncTheory.comapSubmoduleEqA_2 (matrixNeZero_2 hg e) _))
theorem chartFam_r9 : ChartFam M := chartFam_of chartSat_imported chartRkPieces_imported
-- the chart layer, then the standard-jet layer
theorem stdRk_r9 : StdRk M := stdRk_of stdMono_imported supVal_imported kerSplit_imported satDiv_imported hilbSlope_imported
theorem stdShift_r9 : StdShift M :=
  stdShift_of stdRk_r9 stdTrunc_imported stdMulInto_imported mapLeIff_imported kerSplit_imported eqOfLeRank_imported
theorem jetRk_r9 : JetRk M := jetRk_of chartFam_r9 stdRk_r9
theorem jetTrunc_r9 : JetTrunc M := jetTrunc_of chartFam_r9 stdTrunc_imported
theorem jetShift_r9 : JetShift M := jetShift_of chartFam_r9 stdShift_r9
theorem jetArith_deep9 : JetArith M :=
  jetArith_of (truncTop_of jetRk_r9 jetTrunc_r9 truncNullity_imported projFormula_imported comapMono_imported truncPi_imported)
    (truncShift_of jetShift_r9 projFormula_imported mulRank_imported shiftPi_imported) (truncZero_of rankZero_imported)
    (jetIntForm_of pairStep_imported jetStepInt_imported) (jetIntegrable_of jetStepInt_imported)
theorem pullJet_r9 : PullJet Λ M :=
  pullJet_of pullSum_imported (jetIntForm_of pairStep_imported jetStepInt_imported) (jetIntegrable_of jetStepInt_imported)
theorem truncData_r9 : TruncData M := truncData_of distMax_imported sqInt_imported
theorem quad_r9 : Quad M := quad_of jetCN_imported
theorem compat_deep9 : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_deep_of pullFin_imported pullFib_imported pullJet_r9 jetArith_deep9 truncData_r9 quad_r9
    scale_imported oneStepPair_imported jetRank_imported meetLe_imported toZeroDet_imported genLattice_imported
theorem subLeGen_deep9 {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  compat_deep9 s z f g 𝔞 𝔟 ha hb

theorem jetMono_imported : JetMono M := fun g q _ _ h => SaturatedFamily.iSupMonoSubmoduleSystemLe_2 h g q
theorem pullJetLe_imported : PullJetLe Λ M := fun 𝔟 s n => by
  rw [toZeroUp_of]
  have hg := BiSupAddNonemptyIoiTheory.matrixNeZero_4 s
  set g := toZeroMatrix s
  have hinv : g⁻¹.map Λ.φ * g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg.isUnit, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  have hg' : (g.map Λ.φ).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  refine iSup_le fun e => ?_
  refine (ComapEqTruncTheory.monotoneGtTrunc (ComapEqTruncTheory.chartImpl _ hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
  refine ((congrArg (SubmoduleSystem.Sub.map _) (ComapEqTruncTheory.comapSubmoduleEqMatrix hg _)).trans
    (SubmoduleSystem.Sub.hIdentity _ _ _)).trans_le ?_
  refine ComapEqTruncTheory.pullBound Λ.q_pos fun r' r => ?_
  rw [ComapEqTruncTheory.truncEqCoeff, ← Matrix.inv_eq_left_inv hinv]
  refine (SubmoduleSystem.Sub.matrixLeS _ _ _).trans ?_
  rw [← SubmoduleSystem.Sub.hIdentity, ← ComapEqTruncTheory.comapSubmoduleEqMatrix hg']
  exact le_iSup (fun e => ((𝔟.b e).comap (symPowMatrix (g.map Λ.φ) e)).map (trunc K _ e)) _
theorem pullLen_imported : PullLen M := fun _ hq a e => ComapEqTruncTheory.pullEqSum_2 hq a e
theorem lenSum_imported : LenSum := fun _ hq e => ComapEqTruncTheory.icoEqExp hq e
theorem pullRank_imported : PullRank Λ M := fun 𝔟 => ComapEqTruncTheory.pullIdentity_11 𝔟 Λ
theorem pullFam_imported : PullFam Λ M := fun 𝔟 s n => 𝔟.pullEqFam Λ s n

theorem addLtTop_r9 {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m :=
  (Nat.add_lt_add_left r.2 _).trans_le (Nat.mul_le_mul_left p j.2)
theorem frame_imported {p m : ℕ} (a : GradedFamily M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, addLtTop_r9 j r⟩) ∈ (a m).1 := by
  rw [GradedFamily.pull, FiniteMassSubmoduleSystem.iffIInfLeOfFinite]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (arithmeticAction M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, addLtTop_r9 j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [arithmeticActionIdentity_10 (fun j => ⟨p * j + r, addLtTop_r9 j r⟩) t (fun j => by simp [ht])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl
theorem pullSplit_imported : PullSplit Λ M := fun a m X => by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, addLtTop_r9 j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  rw [← FiniteMassSubmoduleSystem.submoduleSystemEqSum, ← FiniteMassSubmoduleSystem.comapSubmoduleSel e]
  congr 1
  refine aEqB fun x => ?_
  rw [comapSubmoduleIff_2, Sub.submoduleSystemIff]
  simp only [Sub.iffIff, frame_imported, iffEquivIdentity, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, addLtTop_r9 j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j

theorem jetRank_r9 : JetRank M := jetRank_of jetRk_r9 jetMono_imported
theorem pullFam_r9 : PullFam Λ M :=
  pullFam_of pullJetLe_imported jetRk_r9 pullLen_imported lenSum_imported pullRank_imported eqOfLeRank_imported
    toZeroDet_imported
theorem pullSum_r9 : PullSum Λ M := pullSum_of pullFam_r9 pullSplit_imported
theorem pullJet_deep9 : PullJet Λ M :=
  pullJet_of pullSum_r9 (jetIntForm_of pairStep_imported jetStepInt_imported) (jetIntegrable_of jetStepInt_imported)
/-- `pullEqStep`, ours with the round-9 leaves plugged in (same statement as the release). -/
theorem pullEqStep_r9 (𝔟 : SaturatedFamily M) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).stepInProof_5 (toZeroMatrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.stepInProof_5 (toZeroMatrix (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) :=
  pullEqStep_of pullSum_r9 𝔟 s m z a
theorem tendstoGtDist_2_r9 (x : M.F) : Tendsto (fun n : ℕ => dist x (x.truncate n)) atTop (𝓝 0) :=
  tendstoTrunc_of distMax_imported sqInt_imported x
theorem matrixLeDist_3_r9 (q : ℕ) (x x' y y' : L2Filtration (M.Sub (Fin q))) :
    conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y' := quad_r9 q x x' y y'
theorem mulIdentity_17_r9 (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal g q) = q * 𝔟.rank := jetRk_r9 𝔟 hg q
theorem compat_deeper9 : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_r9_of pullFin_imported pullFib_imported pullJetLe_imported pullLen_imported lenSum_imported pullRank_imported
    pullSplit_imported pairStep_imported jetStepInt_imported chartSat_imported chartRkPieces_imported stdTrunc_imported
    stdMono_imported supVal_imported kerSplit_imported satDiv_imported hilbSlope_imported stdMulInto_imported
    mapLeIff_imported eqOfLeRank_imported truncNullity_imported projFormula_imported comapMono_imported truncPi_imported
    shiftPi_imported mulRank_imported rankZero_imported distMax_imported sqInt_imported jetCN_imported scale_imported
    oneStepPair_imported jetMono_imported meetLe_imported toZeroDet_imported genLattice_imported
/-- `subLeGen`, ours down to the round-9 leaves (release leaves plugged in). -/
theorem subLeGen_r9_deep {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree)
    (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  compat_deeper9 s z f g 𝔞 𝔟 ha hb
end ImportedR9
section CN
variable (L : Type*) [CompleteRankLattice L]
open L2Filtration

/-- Squared distance in moments [`IntegralMapAemeasurableTheory.distEqAdd_4`]. -/
def MomDist : Prop := ∀ x y : L2Filtration L, dist x y ^ 2 = mixedMoment x x + mixedMoment y y - 2 * mixedMoment x y
/-- The origin is orthogonal to everything [`IntegralMapAemeasurableTheory.constEqZero_9`]. -/
def MomZero : Prop := ∀ x : L2Filtration L, mixedMoment x (const 0) = 0
/-- Moments are homogeneous under dilation [`IntegralMapAemeasurableTheory.evalIffEqMul_6`]. -/
def MomDil : Prop := ∀ (t : ℝ≥0) (x y : L2Filtration L), mixedMoment x (dilate t y) = t * mixedMoment x y
/-- `x` against `x ⊞ y` [`IntegralMapAemeasurableTheory.addIdentity_498`]: `x` and `x ⊞ y` lie in the apartment of `x, y`. -/
def MomConv : Prop := ∀ x y : L2Filtration L, mixedMoment x (convolution x y) = mixedMoment x x + mixedMoment x y
/-- The norm of `x ⊞ y` [`IntegralMapAemeasurableTheory.addIdentity_579`]. -/
def MomConvSq : Prop := ∀ x y : L2Filtration L,
  mixedMoment (convolution x y) (convolution x y) = mixedMoment x x + mixedMoment y y + 2 * mixedMoment x y
/-- [`L2Filtration.convolution_comm`]. -/
def ConvComm : Prop := ∀ x y : L2Filtration L, convolution x y = convolution y x
/-- Superadditivity of `⟨z, ·⟩` under `⊞` for finite-range filtrations [`L2Filtration.measureIntegrableBound`]. -/
def SuperFin : Prop := ∀ (z x y : L2Filtration L), (Set.range x.step).Finite → (Set.range y.step).Finite →
  mixedMoment z x + mixedMoment z y ≤ mixedMoment z (convolution x y)
/-- Finite-range filtrations are dense [`L2Filtration.dense_finiteRange`]. -/
def DenseFin : Prop := Dense {x : L2Filtration L | (Set.range x.step).Finite}

variable {L}

/-- **Ours** (definitional): dilation keeps the range finite. -/
theorem dilate_fin_of (t : ℝ≥0) {x : L2Filtration L} (hx : (Set.range x.step).Finite) :
    (Set.range (dilate t x).step).Finite := by
  refine ((hx.union (Set.toFinite ({⊤, ⊥} : Set L)))).subset ?_
  rintro _ ⟨a, rfl⟩
  change (if t = 0 then (const 0 : L2Filtration L).step a else x.step (a / t)) ∈ _
  split_ifs with h
  · change (if a ≤ 0 then ⊤ else ⊥) ∈ _
    split_ifs <;> simp
  · exact Or.inl ⟨_, rfl⟩

/-- **Ours** (from `MomDist`): the moment pairing is symmetric. -/
theorem mom_symm_of (md : MomDist L) (x y : L2Filtration L) : mixedMoment x y = mixedMoment y x := by
  have h₁ := md x y
  have h₂ := md y x
  rw [dist_comm] at h₂
  linarith

/-- **Ours**: the pairing in distances to the origin (polarisation). -/
theorem mom_eq_of (md : MomDist L) (mz : MomZero L) (x y : L2Filtration L) :
    mixedMoment x y = (dist x (const 0) ^ 2 + dist y (const 0) ^ 2 - dist x y ^ 2) / 2 := by
  have h₀ := md (const 0) (const 0)
  rw [md x (const 0), md y (const 0), md x y]
  rw [dist_self] at h₀
  linarith [mz x, mz y, mz (const 0)]

/-- **Ours** (Mathlib only, from the polarisation): the pairing is jointly continuous. -/
theorem mom_tendsto_of (md : MomDist L) (mz : MomZero L) {u v : ℕ → L2Filtration L} {x y : L2Filtration L}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => mixedMoment (u n) (v n)) atTop (𝓝 (mixedMoment x y)) := by
  simp only [mom_eq_of md mz]
  exact ((((hu.dist tendsto_const_nhds).pow 2).add ((hv.dist tendsto_const_nhds).pow 2)).sub
    ((hu.dist hv).pow 2)).div_const 2

/-- The `t`-point `(1 − t) x ⊞ t y`. -/
noncomputable def tPoint (x y : L2Filtration L) (t : ℝ) : L2Filtration L :=
  convolution (dilate (Real.toNNReal (1 - t)) x) (dilate (Real.toNNReal t) y)

/-- **Ours**: the norm of the `t`-point (from `MomConvSq`, `MomDil`). -/
theorem tPoint_sq_of (md : MomDist L) (mdil : MomDil L) (sq : MomConvSq L) (x y : L2Filtration L) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : mixedMoment (tPoint x y t) (tPoint x y t) =
      (1 - t) ^ 2 * mixedMoment x x + t ^ 2 * mixedMoment y y + 2 * (t * (1 - t)) * mixedMoment x y := by
  have dil2 : ∀ (s r : ℝ≥0) (u v : L2Filtration L), mixedMoment (dilate s u) (dilate r v) = s * r * mixedMoment u v :=
    fun s r u v => by rw [mdil, mom_symm_of md, mdil, mom_symm_of md]; ring
  rw [tPoint, sq, dil2, dil2, dil2, Real.coe_toNNReal _ (sub_nonneg.2 ht.2), Real.coe_toNNReal _ ht.1]
  ring

/-- **Ours**: the `t`-point pairs against `x, y` exactly as the convex combination (from `MomConv`, `ConvComm`,
`MomConvSq`): `(1 − t)⟨p, x⟩ + t⟨p, y⟩ = |p|²`. -/
theorem tPoint_pair_of (md : MomDist L) (mdil : MomDil L) (mc : MomConv L) (sq : MomConvSq L) (cc : ConvComm L)
    (x y : L2Filtration L) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * mixedMoment (tPoint x y t) x + t * mixedMoment (tPoint x y t) y =
      mixedMoment (tPoint x y t) (tPoint x y t) := by
  set a := dilate (Real.toNNReal (1 - t)) x
  set b := dilate (Real.toNNReal t) y
  have ha : mixedMoment (tPoint x y t) a = (1 - t) * mixedMoment (tPoint x y t) x := by
    rw [mdil, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
  have hb : mixedMoment (tPoint x y t) b = t * mixedMoment (tPoint x y t) y := by
    rw [mdil, Real.coe_toNNReal _ ht.1]
  have h₁ : mixedMoment (tPoint x y t) a = mixedMoment a a + mixedMoment a b := by
    rw [mom_symm_of md, tPoint, mc]
  have h₂ : mixedMoment (tPoint x y t) b = mixedMoment b b + mixedMoment b a := by
    rw [mom_symm_of md, tPoint, cc, mc]
  have h₃ : mixedMoment (tPoint x y t) (tPoint x y t) = mixedMoment a a + mixedMoment b b + 2 * mixedMoment a b := sq a b
  rw [mom_symm_of md b a] at h₂
  linarith

/-- **Ours** (pointwise-in-`w` superadditivity at finite range): `⟨w, p⟩ ≥ (1 − t)⟨w, x⟩ + t⟨w, y⟩`. -/
theorem tPoint_superFin_of (mdil : MomDil L) (sf : SuperFin L) (w : L2Filtration L) {x y : L2Filtration L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * mixedMoment w x + t * mixedMoment w y ≤ mixedMoment w (tPoint x y t) := by
  have h := sf w _ _ (dilate_fin_of (Real.toNNReal (1 - t)) hx) (dilate_fin_of (Real.toNNReal t) hy)
  rwa [mdil, mdil, Real.coe_toNNReal _ (sub_nonneg.2 ht.2), Real.coe_toNNReal _ ht.1] at h

/-- **Ours** (Mathlib only, no completeness): `t`-points of finite-range approximants converge to the `t`-point. -/
theorem tPoint_tendsto_of (md : MomDist L) (mz : MomZero L) (mdil : MomDil L) (mc : MomConv L) (sq : MomConvSq L)
    (cc : ConvComm L) (sf : SuperFin L) {u v : ℕ → L2Filtration L} {x y : L2Filtration L}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) (fu : ∀ n, (Set.range (u n).step).Finite)
    (fv : ∀ n, (Set.range (v n).step).Finite) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => tPoint (u n) (v n) t) atTop (𝓝 (tPoint x y t)) := by
  set p := tPoint x y t
  -- the upper bound `e n` for `d(p_n, p)²`
  set e : ℕ → ℝ := fun n => ((1 - t) ^ 2 * mixedMoment (u n) (u n) + t ^ 2 * mixedMoment (v n) (v n) +
    2 * (t * (1 - t)) * mixedMoment (u n) (v n)) + mixedMoment p p -
    2 * ((1 - t) * mixedMoment p (u n) + t * mixedMoment p (v n))
  have bound : ∀ n, dist (tPoint (u n) (v n) t) p ^ 2 ≤ e n := fun n => by
    have h := tPoint_superFin_of mdil sf p (fu n) (fv n) ht
    have hs := mom_symm_of md (tPoint (u n) (v n) t) p
    rw [md, tPoint_sq_of md mdil sq _ _ ht]
    simp only [e]
    linarith
  have lim : Tendsto e atTop (𝓝 (((1 - t) ^ 2 * mixedMoment x x + t ^ 2 * mixedMoment y y +
      2 * (t * (1 - t)) * mixedMoment x y) + mixedMoment p p - 2 * ((1 - t) * mixedMoment p x + t * mixedMoment p y))) := by
    have cu := mom_tendsto_of md mz hu hu
    have cv := mom_tendsto_of md mz hv hv
    have cuv := mom_tendsto_of md mz hu hv
    have pu := mom_tendsto_of md mz (tendsto_const_nhds (x := p)) hu
    have pv := mom_tendsto_of md mz (tendsto_const_nhds (x := p)) hv
    exact (((((cu.const_mul _).add (cv.const_mul _)).add (cuv.const_mul _)).add tendsto_const_nhds).sub
      (((pu.const_mul _).add (pv.const_mul _)).const_mul 2))
  have zero : ((1 - t) ^ 2 * mixedMoment x x + t ^ 2 * mixedMoment y y + 2 * (t * (1 - t)) * mixedMoment x y) +
      mixedMoment p p - 2 * ((1 - t) * mixedMoment p x + t * mixedMoment p y) = 0 := by
    rw [tPoint_pair_of md mdil mc sq cc x y ht, ← tPoint_sq_of md mdil sq x y ht]
    ring
  rw [zero] at lim
  have sq0 : Tendsto (fun n => dist (tPoint (u n) (v n) t) p ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) bound lim
  have := sq0.sqrt
  rw [Real.sqrt_zero] at this
  exact tendsto_iff_dist_tendsto_zero.2 (this.congr fun n => Real.sqrt_sq dist_nonneg)

/-- **Ours**: superadditivity at the `t`-point for all `x, y` (limit of the finite-range case, no completeness). -/
theorem tPoint_super_of (md : MomDist L) (mz : MomZero L) (mdil : MomDil L) (mc : MomConv L) (sq : MomConvSq L)
    (cc : ConvComm L) (sf : SuperFin L) (dn : DenseFin L) (w x y : L2Filtration L) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * mixedMoment w x + t * mixedMoment w y ≤ mixedMoment w (tPoint x y t) := by
  obtain ⟨u, fu, hu⟩ := mem_closure_iff_seq_limit.1 (dn x)
  obtain ⟨v, fv, hv⟩ := mem_closure_iff_seq_limit.1 (dn y)
  have hp := tPoint_tendsto_of md mz mdil mc sq cc sf hu hv fu fv ht
  refine le_of_tendsto_of_tendsto ?_ (mom_tendsto_of md mz tendsto_const_nhds hp)
    (.of_forall fun n => tPoint_superFin_of mdil sf w (fu n) (fv n) ht)
  exact ((mom_tendsto_of md mz tendsto_const_nhds hu).const_mul _).add
    ((mom_tendsto_of md mz tendsto_const_nhds hv).const_mul _)

/-- **Ours** [`IsCompleteCAT0.distBound_37` at `L2Filtration.instIsCompleteCAT0`]: the CN inequality at every `t`, for
the explicit point `(1 − t) x ⊞ t y`; no completeness, no dyadic construction. -/
theorem cn_of (md : MomDist L) (mz : MomZero L) (mdil : MomDil L) (mc : MomConv L) (sq : MomConvSq L)
    (cc : ConvComm L) (sf : SuperFin L) (dn : DenseFin L) : CNt (L2Filtration L) := fun x y t ht =>
  ⟨tPoint x y t, fun w => by
    have h := tPoint_super_of md mz mdil mc sq cc sf dn w x y ht
    rw [md w (tPoint x y t), tPoint_sq_of md mdil sq x y ht, md w x, md w y, md x y]
    nlinarith [h]⟩


/-! ### One layer down: superadditivity at finite range from a supermodular degree -/

variable (L) in
/-- `⟨z, x⟩` as the integrated degree of `S ↦ ⟨z, 1_S⟩` (layer-cake in the second variable)
[`IsUpperSetMeasurableSndTheory.prodIdentityIdentity_4`]. -/
def DegForm : Prop := ∀ z x : L2Filtration L,
  mixedMoment z x = integratedDegree (fun S => mixedMoment z (ofLatticeElement S)) x
variable (L) in
/-- `⟨z, 1_S⟩ = ∫ (rk(z_a ∩ S) − [a ≤ 0] rk S) da`, integrable [`IsUpperSetMeasurableSndTheory.integrableEqStep_5`]. -/
def StepForm : Prop := ∀ (z : L2Filtration L) (S : L),
  Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
    mixedMoment z (ofLatticeElement S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0)
variable (L) in
/-- Integrated degrees of a supermodular `deg` (with `deg ⊥ = 0`) are superadditive under `⊞` on finite-range
filtrations: superadditivity of the Choquet integral for a convex capacity, on the grid of the two chains
[`L2Filtration.degBoundInProof_2` at `S = ⊤`]. -/
def DegBound : Prop := ∀ deg : L → ℝ, deg ⊥ = 0 → (∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) →
  ∀ {x y : L2Filtration L}, (Set.range x.step).Finite → (Set.range y.step).Finite →
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (convolution x y)

/-- **Ours** [`RealValuedLattice.addBound_41`] (class fields only): the pointwise inequality. For a modular rank,
`S ↦ rk(u ∩ S)` is supermodular. -/
theorem infMod_of {L : Type*} [Lattice L] [RealValuedLattice L] (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h₁ := RealValuedLattice.val_sup_add_val_inf (u ⊓ a) (u ⊓ b)
  have h₂ : val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) :=
    RealValuedLattice.strict.monotone (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  have h₃ : (u ⊓ a) ⊓ (u ⊓ b) = u ⊓ (a ⊓ b) := by rw [inf_inf_inf_comm, inf_idem]
  rw [h₃] at h₁
  linarith

/-- **Ours** [`IsUpperSetMeasurableSndTheory.prodIdentityBound_2`]: `S ↦ ⟨z, 1_S⟩` is supermodular — the pointwise
inequality `infMod_of` integrated over the levels of `z`. -/
theorem degSuper_of (sf : StepForm L) (z : L2Filtration L) (S T : L) :
    mixedMoment z (ofLatticeElement S) + mixedMoment z (ofLatticeElement T) ≤
      mixedMoment z (ofLatticeElement (S ⊔ T)) + mixedMoment z (ofLatticeElement (S ⊓ T)) := by
  rw [(sf z S).2, (sf z T).2, (sf z (S ⊔ T)).2, (sf z (S ⊓ T)).2, ← integral_add (sf z S).1 (sf z T).1,
    ← integral_add (sf z _).1 (sf z _).1]
  refine integral_mono ((sf z S).1.add (sf z T).1) ((sf z _).1.add (sf z _).1) fun a => ?_
  have h₁ := infMod_of (z.step a) S T
  have h₂ := RealValuedLattice.val_sup_add_val_inf S T
  dsimp only
  split_ifs <;> linarith

/-- **Ours** [`IsUpperSetMeasurableSndTheory.prodIdentityEqZero`]: `⟨z, 1_⊥⟩ = 0`. -/
theorem degBot_of (sf : StepForm L) (z : L2Filtration L) : mixedMoment z (ofLatticeElement ⊥) = 0 := by
  rw [(sf z ⊥).2]
  simp [CompleteRankLattice.val_bot]

/-- **Ours** [`L2Filtration.measureIntegrableBound` = `IsUpperSetMeasurableSndTheory.prodIdentityBound`]. -/
theorem superFin_of (df : DegForm L) (sf : StepForm L) (db : DegBound L) : SuperFin L := fun z x y hx hy => by
  rw [df z x, df z y, df z (convolution x y)]
  exact db _ (degBot_of sf z) (degSuper_of sf z) hx hy

/-! ### Density of finite-range filtrations: truncate a discretisation -/

variable (L) in
/-- The distance to a truncation as a second moment [`L2Filtration.distEqMax`] (round 9's `DistMax`, any `L`). -/
def DistMaxL : Prop := ∀ (A : ℝ≥0) (x : L2Filtration L),
  dist x (x.truncate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.rankMeasure
variable (L) in
/-- The rank measure has a second moment [`L2Filtration.memLpInProof`] (round 9's `SqInt`, any `L`). -/
def SqIntL : Prop := ∀ x : L2Filtration L, MemLp (fun a : ℝ => a) 2 x.rankMeasure
variable (L) in
/-- Discretising at mesh `δ` moves a filtration by at most `δ·√rk` [`L2Filtration.distLeMul`]. -/
def DiscDist : Prop := ∀ (δ θ : ℝ) (hδ : 0 < δ) (x : L2Filtration L),
  dist x (x.discretize δ θ hδ) ≤ δ * √(totalRank L)

/-- **Ours** [`L2Filtration.tendstoGtDist_2`, any `L`] (round 9's `tendstoTrunc_of`): dominated convergence. -/
theorem truncTendsto_of (dm : DistMaxL L) (sm : SqIntL L) (x : L2Filtration L) :
    Tendsto (fun n : ℕ => dist x (x.truncate n)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => ∫ a, (max (|a| - n) 0) ^ 2 ∂x.rankMeasure) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂x.rankMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (sm x).integrable_sq (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [max_eq_right (sub_nonpos.2 hn), sq, mul_zero]
  rw [integral_zero] at lim
  have := lim.sqrt
  rw [Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  rw [← NNReal.coe_natCast n, ← dm, Real.sqrt_sq dist_nonneg]

/-- **Ours** [`IntegrableSqMeasureTheory.rangeInlBound_3`] (definitional): a truncated discretisation has finite range
(its steps are `⊤`, `⊥` and the values at the finitely many grid points in `[−A, A]`). -/
theorem truncDisc_fin_of (x : L2Filtration L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (Set.range ((x.discretize δ 0 hδ).truncate A).step).Finite := by
  refine (((Set.finite_Icc ⌈(-(A : ℝ) - 0) / δ⌉ ⌈((A : ℝ) - 0) / δ⌉).image
    fun k : ℤ => x.step (0 + δ * k)).insert ⊥ |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  change (if a ≤ -(A : ℝ) then ⊤ else if a ≤ A then x.step (0 + δ * ⌈(a - 0) / δ⌉) else ⊥) ∈ _
  split_ifs with h₁ h₂
  · simp
  · refine .inr (.inr ⟨⌈(a - 0) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;> gcongr
    exact (not_le.1 h₁).le
  · simp

/-- **Ours** [`L2Filtration.dense_finiteRange`]: finite-range filtrations are dense — discretise at a fine mesh
(`DiscDist`), then truncate far out (`truncTendsto_of`). -/
theorem denseFin_of (dm : DistMaxL L) (sm : SqIntL L) (dd : DiscDist L) : DenseFin L := fun x =>
  Metric.mem_closure_iff.2 fun ε hε => by
    set δ := ε / (2 * (√(totalRank L) + 1)) with hδdef
    have hR := Real.sqrt_nonneg (totalRank L)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have h₁ : δ * √(totalRank L) < ε / 2 := by
      rw [hδdef, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    obtain ⟨n, hn⟩ := ((truncTendsto_of dm sm (x.discretize δ 0 hδ)).eventually
      (gt_mem_nhds (half_pos hε))).exists
    refine ⟨_, truncDisc_fin_of x hδ n, ?_⟩
    calc dist x ((x.discretize δ 0 hδ).truncate n)
        ≤ dist x (x.discretize δ 0 hδ) + dist (x.discretize δ 0 hδ) ((x.discretize δ 0 hδ).truncate n) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt ((dd δ 0 hδ x).trans h₁.le) hn
      _ = ε := add_halves ε

end CN

/-! ## Round 10: release leaves plugged in -/
section ImportedR10
open L2Filtration

theorem momDist_imported {L : Type*} [CompleteRankLattice L] : MomDist L := fun x y =>
  IntegralMapAemeasurableTheory.distEqAdd_4 x y
theorem momZero_imported {L : Type*} [CompleteRankLattice L] : MomZero L := fun x =>
  IntegralMapAemeasurableTheory.constEqZero_9 x
theorem momDil_imported {L : Type*} [CompleteRankLattice L] : MomDil L := fun t x y =>
  IntegralMapAemeasurableTheory.evalIffEqMul_6 t x y
theorem momConv_imported {L : Type*} [CompleteRankLattice L] : MomConv L := fun x y =>
  IntegralMapAemeasurableTheory.addIdentity_498 x y
theorem momConvSq_imported {L : Type*} [CompleteRankLattice L] : MomConvSq L := fun x y =>
  IntegralMapAemeasurableTheory.addIdentity_579 x y
theorem convComm_imported {L : Type*} [CompleteRankLattice L] : ConvComm L := fun x y => convolution_comm x y
theorem superFin_imported {L : Type*} [CompleteRankLattice L] : SuperFin L := fun z _ _ hx hy =>
  measureIntegrableBound z hx hy
theorem denseFin_imported {L : Type*} [CompleteRankLattice L] : DenseFin L := dense_finiteRange
theorem distMaxL_imported {L : Type*} [CompleteRankLattice L] : DistMaxL L := fun A x => distEqMax A x
theorem sqIntL_imported {L : Type*} [CompleteRankLattice L] : SqIntL L := fun x => memLpInProof x
theorem discDist_imported {L : Type*} [CompleteRankLattice L] : DiscDist L := fun _ _ hδ x => distLeMul hδ x
/-- Density, ours down to `DistMaxL`, `SqIntL`, `DiscDist`. -/
theorem denseFin_r10 {L : Type*} [CompleteRankLattice L] : DenseFin L :=
  denseFin_of distMaxL_imported sqIntL_imported discDist_imported
theorem degForm_imported {L : Type*} [CompleteRankLattice L] : DegForm L := fun z x =>
  IsUpperSetMeasurableSndTheory.prodIdentityIdentity_4 z x
theorem stepForm_imported {L : Type*} [CompleteRankLattice L] : StepForm L := fun z S =>
  IsUpperSetMeasurableSndTheory.integrableEqStep_5 z S
theorem degBound_imported {L : Type*} [CompleteRankLattice L] : DegBound L := fun deg h0 sup _ _ hx hy =>
  degBoundInProof_2 deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial

/-- Superadditivity at finite range, ours down to `DegForm`, `StepForm`, `DegBound`. -/
theorem superFin_r10 {L : Type*} [CompleteRankLattice L] : SuperFin L :=
  superFin_of degForm_imported stepForm_imported degBound_imported
/-- CN at every `t`, ours over the release's `measureIntegrableBound` (the CN layer only). -/
theorem cn_r10a {L : Type*} [CompleteRankLattice L] : CNt (L2Filtration L) :=
  cn_of momDist_imported momZero_imported momDil_imported momConv_imported momConvSq_imported convComm_imported
    superFin_imported denseFin_imported
/-- CN at every `t`, ours down to the round-10 leaves. -/
theorem cn_r10 {L : Type*} [CompleteRankLattice L] : CNt (L2Filtration L) :=
  cn_of momDist_imported momZero_imported momDil_imported momConv_imported momConvSq_imported convComm_imported
    superFin_r10 denseFin_r10
/-- As `cn_r10`, with the release's density kept (to separate the two layers). -/
theorem cn_r10b {L : Type*} [CompleteRankLattice L] : CNt (L2Filtration L) :=
  cn_of momDist_imported momZero_imported momDil_imported momConv_imported momConvSq_imported convComm_imported
    superFin_r10 denseFin_imported
/-- The release's `t`-points, restated (for comparison): `IsCompleteCAT0.distBound_37` at `iccHaveI`. -/
theorem cn_release {L : Type*} [CompleteRankLattice L] : CNt (L2Filtration L) := fun x y t ht => by
  obtain ⟨p, hp⟩ := IsCompleteCAT0.distBound_37 x y t
  exact ⟨p, hp ht⟩

variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem jetCN_r10a : JetCN M := fun _ => cn_r10a
theorem jetCN_r10 : JetCN M := fun _ => cn_r10
theorem jetCN_r10b : JetCN M := fun _ => cn_r10b
theorem quad_r10 : Quad M := quad_of jetCN_r10
theorem matrixLeDist_3_r10 (q : ℕ) (x x' y y' : L2Filtration (M.Sub (Fin q))) :
    conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y' := quad_r10 q x x' y y'

/-- **Ours** [`BiSupAddNonemptyIoiTheory.subLeGen`], from the round-9 leaves with `JetCN` replaced by the round-10
leaves (on every jet cone `L2Filtration (M.Sub (Fin q))`). -/
theorem subLeGen_r10_of (fin : PullFin Λ M) (fib : PullFib Λ M) (pjle : PullJetLe Λ M) (len : PullLen M) (ls : LenSum)
    (prk : PullRank Λ M) (split : PullSplit Λ M) (ps : PairStep M) (si : JetStepInt M) (csat : ChartSat M)
    (crk : ChartRkPieces M) (strunc : StdTrunc M) (smono : StdMono M) (sup : SupVal M) (ks : KerSplit M) (sd : SatDiv M)
    (hs : HilbSlope M) (into : StdMulInto M) (mle : MapLeIff M) (eq : EqOfLeRank M) (nul : TruncNullity M)
    (proj : ProjFormula M) (cm : ComapMono M) (tpi : TruncPi M) (spi : ShiftPi M) (mr : MulRank M) (rz : RankZero M)
    (dm : ∀ (ι : Type) [Fintype ι], DistMaxL (M.Sub ι)) (sm : ∀ (ι : Type) [Fintype ι], SqIntL (M.Sub ι))
    (md : ∀ q, MomDist (M.Sub (Fin q))) (mz : ∀ q, MomZero (M.Sub (Fin q))) (mdil : ∀ q, MomDil (M.Sub (Fin q)))
    (mc : ∀ q, MomConv (M.Sub (Fin q))) (msq : ∀ q, MomConvSq (M.Sub (Fin q))) (cc : ∀ q, ConvComm (M.Sub (Fin q)))
    (df : ∀ q, DegForm (M.Sub (Fin q))) (sf : ∀ q, StepForm (M.Sub (Fin q))) (db : ∀ q, DegBound (M.Sub (Fin q)))
    (dd : ∀ q, DiscDist (M.Sub (Fin q)))
    (scale : Scale M) (pair : OneStepPair M) (jmono : JetMono M)
    (meet : MeetLe M) (det : ToZeroDet K) (lat : GenLattice Λ M) (s : OnePoint K) (z : M.F) : GenCompat Λ M s z :=
  subLeGen_r9_of fin fib pjle len ls prk split ps si csat crk strunc smono sup ks sd hs into mle eq nul proj cm tpi spi mr
    rz (dm Unit) (sm Unit) (fun q => cn_of (md q) (mz q) (mdil q) (mc q) (msq q) (cc q) (superFin_of (df q) (sf q) (db q))
      (denseFin_of (dm (Fin q)) (sm (Fin q)) (dd q)))
    scale pair jmono meet det lat s z

theorem compat_r10 : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_r10_of pullFin_imported pullFib_imported pullJetLe_imported pullLen_imported lenSum_imported pullRank_imported
    pullSplit_imported pairStep_imported jetStepInt_imported chartSat_imported chartRkPieces_imported stdTrunc_imported
    stdMono_imported supVal_imported kerSplit_imported satDiv_imported hilbSlope_imported stdMulInto_imported
    mapLeIff_imported eqOfLeRank_imported truncNullity_imported projFormula_imported comapMono_imported truncPi_imported
    shiftPi_imported mulRank_imported rankZero_imported (fun _ _ => distMaxL_imported) (fun _ _ => sqIntL_imported)
    (fun _ => momDist_imported) (fun _ => momZero_imported) (fun _ => momDil_imported) (fun _ => momConv_imported)
    (fun _ => momConvSq_imported) (fun _ => convComm_imported) (fun _ => degForm_imported) (fun _ => stepForm_imported)
    (fun _ => degBound_imported) (fun _ => discDist_imported)
    scale_imported oneStepPair_imported jetMono_imported meetLe_imported toZeroDet_imported genLattice_imported
/-- `subLeGen`, ours down to the round-10 leaves (release leaves plugged in). -/
theorem subLeGen_r10_deep {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree)
    (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  compat_r10 s z f g 𝔞 𝔟 ha hb
/-- The CN layer alone (the release's `measureIntegrableBound` kept). -/
theorem compat_r10a : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_r9_of pullFin_imported pullFib_imported pullJetLe_imported pullLen_imported lenSum_imported pullRank_imported
    pullSplit_imported pairStep_imported jetStepInt_imported chartSat_imported chartRkPieces_imported stdTrunc_imported
    stdMono_imported supVal_imported kerSplit_imported satDiv_imported hilbSlope_imported stdMulInto_imported
    mapLeIff_imported eqOfLeRank_imported truncNullity_imported projFormula_imported comapMono_imported truncPi_imported
    shiftPi_imported mulRank_imported rankZero_imported distMax_imported sqInt_imported jetCN_r10a scale_imported
    oneStepPair_imported jetMono_imported meetLe_imported toZeroDet_imported genLattice_imported
theorem subLeGen_r10a {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree)
    (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  compat_r10a s z f g 𝔞 𝔟 ha hb
end ImportedR10
section R11Leaves
open Set

/-! ## Birkhoff: two chains in a modular lattice span a distributive sublattice (Mathlib only) -/
section Birkhoff
variable {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
  {x : α → L} {y : β → L}

/-- The "rectangle" `x_a ⊓ y_b` at a grid point `p = (a, b)`. -/
def rect (x : α → L) (y : β → L) (p : α × β) : L := x p.1 ⊓ y p.2

omit [OrderBot L] [IsModularLattice L] in
theorem rect_anti (hx : Antitone x) (hy : Antitone y) {p q : α × β} (h₁ : p.1 ≤ q.1) (h₂ : p.2 ≤ q.2) :
    rect x y q ≤ rect x y p :=
  inf_le_inf (hx h₁) (hy h₂)

omit [OrderBot L] [IsModularLattice L] in
/-- Two rectangles meet in the rectangle at the componentwise maximum. -/
theorem rect_inf (hx : Antitone x) (hy : Antitone y) (p q : α × β) :
    rect x y p ⊓ rect x y q = rect x y (max p.1 q.1, max p.2 q.2) := by
  change x p.1 ⊓ y p.2 ⊓ (x q.1 ⊓ y q.2) = x (p.1 ⊔ q.1) ⊓ y (p.2 ⊔ q.2)
  rw [hx.map_sup, hy.map_sup, inf_inf_inf_comm]

open Classical in
/-- Meeting a join of rectangles with `x_a` moves every grid point to first coordinate `≥ a`
(modular law against the lowest rectangle below `a`). -/
theorem sup_inf_left_le (hx : Antitone x) (hy : Antitone y) (s : Finset (α × β)) (a : α) :
    s.sup (rect x y) ⊓ x a ≤ (s.image fun p => (max p.1 a, p.2)).sup (rect x y) := by
  set R := (s.image fun p => (max p.1 a, p.2)).sup (rect x y)
  have hR : ∀ p ∈ s, rect x y (max p.1 a, p.2) ≤ R := fun p hp => Finset.le_sup (Finset.mem_image_of_mem _ hp)
  have hRa : R ≤ x a := Finset.sup_le fun q hq => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    exact inf_le_of_left_le (hx (le_max_right _ _))
  by_cases h : ∃ p ∈ s, p.1 < a
  · obtain ⟨p₀, hp₀, hmin⟩ := (s.filter fun p => p.1 < a).exists_min_image Prod.snd
      (by obtain ⟨p, hp, h⟩ := h; exact ⟨p, Finset.mem_filter.2 ⟨hp, h⟩⟩)
    rw [Finset.mem_filter] at hp₀
    have hs : s.sup (rect x y) ≤ R ⊔ y p₀.2 := Finset.sup_le fun p hp => by
      rcases le_or_gt a p.1 with h' | h'
      · refine le_sup_of_le_left ?_
        simpa [max_eq_left h'] using hR p hp
      · exact le_sup_of_le_right (inf_le_of_right_le (hy (hmin p (Finset.mem_filter.2 ⟨hp, h'⟩))))
    have hlow : y p₀.2 ⊓ x a ≤ R := by
      have := hR p₀ hp₀.1
      rw [max_eq_right hp₀.2.le] at this
      exact (inf_comm _ _).le.trans this
    calc s.sup (rect x y) ⊓ x a ≤ (R ⊔ y p₀.2) ⊓ x a := inf_le_inf_right _ hs
      _ = R ⊔ y p₀.2 ⊓ x a := sup_inf_assoc_of_le _ hRa
      _ ≤ R := sup_le le_rfl hlow
  · simp only [not_exists, not_and, not_lt] at h
    refine inf_le_of_left_le (Finset.sup_le fun p hp => ?_)
    simpa [max_eq_left (h p hp)] using hR p hp

/-- Removing a rectangle of `t` that lies below a rectangle of `s` (modular law). -/
theorem inf_le_of_erase {s t : Finset (α × β)} {z : L} {p q : α × β} (hp : p ∈ s) (hq : q ∈ t)
    (hpq : rect x y q ≤ rect x y p) (H : ∀ p ∈ s, ∀ q ∈ t, rect x y p ⊓ rect x y q ≤ z)
    (ih : s.sup (rect x y) ⊓ (t.erase q).sup (rect x y) ≤ z) :
    s.sup (rect x y) ⊓ t.sup (rect x y) ≤ z := by
  classical
  rw [← Finset.insert_erase hq, Finset.sup_insert, inf_comm,
    sup_inf_assoc_of_le _ (hpq.trans (Finset.le_sup hp))]
  exact sup_le ((le_inf hpq le_rfl).trans (H p hp q hq)) ((inf_comm _ _).le.trans ih)

/-- The inductive statement: a meet of two joins of rectangles lies below any `z` above all pairwise meets. -/
def TwoChainLe (x : α → L) (y : β → L) (z : L) (n : ℕ) : Prop :=
  ∀ s t : Finset (α × β), s.card + t.card ≤ n → (∀ p ∈ s, ∀ q ∈ t, rect x y p ⊓ rect x y q ≤ z) →
    s.sup (rect x y) ⊓ t.sup (rect x y) ≤ z

/-- One step: `u ∈ s`, `v ∈ t` with `u.1 ≤ v.1` and `v.1` least in `t`. -/
theorem twoChainLe_step (hx : Antitone x) (hy : Antitone y) {z : L} {n : ℕ} (ih : TwoChainLe x y z n)
    {s t : Finset (α × β)} (hn : s.card + t.card ≤ n + 1) (H : ∀ p ∈ s, ∀ q ∈ t, rect x y p ⊓ rect x y q ≤ z)
    {u v : α × β} (hu : u ∈ s) (hv : v ∈ t) (huv : u.1 ≤ v.1) (hmin : ∀ q ∈ t, v.1 ≤ q.1) :
    s.sup (rect x y) ⊓ t.sup (rect x y) ≤ z := by
  classical
  set s' := s.image fun p => (max p.1 v.1, p.2)
  have ht : t.sup (rect x y) ≤ x v.1 := Finset.sup_le fun q hq => inf_le_of_left_le (hx (hmin q hq))
  have hshift : s.sup (rect x y) ⊓ t.sup (rect x y) ≤ s'.sup (rect x y) ⊓ t.sup (rect x y) :=
    le_inf ((inf_le_inf_left _ ht).trans (sup_inf_left_le hx hy s v.1)) inf_le_right
  have hcard : s'.card ≤ s.card := Finset.card_image_le
  have H' : ∀ p ∈ s', ∀ q ∈ t, rect x y p ⊓ rect x y q ≤ z := fun p' hp' q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    exact (inf_le_inf_right _ (rect_anti hx hy (p := p) (q := (max p.1 v.1, p.2)) (le_max_left _ _) le_rfl)).trans
      (H p hp q hq)
  have hu' : (v.1, u.2) ∈ s' := Finset.mem_image.2 ⟨u, hu, by rw [max_eq_right huv]⟩
  refine hshift.trans ?_
  rcases le_total u.2 v.2 with h | h
  · refine inf_le_of_erase hu' hv (rect_anti hx hy le_rfl h) H' (ih _ _ ?_ fun p hp q hq => H' p hp q
      (Finset.mem_of_mem_erase hq))
    have := Finset.card_erase_add_one hv
    omega
  · rw [inf_comm]
    refine inf_le_of_erase hv hu' (rect_anti hx hy le_rfl h) (fun q hq p hp => (inf_comm _ _).le.trans (H' p hp q hq))
      (ih _ _ ?_ fun q hq p hp => (inf_comm _ _).le.trans (H' p (Finset.mem_of_mem_erase hp) q hq))
    have := Finset.card_erase_add_one hu'
    omega

theorem twoChainLe_all (hx : Antitone x) (hy : Antitone y) (z : L) (n : ℕ) : TwoChainLe x y z n := by
  induction n with
  | zero =>
    intro s t hn _
    rw [Finset.card_eq_zero.1 (show s.card = 0 by omega), Finset.sup_empty, bot_inf_eq]
    exact bot_le
  | succ n ih =>
    intro s t hn H
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    obtain ⟨u, hu, hmu⟩ := s.exists_min_image Prod.fst hs
    obtain ⟨v, hv, hmv⟩ := t.exists_min_image Prod.fst ht
    rcases le_total u.1 v.1 with h | h
    · exact twoChainLe_step hx hy ih hn H hu hv h hmv
    · rw [inf_comm]
      exact twoChainLe_step hx hy ih (by omega) (fun q hq p hp => (inf_comm _ _).le.trans (H p hp q hq)) hv hu h hmu

/-- **Ours** [`LatticeInfCommTheory.supIdentity_12` = `ArithmeticProofFramework.supIdentity_5`] (Mathlib only;
Birkhoff): joins of rectangles of two chains distribute, `(⨆_s) ⊓ (⨆_t) = ⨆_{s × t} rect(p ∨ q)`. -/
theorem twoChain_inf (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    s.sup (rect x y) ⊓ t.sup (rect x y) = (s ×ˢ t).sup fun q => rect x y (max q.1.1 q.2.1, max q.1.2 q.2.2) := by
  refine le_antisymm (twoChainLe_all hx hy _ _ s t le_rfl fun p hp q hq => ?_) (Finset.sup_le fun q hq => ?_)
  · rw [rect_inf hx hy]
    exact Finset.le_sup (f := fun q : (α × β) × α × β => rect x y (max q.1.1 q.2.1, max q.1.2 q.2.2))
      (Finset.mk_mem_product hp hq)
  · rw [Finset.mem_product] at hq
    rw [← rect_inf hx hy]
    exact inf_le_inf (Finset.le_sup hq.1) (Finset.le_sup hq.2)

end Birkhoff

/-! ## Choquet superadditivity for a supermodular set function (Mathlib only) -/
section Choquet
variable {ι : Type*} [DecidableEq ι]

/-- `g` agrees with the additive set function of `m` on the chain of level sets of `f` inside `P`. -/
def LevelAdd (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter (fun i => c ≤ f i), m i

omit [DecidableEq ι] in
theorem LevelAdd.total {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ} (h : LevelAdd g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.finite_toSet.image f).bddBelow
  have e : (P.filter fun i => c ≤ f i) = P := Finset.filter_true_of_mem fun i hi => hc (mem_image_of_mem f hi)
  simpa only [e] using h c

/-- Adding an element of least `f`-value: its weight is the marginal `g(P ∪ {a}) − g(P)`. -/
theorem LevelAdd.cons {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ} (h : LevelAdd g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    LevelAdd g f (insert a P) (Function.update m a (g (insert a P) - g P)) := fun c => by
  have keep : ∀ D ⊆ P, ∑ i ∈ D, Function.update m a (g (insert a P) - g P) i = ∑ i ∈ D, m i :=
    fun D hD => Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (hD hi) ha) _ _
  rw [Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.filter_true_of_mem fun i hi => hc.trans (least i hi), Finset.sum_insert ha, keep P subset_rfl,
      Function.update_self, ← h.total, sub_add_cancel]
  · rw [keep _ (Finset.filter_subset _ _), h c]

/-- Every `g` with `g ∅ = 0` is additive along the chain of level sets of any `f`. -/
theorem levelAdd_exists {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) : ∃ m, LevelAdd g f P m := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0⟩
  | insert a P ha least ih => exact ih.elim fun m hm => ⟨_, hm.cons ha least⟩

/-- **Ours** [`IsUpperSetMeasurableSndTheory.sumBound_119`] (Mathlib only; Shapley 1971, Edmonds 1970): for `g`
supermodular on up-sets with `g ∅ = 0` and `f` strictly monotone, the greedy vector along the level sets of `f` is in
the core: `g D ≤ Σ_D m` on every up-set `D`. -/
theorem greedy_core [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, LevelAdd g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0, fun D hD _ => by simp [Finset.subset_empty.1 hD, h0]⟩
  | insert a P ha least ih =>
    have up : IsUpperSet (P : Set ι) := fun i j hij hi => by
      refine (Finset.mem_insert.1 (hP hij (Finset.mem_insert_of_mem hi))).resolve_left fun e => ?_
      subst e
      exact (hf (hij.lt_of_ne fun e => ha (e ▸ hi))).not_ge (least i hi)
    obtain ⟨m, hm, le⟩ := ih up
    refine ⟨_, hm.cons ha least, fun D hD hD' => ?_⟩
    have keep : ∑ i ∈ D ∩ P, Function.update m a (g (insert a P) - g P) i = ∑ i ∈ D ∩ P, m i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_inter.1 hi).2 ha) _ _
    have low := le (D ∩ P) Finset.inter_subset_right (Finset.coe_inter D P ▸ hD'.inter up)
    by_cases haD : a ∈ D
    · have union : D ∪ P = insert a P := (Finset.union_subset hD (Finset.subset_insert a P)).antisymm
        (Finset.insert_subset (Finset.mem_union_left P haD) Finset.subset_union_right)
      have inter : insert a (D ∩ P) = D := by rw [← Finset.inter_insert_of_mem haD, Finset.inter_eq_left.2 hD]
      have step := sup D P hD' up
      have sum := Finset.sum_insert (s := D ∩ P) (a := a) (f := Function.update m a (g (insert a P) - g P))
        (by simp [ha])
      rw [union] at step
      rw [inter, keep, Function.update_self] at sum
      linarith
    · have inter : D ∩ P = D := Finset.inter_eq_left.2 ((Finset.subset_insert_iff_of_notMem haD).1 hD)
      rwa [← keep, inter] at low

/-- The layer-cake kernel of a point mass at `s`: `∫ ker s = s`. -/
noncomputable def ker (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

theorem ker_eq (s : ℝ) : ker s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [ker, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

theorem ioc_integrable (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

theorem ker_integrable (s : ℝ) : Integrable (ker s) := by
  rw [ker_eq]; exact (ioc_integrable _ _).sub (ioc_integrable _ _)

theorem ker_integral (s : ℝ) : ∫ a, ker s a = s := by
  rw [ker_eq, integral_sub (ioc_integrable _ _) (ioc_integrable _ _), integral_indicator_one measurableSet_Ioc,
    integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, Real.volume_real_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

variable [Fintype ι]

/-- The Choquet integrand of `f` for the capacity `g`, normalised at `0`. -/
noncomputable def choq (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem choq_add_eq (m f : ι → ℝ) : choq (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i * ker (f i) a := by
  funext a
  simp only [choq, ker, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem choq_add_integrable (m f : ι → ℝ) : Integrable (choq (fun D => ∑ i ∈ D, m i) f) := by
  rw [choq_add_eq]
  exact integrable_finsetSum _ fun i _ => (ker_integrable _).const_mul _

omit [DecidableEq ι] in
/-- For an additive capacity the Choquet integral is the `m`-weighted sum. -/
theorem choq_add_integral (m f : ι → ℝ) : ∫ a, choq (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  rw [choq_add_eq, integral_finsetSum _ fun i _ => (ker_integrable _).const_mul _]
  simp only [integral_const_mul, ker_integral]

omit [DecidableEq ι] in
theorem LevelAdd.choq_eq {g : Finset ι → ℝ} {f m : ι → ℝ} (h : LevelAdd g f Finset.univ m) :
    choq g f = choq (fun D => ∑ i ∈ D, m i) f := by
  funext a
  rw [choq, choq, h a, h.total]

theorem choq_integrable {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (choq g f) := by
  obtain ⟨m, hm⟩ := levelAdd_exists h0 f Finset.univ
  rw [hm.choq_eq]
  exact choq_add_integrable m f

/-- **Ours** [`IsUpperSetMeasurableSndTheory.univFilterBound`] (Mathlib only; Choquet 1953, Schmeidler 1986,
Denneberg Prop. 6.3): the Choquet integral of a supermodular capacity is superadditive on comonotone pairs. -/
theorem choquet_super [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f') (strict : StrictMono fun i => f i + f' i) :
    (∫ a, choq g f a) + ∫ a, choq g f' a ≤ ∫ a, choq g (fun i => f i + f' i) a := by
  obtain ⟨m, hm, le⟩ := greedy_core h0 sup strict Finset.univ (by simpa using isUpperSet_univ)
  have bound : ∀ u : ι → ℝ, Monotone u → ∫ a, choq g u a ≤ ∑ i, m i * u i := fun u hu => by
    rw [← choq_add_integral]
    refine integral_mono (choq_integrable h0 u) (choq_add_integrable m u) fun a => ?_
    rw [choq, choq, hm.total]
    refine sub_le_sub_right (le _ (Finset.subset_univ _) fun i j hij hi => ?_) _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi ⊢
    exact hi.trans (hu hij)
  rw [hm.choq_eq, choq_add_integral]
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (bound f hf) (bound f' hf')

end Choquet

/-! ## The grid of two finite-range filtrations -/
open ArithmeticProofFramework ArithmeticProofFramework.L2Filtration

section Grid
variable {L : Type*} [CompleteRankLattice L]

/-- **Ours** [`RealValuedLattice.isModularLatticeInProof`] (class fields only): a real rank makes `L` modular. -/
theorem rk_modular : IsModularLattice L := ⟨fun {x} y {z} h => by
  have l : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)
  have e₁ := RealValuedLattice.val_sup_add_val_inf (x ⊔ y) z
  have e₂ := RealValuedLattice.val_sup_add_val_inf y z
  have e₃ := RealValuedLattice.val_sup_add_val_inf x (y ⊓ z)
  have e₄ := RealValuedLattice.val_sup_add_val_inf x y
  rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at e₁
  rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at e₃
  exact (l.eq_or_lt.resolve_right fun c => (RealValuedLattice.strict c).not_ge (by linarith)).ge⟩

/-- A finite chain of jump points `β₀ < … < βₙ` for `x`: `x` is `⊤` at `β₀`, and every non-`⊥` step value is
taken at a jump point to the right. -/
structure Chain (x : L2Filtration L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)

/-- The last point at which `x` is still `≥ v`. -/
noncomputable def lastAt (x : L2Filtration L) (v : L) : ℝ := sSup {b | v ≤ x.step b}

/-- **Ours** (structure fields only): a non-`⊥` step value is taken up to a last point (left continuity). -/
theorem lastAt_spec (x : L2Filtration L) {a : ℝ} (ha : x.step a ≠ ⊥) :
    a ≤ lastAt x (x.step a) ∧ x.step (lastAt x (x.step a)) = x.step a := by
  have bdd : BddAbove {b | x.step a ≤ x.step b} := by
    by_contra h
    refine ha (le_bot_iff.1 ?_)
    rw [← x.bot]
    refine le_iInf fun b => ?_
    obtain ⟨c, hc, hbc⟩ := not_bddAbove_iff.1 h b
    exact le_trans hc (x.anti hbc.le)
  have hle : a ≤ lastAt x (x.step a) := le_csSup bdd (le_refl (x.step a))
  refine ⟨hle, le_antisymm (x.anti hle) ?_⟩
  rw [x.left (lastAt x (x.step a))]
  refine le_iInf₂ fun c hc => ?_
  obtain ⟨d, hd, hcd⟩ := exists_lt_of_lt_csSup ⟨a, le_refl (x.step a)⟩ hc
  exact le_trans hd (x.anti hcd.le)

/-- **Ours** (structure fields only): a finite-range filtration reaches `⊤`. -/
theorem top_of_fin {x : L2Filtration L} (hx : (range x.step).Finite) : ∃ a, x.step a = ⊤ := by
  obtain ⟨a, -, hmax⟩ := Set.Finite.exists_maximalFor' x.step univ (by rwa [image_univ]) univ_nonempty
  refine ⟨a, top_le_iff.1 ?_⟩
  rw [← x.top]
  refine iSup_le fun b => ?_
  rcases le_total a b with h | h
  · exact x.anti h
  · exact hmax (mem_univ b) (x.anti h)

/-- **Ours** [`IsUpperSetMeasurableSndTheory.strictMonoEqUniv` ← `L2Filtration.strictMonoEqStep`] (structure fields
only): a finite-range filtration has a finite chain of jump points. -/
theorem chain_of_fin {x : L2Filtration L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), Chain x β := by
  classical
  obtain ⟨a₀, h₀⟩ := top_of_fin hx
  set B : Finset ℝ := insert a₀ (hx.toFinset.image (lastAt x))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨a₀, Finset.mem_insert_self _ _⟩)
  have idx {b : ℝ} (hb : b ∈ B) : ∃ i, B.orderEmbOfFin hn i = b := by
    rwa [← Finset.mem_coe, ← B.range_orderEmbOfFin hn] at hb
  refine ⟨n, B.orderEmbOfFin hn, (B.orderEmbOfFin hn).strictMono, ?_, fun a => ?_⟩
  · obtain ⟨i, hi⟩ := idx (Finset.mem_insert_self a₀ _)
    refine top_le_iff.1 (h₀.ge.trans (x.anti ?_))
    rw [← hi]
    exact (B.orderEmbOfFin hn).monotone (Fin.zero_le i)
  · by_cases ha : x.step a = ⊥
    · exact .inl ha
    · obtain ⟨hle, heq⟩ := lastAt_spec x ha
      obtain ⟨i, hi⟩ := idx (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x.step a, hx.mem_toFinset.2 ⟨a, rfl⟩, rfl⟩))
      refine .inr ⟨i, ?_, ?_⟩
      · rw [hi]; exact hle
      · rw [hi, heq]

variable {x y : L2Filtration L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

theorem Chain.anti (h : Chain x β) : Antitone fun i => x.step (β i) := x.anti.comp_monotone h.strict.monotone

/-- The lattice element of a set `D` of grid points: `⨆_{(i,j) ∈ D} x_{βᵢ} ⊓ y_{γⱼ}`. -/
def grid (x y : L2Filtration L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup (rect (fun i => x.step (β i)) (fun j => y.step (γ j)))

theorem grid_le {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)} (hp : p ∈ D) :
    x.step (β p.1) ⊓ y.step (γ p.2) ≤ grid x y β γ D :=
  Finset.le_sup (f := rect (fun i => x.step (β i)) (fun j => y.step (γ j))) hp

theorem grid_union (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    grid x y β γ (D ∪ E) = grid x y β γ D ⊔ grid x y β γ E := Finset.sup_union

/-- **Ours** [`IsUpperSetMeasurableSndTheory.framePreIdentity_10`]: on up-sets of the grid, `grid` preserves meets
(Birkhoff, `twoChain_inf`). -/
theorem grid_inter (hx : Chain x β) (hy : Chain y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1)))) (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    grid x y β γ (D ∩ E) = grid x y β γ D ⊓ grid x y β γ E := by
  have : IsModularLattice L := rk_modular
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right)) ?_
  rw [grid, grid, twoChain_inf hx.anti hy.anti D E]
  refine Finset.sup_le fun q hq => ?_
  rw [Finset.mem_product] at hq
  refine grid_le (Finset.mem_inter.2 ⟨Finset.mem_coe.1 (hD ?_ (Finset.mem_coe.2 hq.1)),
    Finset.mem_coe.1 (hE ?_ (Finset.mem_coe.2 hq.2))⟩)
  · exact ⟨le_max_left _ _, le_max_left _ _⟩
  · exact ⟨le_max_right _ _, le_max_right _ _⟩

theorem grid_top (hx : Chain x β) (hy : Chain y γ) : grid x y β γ Finset.univ = ⊤ :=
  top_le_iff.1 (by simpa [hx.top, hy.top] using grid_le (x := x) (y := y) (β := β) (γ := γ) (Finset.mem_univ (0, 0)))

/-- **Ours** [`stepEqFramePre_4`]. -/
theorem step_x (hx : Chain x β) (hy : Chain y γ) (a : ℝ) :
    x.step a = grid x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (Finset.mem_filter.1 hp).2))
  rcases hx.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hy.top]) (grid_le (p := (i, 0)) (by simpa using hi))

/-- **Ours** [`stepEqFramePre_2`]. -/
theorem step_y (hx : Chain x β) (hy : Chain y γ) (a : ℝ) :
    y.step a = grid x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (Finset.mem_filter.1 hp).2))
  rcases hy.next a with e | ⟨j, hj, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hx.top]) (grid_le (p := (0, j)) (by simpa using hj))

variable (L) in
/-- Joins commute with directed meets (continuity of the rank along chains)
[`CompleteRankLattice.supLeSupLeftSupLeSupRightEq`]. -/
def SupInfDir : Prop := ∀ {ι : Type} (a : ι → L), Directed (· ≥ ·) a → ∀ b : L, b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i

theorem iInf_sup_le (sid : SupInfDir L) {ι : Type} [LinearOrder ι] {u v : ι → L} (hu : Antitone u)
    (hv : Antitone v) : ⨅ c, (u c ⊔ v c) ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  rw [sid _ hv.directed_ge]
  refine le_iInf fun c => ?_
  rw [sup_comm (⨅ c, u c) (v c), sid _ hu.directed_ge]
  refine le_iInf fun d => iInf_le_of_le (max c d) ?_
  exact sup_le (le_sup_of_le_right (hu (le_max_right c d))) (le_sup_of_le_left (hv (le_max_left c d)))

theorem iInf_finsetSup_le (sid : SupInfDir L) {ι κ : Type} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) : ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s _ ih =>
    simp only [Finset.sup_insert]
    refine (iInf_sup_le sid (hu k) fun c d h => Finset.sup_mono_fun fun j _ => hu j h).trans (sup_le_sup_left ih _)

/-- **Ours** [`IsUpperSetMeasurableSndTheory.stepIdentity_44` + `CoeffCondition.stepEqUniv`]: at finite range the
`⨅_{c' < c}` regularisation in `⊞` can be dropped, `(x ⊞ y)_c = ⨆ᵢ x_{βᵢ} ⊓ y_{c − βᵢ}`. -/
theorem conv_step_fin (sid : SupInfDir L) (hx : Chain x β) (y : L2Filtration L) (c : ℝ) :
    (convolution x y).step c = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  have fin : ∀ c', ⨆ a, x.step a ⊓ y.step (c' - a) = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c' - β i) :=
    fun c' => by
    refine le_antisymm (iSup_le fun a => ?_) (Finset.sup_le fun i _ => le_iSup_of_le (β i) le_rfl)
    rcases hx.next a with e | ⟨i, hi, e⟩
    · simp [e]
    · rw [e]
      exact (inf_le_inf_left _ (y.anti (sub_le_sub_left hi c'))).trans
        (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c' - β i)) (Finset.mem_univ i))
  change ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) = _
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => (Finset.sup_le fun i _ => le_iSup_of_le (β i)
    (inf_le_inf_left _ (y.anti (sub_le_sub_right (le_of_lt hc') _)))))
  simp only [fin]
  rw [iInf_subtype']
  have : Nonempty (Set.Iio c) := Set.nonempty_Iio.to_subtype
  refine (iInf_finsetSup_le sid (u := fun i (c' : Set.Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i c₁ c₂ l => inf_le_inf_left _ (y.anti (sub_le_sub_right (Subtype.coe_le_coe.2 l) _))) _).trans
    (Finset.sup_mono_fun fun i _ => ?_)
  rw [← inf_iInf]
  refine inf_le_inf_left _ ?_
  rw [y.left (c - β i)]
  exact le_iInf₂ fun b hb => iInf_le_of_le ⟨b + β i, Set.mem_Iio.2 (lt_sub_iff_add_lt.1 (Set.mem_Iio.1 hb))⟩ (by simp)

/-- **Ours** [`stepEqFramePre_3`]: the steps of `x ⊞ y` are `grid` of the level sets of `β ∘ π₁ + γ ∘ π₂`. -/
theorem step_conv (sid : SupInfDir L) (hx : Chain x β) (hy : Chain y γ) (c : ℝ) :
    (convolution x y).step c = grid x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [conv_step_fin sid hx]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ grid_le (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ p.1))

/-- **Ours** [`IsUpperSetMeasurableSndTheory.degIdentity_13`]: an integrated degree is a Choquet integral. -/
theorem intDeg_choq {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L} (h0 : deg (F ∅) = 0)
    (top : F Finset.univ = ⊤) {z : L2Filtration L} {f : ι → ℝ}
    (step : ∀ a, z.step a = F (Finset.univ.filter fun i => a ≤ f i)) :
    integratedDegree deg z = ∫ a, choq (fun D => deg (F D)) f a := by
  have e : choq (fun D => deg (F D)) f = fun a => deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 := by
    funext a
    rw [choq, step, top]
  have int := choq_integrable (g := fun D => deg (F D)) h0 f
  rw [e] at int ⊢
  show (∫ a in Ioi (0 : ℝ), deg (z.step a)) + ∫ a in Iic (0 : ℝ), (deg (z.step a) - deg ⊤) = _
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

/-- **Ours** [`L2Filtration.degBoundInProof_2`]: Choquet superadditivity of integrated supermodular degrees at finite
range, from the continuity of the rank along chains (`SupInfDir`) alone. -/
theorem degBound_of (sid : SupInfDir L) : DegBound L := fun deg h0 sup x y hx hy => by
  obtain ⟨n, β, hβ⟩ := chain_of_fin hx
  obtain ⟨m, γ, hγ⟩ := chain_of_fin hy
  have bot : deg (grid x y β γ ∅) = 0 := h0
  rw [intDeg_choq bot (grid_top hβ hγ) (step_x hβ hγ), intDeg_choq bot (grid_top hβ hγ) (step_y hβ hγ),
    intDeg_choq bot (grid_top hβ hγ) (step_conv sid hβ hγ)]
  refine choquet_super bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [grid_union, grid_inter hβ hγ hD hE]
    exact sup _ _
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)

end Grid

/-! ## The apartment of `x, y`: the joint measure of `(x, x ⊞ y)` -/
section Apartment
variable (L : Type*) [CompleteRankLattice L]
open Filter Topology

/-- `J(x, x ⊞ y) = (p₁, p₁ + p₂)_* J(x, y)` [`L2Filtration.evalIffEqMeasure`]. -/
def JointConv : Prop := ∀ x y : L2Filtration L,
  jointRankMeasure x (convolution x y) = (jointRankMeasure x y).map fun p => (p.1, p.1 + p.2)
/-- Second moments are marginal [`IntegralMapAemeasurableTheory.measureIdentity_33`]. -/
def MomFst : Prop := ∀ x y : L2Filtration L, mixedMoment x x = ∫ p, p.1 ^ 2 ∂jointRankMeasure x y
/-- [`IntegralMapAemeasurableTheory.measureIdentity_35`]. -/
def MomSnd : Prop := ∀ x y : L2Filtration L, mixedMoment y y = ∫ p, p.2 ^ 2 ∂jointRankMeasure x y
/-- The coordinates are square integrable for the joint measure [`memLpGtMeasure`, `memLpGtMeasure_2`]. -/
def JointL2 : Prop := ∀ x y : L2Filtration L, MemLp (fun p : ℝ × ℝ => p.1) 2 (jointRankMeasure x y) ∧
  MemLp (fun p : ℝ × ℝ => p.2) 2 (jointRankMeasure x y)
/-- The joint measure on quadrants [`L2Filtration.jointRankMeasure_Ici_prod_Ici`]. -/
def JointQuad : Prop := ∀ (x y : L2Filtration L) (a b : ℝ),
  (jointRankMeasure x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)
/-- A finite measure with the quadrant values of `J(x, y)` is `J(x, y)` [`L2Filtration.measureIdentity`]. -/
def QuadUnique : Prop := ∀ (x y : L2Filtration L) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ],
  (∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) → jointRankMeasure x y = μ
/-- The joint rank measure is finite [`L2Filtration.instIsFiniteMeasureProdRealJointRankMeasure`]. -/
def JointFinite : Prop := ∀ x y : L2Filtration L, IsFiniteMeasure (jointRankMeasure x y)
/-- Rank is continuous along increasing families [`CompleteRankLattice.tendstoGtAtTop_7`]. -/
def RankMono : Prop := ∀ {ι : Type} [SemilatticeSup ι] [Nonempty ι] (u : ι → L), Monotone u →
  Tendsto (fun i => val (u i)) atTop (𝓝 (val (⨆ i, u i)))
/-- Rank is continuous along decreasing families [`CompleteRankLattice.tendstoGtAtTop_6`]. -/
def RankAnti : Prop := ∀ {ι : Type} [SemilatticeSup ι] [Nonempty ι] (u : ι → L), Antitone u →
  Tendsto (fun i => val (u i)) atTop (𝓝 (val (⨅ i, u i)))
/-- Meets commute with directed joins [`CompleteRankLattice.infLeInfLeftRelBoundEq`]. -/
def InfSupDir : Prop := ∀ {ι : Type} (a : ι → L), Directed (· ≤ ·) a → ∀ b : L, b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i

variable {L}

/-- **Ours** [`IntegralMapAemeasurableTheory.measureEqAdd_2`]: quadratic forms integrate to moments. -/
theorem momQuad_of (mf : MomFst L) (ms : MomSnd L) (jl : JointL2 L) (x y : L2Filtration L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂jointRankMeasure x y =
      α * mixedMoment x x + β * mixedMoment y y + γ * mixedMoment x y := by
  have h₁ : Integrable (fun p : ℝ × ℝ => α * p.1 ^ 2) (jointRankMeasure x y) := (jl x y).1.integrable_sq.const_mul α
  have h₂ : Integrable (fun p : ℝ × ℝ => β * p.2 ^ 2) (jointRankMeasure x y) := (jl x y).2.integrable_sq.const_mul β
  have h₁₂ : Integrable (fun p : ℝ × ℝ => α * p.1 ^ 2 + β * p.2 ^ 2) (jointRankMeasure x y) := h₁.add h₂
  have h₃ : Integrable (fun p : ℝ × ℝ => γ * (p.1 * p.2)) (jointRankMeasure x y) :=
    ((jl x y).1.integrable_mul (jl x y).2).const_mul γ
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_const_mul,
    ← mf x y, ← ms x y]
  rfl

/-- **Ours** [`IntegralMapAemeasurableTheory.addIdentity_498`]: `⟨x, x ⊞ y⟩ = |x|² + ⟨x, y⟩` (the apartment). -/
theorem momConv_of (jc : JointConv L) (mf : MomFst L) (ms : MomSnd L) (jl : JointL2 L) :
    ∀ x y : L2Filtration L, mixedMoment x (convolution x y) = mixedMoment x x + mixedMoment x y := fun x y => by
  calc mixedMoment x (convolution x y)
      = ∫ p, (1 * p.1 ^ 2 + 0 * p.2 ^ 2 + 1 * (p.1 * p.2)) ∂jointRankMeasure x y := by
        show ∫ p, p.1 * p.2 ∂jointRankMeasure x (convolution x y) = _
        rw [jc, integral_map (by fun_prop) (by fun_prop)]
        congr 1; ext p; ring
    _ = mixedMoment x x + mixedMoment x y := by rw [momQuad_of mf ms jl]; ring

/-- **Ours** [`IntegralMapAemeasurableTheory.addIdentity_579`]: `|x ⊞ y|² = |x|² + |y|² + 2⟨x, y⟩`. -/
theorem momConvSq_of (jc : JointConv L) (mf : MomFst L) (ms : MomSnd L) (jl : JointL2 L) :
    ∀ x y : L2Filtration L, mixedMoment (convolution x y) (convolution x y) =
      mixedMoment x x + mixedMoment y y + 2 * mixedMoment x y := fun x y => by
  calc mixedMoment (convolution x y) (convolution x y)
      = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + 2 * (p.1 * p.2)) ∂jointRankMeasure x y := by
        rw [ms x (convolution x y), jc, integral_map (by fun_prop) (by fun_prop)]
        congr 1; ext p; ring
    _ = mixedMoment x x + mixedMoment y y + 2 * mixedMoment x y := by rw [momQuad_of mf ms jl]; ring

/-! ### One layer down: `JointConv` from quadrant values -/

/-- The open half-plane `{p₁ + p₂ > c}` as a lattice element: `⨆_{q ∈ ℚ², q₁ + q₂ > c} x_{q₁} ⊓ y_{q₂}`. -/
noncomputable def diagSup (x y : L2Filtration L) (c : ℝ) : L :=
  ⨆ q : {q : ℚ × ℚ // c < (q.1 : ℝ) + q.2}, x.step q.1.1 ⊓ y.step q.1.2

theorem rat_below {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) :
    ∃ q : {q : ℚ × ℚ // c < (q.1 : ℝ) + q.2}, (q.1.1 : ℝ) ≤ p.1 ∧ (q.1.2 : ℝ) ≤ p.2 := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by simp only; linarith⟩, r₁.le, r₂.le⟩

theorem le_diagSup {x y : L2Filtration L} {c a b : ℝ} (h : c < a + b) : x.step a ⊓ y.step b ≤ diagSup x y c := by
  obtain ⟨q, h₁, h₂⟩ := rat_below (p := (a, b)) h
  exact le_iSup_of_le q (inf_le_inf (x.anti h₁) (y.anti h₂))

theorem diagSup_anti (x y : L2Filtration L) : Antitone (diagSup x y) := fun c c' h =>
  iSup_le fun q => le_iSup_of_le (⟨q.1, h.trans_lt q.2⟩ : {q : ℚ × ℚ // c < (q.1 : ℝ) + q.2}) le_rfl

/-- **Ours** [`IsUpperSetMeasurableSndTheory.stepEqIio_4`]: `(x ⊞ y)_c = ⨅_{c' < c} (half-plane above c')`. -/
theorem conv_step_diag (x y : L2Filtration L) (c : ℝ) :
    (convolution x y).step c = ⨅ c' : Set.Iio c, diagSup x y c' := by
  change ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) = _
  rw [iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (Set.mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => le_diagSup (by linarith))
  · exact le_iSup_of_le (q.1.1 : ℝ) (inf_le_inf_left _ (y.anti (by linarith [q.2])))

/-- **Ours** (structure eta): an L² filtration is determined by its steps. -/
theorem step_inj {u v : L2Filtration L} (h : u.step = v.step) : u = v := by
  cases u; cases v; cases h; rfl

/-- **Ours** [`L2Filtration.convolution_comm`] (definitional): `x ⊞ y = y ⊞ x`, reindexing `a ↦ c − a`. -/
theorem convComm_of : ConvComm L := fun x y => by
  have h : ∀ (x y : L2Filtration L) (c : ℝ), ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
    fun x y c => iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])
  refine step_inj (funext fun c => ?_)
  change ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) = ⨅ c' ∈ Set.Iio c, ⨆ a, y.step a ⊓ x.step (c' - a)
  simp only [(h x y _).antisymm (h y x _)]

/-- **Ours** [`IsUpperSetMeasurableSndTheory.evalIffEqMeasure`]: the joint measure of `(x, x ⊞ y)` is the image of
`J(x, y)` under `(p₁, p₂) ↦ (p₁, p₁ + p₂)` — checked on quadrants, by monotone limits. -/
theorem jointConv_of (jf : JointFinite L) (qu : QuadUnique L) (ra : RankAnti L)
    (qd : ∀ (x y : L2Filtration L) (a c : ℝ),
      (jointRankMeasure x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ diagSup x y c)) :
    JointConv L := fun x y => by
  have := jf x y
  refine qu x (convolution x y) _ fun a c => ?_
  have : Nonempty (Set.Iio c) := Set.nonempty_Iio.to_subtype
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), conv_step_diag, inf_iInf]
  have hset : (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) ⁻¹' (Ici a ×ˢ Ici c) =
      ⋂ c' : Set.Iio c, ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | (c' : ℝ) < p.1 + p.2}) := by
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_iInter, mem_inter_iff, mem_ofPred_eq, Subtype.forall, mem_Iio]
    exact ⟨fun h b hb => ⟨h.1, hb.trans_le h.2⟩, fun h => ⟨(h (c - 1) (by linarith)).1,
      le_of_forall_lt fun b hb => (h b hb).2⟩⟩
  rw [hset]
  have lim := (ENNReal.tendsto_toReal (measure_ne_top (jointRankMeasure x y) _)).comp
    (tendsto_measure_iInter_atTop (μ := jointRankMeasure x y)
      (s := fun c' : Set.Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p | (c' : ℝ) < p.1 + p.2})
      (fun _ => by measurability)
      (fun _ _ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
      ⟨Classical.arbitrary _, measure_ne_top _ _⟩)
  refine tendsto_nhds_unique (lim.congr fun c' => ?_)
    (ra _ fun c₁ c₂ l => inf_le_inf_left _ (diagSup_anti x y (Subtype.coe_le_coe.2 l)))
  exact qd x y a c'

/-! ### Two layers down: the quadrant values of half-planes (inclusion–exclusion + monotone limits) -/

/-- The quadrant element `x_{p₁} ⊓ y_{p₂}`. -/
def corner (x y : L2Filtration L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

theorem corner_inf_sup {x y : L2Filtration L} {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    corner x y p ⊓ s.sup (fun i => corner x y (f i)) = s.sup fun i => corner x y (p ⊔ f i) := by
  classical
  have : IsModularLattice L := rk_modular
  have h := twoChain_inf x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h

theorem real_Ici (jq : JointQuad L) (x y : L2Filtration L) (p : ℝ × ℝ) :
    (jointRankMeasure x y).real (Ici p) = val (corner x y p) := by
  rw [← Ici_prod_Ici]
  exact jq x y p.1 p.2

/-- **Ours** [`IsUpperSetMeasurableSndTheory.realEqSup`]: finite unions of quadrants (inclusion–exclusion against
modularity of the rank, with Birkhoff for the meets). -/
theorem real_finUnion (jf : JointFinite L) (jq : JointQuad L) (x y : L2Filtration L) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ × ℝ) : (jointRankMeasure x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => corner x y (f i)) := by
  classical
  have := jf x y
  induction s using Finset.induction_on generalizing f with
  | empty => simp [CompleteRankLattice.val_bot]
  | insert j s _ ih =>
    have hm := measureReal_union_add_inter (μ := jointRankMeasure x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have hv := RealValuedLattice.val_sup_add_val_inf (corner x y (f j)) (s.sup fun i => corner x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at hm
    rw [corner_inf_sup] at hv
    rw [ih, ih, real_Ici jq] at hm
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

/-- **Ours** [`IsUpperSetMeasurableSndTheory.realEqDistBound_2`]: countable unions of quadrants (monotone limit). -/
theorem real_ctblUnion (jf : JointFinite L) (jq : JointQuad L) (rm : RankMono L) (x y : L2Filtration L) {ι : Type}
    [Countable ι] (f : ι → ℝ × ℝ) : (jointRankMeasure x y).real (⋃ i, Ici (f i)) = val (⨆ i, corner x y (f i)) := by
  classical
  have := jf x y
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  have lim := (ENNReal.tendsto_toReal (measure_ne_top (jointRankMeasure x y) _)).comp
    (tendsto_measure_iUnion_atTop (μ := jointRankMeasure x y) (s := fun t : Finset ι => ⋃ i ∈ t, Ici (f i))
      fun s t h => biUnion_subset_biUnion_left h)
  have e : ∀ t : Finset ι, ⨆ i ∈ t, corner x y (f i) = t.sup fun i => corner x y (f i) :=
    fun t => (Finset.sup_eq_iSup _ _).symm
  simp only [e]
  refine tendsto_nhds_unique (lim.congr fun t => ?_) (rm _ fun s t h => Finset.sup_mono h)
  exact real_finUnion jf jq x y t f

/-- **Ours** [`IsUpperSetMeasurableSndTheory.realEqDistBound_3`]. -/
theorem real_ctblInter (jf : JointFinite L) (jq : JointQuad L) (rm : RankMono L) (x y : L2Filtration L) {ι κ : Type}
    [Countable ι] [Countable κ] (f : ι → ℝ × ℝ) (g : κ → ℝ × ℝ) :
    (jointRankMeasure x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) =
      val ((⨆ i, corner x y (f i)) ⊓ ⨆ k, corner x y (g k)) := by
  have := jf x y
  have hm := measureReal_union_add_inter (μ := jointRankMeasure x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
  have hv := RealValuedLattice.val_sup_add_val_inf (⨆ i, corner x y (f i)) (⨆ k, corner x y (g k))
  have both := real_ctblUnion jf jq rm x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, real_ctblUnion jf jq rm, real_ctblUnion jf jq rm] at hm
  linarith

/-- **Ours** [`IsUpperSetMeasurableSndTheory.realEqStep_5`]: `J(x,y){p₁ ≥ a, p₁ + p₂ > c} = rk(x_a ⊓ half-plane)`. -/
theorem quadDiag_of (jf : JointFinite L) (jq : JointQuad L) (rm : RankMono L) (isd : InfSupDir L) (x y : L2Filtration L) (a c : ℝ) :
    (jointRankMeasure x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ diagSup x y c) := by
  have h₁ : {p : ℝ × ℝ | a ≤ p.1} = ⋃ n : ℕ, Ici (a, (-n : ℝ)) := by
    ext p
    simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => h⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
    exact ⟨n, h, by linarith⟩
  have h₂ : {p : ℝ × ℝ | c < p.1 + p.2} = ⋃ q : {q : ℚ × ℚ // c < (q.1 : ℝ) + q.2}, Ici ((q.1.1 : ℝ), (q.1.2 : ℝ)) := by
    ext p
    simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
    exact ⟨fun h => (rat_below h).elim fun q hq => ⟨q, hq⟩, fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2)⟩
  have h₃ : ⨆ n : ℕ, corner x y (a, (-n : ℝ)) = x.step a := by
    have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
    have top : ⨆ n : ℕ, y.step (-n) = ⊤ := by
      refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
      obtain ⟨n, hn⟩ := exists_nat_ge (-b)
      exact le_iSup_of_le n (y.anti (by linarith))
    simp only [corner]
    rw [← isd _ mono.directed_le, top, inf_top_eq]
  rw [h₁, h₂, real_ctblInter jf jq rm, h₃]
  rfl

end Apartment
/-! ## The functional calculus: truncation and discretisation are monotone reparametrisations -/
section Functional
variable (L : Type*) [CompleteRankLattice L]
open Filter Topology

/-- The squared distance to a monotone reparametrisation [`IntegralMapAemeasurableTheory.distEqIntegral_5`]. -/
def DistComp : Prop := ∀ (φ : ℝ → ℝ) (h : PrimesPminLogPminData φ) (x : L2Filtration L),
  dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.rankMeasure
/-- The rank measure has total mass `rk ⊤` [`L2Filtration.rankMeasure_univ`]. -/
def RankUniv : Prop := ∀ x : L2Filtration L, x.rankMeasure.real univ = totalRank L
/-- The rank measure is finite [`L2Filtration.instIsFiniteMeasureRealRankMeasure`]. -/
def RankFinite : Prop := ∀ x : L2Filtration L, IsFiniteMeasure x.rankMeasure
variable {L}

/-- **Ours** [`IntegralMapAemeasurableTheory.maxGt_4`] (Mathlib only): the clamp at `±A` is admissible. -/
theorem clampData (A : ℝ≥0) : PrimesPminLogPminData fun a : ℝ => max (-(A : ℝ)) (min (A : ℝ) a) := by
  refine ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => ?_⟩
  have hA : (0 : ℝ) ≤ A := A.2
  have bound : |max (-(A : ℝ)) (min A a)| ≤ A :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  nlinarith [abs_nonneg a]

/-- **Ours** [`IntegralMapAemeasurableTheory.stepIdentityLeMaxLeftEq`] (structure fields only): truncation at `±A` is
the reparametrisation by the clamp. -/
theorem trunc_comp (A : ℝ≥0) (x : L2Filtration L) : x.truncate A = comp _ (clampData A) x := by
  have hA : (0 : ℝ) ≤ A := A.2
  refine step_inj (funext fun a => ?_)
  change (if a ≤ -(A : ℝ) then ⊤ else if a ≤ A then x.step a else ⊥) =
    ⨆ b ∈ {b | a ≤ max (-(A : ℝ)) (min (A : ℝ) b)}, x.step b
  split_ifs with h₁ h₂
  · refine (top_le_iff.1 ?_).symm
    rw [← x.top]
    exact iSup_le fun b => le_iSup₂_of_le b (show a ≤ _ from h₁.trans (le_max_left _ _)) le_rfl
  · refine le_antisymm (le_iSup₂_of_le a (show a ≤ _ from le_max_of_le_right (le_min h₂ le_rfl)) le_rfl)
      (iSup₂_le fun b hb => x.anti ?_)
    rcases le_max_iff.1 (show a ≤ _ from hb) with h | h
    · exact absurd h h₁
    · exact h.trans (min_le_right _ _)
  · refine (le_antisymm (iSup₂_le fun b hb => ?_) bot_le).symm
    exfalso
    exact h₂ ((show a ≤ _ from hb).trans (max_le (by linarith) (min_le_left _ _)))

/-- **Ours** [`IntegralMapAemeasurableTheory.maxIdentity_43`] (Mathlib only). -/
theorem clamp_sq (A : ℝ≥0) (a : ℝ) : (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have hA : (0 : ℝ) ≤ A := A.2
  rcases le_total a (-A) with h₁ | h₁
  · rw [min_eq_right (by linarith), max_eq_left h₁, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  rcases le_total a A with h₂ | h₂
  · rw [min_eq_right h₂, max_eq_right h₁, max_eq_right (sub_nonpos.2 (abs_le.2 ⟨h₁, h₂⟩)), sub_self]
  · rw [min_eq_left h₂, max_eq_right (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith)]

/-- **Ours** [`L2Filtration.distEqMax`]: the distance to a truncation is the tail second moment. -/
theorem distMaxL_of (dc : DistComp L) : DistMaxL L := fun A x => by
  rw [trunc_comp A x, dc]
  simp only [clamp_sq]

theorem floor_gap {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h₁ := (le_div_iff₀' hδ).1 (Int.floor_le ((a - θ) / δ))
  have h₂ := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

/-- **Ours** [`IntegralMapAemeasurableTheory.addGt_91`] (Mathlib only): rounding down to the grid `θ + δℤ` is
admissible. -/
theorem floorData {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : PrimesPminLogPminData fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have : ⌊(a - θ) / δ⌋ ≤ ⌊(b - θ) / δ⌋ := Int.floor_mono (by gcongr)
    gcongr
  · obtain ⟨h₁, h₂⟩ := floor_gap hδ θ a
    have h₃ := mul_nonneg hδ.le (abs_nonneg a)
    exact abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩

/-- **Ours** [`IntegralMapAemeasurableTheory.inlBoundIdentity`] (structure fields only): discretisation is the
reparametrisation by rounding down to the grid. -/
theorem disc_comp {δ θ : ℝ} (hδ : 0 < δ) (x : L2Filtration L) :
    x.discretize δ θ hδ = comp _ (floorData hδ θ) x := by
  refine step_inj (funext fun a => ?_)
  change x.step (θ + δ * ⌈(a - θ) / δ⌉) = ⨆ b ∈ {b | a ≤ θ + δ * ⌊(b - θ) / δ⌋}, x.step b
  set a' := θ + δ * ⌈(a - θ) / δ⌉
  have ha' : (a' - θ) / δ = ⌈(a - θ) / δ⌉ := by
    rw [show a' - θ = δ * ⌈(a - θ) / δ⌉ by ring, mul_div_cancel_left₀ _ hδ.ne']
  refine le_antisymm (le_iSup₂_of_le a' (show a ≤ _ from ?_) le_rfl) (iSup₂_le fun b hb => x.anti ?_)
  · rw [ha', Int.floor_intCast]
    have := (div_le_iff₀' hδ).1 (Int.le_ceil ((a - θ) / δ))
    linarith
  · have hb' : a ≤ θ + δ * ⌊(b - θ) / δ⌋ := hb
    have h₁ : ⌈(a - θ) / δ⌉ ≤ ⌊(b - θ) / δ⌋ := Int.ceil_le.2 ((div_le_iff₀' hδ).2 (by linarith))
    have h₂ := (le_div_iff₀' hδ).1 (Int.floor_le ((b - θ) / δ))
    have h₃ : δ * (⌈(a - θ) / δ⌉ : ℝ) ≤ δ * ⌊(b - θ) / δ⌋ := mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) hδ.le
    show θ + δ * ⌈(a - θ) / δ⌉ ≤ b
    linarith

/-- **Ours** [`IntegralMapAemeasurableTheory.dLeReal`] (Mathlib only). -/
theorem le_of_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) : d ≤ δ * √(μ.real univ) := by
  refine le_of_sq_le_sq (h := ?_) (by positivity)
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [hf] with p hp using sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2

/-- **Ours** [`L2Filtration.distLeMul`]: discretising at mesh `δ` moves a filtration by at most `δ √rk`. -/
theorem discDist_of (dc : DistComp L) (ru : RankUniv L) (rf : RankFinite L) : DiscDist L := fun δ θ hδ x => by
  have := rf x
  rw [disc_comp hδ, ← ru x]
  refine le_of_sq_integral hδ.le (dc _ _ x) (.of_forall fun a => ?_)
  obtain ⟨h₁, h₂⟩ := floor_gap hδ θ a
  rwa [abs_of_nonneg h₁]


variable (L) in
/-- The squared distance as a joint second moment [`L2Filtration.dist_sq_eq_integral_sq_sub`]. -/
def DistJoint : Prop := ∀ x y : L2Filtration L, dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointRankMeasure x y
variable (L) in
/-- Joint measures of reparametrisations are push-forwards [`L2Filtration.measureIdentity_10`]. -/
def JointComp : Prop := ∀ (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ)
  (x y : L2Filtration L), jointRankMeasure (comp φ hφ x) (comp ψ hψ y) = (jointRankMeasure x y).map fun p => (φ p.1, ψ p.2)
variable (L) in
/-- The joint measure of `x` with itself is diagonal [`L2Filtration.measureIdentity_12`]. -/
def JointDiag : Prop := ∀ x : L2Filtration L, jointRankMeasure x x = x.rankMeasure.map fun a => (a, a)

/-- **Ours** [`IntegralMapAemeasurableTheory.monotoneId`]. -/
theorem idData : PrimesPminLogPminData (id : ℝ → ℝ) := ⟨monotone_id, 1, fun a => by simp⟩

/-- **Ours** [`IntegralMapAemeasurableTheory.monotoneIdEqX`] (structure fields only). -/
theorem comp_id (x : L2Filtration L) : comp id idData x = x :=
  step_inj (funext fun a => le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le a (le_refl a) le_rfl))

/-- **Ours** [`IntegralMapAemeasurableTheory.distEqIntegral_5`]: `d(x, φ_* x)² = ∫ (a − φ a)² d rk_x`. -/
theorem distComp_of (dj : DistJoint L) (jc : JointComp L) (jd : JointDiag L) : DistComp L := fun φ h x => by
  have m := h.mono.measurable
  calc dist x (comp φ h x) ^ 2 = dist (comp id idData x) (comp φ h x) ^ 2 := by rw [comp_id]
    _ = ∫ a, (a - φ a) ^ 2 ∂x.rankMeasure := by
      rw [dj, jc, jd, Measure.map_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
      rfl

end Functional

/-! ## The jet cones: step integrals from `StepForm`, and the `GL₂` chart preserves saturation -/
section JetLeaves
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** (polarisation through `0`): the cone pairing is the mixed moment. -/
theorem cone_eq_mom_of {L : Type*} [CompleteRankLattice L] (md : MomDist L) (mz : MomZero L) (x y : L2Filtration L) :
    conePairing x y = mixedMoment x y := by
  rw [mom_eq_of md mz]
  unfold conePairing radius
  rfl

/-- **Ours** [`L2Filtration.stepIdentity_3` on the jet lattices]: from `StepForm` and polarisation. -/
theorem pairStep_of (md : ∀ q, MomDist (M.Sub (Fin q))) (mz : ∀ q, MomZero (M.Sub (Fin q)))
    (sf : ∀ q, StepForm (M.Sub (Fin q))) : PairStep M := fun q S x => by
  rw [cone_eq_mom_of (md q) (mz q), mom_symm_of (md q), (sf q x S).2]
  simp only [inf_comm]

/-- The diagonal jet `a ↦ ⊓ᵢ z_{a − i}` of a filtration `z` is an L² filtration of `W^q`
[`IntegralFinsetSumMeasureBotUnique.stepGt_11`, as `subInProof_25 z q`]. -/
def JetFilt (M : FiniteMassSubmoduleSystem.{0} K) : Prop := ∀ (q : ℕ) (z : M.F),
  ∃ y : L2Filtration (M.Sub (Fin q)), ∀ a, y.step a = piSubspace fun i : Fin q => z.step (a - (i : ℕ))

/-- **Ours** [`L2Filtration.integrableGtStep` at `subInProof_25 z q`]: the integrability half of `StepForm`. -/
theorem jetStepInt_of (sf : ∀ q, StepForm (M.Sub (Fin q))) (jf : JetFilt M) : JetStepInt M := fun q S z => by
  obtain ⟨y, hy⟩ := jf q z
  refine ((sf q y S).1).congr (.of_forall fun a => ?_)
  dsimp only
  rw [hy, inf_comm]

/-- Comaps along matrices compose [`SubmoduleSystem.Sub.comapEqV`]. -/
def ComapComp (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (a b c : ℕ) (s : Matrix (Fin a) (Fin b) K) (t : Matrix (Fin b) (Fin c) K) (C : M.Sub (Fin a)),
    (C.comap s).comap t = C.comap (s * t)

/-- `Sym g` intertwines multiplication by a linear form with multiplication by its `g`-transform
[`ValCastSuccValSuccTheory.addIdentity_104`]: `Sym^{e+1} g · (αX + β) = (α' X + β') · Sym^e g`, `(α', β') = (α, β) g`. -/
def SymInter (K : Type) [Field K] : Prop := ∀ (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ),
  symPowMatrix g (e + 1) * linearMulMatrix α β e =
    linearMulMatrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symPowMatrix g e

/-- **Ours** [`ComapEqTruncTheory.famGtComapSubmodule_2`]: `GL₂` preserves saturation, directly from the
intertwining identity (no inverse matrices, no `det Sym^e g ≠ 0`): the comap of `g^* 𝔟_{e+1}` along `αX + β` is the
`g`-pull of the comap of `𝔟_{e+1}` along `α'X + β'`, and `(α', β') ≠ 0` because `g` is invertible. -/
theorem chartSat_of (cc : ComapComp M) (si : SymInter K) : ChartSat M := fun 𝔟 {g} hg α β e h₀ => by
  have h' : (α * g 0 0 + β * g 1 0, α * g 0 1 + β * g 1 1) ≠ 0 := by
    intro h₁
    have h₂ : Matrix.vecMul ![α, β] g = 0 := by
      obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h₁
      ext i
      fin_cases i <;> simpa [Matrix.vecMul, dotProduct]
    have h₃ := Matrix.eq_zero_of_vecMul_eq_zero hg h₂
    exact h₀ (Prod.ext (congrFun h₃ 0) (congrFun h₃ 1))
  show ((𝔟.b (e + 1)).comap (symPowMatrix g (e + 1))).comap (linearMulMatrix α β e) = (𝔟.b e).comap (symPowMatrix g e)
  rw [cc, si, ← cc, 𝔟.sat _ _ e h']

end JetLeaves

end R11Leaves

/-! ## Round 11: release leaves plugged in -/
section ImportedR11
open L2Filtration

theorem supInfDir_imported {L : Type*} [CompleteRankLattice L] : SupInfDir L := fun {ι} a h b => by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact CompleteRankLattice.supLeSupLeftSupLeSupRightEq h b
theorem infSupDir_imported {L : Type*} [CompleteRankLattice L] : InfSupDir L := fun {ι} a h b => by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact CompleteRankLattice.infLeInfLeftRelBoundEq h b
theorem rankMono_imported {L : Type*} [CompleteRankLattice L] : RankMono L := fun u hu =>
  CompleteRankLattice.tendstoGtAtTop_7 hu
theorem rankAnti_imported {L : Type*} [CompleteRankLattice L] : RankAnti L := fun u hu =>
  CompleteRankLattice.tendstoGtAtTop_6 hu
theorem jointQuad_imported {L : Type*} [CompleteRankLattice L] : JointQuad L := fun x y a b =>
  jointRankMeasure_Ici_prod_Ici x y a b
theorem quadUnique_imported {L : Type*} [CompleteRankLattice L] : QuadUnique L := fun x y _ _ h =>
  L2Filtration.measureIdentity x y h
theorem momFst_imported {L : Type*} [CompleteRankLattice L] : MomFst L := fun x y =>
  IntegralMapAemeasurableTheory.measureIdentity_33 x y
theorem momSnd_imported {L : Type*} [CompleteRankLattice L] : MomSnd L := fun x y =>
  IntegralMapAemeasurableTheory.measureIdentity_35 x y
theorem jointL2_imported {L : Type*} [CompleteRankLattice L] : JointL2 L := fun x y =>
  ⟨memLpGtMeasure x y, memLpGtMeasure_2 x y⟩
theorem jointFinite_imported {L : Type*} [CompleteRankLattice L] : JointFinite L := fun _ _ => inferInstance
theorem distJoint_imported {L : Type*} [CompleteRankLattice L] : DistJoint L := fun x y =>
  dist_sq_eq_integral_sq_sub x y
theorem jointComp_imported {L : Type*} [CompleteRankLattice L] : JointComp L := fun φ ψ hφ hψ x y =>
  L2Filtration.measureIdentity_10 φ ψ hφ hψ x y
theorem jointDiag_imported {L : Type*} [CompleteRankLattice L] : JointDiag L := fun x => L2Filtration.measureIdentity_12 x
theorem distComp_imported {L : Type*} [CompleteRankLattice L] : DistComp L := fun _ h x =>
  IntegralMapAemeasurableTheory.distEqIntegral_5 h x
theorem rankUniv_imported {L : Type*} [CompleteRankLattice L] : RankUniv L := fun x => rankMeasure_univ x
theorem rankFinite_imported {L : Type*} [CompleteRankLattice L] : RankFinite L := fun _ => inferInstance
/-- The functional calculus, ours down to `DistComp` (one layer) and down to the joint-measure leaves. -/
theorem distMaxL_r11a {L : Type*} [CompleteRankLattice L] : DistMaxL L := distMaxL_of distComp_imported
theorem discDist_r11a {L : Type*} [CompleteRankLattice L] : DiscDist L :=
  discDist_of distComp_imported rankUniv_imported rankFinite_imported
theorem distComp_r11 {L : Type*} [CompleteRankLattice L] : DistComp L :=
  distComp_of distJoint_imported jointComp_imported jointDiag_imported
theorem distMaxL_r11 {L : Type*} [CompleteRankLattice L] : DistMaxL L := distMaxL_of distComp_r11
theorem discDist_r11 {L : Type*} [CompleteRankLattice L] : DiscDist L :=
  discDist_of distComp_r11 rankUniv_imported rankFinite_imported
theorem jointConv_imported {L : Type*} [CompleteRankLattice L] : JointConv L := fun x y => evalIffEqMeasure x y

/-- `DegBound`, ours down to `SupInfDir`. -/
theorem degBound_r11 {L : Type*} [CompleteRankLattice L] : DegBound L := degBound_of supInfDir_imported
/-- `JointConv`, ours down to quadrant values and rank continuity. -/
theorem jointConv_r11 {L : Type*} [CompleteRankLattice L] : JointConv L :=
  jointConv_of jointFinite_imported quadUnique_imported rankAnti_imported
    (quadDiag_of jointFinite_imported jointQuad_imported rankMono_imported infSupDir_imported)
/-- The apartment identities, one layer (the release's `evalIffEqMeasure` kept). -/
theorem momConv_r11a {L : Type*} [CompleteRankLattice L] : MomConv L :=
  momConv_of jointConv_imported momFst_imported momSnd_imported jointL2_imported
theorem momConvSq_r11a {L : Type*} [CompleteRankLattice L] : MomConvSq L :=
  momConvSq_of jointConv_imported momFst_imported momSnd_imported jointL2_imported
/-- The apartment identities, ours down to the round-11 leaves. -/
theorem momConv_r11 {L : Type*} [CompleteRankLattice L] : MomConv L :=
  momConv_of jointConv_r11 momFst_imported momSnd_imported jointL2_imported
theorem momConvSq_r11 {L : Type*} [CompleteRankLattice L] : MomConvSq L :=
  momConvSq_of jointConv_r11 momFst_imported momSnd_imported jointL2_imported
/-- Finite-range superadditivity, ours down to `DegForm`, `StepForm`, `SupInfDir`. -/
theorem superFin_r11 {L : Type*} [CompleteRankLattice L] : SuperFin L :=
  superFin_of degForm_imported stepForm_imported degBound_r11

variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem jetFilt_imported : JetFilt M := fun q z => ⟨subInProof_25 z q, fun _ => rfl⟩
theorem comapComp_imported : ComapComp M := fun _ _ _ s t C => SubmoduleSystem.Sub.comapEqV s t C
theorem symInter_imported : SymInter K := fun g α β e => ValCastSuccValSuccTheory.addIdentity_104 g α β e
theorem pairStep_r11 : PairStep M := pairStep_of (fun _ => momDist_imported) (fun _ => momZero_imported)
  (fun _ => stepForm_imported)
theorem jetStepInt_r11 : JetStepInt M := jetStepInt_of (fun _ => stepForm_imported) jetFilt_imported
theorem chartSat_r11 : ChartSat M := chartSat_of comapComp_imported symInter_imported

/-- **Ours** [`BiSupAddNonemptyIoiTheory.subLeGen`]: round 10's `subLeGen_r10_of` with `DegBound` replaced by
`SupInfDir`, `MomConv`/`MomConvSq` by the apartment leaves, `PairStep`/`JetStepInt` by `StepForm` + `JetFilt`, and
`ChartSat` by `ComapComp` + `SymInter`. In `compat_r11`, `ConvComm` is discharged by
`convComm_of` and `DistMaxL`/`DiscDist` by `distMaxL_r11`/`discDist_r11` (ours down to the joint-measure leaves
`DistJoint`, `JointComp`, `JointDiag`, `RankUniv`, `RankFinite`); they stay hypotheses here so that the statement
carries the vocabulary of `⊞`, `truncate`, `discretize`, which the proof uses (on every jet cone `L2Filtration (M.Sub (Fin q))`). -/
theorem subLeGen_r11_of (fin : PullFin Λ M) (fib : PullFib Λ M) (pjle : PullJetLe Λ M) (len : PullLen M) (ls : LenSum)
    (prk : PullRank Λ M) (split : PullSplit Λ M) (jfl : JetFilt M) (cmc : ComapComp M) (sint : SymInter K)
    (crk : ChartRkPieces M) (strunc : StdTrunc M) (smono : StdMono M) (sup : SupVal M) (ks : KerSplit M) (sd : SatDiv M)
    (hs : HilbSlope M) (into : StdMulInto M) (mle : MapLeIff M) (eq : EqOfLeRank M) (nul : TruncNullity M)
    (proj : ProjFormula M) (cm : ComapMono M) (tpi : TruncPi M) (spi : ShiftPi M) (mr : MulRank M) (rz : RankZero M)
    (dm : ∀ (ι : Type) [Fintype ι], DistMaxL (M.Sub ι)) (sm : ∀ (ι : Type) [Fintype ι], SqIntL (M.Sub ι))
    (md : ∀ q, MomDist (M.Sub (Fin q))) (mz : ∀ q, MomZero (M.Sub (Fin q))) (mdil : ∀ q, MomDil (M.Sub (Fin q)))
    (cc : ∀ q, ConvComm (M.Sub (Fin q))) (df : ∀ q, DegForm (M.Sub (Fin q))) (sf : ∀ q, StepForm (M.Sub (Fin q)))
    (dd : ∀ q, DiscDist (M.Sub (Fin q)))
    (sid : ∀ q, SupInfDir (M.Sub (Fin q))) (isd : ∀ q, InfSupDir (M.Sub (Fin q))) (rm : ∀ q, RankMono (M.Sub (Fin q)))
    (ra : ∀ q, RankAnti (M.Sub (Fin q))) (jfin : ∀ q, JointFinite (M.Sub (Fin q))) (jq : ∀ q, JointQuad (M.Sub (Fin q))) (qu : ∀ q, QuadUnique (M.Sub (Fin q)))
    (mf : ∀ q, MomFst (M.Sub (Fin q))) (ms : ∀ q, MomSnd (M.Sub (Fin q))) (jl : ∀ q, JointL2 (M.Sub (Fin q)))
    (scale : Scale M) (pair : OneStepPair M) (jmono : JetMono M)
    (meet : MeetLe M) (det : ToZeroDet K) (lat : GenLattice Λ M) (s : OnePoint K) (z : M.F) : GenCompat Λ M s z :=
  subLeGen_r10_of fin fib pjle len ls prk split (pairStep_of md mz sf) (jetStepInt_of sf jfl) (chartSat_of cmc sint) crk
    strunc smono sup ks sd hs into mle eq nul proj cm tpi spi
    mr rz dm sm md mz mdil
    (fun q => momConv_of (jointConv_of (jfin q) (qu q) (ra q) (quadDiag_of (jfin q) (jq q) (rm q) (isd q))) (mf q) (ms q)
      (jl q))
    (fun q => momConvSq_of (jointConv_of (jfin q) (qu q) (ra q) (quadDiag_of (jfin q) (jq q) (rm q) (isd q))) (mf q)
      (ms q) (jl q))
    cc df sf (fun q => degBound_of (sid q)) dd scale pair jmono meet det lat s z

theorem compat_r11 : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_r11_of pullFin_imported pullFib_imported pullJetLe_imported pullLen_imported lenSum_imported pullRank_imported
    pullSplit_imported jetFilt_imported comapComp_imported symInter_imported chartRkPieces_imported stdTrunc_imported
    stdMono_imported supVal_imported kerSplit_imported satDiv_imported hilbSlope_imported stdMulInto_imported
    mapLeIff_imported eqOfLeRank_imported truncNullity_imported projFormula_imported comapMono_imported truncPi_imported
    shiftPi_imported mulRank_imported rankZero_imported (fun _ _ => distMaxL_r11) (fun _ _ => sqIntL_imported)
    (fun _ => momDist_imported) (fun _ => momZero_imported) (fun _ => momDil_imported)
    (fun _ => convComm_of) (fun _ => degForm_imported) (fun _ => stepForm_imported) (fun _ => discDist_r11)
    (fun _ => supInfDir_imported) (fun _ => infSupDir_imported) (fun _ => rankMono_imported) (fun _ => rankAnti_imported)
    (fun _ => jointFinite_imported) (fun _ => jointQuad_imported) (fun _ => quadUnique_imported) (fun _ => momFst_imported) (fun _ => momSnd_imported)
    (fun _ => jointL2_imported)
    scale_imported oneStepPair_imported jetMono_imported meetLe_imported toZeroDet_imported genLattice_imported
/-- `subLeGen`, ours down to the round-11 leaves (release leaves plugged in). -/
theorem subLeGen_r11_deep {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree)
    (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  compat_r11 s z f g 𝔞 𝔟 ha hb
end ImportedR11
end OwnAbc.S07R16Meet
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms OwnAbc.S07R16Meet


/-! ## `#r16_list`: names outside a reference closure -/
open Lean Meta Elab Command in
elab "#r16_list " a:ident " | " bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let U := OwnAbc.S07R16Meet.repoThms env ca
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let s := OwnAbc.S07R16Meet.repoThms env cb
    let mut out : Array Name := #[]
    for n in s do
      unless U.contains n do out := out.push n
    logInfo m!"{cb}: outside {out.size}: {(out.qsort (·.toString < ·.toString)).toList}"

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Round 12, section (a): the GL₂ block (`PullJetLe`, `ChartRkPieces`) without inverse-matrix lemmas -/
namespace OwnAbc.S07R16Meet
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms
section R12GL
section SubAlg
universe u
set_option linter.unusedSectionVars false
variable {R : Type} [CommRing R] {N : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

/-- **Ours** (Mathlib only): the matrix action is multiplicative. -/
theorem act_mul_of (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → N.W) :
    arithmeticAction N.W (s * t) x = arithmeticAction N.W s (arithmeticAction N.W t x) := by
  funext m
  simp only [arithmeticAction, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    mul_smul]
  exact Finset.sum_comm

theorem act_one_of [DecidableEq ι] (x : ι → N.W) : arithmeticAction N.W (1 : Matrix ι ι R) x = x := by
  funext k
  simp [arithmeticAction, Matrix.one_apply]

theorem act_smul_of (c : R) (t : Matrix κ ι R) (x : ι → N.W) :
    arithmeticAction N.W (c • t) x = arithmeticAction N.W t (c • x) := by
  funext k
  simp [arithmeticAction, Finset.smul_sum, mul_smul, smul_comm c]

/-- **Ours** [`SubmoduleSystem.Sub.hIdentity`]. -/
theorem map_map_of (s : Matrix μ κ R) (t : Matrix κ ι R) (A : N.Sub ι) : (A.map t).map s = A.map (s * t) := by
  refine Subtype.ext ?_
  change (A.1.map (arithmeticAction N.W t)).map (arithmeticAction N.W s) = A.1.map (arithmeticAction N.W (s * t))
  rw [← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun x => (act_mul_of s t x).symm

/-- **Ours** [`SubmoduleSystem.Sub.matrixLeS`]. -/
theorem map_smul_le_of (c : R) (t : Matrix κ ι R) (A : N.Sub ι) : A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, A.1.smul_mem c hx, (act_smul_of c t x).symm⟩

/-- **Ours** [`SubmoduleSystem.Sub.comapSubmoduleIdentity`]: along mutually inverse matrices, comap is map. -/
theorem comap_eq_map_of [DecidableEq ι] {s t : Matrix ι ι R} (h₁ : s * t = 1) (h₂ : t * s = 1) (A : N.Sub ι) :
    A.comap s = A.map t := by
  refine Subtype.ext (le_antisymm (fun x hx => ⟨arithmeticAction N.W s x, hx, ?_⟩) ?_)
  · rintro _ ⟨y, hy, rfl⟩
    change arithmeticAction N.W s (arithmeticAction N.W t y) ∈ A.1
    rw [← act_mul_of, h₁, act_one_of]
    exact hy
  · rw [← act_mul_of, h₂, act_one_of]
/-- **Ours**: the identity matrix acts trivially. -/
theorem map_one_of [DecidableEq ι] (A : N.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  refine Subtype.ext ?_
  change A.1.map (arithmeticAction N.W 1) = A.1
  rw [show arithmeticAction N.W (1 : Matrix ι ι R) = LinearMap.id from LinearMap.ext act_one_of, Submodule.map_id]
end SubAlg

section SymMulSec2
open Polynomial ComapEqTruncTheory
section SymMulSec0
variable {K : Type} [Field K]

/-- Homogeneous evaluation `Q ↦ Σ_{k+l=d} q_k a^k b^l` (Mathlib's `homogenize`, evaluated at `(a, b)`). -/
noncomputable def hev (a b : K[X]) (d : ℕ) (Q : K[X]) : K[X] := MvPolynomial.aeval ![a, b] (Q.homogenize d)

theorem hev_mul (a b : K[X]) {d d' : ℕ} {Q Q' : K[X]} (h : Q.natDegree ≤ d) (h' : Q'.natDegree ≤ d') :
    hev a b (d + d') (Q * Q') = hev a b d Q * hev a b d' Q' := by
  simp only [hev, homogenize_mul Q Q' h h', map_mul]

theorem hev_pow (a b : K[X]) {Q : K[X]} (h : Q.natDegree ≤ 1) (k : ℕ) : hev a b k (Q ^ k) = hev a b 1 Q ^ k := by
  induction k with
  | zero => simp [hev, homogenize_one]
  | succ k ih =>
    rw [pow_succ, hev_mul a b ((natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left k h)) h, ih, pow_succ]

theorem hev_sum (a b : K[X]) (d : ℕ) (Q : K[X]) :
    hev a b d Q = ∑ m ∈ Finset.range (d + 1), C (Q.coeff m) * (a ^ m * b ^ (d - m)) := by
  simp only [hev, homogenize, map_sum, MvPolynomial.aeval_monomial]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Polynomial.algebraMap_eq]

theorem hev_row (a b : K[X]) (g : Matrix (Fin 2) (Fin 2) K) (k : Fin 2) :
    hev a b 1 (rowPolynomial g k) = C (g k 0) * a + C (g k 1) * b := by
  rw [hev_sum]
  simp [Finset.sum_range_succ, rowPolynomial, coeff_C, coeff_X]
  ring

theorem row_natDegree (g : Matrix (Fin 2) (Fin 2) K) (k : Fin 2) : (rowPolynomial g k).natDegree ≤ 1 := by
  change (C (g k 0) * X + C (g k 1)).natDegree ≤ 1
  compute_degree

/-- **Ours** [`matrixIdentity_16`] (Mathlib's `homogenize`): `Sym(gγ) = Sym γ · Sym g`. Column `j` of `Sym g` holds the
coefficients of `ℓ₀ʲ ℓ₁^{e−1−j}` (`ℓₖ` the rows of `g` as linear forms); multiplying by `Sym γ` homogeneously
substitutes the rows `λ₀, λ₁` of `γ`, which is multiplicative and sends `ℓₖ` to the rows of `gγ`. -/
theorem symMul_of : ∀ (g γ : Matrix (Fin 2) (Fin 2) K) (e : ℕ),
    symPowMatrix (g * γ) e = symPowMatrix γ e * symPowMatrix g e := by
  intro g γ e
  ext i j
  set a := rowPolynomial γ 0
  set b := rowPolynomial γ 1
  have hrow : ∀ k, rowPolynomial (g * γ) k = hev a b 1 (rowPolynomial g k) := fun k => by
    rw [hev_row]
    change C ((g * γ) k 0) * X + C ((g * γ) k 1) =
      C (g k 0) * (C (γ 0 0) * X + C (γ 0 1)) + C (g k 1) * (C (γ 1 0) * X + C (γ 1 1))
    simp only [Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul]
    ring
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := i.2; omega⟩
  have hd : (j : ℕ) + (d + 1 - 1 - j) = d := by have := j.2; omega
  have hP : (rowPolynomial g 0 ^ (j : ℕ)).natDegree ≤ j :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (j : ℕ) (row_natDegree g 0))
  have hP' : (rowPolynomial g 1 ^ (d + 1 - 1 - j)).natDegree ≤ d + 1 - 1 - j :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d + 1 - 1 - j) (row_natDegree g 1))
  have key : rowPolynomial (g * γ) 0 ^ (j : ℕ) * rowPolynomial (g * γ) 1 ^ (d + 1 - 1 - j) =
      hev a b d (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (d + 1 - 1 - j)) := by
    rw [hrow, hrow, ← hev_pow a b (row_natDegree g 0), ← hev_pow a b (row_natDegree g 1), ← hev_mul a b hP hP', hd]
  simp only [symPowMatrix, Matrix.mul_apply]
  rw [key, hev_sum, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range (fun m => (C _ * _).coeff (i : ℕ))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_C_mul, mul_comm]
  simp only [Nat.add_sub_cancel]
  rfl

end SymMulSec0

section TC
variable {K : Type} [Field K] {Λ : Frobenius K}

/-- The residue blocks of `trunc · Sym g` in degree `q·m` [`ComapEqTruncTheory.truncEqCoeff`]. -/
def TruncCoeff (Λ : Frobenius K) : Prop :=
  ∀ (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q),
    (trunc K n (Λ.q * m) * symPowMatrix g (Λ.q * m)).submatrix (comapDistinct n r') (comapDistinct _ r) =
      (rowPolynomial g 0 ^ (r : ℕ) * rowPolynomial g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (lengthInProof Λ.q r' n) (lengthInProof Λ.q r (Λ.q * m)) *
          symPowMatrix (g.map Λ.φ) (lengthInProof Λ.q r (Λ.q * m)) : Matrix (Fin _) (Fin _) K)

theorem rowPow_natDegree (g : Matrix (Fin 2) (Fin 2) K) (a b : ℕ) :
    (rowPolynomial g 0 ^ a * rowPolynomial g 1 ^ b).natDegree ≤ a + b := by
  refine natDegree_mul_le.trans (add_le_add ?_ ?_) <;>
    exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ (row_natDegree g _))

/-- **Ours** (Mathlib only): the `(i, j)` entry of `trunc · Sym g` is the `i`-th coefficient of `ℓ₀ʲ ℓ₁^{e−1−j}`. -/
theorem truncSym_apply (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) (i : Fin n) (j : Fin e) :
    (trunc K n e * symPowMatrix g e) i j = (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j)).coeff i := by
  have ht : ∀ (a : Fin n) (b : Fin e), trunc K n e a b = if (a : ℕ) = b then 1 else 0 := fun _ _ => rfl
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < e
  · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun k _ hk => by
      rw [ht, ite_eq_right fun h => hk (Fin.ext h.symm), zero_mul]) (by simp [ht])]
    simp [ht, symPowMatrix]
  · rw [Finset.sum_eq_zero fun k _ => by rw [ht, ite_eq_right fun h : (i : ℕ) = k => hi (h ▸ k.2), zero_mul]]
    refine (coeff_eq_zero_of_natDegree_lt ?_).symm
    have := rowPow_natDegree g j (e - 1 - j)
    have := j.2
    omega

/-- **Ours** [`ComapEqTruncTheory.powEqExpand`]: `(αX + β)^q = expand_q (φα X + φβ)` (the Frobenius structure). -/
theorem powExpand_of (α β : K) : (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rw [map_add, map_mul, expand_C, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.apply_eq_pow, Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, ← Λ.apply_eq_pow, mul_sub, ← C_mul, ← map_mul, mul_div_cancel₀ _ hα, map_neg,
      C_neg, sub_neg_eq_add]

/-- **Ours** [`ComapEqTruncTheory.expandEqCoeff_2`] (Mathlib only). -/
theorem expandCoeff_of {q : ℕ} {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  induction u using Polynomial.induction_on' with
  | add u v hu hv => simp only [_root_.map_add (expand K q), mul_add, coeff_add, hu, hv]
  | monomial m c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_monomial,
      mul_comm m q]
    rcases lt_trichotomy m j with h | rfl | h
    · have := Nat.mul_le_mul_left q (show m + 1 ≤ j from h)
      rw [mul_add] at this
      rw [coeff_eq_zero_of_natDegree_lt (n := q * j + r - q * m) (by omega)]
      simp [h.ne]
    · simp [mul_comm]
    · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
      rw [mul_add] at this
      simp [show ¬ q * m ≤ q * j + r by omega, h.ne']

theorem len_mul_of {q r : ℕ} (hr : r < q) (m : ℕ) : lengthInProof q r (q * m) = m := by
  change (q * m + q - 1 - r) / q = m
  rw [show q * m + q - 1 - r = (q - 1 - r) + q * m by omega, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), zero_add]

/-- **Ours** [`ComapEqTruncTheory.truncEqCoeff`]: in degree `qm`, the column `qj + r` of `Sym g` is
`ℓ₀^r ℓ₁^{q−1−r} · expand_q(ℓ₀^φ ʲ ℓ₁^φ ^{m−1−j})`, so its coefficient at `qi + r'` is
`coeff_{r'}(ℓ₀^r ℓ₁^{q−1−r}) · coeff_i(ℓ₀^φ ʲ ℓ₁^φ ^{m−1−j})`. -/
theorem truncCoeff_of : TruncCoeff Λ := fun g n m r' r => by
  ext i j
  have hm := len_mul_of r.2 m
  rw [Matrix.submatrix_apply, Matrix.smul_apply, truncSym_apply, truncSym_apply, smul_eq_mul]
  obtain ⟨d, hd⟩ : ∃ d, m = j + d + 1 := ⟨m - 1 - j, by have := j.2; omega⟩
  have h₁ : lengthInProof Λ.q r (Λ.q * m) - 1 - j = d := by omega
  have h₂ : Λ.q * m - 1 - (Λ.q * j + r) = Λ.q - 1 - r + Λ.q * d := by
    have := congrArg (Λ.q * ·) hd
    simp only [mul_add, mul_one] at this
    have := r.2
    omega
  have hrow : ∀ k, rowPolynomial g k ^ Λ.q = expand K Λ.q (rowPolynomial (g.map Λ.φ) k) := fun k =>
    powExpand_of (Λ := Λ) (g k 0) (g k 1)
  have hP : (rowPolynomial g 0 ^ (r : ℕ) * rowPolynomial g 1 ^ (Λ.q - 1 - r)).natDegree < Λ.q := by
    have := rowPow_natDegree g r (Λ.q - 1 - r)
    have := r.2
    omega
  have key : rowPolynomial g 0 ^ (comapDistinct (Λ.q * m) r j : ℕ) *
      rowPolynomial g 1 ^ (Λ.q * m - 1 - (comapDistinct (Λ.q * m) r j : ℕ)) =
      (rowPolynomial g 0 ^ (r : ℕ) * rowPolynomial g 1 ^ (Λ.q - 1 - r)) *
        expand K Λ.q (rowPolynomial (g.map Λ.φ) 0 ^ (j : ℕ) * rowPolynomial (g.map Λ.φ) 1 ^ d) := by
    simp only [comapDistinct, h₂, map_mul, _root_.map_pow, ← hrow, ← pow_mul, pow_add]
    ring
  rw [key, h₁]
  exact expandCoeff_of hP _ _ r'.2

end TC

end SymMulSec2
open ComapEqTruncTheory
section PJ
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- `Sym` is an anti-homomorphism [`matrixIdentity_16`]. -/
def SymMul (K : Type) [Field K] : Prop := ∀ (g γ : Matrix (Fin 2) (Fin 2) K) (e : ℕ),
  symPowMatrix (g * γ) e = symPowMatrix γ e * symPowMatrix g e

/-- **Ours** [`matrixEqOne_3`]. -/
theorem symOne_of (e : ℕ) : symPowMatrix (1 : Matrix (Fin 2) (Fin 2) K) e = 1 := by
  ext i j
  simp [symPowMatrix, rowPolynomial, Polynomial.coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

/-- **Ours** [`matrixEqOne_2`/`matrixNeZero_4`]. -/
theorem toZeroDet_of : ToZeroDet K := fun s => by cases s <;> simp [toZeroMatrix]

/-- The residue bound for Frobenius pulls [`ComapEqTruncTheory.pullBound`]. -/
def PullBnd (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ {a a' : GradedFamily M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K},
    (∀ r' r : Fin q, (a (lengthInProof q r e)).map (t.submatrix (comapDistinct e' r') (comapDistinct e r)) ≤
      a' (lengthInProof q r' e')) → (a.pull q e).map t ≤ a'.pull q e'

theorem symComap_of (sm : SymMul K) {g h : Matrix (Fin 2) (Fin 2) K} (h₁ : g * h = 1) (h₂ : h * g = 1) (e : ℕ)
    (A : M.Sub (Fin e)) : A.comap (symPowMatrix g e) = A.map (symPowMatrix h e) :=
  comap_eq_map_of (by rw [← sm, h₂, symOne_of]) (by rw [← sm, h₁, symOne_of]) A

theorem pullJetLe_of (sat : ChartSat M) (mono : StdMono M) (sm : SymMul K) (pb : PullBnd M) (tc : TruncCoeff Λ) :
    PullJetLe Λ M := fun 𝔟 s n => by
  rw [toZeroUp_of]
  have hg : (toZeroMatrix s).det ≠ 0 := toZeroDet_of s
  set g := toZeroMatrix s
  set h := g⁻¹
  have h₁ : g * h = 1 := Matrix.mul_nonsing_inv g hg.isUnit
  have h₂ : h * g = 1 := Matrix.nonsing_inv_mul g hg.isUnit
  have h₁' : g.map Λ.φ * h.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, h₁, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  have h₂' : h.map Λ.φ * g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, h₂, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  refine iSup_le fun e => ?_
  let 𝔠 : SaturatedFamily M := ⟨_, sat (𝔟.pull Λ) hg⟩
  refine (mono 𝔠 n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
  change (((𝔟.b.pull Λ.q) (Λ.q * e)).comap (symPowMatrix g (Λ.q * e))).map (trunc K n (Λ.q * e)) ≤ _
  rw [symComap_of sm h₁ h₂, map_map_of]
  refine pb Λ.q Λ.q_pos fun r' r => ?_
  rw [tc]
  refine (map_smul_le_of _ _ _).trans ?_
  rw [← map_map_of, ← symComap_of sm h₁' h₂']
  exact le_iSup (fun e => ((𝔟.b e).comap (symPowMatrix (g.map Λ.φ) e)).map (trunc K _ e)) _

end PJ

section ChartRk
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
/-- The rank does not increase under a matrix map [`FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker`]. -/
def RankMapLe (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (e : ℕ) (t : Matrix (Fin e) (Fin e) K) (A : M.Sub (Fin e)),
    FiniteMassSubmoduleSystem.rank (A.map t) ≤ FiniteMassSubmoduleSystem.rank A

/-- **Ours** [`subInfBotEq`, `comapSubmoduleEqBot_2`, `matrixNeZero_2`, `comapSubmoduleEqA_2`]: `Sym^e g` is invertible
with inverse `Sym^e g⁻¹` (from `Sym(gγ) = Sym γ · Sym g`, `Sym 1 = 1`), so comap along it is a map along `Sym^e g⁻¹`, and
`A` is recovered by mapping back: the rank can neither go up nor down. -/
theorem chartRkPieces_of (sm : SymMul K) (rml : RankMapLe M) : ChartRkPieces M := fun 𝔟 {g} hg e => by
  have h₁ : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg.isUnit
  have h₂ : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hg.isUnit
  rw [symComap_of sm h₁ h₂]
  refine le_antisymm (rml _ _ _) ?_
  have h₃ : symPowMatrix g e * symPowMatrix g⁻¹ e = 1 := by rw [← sm, h₂, symOne_of]
  calc FiniteMassSubmoduleSystem.rank (𝔟.b e)
      = FiniteMassSubmoduleSystem.rank (((𝔟.b e).map (symPowMatrix g⁻¹ e)).map (symPowMatrix g e)) := by
        rw [map_map_of, h₃, map_one_of]
    _ ≤ _ := rml _ _ _
end ChartRk

end R12GL
section ImportedR12a
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
theorem symMul_imported : SymMul K := fun g γ e => matrixIdentity_16 g γ e
theorem pullBnd_imported : PullBnd M := fun _ hq _ _ _ _ _ h => ComapEqTruncTheory.pullBound hq h
theorem truncCoeff_imported : TruncCoeff Λ := fun g n m r' r => ComapEqTruncTheory.truncEqCoeff Λ g n m r' r
theorem rankMapLe_imported : RankMapLe M := fun e t A => by
  have := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t A
  have h : 0 ≤ FiniteMassSubmoduleSystem.rank (A ⊓ SubmoduleSystem.Sub.comap t ⊥) := ENNReal.toReal_nonneg
  linarith
/-- `PullJetLe`, one layer (release `SymMul`, `TruncCoeff` kept). -/
theorem pullJetLe_r12a : PullJetLe Λ M :=
  pullJetLe_of chartSat_r11 stdMono_imported symMul_imported pullBnd_imported truncCoeff_imported
/-- `PullJetLe`, ours down to `PullBnd`, `StdMono`, `ChartSat`'s leaves. -/
theorem pullJetLe_r12 : PullJetLe Λ M :=
  pullJetLe_of chartSat_r11 stdMono_imported symMul_of pullBnd_imported truncCoeff_of
theorem chartRkPieces_r12 : ChartRkPieces M := chartRkPieces_of symMul_of rankMapLe_imported
theorem toZeroDet_r12 : ToZeroDet K := toZeroDet_of
end ImportedR12a
end OwnAbc.S07R16Meet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R16Meet
open ArithmeticProofFramework ArithmeticProofFramework.L2Filtration RealValuedLattice
open MeasureTheory Set Filter Topology
section LayerCake

/-- The signed layer-cake kernel: `[a ≤ s] − [a ≤ 0]`; `∫ lk s = s`, `∫ |lk s| = |s|`. -/
noncomputable def lk (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - (if a ≤ 0 then 1 else 0)

theorem lk_eq (s a : ℝ) : lk s a = (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  simp only [lk, indicator, mem_Ioc, Pi.one_apply]
  rcases le_or_gt a 0 with h₀ | h₀ <;> rcases le_or_gt a s with h₁ | h₁ <;>
    simp [h₀, h₁, h₀.not_gt, h₁.not_gt, not_le.2]

theorem lk_abs (s a : ℝ) : |lk s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [lk, indicator, mem_Ioc, Pi.one_apply]
  rcases le_or_gt a 0 with h₀ | h₀ <;> rcases le_or_gt a s with h₁ | h₁ <;>
    simp [h₀, h₁, h₀.not_gt, h₁.not_gt, not_le.2]

theorem ioc_int (u v : ℝ) : Integrable ((Ioc u v).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp [Real.volume_Ioc]))

theorem ioc_integral (u v : ℝ) : ∫ a, (Ioc u v).indicator (1 : ℝ → ℝ) a = max (v - u) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal']

theorem lk_integrable (s : ℝ) : Integrable (lk s) := by
  rw [show lk s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a from funext (lk_eq s)]
  exact (ioc_int 0 s).sub (ioc_int s 0)

theorem lk_integral (s : ℝ) : ∫ a, lk s a = s := by
  simp only [lk_eq]
  rw [integral_sub (ioc_int 0 s) (ioc_int s 0), ioc_integral, ioc_integral]
  rcases le_total 0 s with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem lk_abs_integral (s : ℝ) : ∫ a, |lk s a| = |s| := by
  simp only [lk_abs]
  rw [integral_add (ioc_int 0 s) (ioc_int s 0), ioc_integral, ioc_integral]
  rcases le_total 0 s with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg h]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos h]; ring

/-- **Ours** [`IsUpperSetMeasurableSndTheory.integrableGtStep_2`, `integralIdentity_16`] (Mathlib only): the signed
layer-cake formula with a weight, `∫ g f dμ = ∫ (∫ g [a ≤ f] dμ − [a ≤ 0] ∫ g dμ) da` (Fubini–Tonelli against the kernel
`lk`, whose absolute integral is `|f|`). -/
theorem layerCake_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hgi : Integrable g μ) (hgf : Integrable (fun ω => g ω * f ω) μ) :
    Integrable (fun a => (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) ∧
      ∫ a, ((∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * f ω ∂μ := by
  set F : Ω × ℝ → ℝ := fun p => g p.1 * lk (f p.1) p.2
  have hFm : Measurable F := by
    refine (hg.comp measurable_fst).mul (Measurable.sub ?_ ?_)
    · exact Measurable.ite (measurableSet_le measurable_snd (hf.comp measurable_fst)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  have hF : Integrable F (μ.prod volume) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨.of_forall fun ω => (show Integrable (fun y => g ω * lk (f ω) y) volume from
      (lk_integrable (f ω)).const_mul (g ω)), ?_⟩
    refine hgf.norm.congr (.of_forall fun ω => ?_)
    simp only [F, norm_mul, Real.norm_eq_abs, integral_const_mul, lk_abs_integral]
  have inner : ∀ a, (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - (if a ≤ 0 then ∫ ω, g ω ∂μ else 0) =
      ∫ ω, F (ω, a) ∂μ := fun a => by
    have h₁ : Integrable (fun ω => g ω * (if a ≤ f ω then 1 else 0)) μ := by
      refine (hgi.indicator (measurableSet_le (measurable_const (a := a)) hf)).congr (.of_forall fun ω => ?_)
      simp only [indicator, mem_ofPred_eq]
      split_ifs <;> simp
    simp only [F, lk, mul_sub]
    rw [integral_sub h₁ (hgi.mul_const (if a ≤ 0 then (1 : ℝ) else 0)), integral_mul_const]
    split_ifs <;> simp
  simp only [inner]
  refine ⟨hF.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hF]
  simp only [F, integral_const_mul, lk_integral]

/-- **Ours** (Mathlib only) [`IsUpperSetMeasurableSndTheory.ioiEqIntegral`]. -/
theorem ioi_iic_of {u : ℝ → ℝ} {t : ℝ} (int : Integrable fun a => u a - if a ≤ 0 then t else 0) :
    (∫ a in Ioi (0 : ℝ), u a) + ∫ a in Iic (0 : ℝ), (u a - t) = ∫ a, (u a - if a ≤ 0 then t else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

end LayerCake

section DegStep
variable {L : Type*} [CompleteRankLattice L]

/-- **Ours**: the indicator `b ↦ [a ≤ b]` is an admissible reparametrisation. -/
theorem indData (a : ℝ) : PrimesPminLogPminData fun b : ℝ => if a ≤ b then (1 : ℝ) else 0 := by
  refine ⟨fun b c h => ?_, 1, fun b => ?_⟩
  · split_ifs with h₁ h₂ <;> first | exact le_rfl | exact zero_le_one | exact absurd (h₁.trans h) h₂
  · have := abs_nonneg b
    split_ifs <;> norm_num; linarith

/-- **Ours**: the constant `1` is an admissible reparametrisation. -/
theorem oneData : PrimesPminLogPminData fun _ : ℝ => (1 : ℝ) :=
  ⟨monotone_const, 1, fun b => by have := abs_nonneg b; norm_num⟩

/-- **Ours** [`IsUpperSetMeasurableSndTheory.stepEqIndicator` at `U = Ici a`] (structure fields only): the
filtration `1_{x_a}` is `x` reparametrised by the indicator of `[a, ∞)`. -/
theorem ind_comp (x : L2Filtration L) (a : ℝ) : ofLatticeElement (x.step a) = comp _ (indData a) x := by
  refine step_inj (funext fun c => ?_)
  change (if c ≤ 0 then ⊤ else if c ≤ 1 then x.step a else ⊥) =
    ⨆ b ∈ {b | c ≤ if a ≤ b then (1 : ℝ) else 0}, x.step b
  split_ifs with h₀ h₁
  · refine (top_le_iff.1 ?_).symm
    rw [← x.top]
    refine iSup_le fun b => le_iSup₂_of_le b (show c ≤ _ from ?_) le_rfl
    split_ifs <;> linarith
  · refine le_antisymm (le_iSup₂_of_le a (show c ≤ _ by rw [ite_eq_left (le_refl a)]; exact h₁) le_rfl)
      (iSup₂_le fun b hb => x.anti ?_)
    by_contra h
    have hb : c ≤ if a ≤ b then (1 : ℝ) else 0 := hb
    rw [ite_eq_right h] at hb
    exact h₀ hb
  · refine (le_antisymm (iSup₂_le fun b hb => ?_) bot_le).symm
    exfalso
    have hb : c ≤ if a ≤ b then (1 : ℝ) else 0 := hb
    split_ifs at hb <;> linarith

/-- **Ours** (structure fields only): `1_⊤` is any filtration reparametrised by the constant `1`. -/
theorem top_comp (x : L2Filtration L) : ofLatticeElement (⊤ : L) = comp _ oneData x := by
  refine step_inj (funext fun c => ?_)
  change (if c ≤ 0 then ⊤ else if c ≤ 1 then ⊤ else ⊥) = ⨆ b ∈ {b : ℝ | c ≤ (1 : ℝ)}, x.step b
  split_ifs with h₀ h₁
  · exact (top_le_iff.1 (x.top ▸ iSup_le fun b => le_iSup₂_of_le b (show c ≤ (1 : ℝ) by linarith) le_rfl)).symm
  · exact (top_le_iff.1 (x.top ▸ iSup_le fun b => le_iSup₂_of_le b (show c ≤ (1 : ℝ) from h₁) le_rfl)).symm
  · exact (le_antisymm (iSup₂_le fun b hb => absurd (show c ≤ (1 : ℝ) from hb) h₁) bot_le).symm

/-- **Ours** [`IsUpperSetMeasurableSndTheory.prodIdentityEqIndicator`]: a mixed moment against a reparametrised
filtration is a push-forward integral. -/
theorem mom_comp (jc : JointComp L) (z x : L2Filtration L) (φ : ℝ → ℝ) (h : PrimesPminLogPminData φ) :
    mixedMoment z (comp φ h x) = ∫ p, p.1 * φ p.2 ∂jointRankMeasure z x := by
  have m := h.mono.measurable
  calc mixedMoment z (comp φ h x) = mixedMoment (comp id idData z) (comp φ h x) := by rw [comp_id]
    _ = _ := by
      change ∫ p, p.1 * p.2 ∂jointRankMeasure (comp id idData z) (comp φ h x) = _
      rw [jc, integral_map (by fun_prop) (by fun_prop)]
      rfl

theorem jointInt₁ (jf : JointFinite L) (jl : JointL2 L) (z x : L2Filtration L) :
    Integrable (fun p : ℝ × ℝ => p.1) (jointRankMeasure z x) := by
  have := jf z x
  exact (jl z x).1.integrable one_le_two

/-- **Ours** [`IsUpperSetMeasurableSndTheory.prodIdentityIdentity_4`]: `⟨z, x⟩ = ∫ deg_z(x_a)` with
`deg_z(S) = ⟨z, 1_S⟩` — the signed layer cake in the second coordinate of the joint measure. -/
theorem degForm_of (jc : JointComp L) (jf : JointFinite L) (jl : JointL2 L) : DegForm L := fun z x => by
  have := jf z x
  have lc := layerCake_of (μ := jointRankMeasure z x) (f := fun p => p.2) (g := fun p => p.1) measurable_snd
    measurable_fst (jointInt₁ jf jl z x) ((jl z x).1.integrable_mul (jl z x).2)
  have e₁ : ∀ a, mixedMoment z (ofLatticeElement (x.step a)) =
      ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂jointRankMeasure z x := fun a => by
    rw [ind_comp x a, mom_comp jc]
  have e₂ : mixedMoment z (ofLatticeElement ⊤) = ∫ p, p.1 ∂jointRankMeasure z x := by
    rw [top_comp x, mom_comp jc]
    simp
  unfold integratedDegree
  simp only [e₁, e₂]
  rw [ioi_iic_of lc.1, lc.2]
  rfl

/-- **Ours** (quadrant values + rank continuity): the second marginal of `J(z, y)` on `[b, ∞)` is `rk y_b`. -/
theorem marg_snd (jf : JointFinite L) (jq : JointQuad L) (rm : RankMono L) (isd : InfSupDir L) (z y : L2Filtration L)
    (b : ℝ) : (jointRankMeasure z y).real (univ ×ˢ Ici b) = val (y.step b) := by
  have h₁ : (univ ×ˢ Ici b : Set (ℝ × ℝ)) = ⋃ n : ℕ, Ici ((-n : ℝ), b) := by
    ext p
    simp only [mem_prod, mem_univ, true_and, mem_iUnion, mem_Ici, Prod.le_def]
    refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => h⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (-p.1)
    exact ⟨n, by linarith, h⟩
  have h₃ : ⨆ n : ℕ, corner z y ((-n : ℝ), b) = y.step b := by
    have mono : Monotone fun n : ℕ => z.step (-n) := fun m n h => z.anti (neg_le_neg (Nat.cast_le.2 h))
    have top : ⨆ n : ℕ, z.step (-n) = ⊤ := by
      refine top_le_iff.1 (z.top ▸ iSup_le fun c => ?_)
      obtain ⟨n, hn⟩ := exists_nat_ge (-c)
      exact le_iSup_of_le n (z.anti (by linarith))
    simp only [corner, inf_comm (z.step _)]
    rw [← isd _ mono.directed_le, top, inf_top_eq]
  rw [h₁, real_ctblUnion jf jq rm, h₃]

/-- **Ours** [`IsUpperSetMeasurableSndTheory.integrableEqStep_5`]: `⟨z, 1_S⟩ = ∫ (rk(z_a ⊓ S) − [a ≤ 0] rk S) da` — the
signed layer cake in the first coordinate, weighted by `[p₂ ≥ 1]`, evaluated on quadrants. -/
theorem stepForm_of (jc : JointComp L) (jf : JointFinite L) (jl : JointL2 L) (jq : JointQuad L) (rm : RankMono L)
    (isd : InfSupDir L) : StepForm L := fun z S => by
  set y := ofLatticeElement S
  have := jf z y
  have hy : y.step 1 = S := by
    change (if (1 : ℝ) ≤ 0 then ⊤ else if (1 : ℝ) ≤ 1 then S else ⊥) = S
    simp
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have hgm : Measurable fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have hgi : Integrable (fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0) (jointRankMeasure z y) :=
    (integrable_const (1 : ℝ)).indicator hs |>.congr (.of_forall fun p => by simp [indicator])
  have hgf : Integrable (fun p : ℝ × ℝ => (if 1 ≤ p.2 then (1 : ℝ) else 0) * p.1) (jointRankMeasure z y) :=
    ((jointInt₁ jf jl z y).indicator hs).congr (.of_forall fun p => by simp [indicator])
  have lc := layerCake_of (μ := jointRankMeasure z y) (f := fun p => p.1) measurable_fst hgm hgi hgf
  have e : ∀ a, (∫ p, (if 1 ≤ p.2 then (1 : ℝ) else 0) * (if a ≤ p.1 then 1 else 0) ∂jointRankMeasure z y) -
      (if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then (1 : ℝ) else 0) ∂jointRankMeasure z y else 0) =
      val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := fun a => by
    congr 1
    · rw [← hy, ← jq z y a 1, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
      refine integral_congr_ae (.of_forall fun p => ?_)
      by_cases h : a ≤ p.1 <;> by_cases h' : 1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
    · congr 1
      rw [← hy, ← marg_snd jf jq rm isd z y 1, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
      refine integral_congr_ae (.of_forall fun p => ?_)
      by_cases h' : 1 ≤ p.2 <;> simp [indicator, h']
  simp only [e] at lc
  refine ⟨lc.1, ?_⟩
  rw [lc.2]
  have h₁ := mom_comp jc z y _ (indData 1)
  rw [← ind_comp, hy] at h₁
  rw [h₁]
  simp only [mul_comm]

end DegStep
end OwnAbc.S07R16Meet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R16Meet
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.L2Filtration
open RadialMetricAction RealValuedLattice
open MeasureTheory Set Filter Topology

section OneStep
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`L2Filtration.matrixIdentity_29`]: `⟨1_S, 1_T⟩ = rk(S ⊓ T)` — `StepForm` at `z = 1_S`: the integrand
`rk((1_S)_a ⊓ T) − [a ≤ 0] rk T` is `rk(S ⊓ T)` on `(0, 1]` and `0` elsewhere. -/
theorem oneStepPair_of (md : ∀ q, MomDist (M.Sub (Fin q))) (mz : ∀ q, MomZero (M.Sub (Fin q)))
    (sf : ∀ q, StepForm (M.Sub (Fin q))) : OneStepPair M := fun q S T => by
  rw [cone_eq_mom_of (md q) (mz q), (sf q _ T).2]
  have e : ∀ a, val ((ofLatticeElement S).step a ⊓ T) - (if a ≤ 0 then val T else 0) =
      (Ioc (0 : ℝ) 1).indicator (fun _ => val (S ⊓ T)) a := fun a => by
    change val ((if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) ⊓ T) - _ = _
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [h₀, indicator, not_lt.2 h₀]
    · rcases le_or_gt a 1 with h₁ | h₁
      · simp [h₀.not_ge, h₁, indicator, h₀]
      · simp [h₀.not_ge, h₁.not_ge, indicator, CompleteRankLattice.val_bot]
  simp only [e]
  rw [integral_indicator_const _ measurableSet_Ioc, Measure.real, Real.volume_Ioc]
  simp

end OneStep

section ScaleSec
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- The rank of a product subspace is the sum of the ranks [`sumIdentity_7`]. -/
def PiRank (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (J : Type) [Fintype J] (A : J → M.Sub Unit),
    FiniteMassSubmoduleSystem.rank (piSubspace A) = ∑ j, FiniteMassSubmoduleSystem.rank (A j)

/-- **Ours** [`submoduleSystemSubGt`] (definitions only): product subspaces meet coordinatewise. -/
theorem piInf_of {J : Type} [Fintype J] (A B : J → M.Sub Unit) :
    piSubspace A ⊓ piSubspace B = piSubspace fun j => A j ⊓ B j := by
  unfold piSubspace
  rw [← iInf_inf_eq]
  rfl

/-- **Ours** [private `sumIdentity_361`]: the joint rank measure of two product filtrations is the sum of the
coordinate joint measures (compare on quadrants). -/
theorem jointPi_of (qu : ∀ (J : Type) [Fintype J], QuadUnique (M.Sub J)) (jq : JointQuad (M.Sub Unit))
    (jf : JointFinite (M.Sub Unit)) (pr : PiRank M) {J : Type} [Fintype J] (x y : J → M.F) :
    jointRankMeasure (subInProof_42 x) (subInProof_42 y) = ∑ j, jointRankMeasure (x j) (y j) := by
  have : ∀ j, IsFiniteMeasure (jointRankMeasure (x j) (y j)) := fun j => jf _ _
  refine qu J _ _ _ fun a b => ?_
  change _ = val (piSubspace (fun j => (x j).step a) ⊓ piSubspace fun j => (y j).step b)
  rw [piInf_of]
  change _ = FiniteMassSubmoduleSystem.rank (piSubspace fun j => (x j).step a ⊓ (y j).step b)
  rw [pr, Measure.real, Measure.finsetSum_apply,
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
  exact Finset.sum_congr rfl fun j _ => jq (x j) (y j) a b

/-- **Ours** [`distIdentity_61`]: squared distances of product filtrations add up. -/
theorem distPi_of (dj : ∀ (J : Type) [Fintype J], DistJoint (M.Sub J))
    (qu : ∀ (J : Type) [Fintype J], QuadUnique (M.Sub J)) (jq : JointQuad (M.Sub Unit))
    (jf : JointFinite (M.Sub Unit)) (jl : JointL2 (M.Sub Unit)) (pr : PiRank M) {J : Type} [Fintype J] (x y : J → M.F) :
    dist (subInProof_42 x) (subInProof_42 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  have : ∀ j, IsFiniteMeasure (jointRankMeasure (x j) (y j)) := fun j => jf _ _
  rw [dj, jointPi_of qu jq jf pr, integral_finsetSum_measure fun j _ =>
    (show Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (jointRankMeasure (x j) (y j)) from
      ((jl (x j) (y j)).1.sub (jl (x j) (y j)).2).integrable_sq)]
  exact Finset.sum_congr rfl fun j _ => (dj _ _ _).symm

/-- **Ours**: translation is an admissible reparametrisation. -/
theorem addData (c : ℝ) : PrimesPminLogPminData fun b : ℝ => b + c := by
  refine ⟨fun b b' h => by simpa using h, |c| + 1, fun b => ?_⟩
  have h₁ := abs_add_le b c
  have h₂ := abs_nonneg b
  have h₃ := abs_nonneg c
  nlinarith

/-- **Ours** (structure fields only): the shift by `c` is the reparametrisation by `b ↦ b + c`. -/
theorem shift_comp {L : Type*} [CompleteRankLattice L] (x : L2Filtration L) (c : ℝ) :
    x.shift c = comp _ (addData c) x := by
  refine step_inj (funext fun a => ?_)
  change x.step (a - c) = ⨆ b ∈ {b : ℝ | a ≤ b + c}, x.step b
  refine le_antisymm (le_iSup₂_of_le (a - c) (show a ≤ a - c + c by linarith) le_rfl)
    (iSup₂_le fun b hb => x.anti (show a - c ≤ b by have : a ≤ b + c := hb; linarith))

/-- **Ours** [`L2Filtration.distIdentity_17`]: shifting both filtrations does not change their distance. -/
theorem distShift_of {L : Type*} [CompleteRankLattice L] (dj : DistJoint L) (jc : JointComp L) (x y : L2Filtration L)
    (c : ℝ) : dist (x.shift c) (y.shift c) = dist x y := by
  have h : dist (x.shift c) (y.shift c) ^ 2 = dist x y ^ 2 := by
    rw [shift_comp, shift_comp, dj, jc, integral_map (by fun_prop) (by fun_prop), dj]
    congr 1
    funext p
    ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

/-- **Ours** [`distIdentity_40`]: the diagonal jet `z ↦ (z, z[1], …, z[q−1])` scales distances by `√q`. -/
theorem scale_of (dj : ∀ (J : Type) [Fintype J], DistJoint (M.Sub J)) (jc : JointComp (M.Sub Unit))
    (qu : ∀ (J : Type) [Fintype J], QuadUnique (M.Sub J)) (jq : JointQuad (M.Sub Unit))
    (jf : JointFinite (M.Sub Unit)) (jl : JointL2 (M.Sub Unit)) (pr : PiRank M) : Scale M := fun z z' q => by
  have h : dist (subInProof_25 z q) (subInProof_25 z' q) ^ 2 = q * dist z z' ^ 2 := by
    change dist (subInProof_42 fun i : Fin q => z.shift (i : ℕ)) (subInProof_42 fun i : Fin q => z'.shift (i : ℕ)) ^ 2 = _
    rw [distPi_of dj qu jq jf jl pr]
    simp only [distShift_of (dj Unit) jc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Real.sqrt_sq dist_nonneg, h, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq dist_nonneg]

end ScaleSec
end OwnAbc.S07R16Meet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R16Meet
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.L2Filtration
open RadialMetricAction RealValuedLattice

section WholeR12
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`BiSupAddNonemptyIoiTheory.subLeGen`]: round 11's `subLeGen_r11_of` with the round-12 layers:
`PullJetLe` from `PullBnd` (+ `StdMono`, `ChartSat`, and our `SymMul`, `TruncCoeff`), `ChartRkPieces` from
`RankMapLe`, `DegForm`/`StepForm` from `JointComp` and the joint-measure leaves, `Scale` from `DistJoint`, `JointComp`,
`QuadUnique`, `PiRank`, `OneStepPair` from `StepForm`, `ToZeroDet` outright. -/
theorem subLeGen_r12_of (fin : PullFin Λ M) (fib : PullFib Λ M) (pb : PullBnd M) (len : PullLen M) (ls : LenSum)
    (prk : PullRank Λ M) (split : PullSplit Λ M) (jfl : JetFilt M) (cmc : ComapComp M) (sint : SymInter K)
    (rml : RankMapLe M) (strunc : StdTrunc M) (smono : StdMono M) (sup : SupVal M) (ks : KerSplit M) (sd : SatDiv M)
    (hs : HilbSlope M) (into : StdMulInto M) (mle : MapLeIff M) (eq : EqOfLeRank M) (nul : TruncNullity M)
    (proj : ProjFormula M) (cm : ComapMono M) (tpi : TruncPi M) (spi : ShiftPi M) (mr : MulRank M) (rz : RankZero M)
    (dm : ∀ (ι : Type) [Fintype ι], DistMaxL (M.Sub ι)) (sm : ∀ (ι : Type) [Fintype ι], SqIntL (M.Sub ι))
    (md : ∀ q, MomDist (M.Sub (Fin q))) (mz : ∀ q, MomZero (M.Sub (Fin q))) (mdil : ∀ q, MomDil (M.Sub (Fin q)))
    (cc : ∀ q, ConvComm (M.Sub (Fin q))) (dd : ∀ q, DiscDist (M.Sub (Fin q)))
    (sid : ∀ q, SupInfDir (M.Sub (Fin q))) (isd : ∀ q, InfSupDir (M.Sub (Fin q))) (rm : ∀ q, RankMono (M.Sub (Fin q)))
    (ra : ∀ q, RankAnti (M.Sub (Fin q))) (jfin : ∀ (ι : Type) [Fintype ι], JointFinite (M.Sub ι))
    (jq : ∀ (ι : Type) [Fintype ι], JointQuad (M.Sub ι)) (qu : ∀ (ι : Type) [Fintype ι], QuadUnique (M.Sub ι))
    (mf : ∀ q, MomFst (M.Sub (Fin q))) (ms : ∀ q, MomSnd (M.Sub (Fin q)))
    (jl : ∀ (ι : Type) [Fintype ι], JointL2 (M.Sub ι)) (jc : ∀ (ι : Type) [Fintype ι], JointComp (M.Sub ι))
    (dj : ∀ (ι : Type) [Fintype ι], DistJoint (M.Sub ι)) (pr : PiRank M) (jmono : JetMono M)
    (meet : MeetLe M) (lat : GenLattice Λ M) (s : OnePoint K) (z : M.F) : GenCompat Λ M s z :=
  have sf : ∀ q, StepForm (M.Sub (Fin q)) := fun q =>
    stepForm_of (jc _) (jfin _) (jl _) (jq _) (rm q) (isd q)
  subLeGen_r11_of fin fib (pullJetLe_of (chartSat_of cmc sint) smono symMul_of pb truncCoeff_of) len ls prk split jfl
    cmc sint (chartRkPieces_of symMul_of rml) strunc smono sup ks sd hs into mle eq nul proj cm tpi spi mr rz dm sm md
    mz mdil cc (fun q => degForm_of (jc _) (jfin _) (jl _)) sf dd sid isd rm ra (fun q => jfin _) (fun q => jq _)
    (fun q => qu _) mf ms (fun q => jl _) (scale_of dj (jc Unit) qu (jq Unit) (jfin Unit) (jl Unit) pr)
    (oneStepPair_of md mz sf) jmono meet toZeroDet_of lat s z

theorem piRank_imported : PiRank M := fun _ _ A => sumIdentity_7 A
theorem degForm_r12 {L : Type*} [CompleteRankLattice L] : DegForm L :=
  degForm_of jointComp_imported jointFinite_imported jointL2_imported
theorem stepForm_r12 {L : Type*} [CompleteRankLattice L] : StepForm L :=
  stepForm_of jointComp_imported jointFinite_imported jointL2_imported jointQuad_imported rankMono_imported
    infSupDir_imported
theorem oneStepPair_r12 : OneStepPair M :=
  oneStepPair_of (fun _ => momDist_imported) (fun _ => momZero_imported) (fun _ => stepForm_r12)
theorem scale_r12 : Scale M :=
  scale_of (fun _ _ => distJoint_imported) jointComp_imported (fun _ _ => quadUnique_imported) jointQuad_imported
    jointFinite_imported jointL2_imported piRank_imported

theorem compat_r12abc : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_r12_of pullFin_imported pullFib_imported pullBnd_imported pullLen_imported lenSum_imported pullRank_imported
    pullSplit_imported jetFilt_imported comapComp_imported symInter_imported rankMapLe_imported stdTrunc_imported
    stdMono_imported supVal_imported kerSplit_imported satDiv_imported hilbSlope_imported stdMulInto_imported
    mapLeIff_imported eqOfLeRank_imported truncNullity_imported projFormula_imported comapMono_imported truncPi_imported
    shiftPi_imported mulRank_imported rankZero_imported (fun _ _ => distMaxL_r11) (fun _ _ => sqIntL_imported)
    (fun _ => momDist_imported) (fun _ => momZero_imported) (fun _ => momDil_imported)
    (fun _ => convComm_of) (fun _ => discDist_r11)
    (fun _ => supInfDir_imported) (fun _ => infSupDir_imported) (fun _ => rankMono_imported) (fun _ => rankAnti_imported)
    (fun _ _ => jointFinite_imported) (fun _ _ => jointQuad_imported) (fun _ _ => quadUnique_imported)
    (fun _ => momFst_imported) (fun _ => momSnd_imported) (fun _ _ => jointL2_imported) (fun _ _ => jointComp_imported)
    (fun _ _ => distJoint_imported) piRank_imported jetMono_imported meetLe_imported genLattice_imported

/-- `subLeGen`, ours down to the round-12 leaves (release leaves plugged in). -/
theorem subLeGen_r12abc_deep {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree)
    (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  compat_r12abc s z f g 𝔞 𝔟 ha hb
end WholeR12
end OwnAbc.S07R16Meet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R16Meet
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms
open Polynomial

section TailSub
universe u
variable {R : Type} [CommRing R] {N : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

/-- **Ours** [`SubmoduleSystem.Sub.comapEqV`] (definitions only): comaps compose. -/
theorem comap_comap_of (s : Matrix μ κ R) (t : Matrix κ ι R) (C : N.Sub μ) : (C.comap s).comap t = C.comap (s * t) := by
  refine Subtype.ext ?_
  change (C.1.comap (arithmeticAction N.W s)).comap (arithmeticAction N.W t) = C.1.comap (arithmeticAction N.W (s * t))
  rw [← Submodule.comap_comp]
  congr 1
  exact LinearMap.ext fun x => (act_mul_of s t x).symm

/-- **Ours** (definitions only). -/
theorem comap_one_of [DecidableEq ι] (A : N.Sub ι) : A.comap (1 : Matrix ι ι R) = A := by
  refine Subtype.ext ?_
  change A.1.comap (arithmeticAction N.W 1) = A.1
  rw [show arithmeticAction N.W (1 : Matrix ι ι R) = LinearMap.id from LinearMap.ext act_one_of, Submodule.comap_id]
end TailSub

section SatDivSec
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem polyMul_zero_of (e : ℕ) : polyMulMatrix (X ^ 0 : K[X]) e (e + 0) = 1 := by
  ext r i
  simp [polyMulMatrix, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

/-- **Ours** (Mathlib only): multiplication by `X^{q+1}` is multiplication by `X^q` followed by `X`. -/
theorem polyMul_succ_of (e q : ℕ) : polyMulMatrix (X ^ (q + 1) : K[X]) e (e + (q + 1)) =
    linearMulMatrix (1 : K) 0 (e + q) * polyMulMatrix (X ^ q : K[X]) e (e + q) := by
  ext r i
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨q + i, by omega⟩]
  · simp only [polyMulMatrix, linearMulMatrix, ← pow_add, coeff_X_pow]
    simp only [mul_ite, mul_one, mul_zero]
    by_cases h : (r : ℕ) = q + i + 1
    · simp [h]; omega
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      split_ifs <;> simp_all
  · intro k _ hk
    simp only [polyMulMatrix, ← pow_add, coeff_X_pow]
    rw [ite_eq_right (fun h => hk (Fin.ext (by omega))), mul_zero]
  · simp

/-- **Ours** [`FamDegNatDegreeTruncData.polynomialMvPolynomial_16`]: saturation divides by `X^q` — iterate the
saturation step for the linear form `X` (`(α, β) = (1, 0)`). -/
theorem satDiv_of : SatDiv M := fun 𝔠 q e => by
  induction q with
  | zero => rw [polyMul_zero_of]; exact comap_one_of _
  | succ q ih =>
    rw [polyMul_succ_of, ← comap_comap_of]
    change ((𝔠.b (e + q + 1)).comap (linearMulMatrix 1 0 (e + q))).comap _ = _
    rw [𝔠.sat 1 0 (e + q) (by simp), ih]

/-- **Ours** (Mathlib only): the matrix of multiplication by `αX + β`, applied to a coefficient column of a form of
degree `< e`, gives the coefficients of the product. -/
theorem linMul_apply (α β : K) {e m : ℕ} (B : Matrix (Fin e) (Fin m) K) (Q : Fin m → K[X])
    (hB : ∀ k j, B k j = (Q j).coeff k) (hQ : ∀ j, (Q j).natDegree < e) (i : Fin (e + 1)) (j : Fin m) :
    (linearMulMatrix α β e * B) i j = ((C α * X + C β) * Q j).coeff i := by
  rw [Matrix.mul_apply, add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul]
  simp only [linearMulMatrix, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, hB]
  congr 1
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · rw [h, coeff_X_mul_zero, mul_zero]
      exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (by omega)]
    · obtain ⟨i', hi'⟩ : ∃ i', (i : ℕ) = i' + 1 := ⟨i - 1, by omega⟩
      rw [hi', coeff_X_mul, Finset.sum_eq_single ⟨i', by have := i.2; omega⟩
        (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simp only; omega))) (by simp)]
      simp
  · by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun k _ hk => ite_eq_right fun h' => hk (Fin.ext h'.symm)) (by simp)]
      simp
    · rw [Finset.sum_eq_zero fun k _ => ite_eq_right fun h' => h (by have := k.2; omega),
        coeff_eq_zero_of_natDegree_lt ((hQ j).trans_le (not_lt.1 h)), mul_zero]

/-- **Ours** [`ValCastSuccValSuccTheory.addIdentity_104`] (Mathlib only): `Sym^{e+1} g · (αX + β) = (α'X + β') · Sym^e g`
with `(α', β') = (α, β)g`: both sides send the column `ℓ₀ʲℓ₁^{e−1−j}` to `ℓ₀ʲℓ₁^{e−1−j}·(αℓ₀ + βℓ₁)`. -/
theorem symInter_of : SymInter K := fun g α β e => by
  ext i j
  have hQ : ∀ j : Fin e, (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j)).natDegree < e := fun j => by
    have := rowPow_natDegree g j (e - 1 - j)
    have := j.2
    omega
  rw [linMul_apply _ _ (symPowMatrix g e) _ (fun k j => rfl) hQ]
  rw [Matrix.mul_apply, Finset.sum_eq_add (⟨j + 1, by omega⟩ : Fin (e + 1)) (⟨j, by omega⟩ : Fin (e + 1))
    (by simp [Fin.ext_iff]) (fun k _ hk => ?_) (by simp) (by simp)]
  · simp only [symPowMatrix, linearMulMatrix]
    simp only [ite_true, show ¬ ((j : ℕ) + 1 = j) by omega, show ¬ ((j : ℕ) = j + 1) by omega, ite_false, add_zero,
      zero_add]
    have e₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
    have e₂ : e + 1 - 1 - j = e - 1 - j + 1 := by have := j.2; omega
    rw [e₁, e₂]
    have key : (C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1)) *
        (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j)) =
        C α * (rowPolynomial g 0 ^ ((j : ℕ) + 1) * rowPolynomial g 1 ^ (e - 1 - j)) +
          C β * (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j + 1)) := by
      have r₀ : rowPolynomial g 0 = C (g 0 0) * X + C (g 0 1) := rfl
      have r₁ : rowPolynomial g 1 = C (g 1 0) * X + C (g 1 1) := rfl
      rw [r₀, r₁]
      simp only [C_add, C_mul, pow_succ]
      ring
    rw [key, coeff_add, coeff_C_mul, coeff_C_mul, mul_comm α, mul_comm β]
  · simp only [linearMulMatrix]
    rw [ite_eq_right (fun h => hk.1 (Fin.ext (by simp only; omega))),
      ite_eq_right (fun h => hk.2 (Fin.ext (by simp only; omega))), add_zero, mul_zero]
end SatDivSec
end OwnAbc.S07R16Meet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R16Meet
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms
open Polynomial

section TailF
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`arithmeticActionCons`] (definitions only): multiplication by `X` shifts coefficients up. -/
theorem shiftAct_of (q : ℕ) (x : Fin q → M.W) :
    arithmeticAction M.W (polyMulMatrix (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  change ∑ i, polyMulMatrix (X ^ 1 : K[X]) q (q + 1) r i • x i = _
  refine Fin.cases ?_ (fun r => ?_) r
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp only [polyMulMatrix, ← pow_add, coeff_X_pow]
    rw [ite_eq_right (by simp; omega), zero_smul]
  · rw [Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)]
    · simp [polyMulMatrix, coeff_X_pow]
    · simp only [polyMulMatrix, ← pow_add, coeff_X_pow]
      rw [ite_eq_right (fun h => hj (Fin.ext (by simp at h; omega))), zero_smul]

/-- **Ours** [`arithmeticActionEqCastLE`] (definitions only): truncation reads off the low coefficients. -/
theorem truncAct_of {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    arithmeticAction M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  have ht : ∀ (a : Fin q) (b : Fin e), trunc K q e a b = if (a : ℕ) = b then 1 else 0 := fun _ _ => rfl
  change ∑ j, trunc K q e i j • x j = _
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · rw [ht, ite_eq_left rfl, one_smul]
    · rw [ht, ite_eq_right fun e => hj (Fin.ext e.symm), zero_smul]
  · exact Finset.sum_eq_zero fun j _ => by rw [ht, ite_eq_right fun e' : (i : ℕ) = j => h (e' ▸ j.2), zero_smul]

/-- **Ours** [`truncPi_imported`]: a free top coordinate is the truncation preimage. -/
theorem truncPi_of : TruncPi M := fun q X h => by
  refine aEqB fun x => ?_
  simp only [Sub.submoduleSystemIffArithmeticAction, iffEquivIdentity, truncAct_of, Fin.forall_fin_succ',
    Fin.val_last, h]
  refine (and_iff_left (Submodule.mem_top : _ ∈ (⊤ : Submodule K (Unit → M.W)))).trans (forall_congr' fun i => ?_)
  rw [dite_eq_left (i.2.trans q.lt_succ_self)]
  rfl

/-- **Ours** [`shiftPi_imported`]: a zero bottom coordinate is the image of multiplication by `X`. -/
theorem shiftPi_of : ShiftPi M := fun q X h => by
  refine aEqB fun x => ?_
  simp only [Sub.specIffTop, iffEquivIdentity, shiftAct_of, Fin.forall_fin_succ, Fin.val_zero, h, Sub.subIff_3,
    Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

/-- **Ours** [`subInfBotEq` ∘ `submoduleSystemSub_5`]: multiplication by `X` is injective, so preserves rank. -/
theorem mulRank_of : MulRank M := fun q A => by
  have hker : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem)
      (polyMulMatrix (X ^ 1 : K[X]) q (q + 1)) ⊥ = ⊥ := by
    refine aEqB fun x => ?_
    rw [Sub.submoduleSystemIffArithmeticAction, Sub.subIff_3, Sub.subIff_3, shiftAct_of]
    constructor
    · intro hx; funext i; simpa using congrFun hx i.succ
    · rintro rfl; funext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (polyMulMatrix (X ^ 1 : K[X]) q (q + 1)) A, hker, inf_bot_eq,
    FiniteMassSubmoduleSystem.rank_bot, add_zero]

/-- **Ours** [`infLeLeftInfLeRightLe`, `infLeRightInfEqLeftLe`]. -/
theorem meetLe_of : MeetLe M := fun _ _ => ⟨fun _ => inf_le_left, fun _ => inf_le_right⟩

/-- **Ours** [`iSupMonoSubmoduleSystemLe_2`]. -/
theorem jetMono_of : JetMono M := fun _ _ _ _ h =>
  iSup_mono fun _ => SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.monotoneSetoid _ (h _))
end TailF
end OwnAbc.S07R16Meet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R16Meet
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms
open Polynomial

section TruncCluster
open SubmoduleSystem SubmoduleSystem.Sub ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`powerSeriesIdentity_4`] (definitions only): truncation is multiplication by `1`. -/
theorem truncPoly_of (q e : ℕ) : trunc K q e = polyMulMatrix 1 e q := by
  ext i j
  change (if (i : ℕ) = j then (1 : K) else 0) = ((1 : K[X]) * X ^ (j : ℕ)).coeff i
  rw [one_mul, coeff_X_pow]

/-- **Ours** [`truncIdentity_4`]: truncating a product of low degree forgets nothing. -/
theorem truncMulPoly_of {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * polyMulMatrix p e e' = polyMulMatrix p e q := by
  rw [truncPoly_of, eIdentity_2 1 hp, one_mul]

/-- **Ours** [`truncEqPow`] (Mathlib only). -/
theorem polyTrunc_of (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    polyMulMatrix (r * X ^ i) q n * trunc K q e = polyMulMatrix (r * X ^ i) e n := by
  have ht : ∀ (a : Fin q) (b : Fin e), trunc K q e a b = if (a : ℕ) = b then 1 else 0 := fun _ _ => rfl
  ext m j
  simp only [Matrix.mul_apply, ht, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h)) (by simp), ite_eq_left rfl]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)]
    change 0 = (r * X ^ i * X ^ (j : ℕ)).coeff m
    rw [mul_assoc, ← pow_add, coeff_mul_X_pow', ite_eq_right]
    omega

/-- **Ours** [`truncIdentity_3`]: truncations compose. -/
theorem truncTrunc_of {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  have := polyTrunc_of (1 : K[X]) (i := 0) h e
  rwa [pow_zero, one_mul, ← truncPoly_of, ← truncPoly_of] at this

/-- **Ours** [`submoduleSystemEqSub`]: images commute with joins (left adjoint). -/
theorem mapISup_of {ι κ : Type} [Fintype ι] [Fintype κ] {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).map t = ⨆ j, ((A j).map t : M.Sub κ) :=
  (galoisConnectionSub_2 t).l_iSup

/-- **Ours** [`monotoneGtTrunc`]: `e ↦ trunc_q(B_e)` increases (multiply by `1` into degree `e+1`, saturation). -/
theorem stdMono_of : StdMono M := fun 𝔟 q => monotone_nat_of_le_succ fun e => by
  rw [truncPoly_of q e, ← truncMulPoly_of (e' := e + 1) (by simp), ← hIdentity]
  exact monoIdentity _ (eqZeroOrPosSubsingletonLe 𝔟.sat.mul fun j hj => by simp; omega)

/-- **Ours** [`leISupOfLeNatDegreeLe`]. -/
theorem leStd_of (𝔟 : SaturatedFamily M) (p : K[X]) (e q : ℕ) :
    (𝔟.b e).map (polyMulMatrix p e q) ≤ evalEqZero_34 𝔟 q := by
  refine le_iSup_of_le (p.natDegree + e) ?_
  rw [← truncMulPoly_of le_rfl q, ← hIdentity]
  exact monoIdentity _ (eqZeroOrPosSubsingletonLe 𝔟.sat.mul fun j hj => by omega)

/-- **Ours** [`truncIdentity_6`]: standard jets truncate onto lower orders. -/
theorem stdTrunc_of : StdTrunc M := fun 𝔟 q q' h => by
  change (⨆ e, (𝔟.b e).map (trunc K q' e)).map (trunc K q q') = ⨆ e, (𝔟.b e).map (trunc K q e)
  simp only [mapISup_of, hIdentity, truncTrunc_of h]

/-- **Ours** [`powBoundInProof_388`, `r = 1`]: `X^i` maps standard `q`-jets into `(q+i)`-jets. -/
theorem stdMulInto_of : StdMulInto M := fun 𝔟 q i => by
  have := polyTrunc_of (K := K) 1 (le_refl (q + i))
  simp only [one_mul] at this
  change (⨆ e, (𝔟.b e).map (trunc K q e)).map _ ≤ _
  simp only [mapISup_of, hIdentity, this]
  exact iSup_le fun e => leStd_of 𝔟 _ e (q + i)

/-- **Ours** (definitions only): multiplication by `X^i` shifts coefficients up by `i`. -/
theorem shiftPowAct_of (i q : ℕ) (x : Fin q → M.W) (r : Fin (q + i)) :
    arithmeticAction M.W (polyMulMatrix (X ^ i : K[X]) q (q + i)) x r =
      if h : i ≤ (r : ℕ) then x ⟨r - i, by omega⟩ else 0 := by
  change ∑ k, polyMulMatrix (X ^ i : K[X]) q (q + i) r k • x k = _
  have hp : ∀ k : Fin q, polyMulMatrix (X ^ i : K[X]) q (q + i) r k = if (r : ℕ) = i + k then 1 else 0 := fun k => by
    change (X ^ i * X ^ (k : ℕ) : K[X]).coeff r = _
    rw [← pow_add, coeff_X_pow]
  simp only [hp, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r - i, by omega⟩ (fun k _ hk => ite_eq_right fun h' => hk (Fin.ext (by simp; omega)))
      (by simp), ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)

/-- **Ours** [`comapSubmoduleEqBot_5`]: multiplication by `X^i` is injective. -/
theorem shiftKer_of (i q : ℕ) :
    comap (polyMulMatrix (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub (Fin (q + i))) = ⊥ := by
  refine aEqB fun x => ?_
  rw [submoduleSystemIffArithmeticAction, subIff_3, subIff_3]
  constructor
  · intro hx; funext k
    have := congrFun hx ⟨k + i, by omega⟩
    rw [shiftPowAct_of, dite_eq_left_of_eq_true (eq_true (by simp))] at this
    simpa using this
  · rintro rfl; funext r; rw [shiftPowAct_of]; split_ifs <;> rfl

/-- **Ours** [`comapSubmoduleEqSub_3`]: the kernel of `trunc_i` is the image of `X^i`. -/
theorem truncKer_of (i q : ℕ) :
    comap (trunc K i (q + i)) (⊥ : M.Sub (Fin i)) = (⊤ : M.Sub (Fin q)).map (polyMulMatrix (X ^ i) q (q + i)) := by
  refine aEqB fun x => ?_
  rw [submoduleSystemIffArithmeticAction, subIff_3, specIffTop]
  constructor
  · intro hx
    refine ⟨fun k => x ⟨k + i, by omega⟩, Submodule.mem_top, funext fun r => ?_⟩
    rw [shiftPowAct_of]
    split_ifs with hr
    · congr 1; exact Fin.ext (by simp; omega)
    · have := congrFun hx ⟨r, by omega⟩
      rw [truncAct_of, dite_eq_left_of_eq_true (eq_true (by simp))] at this
      exact this.symm
  · rintro ⟨y, -, rfl⟩
    funext r
    rw [truncAct_of, dite_eq_left_of_eq_true (eq_true (by omega)), shiftPowAct_of,
      dite_eq_right_of_eq_false (eq_false (by simp))]
    rfl

/-- **Ours** [`comapSubmoduleInfCommEq` with `comapSubmoduleEqBot_5`, `comapSubmoduleEqSub_3`]: exactness of
`0 → W^e —X^q→ W^{e+q} —trunc→ W^q → 0` as a rank count. -/
theorem kerSplit_of : KerSplit M := fun e q B => by
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc K q (e + q)) B, truncKer_of q e, inf_comm,
    ← comapSubmoduleEqSub, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker
      (polyMulMatrix (X ^ q : K[X]) e (e + q)) (B.comap _), shiftKer_of, inf_bot_eq,
    FiniteMassSubmoduleSystem.rank_bot, add_zero]
end TruncCluster
end OwnAbc.S07R16Meet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R16Meet
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms
open Polynomial

section LenSumSec
open ComapEqTruncTheory

theorem lenLt_of {q r : ℕ} (hr : r < q) {e j : ℕ} : j < lengthInProof q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

/-- **Ours** [`icoEqExp`] (Hermite's identity `∑_{r<q} ⌊(e+q−1−r)/q⌋ = e`): `Fin e ≃ Σ r, Fin (len r)` by
`i ↦ (i mod q, i div q)`. -/
theorem lenSum_of : LenSum := fun q hq e => by
  let f : (Σ r : Fin q, Fin (lengthInProof q r e)) → Fin e := fun p => ⟨q * p.2 + p.1, (lenLt_of p.1.2).1 p.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨r, j⟩ ⟨r', j'⟩ h
      have h : q * j + r = q * j' + r' := congrArg Fin.val h
      obtain rfl : r = r' := Fin.ext <| by
        have := congrArg (· % q) h
        simpa [Nat.mod_eq_of_lt] using this
      obtain rfl : j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_left hq (by omega))
      rfl
    · intro i
      exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (lenLt_of (Nat.mod_lt _ hq)).2 (by rw [Nat.div_add_mod]; exact i.2)⟩⟩,
        Fin.ext (Nat.div_add_mod i q)⟩
  simpa using Fintype.card_of_bijective hf
end LenSumSec

section GenLatticeSec
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

open RealValuedLattice in
/-- **Ours** [`submonoidEnd_2.genIdentity_7`]: the generator of `𝔟` has rank `rk 𝔟`. -/
theorem genVal_of (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    val (submonoidEnd_2.gen Λ f 𝔟 h) = 𝔟.rank := CofiniteLatticeTheory.cofiniteEq 𝔟 f _

/-- **Ours** [`submonoidEnd_2.genIdentity_2`]: generators take meets of families to meets (`IsGLB` uniqueness
against the cofinite limit). -/
theorem genMeet_of (f : ℕ) {𝔞 𝔟 : SaturatedFamily M} (h : 𝔞.HasFiniteDegree) (h' : 𝔟.HasFiniteDegree) :
    submonoidEnd_2.gen Λ f (𝔞.degreeOfLeN 𝔟) (h.degreeOfLeN h') = submonoidEnd_2.gen Λ f 𝔞 h ⊓ submonoidEnd_2.gen Λ f 𝔟 h' :=
  IsGLB.unique (CofiniteLatticeTheory.isGLBInProof (x := submonoidEnd_2.gen Λ f 𝔞 h) (y := submonoidEnd_2.gen Λ f 𝔟 h')
    (CofiniteLatticeTheory.tendstoGtCofinite h h' f)) isGLB_pair

/-- **Ours** [`genLattice_imported`]. -/
theorem genLattice_of : GenLattice Λ M := fun F 𝔞 𝔟 ha hb =>
  ⟨genVal_of F 𝔞 ha, genVal_of F 𝔟 hb, by rw [← genMeet_of F ha hb, genVal_of]⟩
end GenLatticeSec

section PullSplitSec
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`arithmeticActionIdentity_10`] (definitions only): a selection matrix acts by reindexing. -/
theorem selAct_of {ι μ : Type} [Fintype ι] (f : μ → ι) (t : Matrix μ ι K) (h₁ : ∀ k, t k (f k) = 1)
    (h₀ : ∀ k i, i ≠ f k → t k i = 0) (x : ι → M.W) : arithmeticAction M.W t x = fun k => x (f k) := by
  funext k
  change ∑ i, t k i • x i = _
  rw [Finset.sum_eq_single (f k) (fun i _ hi => by rw [h₀ k i hi, zero_smul]) (by simp), h₁, one_smul]

/-- **Ours** [`frame_imported`] (unfolding `GradedFamily.pull` by `change`). -/
theorem frame_of {p m : ℕ} (a : GradedFamily M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, addLtTop_r9 j r⟩) ∈ (a m).1 := by
  change x ∈ (⨅ r : Fin p, (a _).comap (comapEqValuation K p r (p * m))).1 ↔ _
  rw [FiniteMassSubmoduleSystem.iffIInfLeOfFinite]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (arithmeticAction M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, addLtTop_r9 j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [selAct_of (fun j => ⟨p * j + r, addLtTop_r9 j r⟩) t (fun j => by rw [ht, ite_eq_left rfl])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl

/-- **Ours** [`SaturatedFamily.pullEqSum`]: the residue split of a pulled constrained count. -/
theorem pullSplit_of : PullSplit Λ M := fun a m X => by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, addLtTop_r9 j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  rw [← FiniteMassSubmoduleSystem.submoduleSystemEqSum, ← FiniteMassSubmoduleSystem.comapSubmoduleSel e]
  congr 1
  refine aEqB fun x => ?_
  rw [comapSubmoduleIff_2, Sub.submoduleSystemIff]
  simp only [Sub.iffIff, frame_of, iffEquivIdentity, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, addLtTop_r9 j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j
end PullSplitSec
end OwnAbc.S07R16Meet

set_option autoImplicit false
namespace OwnAbc.S07R16Meet
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.L2Filtration
open RadialMetricAction RealValuedLattice
section WholeR12Final
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
theorem compat_r12 : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_r12_of pullFin_imported pullFib_imported pullBnd_imported pullLen_imported lenSum_of pullRank_imported
    pullSplit_of jetFilt_imported (fun _ _ _ s t C => comap_comap_of s t C) symInter_of rankMapLe_imported
    stdTrunc_of stdMono_of supVal_imported kerSplit_of satDiv_of hilbSlope_imported
    stdMulInto_of mapLeIff_imported eqOfLeRank_imported truncNullity_imported projFormula_imported
    comapMono_imported truncPi_of shiftPi_of mulRank_of rankZero_imported (fun _ _ => distMaxL_r11)
    (fun _ _ => sqIntL_imported)
    (fun _ => momDist_imported) (fun _ => momZero_imported) (fun _ => momDil_imported)
    (fun _ => convComm_of) (fun _ => discDist_r11)
    (fun _ => supInfDir_imported) (fun _ => infSupDir_imported) (fun _ => rankMono_imported) (fun _ => rankAnti_imported)
    (fun _ _ => jointFinite_imported) (fun _ _ => jointQuad_imported) (fun _ _ => quadUnique_imported)
    (fun _ => momFst_imported) (fun _ => momSnd_imported) (fun _ _ => jointL2_imported) (fun _ _ => jointComp_imported)
    (fun _ _ => distJoint_imported) piRank_imported jetMono_of meetLe_of genLattice_of
theorem subLeGen_r12_deep {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree)
    (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  compat_r12 s z f g 𝔞 𝔟 ha hb
end WholeR12Final
end OwnAbc.S07R16Meet

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace OwnAbc.S07R16Meet
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.L2Filtration RealValuedLattice
open ArithmeticProofFramework.BinaryForms RadialMetricAction

section JointCompSec
variable {L : Type*} [CompleteRankLattice L]

/-- Countable index for an upper set of ℝ: its rational points and its least element (if any). -/
def UIdx (U : Set ℝ) : Type := {q : ℚ // (q : ℝ) ∈ U} ⊕ {s : ℝ // IsLeast U s}

/-- The point of `U` indexed by `i`. -/
def uPt (U : Set ℝ) : UIdx U → ℝ := Sum.elim (fun q => (q.1 : ℝ)) (fun s => s.1)

instance (U : Set ℝ) : Countable (UIdx U) := by
  have : Subsingleton {s : ℝ // IsLeast U s} := ⟨fun a b => Subtype.ext (a.2.unique b.2)⟩
  unfold UIdx
  infer_instance

theorem uPt_mem (U : Set ℝ) (i : UIdx U) : uPt U i ∈ U := by
  rcases i with q | s
  · exact q.2
  · exact s.2.1

/-- **Ours** (Mathlib only): an upper set of `ℝ` is the union of the quadrant-rays `[u, ∞)` over its rational points
and its least element. -/
theorem upper_cover {U : Set ℝ} (hU : IsUpperSet U) : U = ⋃ i, Ici (uPt U i) := by
  ext s
  simp only [mem_iUnion, mem_Ici]
  refine ⟨fun hs => ?_, fun ⟨i, hi⟩ => hU hi (uPt_mem U i)⟩
  by_cases hl : IsLeast U s
  · exact ⟨Sum.inr ⟨s, hl⟩, le_rfl⟩
  · have : ¬ s ∈ lowerBounds U := fun h => hl ⟨hs, h⟩
    simp only [mem_lowerBounds, not_forall, not_le] at this
    obtain ⟨u, hu, hus⟩ := this
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hus
    exact ⟨Sum.inl ⟨q, hU hq₁.le hu⟩, hq₂.le⟩

theorem mem_upper_iff {U : Set ℝ} (hU : IsUpperSet U) (s : ℝ) : s ∈ U ↔ ∃ i, uPt U i ≤ s := by
  conv_lhs => rw [upper_cover hU]
  simp only [mem_iUnion, mem_Ici]

theorem upper_sup (x : L2Filtration L) {U : Set ℝ} (hU : IsUpperSet U) :
    ⨆ b ∈ U, x.step b = ⨆ i, x.step (uPt U i) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (iSup_le fun i => le_iSup₂_of_le (uPt U i) (uPt_mem U i) le_rfl)
  rw [upper_cover hU] at hb
  obtain ⟨i, hi⟩ := mem_iUnion.1 hb
  exact le_iSup_of_le i (x.anti hi)

theorem upper_dir (x : L2Filtration L) (U : Set ℝ) : Directed (· ≤ ·) fun i => x.step (uPt U i) := fun i j => by
  rcases le_total (uPt U i) (uPt U j) with h | h
  · exact ⟨i, le_rfl, x.anti h⟩
  · exact ⟨j, x.anti h, le_rfl⟩

theorem iSup_inf_iSup_of (isd : InfSupDir L) {ι κ : Type} {A : ι → L} {B : κ → L} (hA : Directed (· ≤ ·) A)
    (hB : Directed (· ≤ ·) B) : ⨆ p : ι × κ, A p.1 ⊓ B p.2 = (⨆ i, A i) ⊓ ⨆ k, B k := by
  rw [iSup_prod, inf_comm, isd _ hA]
  refine iSup_congr fun i => ?_
  rw [inf_comm, isd _ hB]

/-- **Ours** [`L2Filtration.measureIdentity_10`]: the joint rank measure of two monotone reparametrisations is the
push-forward — compared on quadrants (`QuadUnique`); the preimage of a quadrant is a product of two upper sets, a
countable union of quadrants (`upper_cover`), whose mass is the rank of the meet of the two directed sups. -/
theorem jointComp_of (jf : JointFinite L) (qu : QuadUnique L) (jq : JointQuad L) (rm : RankMono L)
    (isd : InfSupDir L) : JointComp L := fun φ ψ hφ hψ x y => by
  have := jf x y
  have mΦ : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
  refine qu _ _ _ fun a b => ?_
  have hU : IsUpperSet {s | a ≤ φ s} := fun s t h hs => le_trans hs (hφ.mono h)
  have hV : IsUpperSet {s | b ≤ ψ s} := fun s t h hs => le_trans hs (hψ.mono h)
  rw [map_measureReal_apply mΦ (measurableSet_Ici.prod measurableSet_Ici)]
  have pre : (fun p : ℝ × ℝ => (φ p.1, ψ p.2)) ⁻¹' (Ici a ×ˢ Ici b) =
      ⋃ p : UIdx {s | a ≤ φ s} × UIdx {s | b ≤ ψ s}, Ici (uPt _ p.1, uPt _ p.2) := by
    have e : (fun p : ℝ × ℝ => (φ p.1, ψ p.2)) ⁻¹' (Ici a ×ˢ Ici b) = {s | a ≤ φ s} ×ˢ {s | b ≤ ψ s} := rfl
    rw [e]
    ext ⟨s, t⟩
    simp only [mem_prod, mem_iUnion, mem_Ici, Prod.mk_le_mk, Prod.exists]
    rw [mem_upper_iff hU, mem_upper_iff hV]
    exact ⟨fun ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ => ⟨i, k, hi, hk⟩, fun ⟨i, k, hi, hk⟩ => ⟨⟨i, hi⟩, ⟨k, hk⟩⟩⟩
  rw [pre, real_ctblUnion jf jq rm]
  change val (⨆ p : UIdx {s | a ≤ φ s} × UIdx {s | b ≤ ψ s}, x.step (uPt _ p.1) ⊓ y.step (uPt _ p.2)) =
    val ((⨆ s ∈ {s | a ≤ φ s}, x.step s) ⊓ ⨆ s ∈ {s | b ≤ ψ s}, y.step s)
  rw [upper_sup x hU, upper_sup y hV, iSup_inf_iSup_of isd (upper_dir x _) (upper_dir y _)]

end JointCompSec

section ConvWDSec
variable {L : Type*} [CompleteRankLattice L]

/-- **Ours** (Mathlib only): integrability on a scale-invariant set survives `a ↦ f (R a)`. -/
theorem intOn_scale {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) {R : ℝ} (hR : 0 < R)
    (hsR : ∀ a, R * a ∈ s ↔ a ∈ s) (hf : IntegrableOn f s) : IntegrableOn (fun a => f (R * a)) s := by
  rw [← integrable_indicator_iff hs] at hf ⊢
  refine ((integrable_comp_mul_left_iff _ hR.ne').2 hf).congr (.of_forall fun a => ?_)
  by_cases h : a ∈ s
  · simp [indicator, h, (hsR a).2 h]
  · simp [indicator, h, mt (hsR a).1 h]

theorem val_nonneg_of (a : L) : 0 ≤ val a := by
  have := RealValuedLattice.strict.monotone (bot_le : (⊥ : L) ≤ a)
  rwa [CompleteRankLattice.val_bot] at this

theorem val_le_top_of (a : L) : val a ≤ totalRank L := RealValuedLattice.strict.monotone le_top

theorem val_sup_le_of (a b : L) : val (a ⊔ b) ≤ val a + val b := by
  linarith [RealValuedLattice.val_sup_add_val_inf a b, val_nonneg_of (a ⊓ b)]

theorem val_inf_ge_of (a b : L) : val a + val b - totalRank L ≤ val (a ⊓ b) := by
  linarith [RealValuedLattice.val_sup_add_val_inf a b, val_le_top_of (a ⊔ b)]

theorem eq_of_le_val (a b : L) (h : a ≤ b) (hv : val b ≤ val a) : a = b :=
  eq_of_le_of_not_lt h fun hlt => absurd (RealValuedLattice.strict hlt) (not_lt.2 hv)

/-- **Ours** [`CompleteRankLattice.supLeSupLeftSupLeSupRightEq`]: joins commute with directed meets — compare ranks,
using only continuity of the rank along decreasing families (`RankAnti`) and modularity (finite meets of the
directed family, indexed by finsets). -/
theorem supInfDir_of (ra : RankAnti L) : SupInfDir L := fun {ι} a hd b => by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have le : b ⊔ ⨅ i, a i ≤ ⨅ i, b ⊔ a i := le_iInf fun i => sup_le_sup_left (iInf_le a i) b
  refine eq_of_le_val _ _ le ?_
  have hu : ⨅ s : Finset ι, s.inf a = ⨅ i, a i :=
    le_antisymm (le_iInf fun i => iInf_le_of_le {i} (by simp)) (le_iInf fun s => Finset.le_inf fun i _ => iInf_le a i)
  have hv : ⨅ s : Finset ι, b ⊔ s.inf a = ⨅ i, b ⊔ a i := by
    refine le_antisymm (le_iInf fun i => iInf_le_of_le {i} (by simp)) (le_iInf fun s => ?_)
    obtain ⟨z, hz⟩ := hd.finset_le s
    exact iInf_le_of_le z (sup_le_sup_left (Finset.le_inf fun i hi => hz i hi) b)
  have hw : ⨅ s : Finset ι, b ⊓ s.inf a = b ⊓ ⨅ i, a i := by rw [← inf_iInf, hu]
  have anti : Antitone fun s : Finset ι => s.inf a := fun s t h => Finset.inf_mono h
  have lu := ra (fun s : Finset ι => s.inf a) anti
  have lv := ra (fun s : Finset ι => b ⊔ s.inf a) fun s t h => sup_le_sup_left (anti h) b
  have lw := ra (fun s : Finset ι => b ⊓ s.inf a) fun s t h => inf_le_inf_left b (anti h)
  rw [hu] at lu
  rw [hv] at lv
  rw [hw] at lw
  have lim := (lu.const_add (val b)).sub lw
  have e : ∀ s : Finset ι, val b + val (s.inf a) - val (b ⊓ s.inf a) = val (b ⊔ s.inf a) := fun s => by
    linarith [RealValuedLattice.val_sup_add_val_inf b (s.inf a)]
  simp only [e] at lim
  have := tendsto_nhds_unique lv lim
  linarith [RealValuedLattice.val_sup_add_val_inf b (⨅ i, a i)]


variable (L) in
/-- The step function of `x ⊞ y` defines an L² filtration (our well-definedness hypothesis for `conv13`). -/
class ConvWD : Prop where
  wd : ∀ x y : L2Filtration L, IsL2Filtration fun c => ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)

/-- **Ours**: `x ⊞ y`, the release step formula `c ↦ ⨅_{c' < c} ⨆_a x_a ⊓ y_{c' − a}` with our well-definedness proof. -/
noncomputable def conv13 [ConvWD L] (x y : L2Filtration L) : L2Filtration L :=
  ofIsL2Filtration (fun c => ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (ConvWD.wd x y)

/-- The pre-regularised step `⨆_a x_a ⊓ y_{c − a}`. -/
noncomputable def preConv (x y : L2Filtration L) (c : ℝ) : L := ⨆ a, x.step a ⊓ y.step (c - a)

theorem preConv_ge (x y : L2Filtration L) (c : ℝ) : x.step (2⁻¹ * c) ⊓ y.step (2⁻¹ * c) ≤ preConv x y c :=
  le_iSup_of_le (2⁻¹ * c) (by rw [show c - 2⁻¹ * c = 2⁻¹ * c by ring])

theorem preConv_le (x y : L2Filtration L) (c : ℝ) : preConv x y c ≤ x.step (2⁻¹ * c) ⊔ y.step (2⁻¹ * c) :=
  iSup_le fun a => by
    rcases le_total (2⁻¹ * c) a with h | h
    · exact inf_le_left.trans ((x.anti h).trans le_sup_left)
    · exact inf_le_right.trans ((y.anti (by linarith)).trans le_sup_right)

theorem reg_ge (x y : L2Filtration L) (c : ℝ) :
    x.step (2⁻¹ * c) ⊓ y.step (2⁻¹ * c) ≤ ⨅ c' ∈ Iio c, preConv x y c' :=
  le_iInf₂ fun c' hc' => (inf_le_inf (x.anti (by have := mem_Iio.1 hc'; linarith))
    (y.anti (by have := mem_Iio.1 hc'; linarith))).trans (preConv_ge x y c')

theorem reg_le (x y : L2Filtration L) {c c' : ℝ} (h : c' < c) :
    ⨅ c' ∈ Iio c, preConv x y c' ≤ x.step (2⁻¹ * c') ⊔ y.step (2⁻¹ * c') :=
  (iInf₂_le c' h).trans (preConv_le x y c')

/-- **Ours** [`L2Filtration.iioGt` = `LeIInfLeISupTheory.iioGt`]: the step function of `x ⊞ y` is an L² filtration.
Antitone and left-continuous by construction (a regularised infimum); `⊤`/`⊥` at `∓∞` from the continuity hypotheses
`InfSupDir`, `SupInfDir` (via `x_{c/2} ⊓ y_{c/2} ≤ (x ⊞ y)_c ≤ x_{c/4} ⊔ y_{c/4}`); integrability by domination with the
rescaled integrands of `x` and `y`. -/
theorem convWD_of (isd : InfSupDir L) (sid : SupInfDir L) : ConvWD L := ⟨fun x y => by
  set Z : ℝ → L := fun c => ⨅ c' ∈ Iio c, preConv x y c' with hZ
  have anti : Antitone Z := fun c d h => le_iInf₂ fun c' hc' => iInf₂_le c' (mem_Iio.2 ((mem_Iio.1 hc').trans_le h))
  have meas : Measurable fun a => val (Z a) := (RealValuedLattice.strict.monotone.comp_antitone anti).measurable
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm (le_iInf₂ fun b hb => anti (mem_Iio.1 hb).le) (le_iInf₂ fun c' hc' => ?_)
    obtain ⟨b, hb₁, hb₂⟩ := exists_between (mem_Iio.1 hc')
    exact iInf₂_le_of_le b hb₂ (iInf₂_le c' hb₁)
  · refine top_le_iff.1 ?_
    rw [← x.top]
    refine iSup_le fun b => ?_
    have e : x.step b = ⨆ e, x.step b ⊓ y.step e := by rw [← isd _ y.anti.directed_le, y.top, inf_top_eq]
    rw [e]
    refine iSup_le fun e => le_iSup_of_le (2 * min b e) ?_
    refine (inf_le_inf (x.anti (min_le_left b e)) (y.anti (min_le_right b e))).trans ?_
    have := reg_ge x y (2 * min b e)
    rwa [show 2⁻¹ * (2 * min b e) = min b e by ring] at this
  · refine le_bot_iff.1 ?_
    rw [← x.bot]
    refine le_iInf fun b => ?_
    have e : x.step b = ⨅ e, x.step b ⊔ y.step e := by rw [← sid _ y.anti.directed_ge, y.bot, sup_bot_eq]
    rw [e]
    refine le_iInf fun e => iInf_le_of_le (2 * max b e + 1) ?_
    refine (reg_le x y (c' := 2 * max b e) (by linarith)).trans ?_
    rw [show 2⁻¹ * (2 * max b e) = max b e by ring]
    exact sup_le_sup (x.anti (le_max_left b e)) (y.anti (le_max_right b e))
  · -- `0 ≤ a·rk(Z a) ≤ a·rk(x_{a/4}) + a·rk(y_{a/4})` on `a > 0`
    show IntegrableOn (fun a => a * val (Z a)) (Ioi 0)
    have gx := (intOn_scale measurableSet_Ioi (R := 4⁻¹) (by norm_num)
      (fun a => by simp only [mem_Ioi]; constructor <;> intro h <;> linarith) x.integrableOn_Ioi_mul_val).const_mul 4
    have gy := (intOn_scale measurableSet_Ioi (R := 4⁻¹) (by norm_num)
      (fun a => by simp only [mem_Ioi]; constructor <;> intro h <;> linarith) y.integrableOn_Ioi_mul_val).const_mul 4
    refine Integrable.mono' (gx.add gy) (measurable_id.mul meas).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun a ha => ?_))
    have ha : 0 < a := ha
    have h₁ := RealValuedLattice.strict.monotone (reg_le x y (c := a) (c' := 2⁻¹ * a) (by linarith))
    have h₂ := val_sup_le_of (x.step (2⁻¹ * (2⁻¹ * a))) (y.step (2⁻¹ * (2⁻¹ * a)))
    have h₃ := val_nonneg_of (Z a)
    rw [show 2⁻¹ * (2⁻¹ * a) = 4⁻¹ * a by ring] at h₁ h₂
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le h₃)]
    simp only [Pi.add_apply]
    nlinarith
  · -- `0 ≤ |a|·(rk ⊤ − rk(Z a)) ≤ |a|·(rk ⊤ − rk x_{a/2}) + |a|·(rk ⊤ − rk y_{a/2})` on `a < 0`
    show IntegrableOn (fun a => a * (totalRank L - val (Z a))) (Iio 0)
    have gx := (intOn_scale measurableSet_Iio (R := 2⁻¹) (by norm_num)
      (fun a => by simp only [mem_Iio]; constructor <;> intro h <;> linarith) x.integrableOn_Iio_mul_sub_val).const_mul 2
    have gy := (intOn_scale measurableSet_Iio (R := 2⁻¹) (by norm_num)
      (fun a => by simp only [mem_Iio]; constructor <;> intro h <;> linarith) y.integrableOn_Iio_mul_sub_val).const_mul 2
    refine Integrable.mono' (gx.neg.add gy.neg) (measurable_id.mul (measurable_const.sub meas)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2 (.of_forall fun a ha => ?_))
    have ha : a < 0 := ha
    have h₁ := RealValuedLattice.strict.monotone (reg_ge x y a)
    have h₂ := val_inf_ge_of (x.step (2⁻¹ * a)) (y.step (2⁻¹ * a))
    have h₃ := val_le_top_of (Z a)
    have h₄ := val_le_top_of (x.step (2⁻¹ * a))
    have h₅ := val_le_top_of (y.step (2⁻¹ * a))
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha.le (by linarith))]
    simp only [Pi.add_apply, Pi.neg_apply]
    nlinarith⟩

end ConvWDSec

/-! ## Round 13 (b): the statements, for our `⊞` -/
section Conv13Defs
variable (L : Type*) [CompleteRankLattice L] [ConvWD L]
open L2Filtration


/-- `x` against `x ⊞ y` [`IntegralMapAemeasurableTheory.addIdentity_498`]: `x` and `x ⊞ y` lie in the apartment of `x, y`. -/
def MomConv13 : Prop := ∀ x y : L2Filtration L, mixedMoment x (conv13 x y) = mixedMoment x x + mixedMoment x y
/-- The norm of `x ⊞ y` [`IntegralMapAemeasurableTheory.addIdentity_579`]. -/
def MomConvSq13 : Prop := ∀ x y : L2Filtration L,
  mixedMoment (conv13 x y) (conv13 x y) = mixedMoment x x + mixedMoment y y + 2 * mixedMoment x y
/-- [`L2Filtration.convolution_comm`]. -/
def ConvComm13 : Prop := ∀ x y : L2Filtration L, conv13 x y = conv13 y x
/-- Superadditivity of `⟨z, ·⟩` under `⊞` for finite-range filtrations [`L2Filtration.measureIntegrableBound`]. -/
def SuperFin13 : Prop := ∀ (z x y : L2Filtration L), (Set.range x.step).Finite → (Set.range y.step).Finite →
  mixedMoment z x + mixedMoment z y ≤ mixedMoment z (conv13 x y)
/-- Integrated degrees of a supermodular `deg` (with `deg ⊥ = 0`) are superadditive under `⊞` on finite-range
filtrations: superadditivity of the Choquet integral for a convex capacity, on the grid of the two chains
[`L2Filtration.degBoundInProof_2` at `S = ⊤`]. -/
def DegBound13 : Prop := ∀ deg : L → ℝ, deg ⊥ = 0 → (∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) →
  ∀ {x y : L2Filtration L}, (Set.range x.step).Finite → (Set.range y.step).Finite →
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (conv13 x y)

/-- `J(x, x ⊞ y) = (p₁, p₁ + p₂)_* J(x, y)` [`L2Filtration.evalIffEqMeasure`]. -/
def JointConv13 : Prop := ∀ x y : L2Filtration L,
  jointRankMeasure x (conv13 x y) = (jointRankMeasure x y).map fun p => (p.1, p.1 + p.2)
end Conv13Defs


/-! ## Round 13 (b): our `⊞` (`conv13`), and the CN chain restated for it -/
section Conv13A
variable {L : Type*} [CompleteRankLattice L] [ConvWD L]
open Filter Topology L2Filtration


/-- The `t`-point `(1 − t) x ⊞ t y`. -/
noncomputable def tPoint13 (x y : L2Filtration L) (t : ℝ) : L2Filtration L :=
  conv13 (dilate (Real.toNNReal (1 - t)) x) (dilate (Real.toNNReal t) y)

/-- **Ours**: the norm of the `t`-point (from `MomConvSq13`, `MomDil`). -/
theorem tPoint13_sq_of (md : MomDist L) (mdil : MomDil L) (sq : MomConvSq13 L) (x y : L2Filtration L) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : mixedMoment (tPoint13 x y t) (tPoint13 x y t) =
      (1 - t) ^ 2 * mixedMoment x x + t ^ 2 * mixedMoment y y + 2 * (t * (1 - t)) * mixedMoment x y := by
  have dil2 : ∀ (s r : ℝ≥0) (u v : L2Filtration L), mixedMoment (dilate s u) (dilate r v) = s * r * mixedMoment u v :=
    fun s r u v => by rw [mdil, mom_symm_of md, mdil, mom_symm_of md]; ring
  rw [tPoint13, sq, dil2, dil2, dil2, Real.coe_toNNReal _ (sub_nonneg.2 ht.2), Real.coe_toNNReal _ ht.1]
  ring

/-- **Ours**: the `t`-point pairs against `x, y` exactly as the convex combination (from `MomConv13`, `ConvComm13`,
`MomConvSq13`): `(1 − t)⟨p, x⟩ + t⟨p, y⟩ = |p|²`. -/
theorem tPoint13_pair_of (md : MomDist L) (mdil : MomDil L) (mc : MomConv13 L) (sq : MomConvSq13 L) (cc : ConvComm13 L)
    (x y : L2Filtration L) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * mixedMoment (tPoint13 x y t) x + t * mixedMoment (tPoint13 x y t) y =
      mixedMoment (tPoint13 x y t) (tPoint13 x y t) := by
  set a := dilate (Real.toNNReal (1 - t)) x
  set b := dilate (Real.toNNReal t) y
  have ha : mixedMoment (tPoint13 x y t) a = (1 - t) * mixedMoment (tPoint13 x y t) x := by
    rw [mdil, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
  have hb : mixedMoment (tPoint13 x y t) b = t * mixedMoment (tPoint13 x y t) y := by
    rw [mdil, Real.coe_toNNReal _ ht.1]
  have h₁ : mixedMoment (tPoint13 x y t) a = mixedMoment a a + mixedMoment a b := by
    rw [mom_symm_of md, tPoint13, mc]
  have h₂ : mixedMoment (tPoint13 x y t) b = mixedMoment b b + mixedMoment b a := by
    rw [mom_symm_of md, tPoint13, cc, mc]
  have h₃ : mixedMoment (tPoint13 x y t) (tPoint13 x y t) = mixedMoment a a + mixedMoment b b + 2 * mixedMoment a b := sq a b
  rw [mom_symm_of md b a] at h₂
  linarith

/-- **Ours** (pointwise-in-`w` superadditivity at finite range): `⟨w, p⟩ ≥ (1 − t)⟨w, x⟩ + t⟨w, y⟩`. -/
theorem tPoint13_superFin_of (mdil : MomDil L) (sf : SuperFin13 L) (w : L2Filtration L) {x y : L2Filtration L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * mixedMoment w x + t * mixedMoment w y ≤ mixedMoment w (tPoint13 x y t) := by
  have h := sf w _ _ (dilate_fin_of (Real.toNNReal (1 - t)) hx) (dilate_fin_of (Real.toNNReal t) hy)
  rwa [mdil, mdil, Real.coe_toNNReal _ (sub_nonneg.2 ht.2), Real.coe_toNNReal _ ht.1] at h

/-- **Ours** (Mathlib only, no completeness): `t`-points of finite-range approximants converge to the `t`-point. -/
theorem tPoint13_tendsto_of (md : MomDist L) (mz : MomZero L) (mdil : MomDil L) (mc : MomConv13 L) (sq : MomConvSq13 L)
    (cc : ConvComm13 L) (sf : SuperFin13 L) {u v : ℕ → L2Filtration L} {x y : L2Filtration L}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) (fu : ∀ n, (Set.range (u n).step).Finite)
    (fv : ∀ n, (Set.range (v n).step).Finite) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => tPoint13 (u n) (v n) t) atTop (𝓝 (tPoint13 x y t)) := by
  set p := tPoint13 x y t
  -- the upper bound `e n` for `d(p_n, p)²`
  set e : ℕ → ℝ := fun n => ((1 - t) ^ 2 * mixedMoment (u n) (u n) + t ^ 2 * mixedMoment (v n) (v n) +
    2 * (t * (1 - t)) * mixedMoment (u n) (v n)) + mixedMoment p p -
    2 * ((1 - t) * mixedMoment p (u n) + t * mixedMoment p (v n))
  have bound : ∀ n, dist (tPoint13 (u n) (v n) t) p ^ 2 ≤ e n := fun n => by
    have h := tPoint13_superFin_of mdil sf p (fu n) (fv n) ht
    have hs := mom_symm_of md (tPoint13 (u n) (v n) t) p
    rw [md, tPoint13_sq_of md mdil sq _ _ ht]
    simp only [e]
    linarith
  have lim : Tendsto e atTop (𝓝 (((1 - t) ^ 2 * mixedMoment x x + t ^ 2 * mixedMoment y y +
      2 * (t * (1 - t)) * mixedMoment x y) + mixedMoment p p - 2 * ((1 - t) * mixedMoment p x + t * mixedMoment p y))) := by
    have cu := mom_tendsto_of md mz hu hu
    have cv := mom_tendsto_of md mz hv hv
    have cuv := mom_tendsto_of md mz hu hv
    have pu := mom_tendsto_of md mz (tendsto_const_nhds (x := p)) hu
    have pv := mom_tendsto_of md mz (tendsto_const_nhds (x := p)) hv
    exact (((((cu.const_mul _).add (cv.const_mul _)).add (cuv.const_mul _)).add tendsto_const_nhds).sub
      (((pu.const_mul _).add (pv.const_mul _)).const_mul 2))
  have zero : ((1 - t) ^ 2 * mixedMoment x x + t ^ 2 * mixedMoment y y + 2 * (t * (1 - t)) * mixedMoment x y) +
      mixedMoment p p - 2 * ((1 - t) * mixedMoment p x + t * mixedMoment p y) = 0 := by
    rw [tPoint13_pair_of md mdil mc sq cc x y ht, ← tPoint13_sq_of md mdil sq x y ht]
    ring
  rw [zero] at lim
  have sq0 : Tendsto (fun n => dist (tPoint13 (u n) (v n) t) p ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) bound lim
  have := sq0.sqrt
  rw [Real.sqrt_zero] at this
  exact tendsto_iff_dist_tendsto_zero.2 (this.congr fun n => Real.sqrt_sq dist_nonneg)

/-- **Ours**: superadditivity at the `t`-point for all `x, y` (limit of the finite-range case, no completeness). -/
theorem tPoint13_super_of (md : MomDist L) (mz : MomZero L) (mdil : MomDil L) (mc : MomConv13 L) (sq : MomConvSq13 L)
    (cc : ConvComm13 L) (sf : SuperFin13 L) (dn : DenseFin L) (w x y : L2Filtration L) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * mixedMoment w x + t * mixedMoment w y ≤ mixedMoment w (tPoint13 x y t) := by
  obtain ⟨u, fu, hu⟩ := mem_closure_iff_seq_limit.1 (dn x)
  obtain ⟨v, fv, hv⟩ := mem_closure_iff_seq_limit.1 (dn y)
  have hp := tPoint13_tendsto_of md mz mdil mc sq cc sf hu hv fu fv ht
  refine le_of_tendsto_of_tendsto ?_ (mom_tendsto_of md mz tendsto_const_nhds hp)
    (.of_forall fun n => tPoint13_superFin_of mdil sf w (fu n) (fv n) ht)
  exact ((mom_tendsto_of md mz tendsto_const_nhds hu).const_mul _).add
    ((mom_tendsto_of md mz tendsto_const_nhds hv).const_mul _)

/-- **Ours** [`IsCompleteCAT0.distBound_37` at `L2Filtration.instIsCompleteCAT0`]: the CN inequality at every `t`, for
the explicit point `(1 − t) x ⊞ t y`; no completeness, no dyadic construction. -/
theorem cn13_of (md : MomDist L) (mz : MomZero L) (mdil : MomDil L) (mc : MomConv13 L) (sq : MomConvSq13 L)
    (cc : ConvComm13 L) (sf : SuperFin13 L) (dn : DenseFin L) : CNt (L2Filtration L) := fun x y t ht =>
  ⟨tPoint13 x y t, fun w => by
    have h := tPoint13_super_of md mz mdil mc sq cc sf dn w x y ht
    rw [md w (tPoint13 x y t), tPoint13_sq_of md mdil sq x y ht, md w x, md w y, md x y]
    nlinarith [h]⟩

/-- **Ours** [`L2Filtration.measureIntegrableBound` = `IsUpperSetMeasurableSndTheory.prodIdentityBound`]. -/
theorem superFin13_of (df : DegForm L) (sf : StepForm L) (db : DegBound13 L) : SuperFin13 L := fun z x y hx hy => by
  rw [df z x, df z y, df z (conv13 x y)]
  exact db _ (degBot_of sf z) (degSuper_of sf z) hx hy
end Conv13A

section Conv13Grid
variable {L : Type*} [CompleteRankLattice L] [ConvWD L]
variable {x y : L2Filtration L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}
open L2Filtration


/-- **Ours** [`IsUpperSetMeasurableSndTheory.stepIdentity_44` + `CoeffCondition.stepEqUniv`]: at finite range the
`⨅_{c' < c}` regularisation in `⊞` can be dropped, `(x ⊞ y)_c = ⨆ᵢ x_{βᵢ} ⊓ y_{c − βᵢ}`. -/
theorem conv13_step_fin (sid : SupInfDir L) (hx : Chain x β) (y : L2Filtration L) (c : ℝ) :
    (conv13 x y).step c = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  have fin : ∀ c', ⨆ a, x.step a ⊓ y.step (c' - a) = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c' - β i) :=
    fun c' => by
    refine le_antisymm (iSup_le fun a => ?_) (Finset.sup_le fun i _ => le_iSup_of_le (β i) le_rfl)
    rcases hx.next a with e | ⟨i, hi, e⟩
    · simp [e]
    · rw [e]
      exact (inf_le_inf_left _ (y.anti (sub_le_sub_left hi c'))).trans
        (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c' - β i)) (Finset.mem_univ i))
  change ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) = _
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => (Finset.sup_le fun i _ => le_iSup_of_le (β i)
    (inf_le_inf_left _ (y.anti (sub_le_sub_right (le_of_lt hc') _)))))
  simp only [fin]
  rw [iInf_subtype']
  have : Nonempty (Set.Iio c) := Set.nonempty_Iio.to_subtype
  refine (iInf_finsetSup_le sid (u := fun i (c' : Set.Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i c₁ c₂ l => inf_le_inf_left _ (y.anti (sub_le_sub_right (Subtype.coe_le_coe.2 l) _))) _).trans
    (Finset.sup_mono_fun fun i _ => ?_)
  rw [← inf_iInf]
  refine inf_le_inf_left _ ?_
  rw [y.left (c - β i)]
  exact le_iInf₂ fun b hb => iInf_le_of_le ⟨b + β i, Set.mem_Iio.2 (lt_sub_iff_add_lt.1 (Set.mem_Iio.1 hb))⟩ (by simp)

/-- **Ours** [`stepEqFramePre_3`]: the steps of `x ⊞ y` are `grid` of the level sets of `β ∘ π₁ + γ ∘ π₂`. -/
theorem step_conv13 (sid : SupInfDir L) (hx : Chain x β) (hy : Chain y γ) (c : ℝ) :
    (conv13 x y).step c = grid x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [conv13_step_fin sid hx]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ grid_le (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ p.1))

/-- **Ours** [`L2Filtration.degBoundInProof_2`]: Choquet superadditivity of integrated supermodular degrees at finite
range, from the continuity of the rank along chains (`SupInfDir`) alone. -/
theorem degBound13_of (sid : SupInfDir L) : DegBound13 L := fun deg h0 sup x y hx hy => by
  obtain ⟨n, β, hβ⟩ := chain_of_fin hx
  obtain ⟨m, γ, hγ⟩ := chain_of_fin hy
  have bot : deg (grid x y β γ ∅) = 0 := h0
  rw [intDeg_choq bot (grid_top hβ hγ) (step_x hβ hγ), intDeg_choq bot (grid_top hβ hγ) (step_y hβ hγ),
    intDeg_choq bot (grid_top hβ hγ) (step_conv13 sid hβ hγ)]
  refine choquet_super bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [grid_union, grid_inter hβ hγ hD hE]
    exact sup _ _
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)

end Conv13Grid

section Conv13Apt
variable {L : Type*} [CompleteRankLattice L] [ConvWD L]
open Filter Topology L2Filtration


/-- **Ours** [`IntegralMapAemeasurableTheory.addIdentity_498`]: `⟨x, x ⊞ y⟩ = |x|² + ⟨x, y⟩` (the apartment). -/
theorem momConv13_of (jc : JointConv13 L) (mf : MomFst L) (ms : MomSnd L) (jl : JointL2 L) :
    ∀ x y : L2Filtration L, mixedMoment x (conv13 x y) = mixedMoment x x + mixedMoment x y := fun x y => by
  calc mixedMoment x (conv13 x y)
      = ∫ p, (1 * p.1 ^ 2 + 0 * p.2 ^ 2 + 1 * (p.1 * p.2)) ∂jointRankMeasure x y := by
        show ∫ p, p.1 * p.2 ∂jointRankMeasure x (conv13 x y) = _
        rw [jc, integral_map (by fun_prop) (by fun_prop)]
        congr 1; ext p; ring
    _ = mixedMoment x x + mixedMoment x y := by rw [momQuad_of mf ms jl]; ring

/-- **Ours** [`IntegralMapAemeasurableTheory.addIdentity_579`]: `|x ⊞ y|² = |x|² + |y|² + 2⟨x, y⟩`. -/
theorem momConvSq13_of (jc : JointConv13 L) (mf : MomFst L) (ms : MomSnd L) (jl : JointL2 L) :
    ∀ x y : L2Filtration L, mixedMoment (conv13 x y) (conv13 x y) =
      mixedMoment x x + mixedMoment y y + 2 * mixedMoment x y := fun x y => by
  calc mixedMoment (conv13 x y) (conv13 x y)
      = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + 2 * (p.1 * p.2)) ∂jointRankMeasure x y := by
        rw [ms x (conv13 x y), jc, integral_map (by fun_prop) (by fun_prop)]
        congr 1; ext p; ring
    _ = mixedMoment x x + mixedMoment y y + 2 * mixedMoment x y := by rw [momQuad_of mf ms jl]; ring


/-- **Ours** [`IsUpperSetMeasurableSndTheory.stepEqIio_4`]: `(x ⊞ y)_c = ⨅_{c' < c} (half-plane above c')`. -/
theorem conv13_step_diag (x y : L2Filtration L) (c : ℝ) :
    (conv13 x y).step c = ⨅ c' : Set.Iio c, diagSup x y c' := by
  change ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) = _
  rw [iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (Set.mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => le_diagSup (by linarith))
  · exact le_iSup_of_le (q.1.1 : ℝ) (inf_le_inf_left _ (y.anti (by linarith [q.2])))


/-- **Ours** [`L2Filtration.convolution_comm`] (definitional): `x ⊞ y = y ⊞ x`, reindexing `a ↦ c − a`. -/
theorem convComm13_of : ConvComm13 L := fun x y => by
  have h : ∀ (x y : L2Filtration L) (c : ℝ), ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
    fun x y c => iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])
  refine step_inj (funext fun c => ?_)
  change ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) = ⨅ c' ∈ Set.Iio c, ⨆ a, y.step a ⊓ x.step (c' - a)
  simp only [(h x y _).antisymm (h y x _)]

/-- **Ours** [`IsUpperSetMeasurableSndTheory.evalIffEqMeasure`]: the joint measure of `(x, x ⊞ y)` is the image of
`J(x, y)` under `(p₁, p₂) ↦ (p₁, p₁ + p₂)` — checked on quadrants, by monotone limits. -/
theorem jointConv13_of (jf : JointFinite L) (qu : QuadUnique L) (ra : RankAnti L)
    (qd : ∀ (x y : L2Filtration L) (a c : ℝ),
      (jointRankMeasure x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ diagSup x y c)) :
    JointConv13 L := fun x y => by
  have := jf x y
  refine qu x (conv13 x y) _ fun a c => ?_
  have : Nonempty (Set.Iio c) := Set.nonempty_Iio.to_subtype
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), conv13_step_diag, inf_iInf]
  have hset : (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) ⁻¹' (Ici a ×ˢ Ici c) =
      ⋂ c' : Set.Iio c, ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | (c' : ℝ) < p.1 + p.2}) := by
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_iInter, mem_inter_iff, mem_ofPred_eq, Subtype.forall, mem_Iio]
    exact ⟨fun h b hb => ⟨h.1, hb.trans_le h.2⟩, fun h => ⟨(h (c - 1) (by linarith)).1,
      le_of_forall_lt fun b hb => (h b hb).2⟩⟩
  rw [hset]
  have lim := (ENNReal.tendsto_toReal (measure_ne_top (jointRankMeasure x y) _)).comp
    (tendsto_measure_iInter_atTop (μ := jointRankMeasure x y)
      (s := fun c' : Set.Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p | (c' : ℝ) < p.1 + p.2})
      (fun _ => by measurability)
      (fun _ _ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
      ⟨Classical.arbitrary _, measure_ne_top _ _⟩)
  refine tendsto_nhds_unique (lim.congr fun c' => ?_)
    (ra _ fun c₁ c₂ l => inf_le_inf_left _ (diagSup_anti x y (Subtype.coe_le_coe.2 l)))
  exact qd x y a c'
end Conv13Apt

/-! ## Round 13 (b): our truncation and discretisation (reparametrisations), density, and the jet-limit layer -/
section Func13
variable {L : Type*} [CompleteRankLattice L]
open Filter Topology L2Filtration

/-- **Ours**: truncation at `±A` as the reparametrisation by the clamp (well-definedness = `comp`'s, in the
vocabulary, plus our `clampData`). -/
noncomputable def trunc13 (A : ℝ≥0) (x : L2Filtration L) : L2Filtration L := comp _ (clampData A) x

/-- **Ours**: discretisation to the grid `θ + δℤ` as the reparametrisation by rounding down. -/
noncomputable def disc13 (δ θ : ℝ) (hδ : 0 < δ) (x : L2Filtration L) : L2Filtration L := comp _ (floorData hδ θ) x

/-- Agreement with the release truncation (round 11's `trunc_comp`; this cites the release definition and is not
used by the chain). -/
theorem trunc13_eq (A : ℝ≥0) (x : L2Filtration L) : trunc13 A x = x.truncate A := (trunc_comp A x).symm

/-- Agreement with the release discretisation (round 11's `disc_comp`; not used by the chain). -/
theorem disc13_eq {δ θ : ℝ} (hδ : 0 < δ) (x : L2Filtration L) : disc13 δ θ hδ x = x.discretize δ θ hδ :=
  (disc_comp hδ x).symm

variable (L) in
/-- `DistMaxL` for our truncation. -/
def DistMaxL13 : Prop := ∀ (A : ℝ≥0) (x : L2Filtration L),
  dist x (trunc13 A x) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.rankMeasure
variable (L) in
/-- `DiscDist` for our discretisation. -/
def DiscDist13 : Prop := ∀ (δ θ : ℝ) (hδ : 0 < δ) (x : L2Filtration L),
  dist x (disc13 δ θ hδ x) ≤ δ * √(totalRank L)

/-- **Ours** [`L2Filtration.distEqMax`]. -/
theorem distMaxL13_of (dc : DistComp L) : DistMaxL13 L := fun A x => by
  rw [trunc13, dc]
  simp only [clamp_sq]

/-- **Ours** [`L2Filtration.distLeMul`]. -/
theorem discDist13_of (dc : DistComp L) (ru : RankUniv L) (rf : RankFinite L) : DiscDist13 L := fun δ θ hδ x => by
  have := rf x
  rw [disc13, ← ru x]
  refine le_of_sq_integral hδ.le (dc _ _ x) (.of_forall fun a => ?_)
  obtain ⟨h₁, h₂⟩ := floor_gap hδ θ a
  rwa [abs_of_nonneg h₁]

/-- **Ours** (structure fields only): reparametrisations compose. -/
theorem comp_comp_step {φ ψ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ)
    (x : L2Filtration L) (a : ℝ) : (comp φ hφ (comp ψ hψ x)).step a = ⨆ c ∈ {c | a ≤ φ (ψ c)}, x.step c := by
  change ⨆ b ∈ {b | a ≤ φ b}, ⨆ c ∈ {c | b ≤ ψ c}, x.step c = _
  refine le_antisymm (iSup₂_le fun b hb => iSup₂_le fun c hc => le_iSup₂_of_le c ?_ le_rfl)
    (iSup₂_le fun c hc => le_iSup₂_of_le (ψ c) hc (le_iSup₂_of_le c (show ψ c ≤ ψ c from le_rfl) le_rfl))
  exact (show a ≤ φ b from hb).trans (hφ.mono hc)

/-- **Ours** (Mathlib only): a reparametrisation by a function with finite range has finitely many steps. -/
theorem finRange_of {χ : ℝ → ℝ} (hχ : (range χ).Finite) (x : L2Filtration L) :
    (range fun a => ⨆ c ∈ {c | a ≤ χ c}, x.step c).Finite := by
  refine (hχ.finite_subsets.image fun T => ⨆ c ∈ χ ⁻¹' T, x.step c).subset ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨{t | t ∈ range χ ∧ a ≤ t}, fun t ht => ht.1, ?_⟩
  have e : χ ⁻¹' {t | t ∈ range χ ∧ a ≤ t} = {c | a ≤ χ c} := by
    ext c
    simp only [mem_preimage, mem_ofPred_eq, mem_range_self, true_and]
  simp only [e]

/-- **Ours** [`IntegrableSqMeasureTheory.rangeInlBound_3`]: a discretised truncation has finite range (its steps
are the reparametrisation by `floor ∘ clamp`, whose values lie on finitely many grid points of `[−A, A]`). -/
theorem discTrunc_fin_of (x : L2Filtration L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (range (disc13 δ 0 hδ (trunc13 A x)).step).Finite := by
  have e : (disc13 δ 0 hδ (trunc13 A x)).step =
      fun a => ⨆ c ∈ {c | a ≤ (fun b => 0 + δ * ⌊(b - 0) / δ⌋) ((fun b => max (-(A : ℝ)) (min (A : ℝ) b)) c)},
        x.step c := funext fun a => comp_comp_step _ _ x a
  rw [e]
  refine finRange_of (((finite_Icc ⌊(-(A : ℝ) - 0) / δ⌋ ⌊((A : ℝ) - 0) / δ⌋).image
    fun k : ℤ => 0 + δ * k).subset ?_) x
  rintro _ ⟨c, rfl⟩
  have hA : (0 : ℝ) ≤ A := A.2
  have l : -(A : ℝ) ≤ max (-(A : ℝ)) (min (A : ℝ) c) := le_max_left _ _
  have u : max (-(A : ℝ)) (min (A : ℝ) c) ≤ A := max_le (by linarith) (min_le_left _ _)
  refine ⟨⌊(max (-(A : ℝ)) (min (A : ℝ) c) - 0) / δ⌋, ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩, rfl⟩ <;> gcongr

/-- **Ours** (round 9's `tendstoTrunc_of`, for `trunc13`): dominated convergence. -/
theorem truncTendsto13_of (dm : DistMaxL13 L) (sm : SqIntL L) (x : L2Filtration L) :
    Tendsto (fun n : ℕ => dist x (trunc13 n x)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => ∫ a, (max (|a| - n) 0) ^ 2 ∂x.rankMeasure) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂x.rankMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (sm x).integrable_sq (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [max_eq_right (sub_nonpos.2 hn), sq, mul_zero]
  rw [integral_zero] at lim
  have := lim.sqrt
  rw [Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  rw [← NNReal.coe_natCast n, ← dm, Real.sqrt_sq dist_nonneg]

/-- **Ours** [`L2Filtration.dense_finiteRange`]: finite-range filtrations are dense — truncate far out
(`truncTendsto13_of`), then discretise at a fine mesh (`DiscDist13`). -/
theorem denseFin13_of (dm : DistMaxL13 L) (sm : SqIntL L) (dd : DiscDist13 L) : DenseFin L := fun x =>
  Metric.mem_closure_iff.2 fun ε hε => by
    set δ := ε / (2 * (√(totalRank L) + 1)) with hδdef
    have hR := Real.sqrt_nonneg (totalRank L)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have h₁ : δ * √(totalRank L) < ε / 2 := by
      rw [hδdef, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    obtain ⟨n, hn⟩ := ((truncTendsto13_of dm sm x).eventually (gt_mem_nhds (half_pos hε))).exists
    refine ⟨_, discTrunc_fin_of x hδ n, ?_⟩
    calc dist x (disc13 δ 0 hδ (trunc13 n x))
        ≤ dist x (trunc13 n x) + dist (trunc13 n x) (disc13 δ 0 hδ (trunc13 n x)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hn ((dd δ 0 hδ _).trans h₁.le)
      _ = ε := add_halves ε

/-- **Ours** [`L2Filtration.lowIteEqLeft`] (structure fields only): `trunc13 R x` has its steps in `[−R, R]`. -/
theorem truncLow13_of (x : L2Filtration L) (R : ℝ≥0) : (trunc13 R x).LowStepFtopData R where
  low a ha := top_le_iff.1 (x.top ▸ iSup_le fun b =>
    le_iSup₂_of_le (f := fun b (_ : b ∈ {b | a ≤ max (-(R : ℝ)) (min (R : ℝ) b)}) => x.step b) b
      (show a ≤ max (-(R : ℝ)) (min (R : ℝ) b) from ha.trans (le_max_left _ _)) le_rfl)
  high a ha := le_bot_iff.1 (iSup₂_le fun b hb =>
    absurd ((show a ≤ max (-(R : ℝ)) (min (R : ℝ) b) from hb).trans
      (max_le (by linarith [R.2]) (min_le_left _ _))) (not_le.2 ha))

end Func13

section Jet13
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
open Filter Topology

/-- Data are limits of data with bounded steps (round 8's `TruncData`, without naming a truncation operator). -/
def TruncSeq (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ z : M.F, ∃ u : ℕ → M.F, (∀ n : ℕ, (u n).LowStepFtopData (n : ℝ)) ∧ Tendsto (fun n => dist z (u n)) atTop (𝓝 0)

/-- **Ours** [`L2Filtration.lowIteEqLeft`, `L2Filtration.tendstoGtDist_2`]: `TruncSeq` from our truncation. -/
theorem truncSeq_of (dm : DistMaxL13 (M.Sub Unit)) (sm : SqIntL (M.Sub Unit)) : TruncSeq M := fun z =>
  ⟨fun n => trunc13 (n : ℝ≥0) z, fun n => by simpa using truncLow13_of z (n : ℝ≥0), truncTendsto13_of dm sm z⟩

/-- **Ours** [`SaturatedFamily.tendstoGtMatrix_3`] (round 8's `famQLim_of` with `TruncSeq`). -/
theorem famQLim13_of (arith : JetArith M) (ts : TruncSeq M) (quad : Quad M) (scale : Scale M) (pair : OneStepPair M)
    (jet : JetRank M) : FamQLim M := by
  intro 𝔟 g hg z
  refine tendsto_nhds_limUnder (approx_lim_of fun ε hε => ?_)
  obtain ⟨u, low, tl⟩ := ts z
  have lim := tl.const_mul √𝔟.rank
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  obtain ⟨C, hC⟩ := arith 𝔟 hg (low n)
  exact ⟨_, _, arith_lim_of hC, fun q => (jetLip_of quad scale pair jet hg 𝔟 _ _ q).trans hn.le⟩

/-- **Ours** (round 8's `subLeGen_deep_of` with `TruncSeq`). -/
theorem subLeGen_deep13_of (fin : PullFin Λ M) (fib : PullFib Λ M) (pj : PullJet Λ M) (arith : JetArith M)
    (ts : TruncSeq M) (quad : Quad M) (scale : Scale M) (pair : OneStepPair M) (jet : JetRank M) (meet : MeetLe M)
    (det : ToZeroDet K) (lat : GenLattice Λ M) (s : OnePoint K) (z : M.F) : GenCompat Λ M s z :=
  have lim := famQLim13_of arith ts quad scale pair jet
  subLeGen_of fin fib (pullWeight_of_jets lim pj det) lim quad scale pair jet meet det lat s z

/-- **Ours** (round 9's `subLeGen_r9_of` with `TruncSeq` in place of `DistMax`, `SqInt`). -/
theorem subLeGen_core13_of (fin : PullFin Λ M) (fib : PullFib Λ M) (pjle : PullJetLe Λ M) (len : PullLen M)
    (ls : LenSum) (prk : PullRank Λ M) (split : PullSplit Λ M) (ps : PairStep M) (si : JetStepInt M) (csat : ChartSat M)
    (crk : ChartRkPieces M) (strunc : StdTrunc M) (smono : StdMono M) (sup : SupVal M) (ks : KerSplit M) (sd : SatDiv M)
    (hs : HilbSlope M) (into : StdMulInto M) (mle : MapLeIff M) (eq : EqOfLeRank M) (nul : TruncNullity M)
    (proj : ProjFormula M) (cm : ComapMono M) (tpi : TruncPi M) (spi : ShiftPi M) (mr : MulRank M) (rz : RankZero M)
    (ts : TruncSeq M) (cn : JetCN M) (scale : Scale M) (pair : OneStepPair M) (jmono : JetMono M)
    (meet : MeetLe M) (det : ToZeroDet K) (lat : GenLattice Λ M) (s : OnePoint K) (z : M.F) : GenCompat Λ M s z :=
  have ch := chartFam_of csat crk
  have srk := stdRk_of smono sup ks sd hs
  have rk := jetRk_of ch srk
  have sh := jetShift_of ch (stdShift_of srk strunc into mle ks eq)
  have tr := jetTrunc_of ch strunc
  have intF := jetIntForm_of ps si
  have integ := jetIntegrable_of si
  subLeGen_deep13_of fin fib (pullJet_of (pullSum_of (pullFam_of pjle rk len ls prk eq det) split) intF integ)
    (jetArith_of (truncTop_of rk tr nul proj cm tpi) (truncShift_of sh proj mr spi) (truncZero_of rz) intF integ)
    ts (quad_of cn) scale pair (jetRank_of rk jmono) meet det lat s z

/-- **Ours** [`BiSupAddNonemptyIoiTheory.subLeGen`]: round 12's `subLeGen_r12_of` with our `⊞`, truncation and
discretisation (`conv13`, `trunc13`, `disc13`), `JointComp` from `jointComp_of`, `SupInfDir` from `supInfDir_of`,
`DistMaxL`/`DiscDist` from `DistComp` (`JointDiag`, `RankUniv`, `RankFinite`). No hypothesis mentions a release
`⊞`, `truncate` or `discretize`. -/
theorem subLeGen_r13_of (fin : PullFin Λ M) (fib : PullFib Λ M) (pb : PullBnd M) (len : PullLen M) (ls : LenSum)
    (prk : PullRank Λ M) (split : PullSplit Λ M) (jfl : JetFilt M) (cmc : ComapComp M) (sint : SymInter K)
    (rml : RankMapLe M) (strunc : StdTrunc M) (smono : StdMono M) (sup : SupVal M) (ks : KerSplit M) (sd : SatDiv M)
    (hs : HilbSlope M) (into : StdMulInto M) (mle : MapLeIff M) (eq : EqOfLeRank M) (nul : TruncNullity M)
    (proj : ProjFormula M) (cm : ComapMono M) (tpi : TruncPi M) (spi : ShiftPi M) (mr : MulRank M) (rz : RankZero M)
    (sm : ∀ (ι : Type) [Fintype ι], SqIntL (M.Sub ι))
    (md : ∀ q, MomDist (M.Sub (Fin q))) (mz : ∀ q, MomZero (M.Sub (Fin q))) (mdil : ∀ q, MomDil (M.Sub (Fin q)))
    (isd : ∀ (ι : Type) [Fintype ι], InfSupDir (M.Sub ι)) (rm : ∀ (ι : Type) [Fintype ι], RankMono (M.Sub ι))
    (ra : ∀ q, RankAnti (M.Sub (Fin q))) (jfin : ∀ (ι : Type) [Fintype ι], JointFinite (M.Sub ι))
    (jq : ∀ (ι : Type) [Fintype ι], JointQuad (M.Sub ι)) (qu : ∀ (ι : Type) [Fintype ι], QuadUnique (M.Sub ι))
    (mf : ∀ q, MomFst (M.Sub (Fin q))) (ms : ∀ q, MomSnd (M.Sub (Fin q)))
    (jl : ∀ (ι : Type) [Fintype ι], JointL2 (M.Sub ι)) (dj : ∀ (ι : Type) [Fintype ι], DistJoint (M.Sub ι))
    (jd : ∀ (ι : Type) [Fintype ι], JointDiag (M.Sub ι)) (ru : ∀ (ι : Type) [Fintype ι], RankUniv (M.Sub ι))
    (rf : ∀ (ι : Type) [Fintype ι], RankFinite (M.Sub ι)) (pr : PiRank M) (jmono : JetMono M)
    (meet : MeetLe M) (lat : GenLattice Λ M) (s : OnePoint K) (z : M.F) : GenCompat Λ M s z :=
  have jc : ∀ (ι : Type) [Fintype ι], JointComp (M.Sub ι) := fun ι _ =>
    jointComp_of (jfin ι) (qu ι) (jq ι) (rm ι) (isd ι)
  have dc : ∀ (ι : Type) [Fintype ι], DistComp (M.Sub ι) := fun ι _ => distComp_of (dj ι) (jc ι) (jd ι)
  have sf : ∀ q, StepForm (M.Sub (Fin q)) := fun q => stepForm_of (jc _) (jfin _) (jl _) (jq _) (rm _) (isd _)
  have cn : JetCN M := fun q =>
    have : ConvWD (M.Sub (Fin q)) := convWD_of (isd _) (supInfDir_of (ra q))
    have jcv := jointConv13_of (jfin _) (qu _) (ra q) (quadDiag_of (jfin _) (jq _) (rm _) (isd _))
    cn13_of (md q) (mz q) (mdil q) (momConv13_of jcv (mf q) (ms q) (jl _)) (momConvSq13_of jcv (mf q) (ms q) (jl _))
      convComm13_of (superFin13_of (degForm_of (jc _) (jfin _) (jl _)) (sf q) (degBound13_of (supInfDir_of (ra q))))
      (denseFin13_of (distMaxL13_of (dc _)) (sm _) (discDist13_of (dc _) (ru _) (rf _)))
  subLeGen_core13_of fin fib (pullJetLe_of (chartSat_of cmc sint) smono symMul_of pb truncCoeff_of) len ls prk split
    (pairStep_of md mz sf) (jetStepInt_of sf jfl) (chartSat_of cmc sint) (chartRkPieces_of symMul_of rml) strunc smono
    sup ks sd hs into mle eq nul proj cm tpi spi mr rz (truncSeq_of (distMaxL13_of (dc Unit)) (sm Unit)) cn
    (scale_of dj (jc Unit) qu (jq Unit) (jfin Unit) (jl Unit) pr) (oneStepPair_of md mz sf) jmono meet toZeroDet_of
    lat s z

end Jet13

/-! ## Round 13 (c): the round-12 tail replacements as hypothesis-only layers -/
section TailAPI13
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **Ours** [`SubmoduleSystem.Sub.aEqB`] (definitions + Mathlib). -/
theorem sub_ext_of {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
/-- **Ours** [`Sub.submoduleSystemIffArithmeticAction`] (definitional). -/
theorem mem_comap_of {t : Matrix κ ι K} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.comap t).1 ↔ arithmeticAction M.W t x ∈ B.1 := Iff.rfl
/-- **Ours** [`Sub.specIffTop`] (definitional). -/
theorem mem_map_of {t : Matrix κ ι K} {A : M.Sub ι} {y : κ → M.W} :
    y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, arithmeticAction M.W t x = y := Iff.rfl
/-- **Ours** [`Sub.subIff_3`] (Mathlib). -/
theorem mem_bot_of {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot K
/-- **Ours** [`Sub.iffIff`] (definitional). -/
theorem mem_inf_of {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := Iff.rfl
/-- **Ours** [`Sub.galoisConnectionSub_2`] (Mathlib). -/
theorem gc_of (t : Matrix κ ι K) : GaloisConnection (Sub.map (M := M.toSubmoduleSystem) t) (Sub.comap t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
/-- **Ours** [`FiniteMassSubmoduleSystem.rank_bot`]: the class field `val_bot`. -/
theorem rank_bot_of : FiniteMassSubmoduleSystem.rank (⊥ : M.Sub ι) = 0 := by
  show val (⊥ : M.Sub ι) = 0
  exact CompleteRankLattice.val_bot
/-- **Ours** [`FiniteMassSubmoduleSystem.iffIInfLeOfFinite`] (lattice + Mathlib). -/
theorem mem_iInf_of {J : Type} [Finite J] {S : J → M.Sub ι} {y : ι → M.W} :
    y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j
/-- **Ours** [`Sub.submoduleSystemIff`] (Mathlib). -/
theorem mem_pi_of {J : Type} [Fintype J] {A : J → M.Sub ι} {x : ι × J → M.W} :
    x ∈ (Sub.pi A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 := Submodule.mem_iInf _
/-- **Ours** [`Sub.comapSubmoduleIff_2`] (via `selAct_of`). -/
theorem mem_comap_sel_of {f : κ → ι} {B : M.Sub κ} {x : ι → M.W} : x ∈ (B.comap (selImpl K f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [mem_comap_of, selAct_of f _ (fun k => by simp [selImpl]) (fun k i hi => by simp [selImpl, hi])]
  rfl
open Classical in
/-- **Ours** [`BinaryForms.iffEquivIdentity`]. -/
theorem mem_piSub_of {J : Type} [Fintype J] (A : J → M.Sub Unit) (x : J → M.W) :
    x ∈ (piSubspace A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 := by
  refine (mem_iInf_of (S := fun j => SubmoduleSystem.Sub.comap (fun (_ : Unit) i => if i = j then (1 : K) else 0) (A j))).trans
    (forall_congr' fun j => ?_)
  have := selAct_of (M := M) (fun _ : Unit => j) (fun (_ : Unit) i => if i = j then (1 : K) else 0) (by simp)
    (fun k i hi => by simp [hi]) x
  exact iff_of_eq (congrArg (· ∈ (A j).1) this)
end TailAPI13

section TailHyp13
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
open Polynomial

/-- Rank–nullity [`FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker`]. -/
def RankNull (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), FiniteMassSubmoduleSystem.rank A =
    FiniteMassSubmoduleSystem.rank (A.map t) + FiniteMassSubmoduleSystem.rank (A ⊓ SubmoduleSystem.Sub.comap t ⊥)
/-- Multiplication matrices compose [`ComapEqTruncTheory.eIdentity_2`]. -/
def PolyMulComp (K : Type) [Field K] : Prop :=
  ∀ (p' p : K[X]) {e e' : ℕ}, p.natDegree + e ≤ e' → ∀ e'' : ℕ,
    polyMulMatrix p' e' e'' * polyMulMatrix p e e' = polyMulMatrix (p' * p) e e''
/-- Saturated families are multiplicatively closed [`eqZeroOrPosSubsingletonLe` ∘ `GradedFamily.IsSaturated.mul`]. -/
def SatMulLe (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) {p : K[X]} {e e' : ℕ}, (∀ j < e, p.natDegree + j < e') →
    (𝔟.b e).map (polyMulMatrix p e e') ≤ 𝔟.b e'
/-- Rank is invariant under reindexing [`FiniteMassSubmoduleSystem.comapSubmoduleSel`]. -/
def SelRank (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (X : M.Sub κ),
    FiniteMassSubmoduleSystem.rank (X.comap (selImpl K e)) = FiniteMassSubmoduleSystem.rank X
/-- Rank is additive on products [`FiniteMassSubmoduleSystem.submoduleSystemEqSum`]. -/
def PiSum (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι),
    FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.pi A : M.Sub (ι × J)) = ∑ j, FiniteMassSubmoduleSystem.rank (A j)
end TailHyp13

section TailF13
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open Polynomial

/-- **Ours**, hypothesis-free (round 12's `truncPi_of` on our API lemmas). -/
theorem truncPi13_of : TruncPi M := fun q X h => by
  refine sub_ext_of fun x => ?_
  simp only [mem_comap_of, mem_piSub_of, truncAct_of, Fin.forall_fin_succ', Fin.val_last, h]
  refine (and_iff_left (Submodule.mem_top : _ ∈ (⊤ : Submodule K (Unit → M.W)))).trans (forall_congr' fun i => ?_)
  rw [dite_eq_left (i.2.trans q.lt_succ_self)]
  rfl

/-- **Ours**, hypothesis-free (round 12's `shiftPi_of`). -/
theorem shiftPi13_of : ShiftPi M := fun q X h => by
  refine sub_ext_of fun x => ?_
  simp only [mem_map_of, mem_piSub_of, shiftAct_of, Fin.forall_fin_succ, Fin.val_zero, h, mem_bot_of, Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

/-- **Ours** from rank–nullity (round 12's `mulRank_of`). -/
theorem mulRank13_of (rn : RankNull M) : MulRank M := fun q A => by
  have hker : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem)
      (polyMulMatrix (X ^ 1 : K[X]) q (q + 1)) ⊥ = ⊥ := by
    refine sub_ext_of fun x => ?_
    rw [mem_comap_of, mem_bot_of, mem_bot_of, shiftAct_of]
    constructor
    · intro hx; funext i; simpa using congrFun hx i.succ
    · rintro rfl; funext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [rn (polyMulMatrix (X ^ 1 : K[X]) q (q + 1)) A, hker, inf_bot_eq, rank_bot_of, add_zero]

/-- **Ours**, hypothesis-free (round 12's `jetMono_of`). -/
theorem jetMono13_of : JetMono M := fun _ _ _ _ h =>
  iSup_mono fun _ => (gc_of _).monotone_l ((gc_of _).monotone_u (h _))
end TailF13

section TruncCluster13
open SubmoduleSystem SubmoduleSystem.Sub ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open Polynomial

theorem truncMulPoly13_of (pmc : PolyMulComp K) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * polyMulMatrix p e e' = polyMulMatrix p e q := by
  rw [truncPoly_of, pmc 1 p hp, one_mul]

theorem mapISup13_of {ι κ : Type} [Fintype ι] [Fintype κ] {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).map t = ⨆ j, ((A j).map t : M.Sub κ) :=
  (gc_of t).l_iSup

theorem stdMono13_of (pmc : PolyMulComp K) (sml : SatMulLe M) : StdMono M := fun 𝔟 q => monotone_nat_of_le_succ fun e => by
  rw [truncPoly_of q e, ← truncMulPoly13_of pmc (e' := e + 1) (by simp), ← map_map_of]
  exact (gc_of _).monotone_l (sml 𝔟 fun j hj => by simp; omega)

theorem leStd13_of (pmc : PolyMulComp K) (sml : SatMulLe M) (𝔟 : SaturatedFamily M) (p : K[X]) (e q : ℕ) :
    (𝔟.b e).map (polyMulMatrix p e q) ≤ evalEqZero_34 𝔟 q := by
  refine le_iSup_of_le (p.natDegree + e) ?_
  rw [← truncMulPoly13_of pmc le_rfl q, ← map_map_of]
  exact (gc_of _).monotone_l (sml 𝔟 fun j hj => by omega)

theorem stdTrunc13_of : StdTrunc M := fun 𝔟 q q' h => by
  change (⨆ e, (𝔟.b e).map (trunc K q' e)).map (trunc K q q') = ⨆ e, (𝔟.b e).map (trunc K q e)
  simp only [mapISup13_of, map_map_of, truncTrunc_of h]

theorem stdMulInto13_of (pmc : PolyMulComp K) (sml : SatMulLe M) : StdMulInto M := fun 𝔟 q i => by
  have := polyTrunc_of (K := K) 1 (le_refl (q + i))
  simp only [one_mul] at this
  change (⨆ e, (𝔟.b e).map (trunc K q e)).map _ ≤ _
  simp only [mapISup13_of, map_map_of, this]
  exact iSup_le fun e => leStd13_of pmc sml 𝔟 _ e (q + i)

theorem shiftKer13_of (i q : ℕ) :
    comap (polyMulMatrix (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub (Fin (q + i))) = ⊥ := by
  refine sub_ext_of fun x => ?_
  rw [mem_comap_of, mem_bot_of, mem_bot_of]
  constructor
  · intro hx; funext k
    have := congrFun hx ⟨k + i, by omega⟩
    rw [shiftPowAct_of, dite_eq_left_of_eq_true (eq_true (by simp))] at this
    simpa using this
  · rintro rfl; funext r; rw [shiftPowAct_of]; split_ifs <;> rfl

theorem truncKer13_of (i q : ℕ) :
    comap (trunc K i (q + i)) (⊥ : M.Sub (Fin i)) = (⊤ : M.Sub (Fin q)).map (polyMulMatrix (X ^ i) q (q + i)) := by
  refine sub_ext_of fun x => ?_
  rw [mem_comap_of, mem_bot_of, mem_map_of]
  constructor
  · intro hx
    refine ⟨fun k => x ⟨k + i, by omega⟩, Submodule.mem_top, funext fun r => ?_⟩
    rw [shiftPowAct_of]
    split_ifs with hr
    · congr 1; exact Fin.ext (by simp; omega)
    · have := congrFun hx ⟨r, by omega⟩
      rw [truncAct_of, dite_eq_left_of_eq_true (eq_true (by simp))] at this
      exact this.symm
  · rintro ⟨y, -, rfl⟩
    funext r
    rw [truncAct_of, dite_eq_left_of_eq_true (eq_true (by omega)), shiftPowAct_of,
      dite_eq_right_of_eq_false (eq_false (by simp))]
    rfl

/-- **Ours** from rank–nullity and the projection formula (round 12's `kerSplit_of`). -/
theorem kerSplit13_of (rn : RankNull M) (pf : ProjFormula M) : KerSplit M := fun e q B => by
  have proj : (B.comap (polyMulMatrix (X ^ q : K[X]) e (e + q))).map (polyMulMatrix (X ^ q : K[X]) e (e + q)) =
      (⊤ : M.Sub (Fin e)).map (polyMulMatrix (X ^ q : K[X]) e (e + q)) ⊓ B := by
    rw [← pf _ _ _ ⊤ B, top_inf_eq]
  rw [rn (trunc K q (e + q)) B, truncKer13_of q e, inf_comm, ← proj,
    rn (polyMulMatrix (X ^ q : K[X]) e (e + q)) (B.comap _), shiftKer13_of, inf_bot_eq, rank_bot_of, add_zero]
end TruncCluster13

section GenLattice13
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
open Filter Topology RealValuedLattice

/-- The family weights have the family rank [`CofiniteLatticeTheory.cofiniteEq`]. -/
def CofVal (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K), val (𝔟.at Λ f s) = 𝔟.rank
/-- A cofinite limit of meets is the lattice meet [`CofiniteLatticeTheory.isGLBInProof`]. -/
def GLBLim (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ {x y m : submonoidEnd_2 Λ M}, Tendsto (fun s => rankDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) →
    IsGLB {x, y} m
/-- The meet family is cofinitely the meet [`CofiniteLatticeTheory.tendstoGtCofinite`]. -/
def CofMeet (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ {𝔞 𝔟 : SaturatedFamily M}, 𝔞.HasFiniteDegree → 𝔟.HasFiniteDegree → ∀ f : ℕ,
    Tendsto (fun s => rankDistance ((𝔞.degreeOfLeN 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0)
/-- Meets of finite-degree families have finite degree [`SaturatedFamily.HasFiniteDegree.degreeOfLeN`]. -/
def FinDegMeet (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ {𝔞 𝔟 : SaturatedFamily M}, 𝔞.HasFiniteDegree → 𝔟.HasFiniteDegree → (𝔞.degreeOfLeN 𝔟).HasFiniteDegree

/-- **Ours** (round 12's `genLattice_of`, hypothesis-only). -/
theorem genLattice13_of (cv : CofVal Λ M) (gl : GLBLim Λ M) (cm : CofMeet Λ M) (fd : FinDegMeet M) :
    GenLattice Λ M := fun F 𝔞 𝔟 ha hb => by
  have meet : submonoidEnd_2.gen Λ F (𝔞.degreeOfLeN 𝔟) (fd ha hb) =
      submonoidEnd_2.gen Λ F 𝔞 ha ⊓ submonoidEnd_2.gen Λ F 𝔟 hb :=
    IsGLB.unique (gl (x := submonoidEnd_2.gen Λ F 𝔞 ha) (y := submonoidEnd_2.gen Λ F 𝔟 hb) (cm ha hb F)) isGLB_pair
  exact ⟨cv 𝔞 F _, cv 𝔟 F _, by rw [← meet]; exact cv _ F _⟩
end GenLattice13

section PullSplit13
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem frame13_of {p m : ℕ} (a : GradedFamily M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, addLtTop_r9 j r⟩) ∈ (a m).1 := by
  change x ∈ (⨅ r : Fin p, (a _).comap (comapEqValuation K p r (p * m))).1 ↔ _
  rw [mem_iInf_of]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (arithmeticAction M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, addLtTop_r9 j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [selAct_of (fun j => ⟨p * j + r, addLtTop_r9 j r⟩) t (fun j => by rw [ht, ite_eq_left rfl])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl

/-- **Ours** from `SelRank`, `PiSum` (round 12's `pullSplit_of`, hypothesis-only). -/
theorem pullSplit13_of (sr : SelRank M) (ps : PiSum M) : PullSplit Λ M := fun a m X => by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, addLtTop_r9 j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  rw [← ps, ← sr e]
  congr 1
  refine sub_ext_of fun x => ?_
  rw [mem_comap_sel_of, mem_pi_of]
  simp only [mem_inf_of, frame13_of, mem_piSub_of, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, addLtTop_r9 j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j
end PullSplit13

/-! ## Round 13: imported leaves for the new hypotheses, and the composites -/
section ImportedR13
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem rankNull_imported : RankNull M := fun t A => FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t A
theorem polyMulComp_imported : PolyMulComp K := fun p' _ _ _ hp e'' => ComapEqTruncTheory.eIdentity_2 p' hp e''
theorem satMulLe_imported : SatMulLe M := fun 𝔟 _ _ _ h => ComapEqTruncTheory.eqZeroOrPosSubsingletonLe 𝔟.sat.mul h
theorem selRank_imported : SelRank M := fun e X => FiniteMassSubmoduleSystem.comapSubmoduleSel e X
theorem piSum_imported : PiSum M := fun A => FiniteMassSubmoduleSystem.submoduleSystemEqSum A
theorem cofVal_imported : CofVal Λ M := fun 𝔟 f s => CofiniteLatticeTheory.cofiniteEq 𝔟 f s
theorem gLBLim_imported : GLBLim Λ M := fun h => CofiniteLatticeTheory.isGLBInProof h
theorem cofMeet_imported : CofMeet Λ M := fun ha hb f => CofiniteLatticeTheory.tendstoGtCofinite ha hb f
theorem finDegMeet_imported : FinDegMeet M := fun ha hb => ha.degreeOfLeN hb

/-- (a) with release leaves: `JointComp` from the five joint-measure / continuity leaves. -/
theorem jointComp_r13 {L : Type*} [CompleteRankLattice L] : JointComp L :=
  jointComp_of jointFinite_imported quadUnique_imported jointQuad_imported rankMono_imported infSupDir_imported
/-- `SupInfDir` from `RankAnti`. -/
theorem supInfDir_r13 {L : Type*} [CompleteRankLattice L] : SupInfDir L := supInfDir_of rankAnti_imported
/-- Our `⊞` is well defined, with release leaves. -/
theorem convWD_r13 {L : Type*} [CompleteRankLattice L] : ConvWD L := convWD_of infSupDir_imported supInfDir_r13
/-- Agreement of our `⊞` with the release one (cites the release definition; not used by the chain). -/
theorem conv13_eq {L : Type*} [CompleteRankLattice L] [ConvWD L] (x y : L2Filtration L) :
    conv13 x y = convolution x y := rfl

/-- After (a), (b) only: round 12's tail replacements (which cite release lemmas inside the vocabulary). -/
theorem compat_r13ab : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_r13_of pullFin_imported pullFib_imported pullBnd_imported pullLen_imported lenSum_of pullRank_imported
    pullSplit_of jetFilt_imported (fun _ _ _ s t C => comap_comap_of s t C) symInter_of rankMapLe_imported
    stdTrunc_of stdMono_of supVal_imported kerSplit_of satDiv_of hilbSlope_imported
    stdMulInto_of mapLeIff_imported eqOfLeRank_imported truncNullity_imported projFormula_imported
    comapMono_imported truncPi_of shiftPi_of mulRank_of rankZero_imported (fun _ _ => sqIntL_imported)
    (fun _ => momDist_imported) (fun _ => momZero_imported) (fun _ => momDil_imported)
    (fun _ _ => infSupDir_imported) (fun _ _ => rankMono_imported) (fun _ => rankAnti_imported)
    (fun _ _ => jointFinite_imported) (fun _ _ => jointQuad_imported) (fun _ _ => quadUnique_imported)
    (fun _ => momFst_imported) (fun _ => momSnd_imported) (fun _ _ => jointL2_imported)
    (fun _ _ => distJoint_imported) (fun _ _ => jointDiag_imported) (fun _ _ => rankUniv_imported)
    (fun _ _ => rankFinite_imported) piRank_imported jetMono_of meetLe_of genLattice_of

theorem subLeGen_r13ab_deep {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree)
    (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  compat_r13ab s z f g 𝔞 𝔟 ha hb

/-- Final: (a), (b), and the hypothesis-only tail layers (c), with release leaves plugged in. -/
theorem compat_r13 : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_r13_of pullFin_imported pullFib_imported pullBnd_imported pullLen_imported lenSum_of pullRank_imported
    (pullSplit13_of selRank_imported piSum_imported) jetFilt_imported (fun _ _ _ s t C => comap_comap_of s t C)
    symInter_of rankMapLe_imported stdTrunc13_of (stdMono13_of polyMulComp_imported satMulLe_imported)
    supVal_imported (kerSplit13_of rankNull_imported projFormula_imported) satDiv_of hilbSlope_imported
    (stdMulInto13_of polyMulComp_imported satMulLe_imported) mapLeIff_imported eqOfLeRank_imported
    truncNullity_imported projFormula_imported comapMono_imported truncPi13_of shiftPi13_of
    (mulRank13_of rankNull_imported) rankZero_imported (fun _ _ => sqIntL_imported)
    (fun _ => momDist_imported) (fun _ => momZero_imported) (fun _ => momDil_imported)
    (fun _ _ => infSupDir_imported) (fun _ _ => rankMono_imported) (fun _ => rankAnti_imported)
    (fun _ _ => jointFinite_imported) (fun _ _ => jointQuad_imported) (fun _ _ => quadUnique_imported)
    (fun _ => momFst_imported) (fun _ => momSnd_imported) (fun _ _ => jointL2_imported)
    (fun _ _ => distJoint_imported) (fun _ _ => jointDiag_imported) (fun _ _ => rankUniv_imported)
    (fun _ _ => rankFinite_imported) piRank_imported jetMono13_of meetLe_of
    (genLattice13_of cofVal_imported gLBLim_imported cofMeet_imported finDegMeet_imported)

/-- `subLeGen`, round 13: ours down to leaves that are all inside the statement vocabulary. -/
theorem subLeGen_r13_deep {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree)
    (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  compat_r13 s z f g 𝔞 𝔟 ha hb
end ImportedR13

end OwnAbc.S07R16Meet


namespace OwnAbc.S07R16Meet
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms
  RealValuedLattice

/-! ## Layer 0: metric pieces, Mathlib (and class fields) only -/
section Metric

variable {L : Type*} [Lattice L] [RealValuedLattice L]

variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

end Metric

/-! ## Layer 1: the Lipschitz-extension theorem that defines the parabolic weight on the lattice -/
section Gen
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`BiSupAddNonemptyIoiTheory.existsSubmonoidEndGenCondition`, whose `choose` is the parabolic weight
`submonoidEnd_2.isIntegralToSubring`]: McShane extension from the generators, given their compatibility. -/
theorem existsGen_of (s : OnePoint K) (z : M.F) (compat : GenCompat Λ M s z)
    (ne : ∃ 𝔟 : SaturatedFamily M, 𝔟.HasFiniteDegree) :
    ∃ c : submonoidEnd_2 Λ M → ℝ, BiSupAddNonemptyIoiTheory.GenCondition_4 s z c := by
  obtain ⟨𝔟₀, h₀⟩ := ne
  have : Nonempty (ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree}) := ⟨(0, ⟨𝔟₀, h₀⟩)⟩
  have rz : 0 ≤ radius z := dist_nonneg
  obtain ⟨c, ext, lip⟩ := mcshane_of (ρ := fun x y : submonoidEnd_2 Λ M => radius z * √(rankDistance x y))
    (fun x => by simp only [rank_self_of, Real.sqrt_zero, mul_zero])
    (fun x y w => (mul_le_mul_of_nonneg_left (sqrt_tri_of x y w) rz).trans_eq (mul_add ..))
    (g := fun i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree} => submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2)
    (v := fun i => i.2.1.submonoidEndSupportMonomial Λ i.1 s z) fun i j => compat _ _ _ _ i.2.2 j.2.2
  exact ⟨c, fun f 𝔟 h => ext (f, ⟨𝔟, h⟩), lip⟩

end Gen
/-! ## Layer 1': the explicit parabolic weight Φ' (McShane's formula), and uniqueness -/
section Phi
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- The McShane terms are bounded below at `y` as soon as they are at `x`. -/
theorem phiBdd_move (s : OnePoint K) (z : M.F) {x : submonoidEnd_2 Λ M} (y : submonoidEnd_2 Λ M)
    (h : BddBelow (Set.range fun i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree} =>
      i.2.1.submonoidEndSupportMonomial Λ i.1 s z + radius z * √(rankDistance x (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2)))) :
    BddBelow (Set.range fun i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree} =>
      i.2.1.submonoidEndSupportMonomial Λ i.1 s z + radius z * √(rankDistance y (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2))) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m - radius z * √(rankDistance x y), ?_⟩
  rintro _ ⟨i, rfl⟩
  have h1 := hm ⟨i, rfl⟩
  have t := (mul_le_mul_of_nonneg_left (sqrt_tri_of x y (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2)) (radius_nonneg_of z)).trans_eq
    (mul_add ..)
  simp only at h1 ⊢
  linarith

/-- **Ours** (no hypothesis): Φ' is `|z|·√rd`-Lipschitz (one-sided). If the McShane terms are bounded below, this is
the triangle inequality; if not, they are unbounded at every point and Φ' ≡ 0 (also if there is no generator). -/
theorem phiLat_lip (s : OnePoint K) (z : M.F) (x y : submonoidEnd_2 Λ M) :
    phiLat s z x - phiLat s z y ≤ radius z * √(rankDistance x y) := by
  have rz := radius_nonneg_of z
  rcases isEmpty_or_nonempty (ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree}) with e | ne
  · unfold phiLat
    rw [Real.iInf_of_isEmpty, Real.iInf_of_isEmpty, sub_zero]
    exact mul_nonneg rz (Real.sqrt_nonneg _)
  by_cases hy : BddBelow (Set.range fun i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree} =>
      i.2.1.submonoidEndSupportMonomial Λ i.1 s z + radius z * √(rankDistance y (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2)))
  · have hx := phiBdd_move s z x hy
    unfold phiLat
    refine sub_le_comm.1 (le_ciInf fun i => ?_)
    have h1 := ciInf_le hx i
    have t := (mul_le_mul_of_nonneg_left (sqrt_tri_of x y (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2)) rz).trans_eq (mul_add ..)
    linarith
  · have hx : ¬ BddBelow (Set.range fun i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree} =>
        i.2.1.submonoidEndSupportMonomial Λ i.1 s z + radius z * √(rankDistance x (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2))) :=
      fun h => hy (phiBdd_move s z y h)
    unfold phiLat
    rw [Real.iInf_of_not_bddBelow hx, Real.iInf_of_not_bddBelow hy, sub_zero]
    exact mul_nonneg rz (Real.sqrt_nonneg _)

/-- Generators are dense in the lattice of perfected subsheaves [`submonoidEnd_2.genBound_4`, one-element form]. -/
def LatDense (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (x : submonoidEnd_2 Λ M) (ε : ℝ), 0 < ε → ∃ (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
    rankDistance x (submonoidEnd_2.gen Λ f 𝔟 h) ≤ ε

/-- **Ours**: with the compatibility, the McShane terms are bounded below (by `w_j − |z|√rd(gen_j, x)`). -/
theorem phiBdd_of (s : OnePoint K) (z : M.F) (compat : GenCompat Λ M s z) (j : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree})
    (x : submonoidEnd_2 Λ M) :
    BddBelow (Set.range fun i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree} =>
      i.2.1.submonoidEndSupportMonomial Λ i.1 s z + radius z * √(rankDistance x (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2))) := by
  refine ⟨j.2.1.submonoidEndSupportMonomial Λ j.1 s z - radius z * √(rankDistance (submonoidEnd_2.gen Λ j.1 j.2.1 j.2.2) x), ?_⟩
  rintro _ ⟨i, rfl⟩
  have c := compat j.1 i.1 j.2.1 i.2.1 j.2.2 i.2.2
  have t := (mul_le_mul_of_nonneg_left (sqrt_tri_of (submonoidEnd_2.gen Λ j.1 j.2.1 j.2.2) x
    (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2)) (radius_nonneg_of z)).trans_eq (mul_add ..)
  simp only
  linarith

/-- **Ours** [`submonoidEnd_2.genIdentity_4` for Φ']: given the compatibility, Φ' takes the prescribed values on
generators. -/
theorem phiLat_gen (s : OnePoint K) (z : M.F) (compat : GenCompat Λ M s z) (f : ℕ) (𝔟 : SaturatedFamily M)
    (h : 𝔟.HasFiniteDegree) : phiLat s z (submonoidEnd_2.gen Λ f 𝔟 h) = 𝔟.submonoidEndSupportMonomial Λ f s z := by
  have : Nonempty (ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree}) := ⟨(f, ⟨𝔟, h⟩)⟩
  unfold phiLat
  refine le_antisymm ((ciInf_le (phiBdd_of s z compat (f, ⟨𝔟, h⟩) _) (f, ⟨𝔟, h⟩)).trans_eq ?_) (le_ciInf fun i => ?_)
  · simp only [rank_self_of, Real.sqrt_zero, mul_zero, add_zero]
  · have c := compat f i.1 𝔟 i.2.1 h i.2.2
    linarith

/-- **Ours** [`BiSupAddNonemptyIoiTheory.existsSubmonoidEndGenCondition` with an explicit witness]: Φ' satisfies the
specification of `genLeMul`, given the compatibility. -/
theorem phiLat_genCond (s : OnePoint K) (z : M.F) (compat : GenCompat Λ M s z) :
    BiSupAddNonemptyIoiTheory.GenCondition_4 s z (phiLat (Λ := Λ) s z) :=
  ⟨phiLat_gen s z compat, phiLat_lip s z⟩

/-- **Ours**: two functions satisfying the specification of `genLeMul` agree (uniqueness of a Lipschitz extension
from a dense set), one inequality. -/
theorem genCond_le_of (dense : LatDense Λ M) {s : OnePoint K} {z : M.F} {c c' : submonoidEnd_2 Λ M → ℝ}
    (h : BiSupAddNonemptyIoiTheory.GenCondition_4 s z c) (h' : BiSupAddNonemptyIoiTheory.GenCondition_4 s z c')
    (x : submonoidEnd_2 Λ M) : c x ≤ c' x := by
  choose f 𝔟 hb hd using fun n : ℕ => dense x (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hu : Tendsto (fun n => rankDistance x (submonoidEnd_2.gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => rank_nonneg_of _ _) hd tendsto_one_div_add_atTop_nhds_zero_nat
  have t : Tendsto (fun n => 2 * radius z * √(rankDistance x (submonoidEnd_2.gen Λ (f n) (𝔟 n) (hb n)))) atTop (𝓝 0) := by
    simpa using hu.sqrt.const_mul (2 * radius z)
  refine sub_nonpos.1 (ge_of_tendsto' t fun n => ?_)
  have e1 := h.1 (f n) (𝔟 n) (hb n)
  have e2 := h'.1 (f n) (𝔟 n) (hb n)
  have l1 := h.2 x (submonoidEnd_2.gen Λ (f n) (𝔟 n) (hb n))
  have l2 := h'.2 (submonoidEnd_2.gen Λ (f n) (𝔟 n) (hb n)) x
  rw [rank_comm_of] at l2
  linarith

/-- **Ours**: uniqueness of the function specified by `genLeMul`. -/
theorem genCond_unique_of (dense : LatDense Λ M) {s : OnePoint K} {z : M.F} {c c' : submonoidEnd_2 Λ M → ℝ}
    (h : BiSupAddNonemptyIoiTheory.GenCondition_4 s z c) (h' : BiSupAddNonemptyIoiTheory.GenCondition_4 s z c') :
    c = c' :=
  funext fun x => le_antisymm (genCond_le_of dense h h' x) (genCond_le_of dense h' h x)

/-- Φ' is the release's weight, as functions on the lattice (the statement carries `genLeMul`'s `choose`). -/
def LatEq (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  (phiLat : OnePoint K → M.F → submonoidEnd_2 Λ M → ℝ) = submonoidEnd_2.isIntegralToSubring

/-- Φ' is the release's weight on the cone. -/
def ConeEq (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  (phiCone : OnePoint K → M.F → submonoidEnd Λ M → ℝ) = submonoidEnd.isIntegralToSubring

/-- **Ours**: Φ' = Φ (release consumers transfer), from the compatibility and density of generators. -/
theorem latEq_of (compat : ∀ s z, GenCompat Λ M s z) (dense : LatDense Λ M) : LatEq Λ M :=
  funext fun s => funext fun z => genCond_unique_of dense (phiLat_genCond s z (compat s z)) (submonoidEnd_2.genLeMul s z).choose_spec

theorem coneEq_of (h : LatEq Λ M) : ConeEq Λ M := by
  unfold ConeEq phiCone
  funext s z ξ
  rw [h]
  rfl

end Phi
/-! ## Layer 1: the finite-level mixed bound, from level 0 by Frobenius rescaling -/
section Finite
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- The point term of a finite-level element is the rescaled level-0 weight of the saturated filtration
[`SaturatedFiltration.constSubmonoidEndEq`]. -/
def Rescale (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (c : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z : M.F),
    phiCone s z (c.submonoidEnd_3 Λ f) =
      c.isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) / Λ.Q f

/-- Pairings of finite-level elements are the asymptotic fibre pairings [`SaturatedFiltration.matrixIdentity_123`]. -/
def PairEq (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (c c' : SaturatedFiltration M) (f : ℕ), conePairing (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) = c.limUnderCofinite c'

/-- The level-0 mixed bound for saturated filtrations at the matrices `toZeroMatrix t`
[`SaturatedFiltration.subLeDist_7`]. -/
def SatMixed (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (t : OnePoint K) (c c' : SaturatedFiltration M) (z z' : M.F),
    (c.isIntegralToSubring (toZeroMatrix t) z - c.isIntegralToSubring (toZeroMatrix t) z') -
      (c'.isIntegralToSubring (toZeroMatrix t) z - c'.isIntegralToSubring (toZeroMatrix t) z') ≤ dist z z' * c.matrixStep c'

/-- **Ours** [`SaturatedFiltration.matrixStep` = distance, release private `distIdentity_122`]. -/
theorem matrixStep_of (pair : PairEq Λ M) (c c' : SaturatedFiltration M) (f : ℕ) :
    c.matrixStep c' = dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) := by
  have self : ∀ x : submonoidEnd Λ M, conePairing x x = radius x ^ 2 := fun x => by simp [conePairing]
  unfold SaturatedFiltration.matrixStep
  rw [← pair c c f, ← pair c' c' f, ← pair c c' f, self, self,
    ← dist_sq_of, Real.sqrt_sq dist_nonneg]

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.subLeDist_14`]: the finite-level mixed Lipschitz bound. -/
theorem subLeDist_14_of (resc : Rescale Λ M) (pair : PairEq Λ M) (sat : SatMixed M)
    (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) := by
  have Q : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (qpos_of Λ f)
  have h := sat (Λ.down f s) c c' (Λ.Q f • z) (Λ.Q f • z')
  rw [RadialMetricAction.dist_smul_eq_mul, matrixStep_of pair c c' f] at h
  rw [resc, resc, resc, resc, div_sub_div_same, div_sub_div_same, div_sub_div_same, div_le_iff₀ Q]
  linarith

/-- The `q`-th jet approximation of the saturated-filtration weight [`SaturatedFiltration.tendstoGtAtTop_33`]. -/
def QLim (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F),
    Tendsto (fun q : ℕ => c.botValBotGt hg z z' q / q) atTop (𝓝 (c.isIntegralToSubring g z' - c.isIntegralToSubring g z))

/-- The Gram data of the jet modules: `|S_q c|² = q⟨c,c⟩_∞`, `q⟨c,c'⟩_∞ ≤ ⟨S_q c, S_q c'⟩`
[`SaturatedFiltration.powEqMul_10`, `SaturatedFiltration.mulLeMatrix_7`]. -/
def JetGram (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c c' : SaturatedFiltration M) (q : ℕ),
    radius (c.supportMemIdeal g hg q) ^ 2 = q * c.limUnderCofinite c ∧
      q * c.limUnderCofinite c' ≤ conePairing (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q)

omit [Infinite K] in
/-- **Ours** [release private `SaturatedFiltration.distLeMul_61`]. -/
theorem jetDist_of (gram : JetGram M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c c' : SaturatedFiltration M) (q : ℕ) :
    dist (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q) ≤ √q * c.matrixStep c' := by
  unfold SaturatedFiltration.matrixStep
  rw [← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_of, (gram hg c c' q).1, (gram hg c' c q).1]
  nlinarith [(gram hg c c' q).2]

omit [Infinite K] in
/-- **Ours** [`SaturatedFiltration.subLeDist_7`]: the level-0 mixed bound, as the `q → ∞` limit of the quadrilateral
inequality between the diagonal jets of `z, z'` and the jet modules of `c, c'`. -/
theorem satMixed_of (lim : QLim M) (quad : Quad M) (scale : Scale M) (gram : JetGram M)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c c' : SaturatedFiltration M) (z z' : M.F) :
    (c.isIntegralToSubring g z - c.isIntegralToSubring g z') - (c'.isIntegralToSubring g z - c'.isIntegralToSubring g z') ≤
      dist z z' * c.matrixStep c' := by
  have lu : Tendsto (fun q : ℕ => (c.botValBotGt hg z' z q - c'.botValBotGt hg z' z q) / q) atTop
      (𝓝 ((c.isIntegralToSubring g z - c.isIntegralToSubring g z') - (c'.isIntegralToSubring g z - c'.isIntegralToSubring g z'))) := by
    simpa only [sub_div] using (lim c hg z' z).sub (lim c' hg z' z)
  have lv : Tendsto (fun q : ℕ => (q : ℝ) * (dist z z' * c.matrixStep c') / q) atTop (𝓝 (dist z z' * c.matrixStep c')) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    rw [mul_div_cancel_left₀ _ (by positivity)]
  refine le_of_tendsto_of_tendsto' lu lv fun q => div_le_div_of_nonneg_right ?_ q.cast_nonneg
  have h := quad q (subInProof_25 z q) (subInProof_25 z' q) (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q)
  have d := jetDist_of gram hg c c' q
  have sq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt q.cast_nonneg
  rw [scale] at h
  have hz : 0 ≤ √(q : ℝ) * dist z z' := mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
  have := h.trans (mul_le_mul_of_nonneg_left d hz)
  have e : √(q : ℝ) * dist z z' * (√(q : ℝ) * c.matrixStep c') = q * (dist z z' * c.matrixStep c') := by
    linear_combination (dist z z' * c.matrixStep c') * sq
  simp only [SaturatedFiltration.botValBotGt]
  linarith

end Finite

/-! ## Layer 2: from finite level to all of the cone, by density -/
section Cone
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- Density of the finite-level elements, in pairs [`submonoidEnd.isAdmissibleEqRange`]. -/
def DensePairs (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (ξ η : submonoidEnd Λ M) (ε : ℝ), 0 < ε → ∃ f : ℕ, ∃ c c' : SaturatedFiltration M,
    dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ dist η (c'.submonoidEnd_3 Λ f) ≤ ε

/-- The finite-level mixed bound [`OfLeAddMulLipschitzWithTheory.subLeDist_14`]. -/
def FiniteMixedLip (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (f : ℕ) (c c' : SaturatedFiltration M) (s : OnePoint K) (z z' : M.F),
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f)

theorem finiteMixedLip_of (resc : Rescale Λ M) (pair : PairEq Λ M) (sat : SatMixed M) : FiniteMixedLip Λ M :=
  fun f c c' s z z' => subLeDist_14_of resc pair sat c c' f s z z'

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.isClosedLeClosureSubsetLe_2`]: a closed inequality between continuous
functions of a pair that holds on finite-level pairs holds everywhere. -/
theorem closure_le_of (dense : DensePairs Λ M) {F G : submonoidEnd Λ M → submonoidEnd Λ M → ℝ}
    (hF : Continuous fun q : submonoidEnd Λ M × submonoidEnd Λ M => F q.1 q.2)
    (hG : Continuous fun q : submonoidEnd Λ M × submonoidEnd Λ M => G q.1 q.2)
    (h : ∀ f (c c' : SaturatedFiltration M), F (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) ≤ G (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f))
    (ξ η : submonoidEnd Λ M) : F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, c, c', h₁, h₂⟩ := dense ξ η (ε / 2) (half_pos hε)
  refine ⟨(c.submonoidEnd_3 Λ f, c'.submonoidEnd_3 Λ f), h f c c', ?_⟩
  rw [Prod.dist_eq]
  exact (max_le h₁ h₂).trans_lt (half_lt_self hε)

/-- For truncated data the point term is continuous (with a crude constant) [`OfLeAddMulLipschitzWithTheory.continuousInProof_16`]. -/
def TruncCont (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (s : OnePoint K) (z : M.F) (A : ℝ≥0), Continuous (phiCone (Λ := Λ) s (L2Filtration.truncate A z))

/-- Truncation of the data converges in the point term (dominated convergence) [`OfLeAddMulLipschitzWithTheory.tendstoGtAtTop_13`]. -/
def TruncLim (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F),
    Tendsto (fun A : ℝ≥0 => phiCone s (L2Filtration.truncate A z) ξ) atTop (𝓝 (phiCone s z ξ))

/-- Truncations converge [`L2Filtration.tendstoGeAtTop`]. -/
def TruncTo (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ z : M.F, Tendsto (fun A : ℝ≥0 => L2Filtration.truncate A z) atTop (𝓝 z)

/-- The point term vanishes for zero data [`OfLeAddMulLipschitzWithTheory.valueEqZero_29`]. -/
def ZeroData (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (s : OnePoint K) (ξ : submonoidEnd Λ M), phiCone s (0 : M.F) ξ = 0

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.subLeDist_5` = `submonoidEnd.subLeDist_5`]: the point term is
`|z|`-Lipschitz in `ξ`. Truncate the data (continuity is then free), use the finite-level mixed bound at `z' = 0` on a
dense set, and let the truncation go to infinity. -/
theorem subLeDist_5_of (cont : TruncCont Λ M) (tlim : TruncLim Λ M) (tto : TruncTo M) (zero : ZeroData Λ M)
    (dense : DensePairs Λ M) (fin : FiniteMixedLip Λ M) (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η := by
  have clip : ∀ A : ℝ≥0, phiCone s (L2Filtration.truncate A z) ξ -
      phiCone s (L2Filtration.truncate A z) η ≤ dist (L2Filtration.truncate A z) 0 * dist ξ η := fun A =>
    closure_le_of dense (F := fun ξ η => phiCone s (L2Filtration.truncate A z) ξ -
        phiCone s (L2Filtration.truncate A z) η)
      (G := fun ξ η => dist (L2Filtration.truncate A z) 0 * dist ξ η)
      (((cont s z A).comp continuous_fst).sub ((cont s z A).comp continuous_snd)) (continuous_dist.const_mul _)
      (fun f c c' => by
        have h := fin f c c' s (L2Filtration.truncate A z) 0
        rw [zero s (c.submonoidEnd_3 Λ f), zero s (c'.submonoidEnd_3 Λ f), sub_zero, sub_zero] at h
        exact h) ξ η
  exact le_of_tendsto_of_tendsto' ((tlim ξ s z).sub (tlim η s z)) (((tto z).dist tendsto_const_nhds).mul_const _) clip

/-- The point term is `|z|`-Lipschitz in `ξ`. -/
def RightLip (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (s : OnePoint K) (z : M.F) (ξ η : submonoidEnd Λ M),
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η

/-- **Ours** [`submonoidEnd.subLeDist_7`] (round 6's `mixedLip_of`, restated): the mixed Lipschitz bound of the
parabolic weight, by density. -/
theorem subLeDist_7_of (rlip : RightLip Λ M) (dense : DensePairs Λ M) (fin : FiniteMixedLip Λ M)
    (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) -
      (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η := by
  have cz : ∀ x : M.F, Continuous (fun ξ : submonoidEnd Λ M => phiCone s x ξ) := fun x =>
    (LipschitzWith.of_le_add_mul' (radius x) fun ξ η => sub_le_iff_le_add'.1 (rlip s x ξ η)).continuous
  exact closure_le_of dense
    (F := fun ξ η => (phiCone s z ξ - phiCone s z' ξ) -
      (phiCone s z η - phiCone s z' η))
    (G := fun ξ η => dist z z' * dist ξ η)
    ((((cz z).comp continuous_fst).sub ((cz z').comp continuous_fst)).sub
      (((cz z).comp continuous_snd).sub ((cz z').comp continuous_snd)))
    (continuous_const.mul (continuous_fst.dist continuous_snd)) (fun f c c' => fin f c c' s z z') ξ η

/-- Eventual density of finite-level elements [`MonotoneOnToRealTheory.distBound_134`]. -/
def EvDense (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (ξ : submonoidEnd Λ M) (ε : ℝ), 0 < ε → ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε

/-- **Ours** [`submonoidEnd.isAdmissibleEqRange`]. -/
theorem isAdmissibleEqRange_of (ev : EvDense Λ M) (ξ η : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ dist η (c'.submonoidEnd_3 Λ f) ≤ ε := by
  obtain ⟨f, hf, ⟨c, hc⟩, c', hc'⟩ := ((eventually_ge_atTop f₀).and ((ev ξ ε hε).and (ev η ε hε))).exists
  exact ⟨f, hf, c, c', hc, hc'⟩

theorem densePairs_of (ev : EvDense Λ M) : DensePairs Λ M := fun ξ η ε hε => by
  obtain ⟨f, -, c, c', h₁, h₂⟩ := isAdmissibleEqRange_of ev ξ η hε 0
  exact ⟨f, c, c', h₁, h₂⟩

/-- L²-filtrations with finitely many steps, each of finite degree, are dense
[`MonotoneOnToRealTheory.existsIsAlgebraicEval`]. -/
def FinStepApprox (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (ξ : submonoidEnd Λ M) (ε : ℝ), 0 < ε → ∃ y : submonoidEnd Λ M,
    (Set.range y.step).Finite ∧ (∀ a, (y.step a).ringHomEqSupport ≠ ⊤) ∧ dist ξ y < ε

/-- A finite-step, finite-degree filtration is eventually approximated at every Frobenius level
[`MonotoneOnToRealTheory.distLeAdd_34`, degree part dropped]. -/
def FinStepLevel (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (y : submonoidEnd Λ M), (Set.range y.step).Finite → (∀ a, (y.step a).ringHomEqSupport ≠ ⊤) →
    ∀ (ε : ℝ), 0 < ε → ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist y (c.submonoidEnd_3 Λ f) ≤ ε

/-- **Ours** [`MonotoneOnToRealTheory.distBound_134`]. -/
theorem evDense_of (app : FinStepApprox Λ M) (lev : FinStepLevel Λ M) : EvDense Λ M := fun ξ ε hε => by
  obtain ⟨y, fin, hy, h⟩ := app ξ (ε / 2) (half_pos hε)
  filter_upwards [lev y fin hy (ε / 2) (half_pos hε)] with f ⟨c, hc⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.submonoidEnd_3 Λ f)]⟩

end Cone

/-! ## Frobenius scaling, by iterating one pullback -/
section Frob
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- One Frobenius pullback keeps pairings, multiplies degrees by `p` and moves the point term
[`submonoidEnd.matrixIdentity_252`]. -/
def OneStep (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F),
    conePairing ξ.valuationBound_3 η.valuationBound_3 = conePairing ξ η ∧
      ξ.valuationBound_3.matrixInProof_16 = Λ.q * ξ.matrixInProof_16 ∧
      phiCone s ((Λ.q : ℝ≥0) • z) ξ.valuationBound_3 = Λ.q * phiCone (Λ.up 1 s) z ξ

omit [Infinite K] in
/-- **Ours** [`LeOfTendstoOfTendstoSqueezeZeroTheory.lamMemAdd`] (Mathlib only). -/
theorem up_succ_of (Λ : Frobenius K) (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
/-- **Ours** [`LeOfTendstoOfTendstoSqueezeZeroTheory.onePointIdentity_2`] (Mathlib only). -/
theorem up_zero_of (Λ : Frobenius K) (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

/-- **Ours** [`LeOfTendstoOfTendstoSqueezeZeroTheory.matrixIdentity_709`]: Frobenius scaling of the cone
(`deg F^{f*} = p^f deg`), by induction on `f` from one pullback. -/
theorem matrixIdentity_709_of (one : OneStep Λ M) (f : ℕ) (ξ η : submonoidEnd Λ M) (s : OnePoint K) (x : M.F) :
    conePairing (submonoidEnd.valuationBound_3^[f] ξ) (submonoidEnd.valuationBound_3^[f] η) = conePairing ξ η ∧
      (submonoidEnd.valuationBound_3^[f] ξ).matrixInProof_16 = Λ.Q f * ξ.matrixInProof_16 ∧
      phiCone s (Λ.Q f • x) (submonoidEnd.valuationBound_3^[f] ξ) =
        Λ.Q f * phiCone (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [Frobenius.Q, up_zero_of]
  | succ f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := one (submonoidEnd.valuationBound_3^[f] ξ) (submonoidEnd.valuationBound_3^[f] η) s (Λ.Q f • x)
    obtain ⟨k₁, k₂, k₃⟩ := ih (Λ.up 1 s)
    simp only [Function.iterate_succ_apply', q_succ_of, mul_smul, up_succ_of Λ f]
    rw [h₁, h₂, h₃, k₁, k₂, k₃]
    push_cast
    exact ⟨rfl, (mul_assoc ..).symm, (mul_assoc ..).symm⟩

end Frob


/-! ## Layer 3: the lattice level (the parabolic weight on perfected subsheaves) and the integral -/
section Lattice
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
/-- A generator, as a one-step L²-filtration, is a finite-level element [`OfLeAddMulLipschitzWithTheory.stepConstEqSubmonoidEnd`]. -/
def StepConst (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) (f : ℕ), ∃ c : SaturatedFiltration M,
    c.submonoidEnd_3 Λ f = L2Filtration.ofLatticeElement (submonoidEnd_2.gen Λ f 𝔟 h)

/-- One-step filtrations: `d(1_x, 1_y)² = rankDistance x y` [`L2Filtration.distIdentity_19`]. -/
def OfLatDist (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ x y : submonoidEnd_2 Λ M, dist (L2Filtration.ofLatticeElement x) (L2Filtration.ofLatticeElement y) ^ 2 = rankDistance x y

/-- The point term of a one-step filtration is the lattice weight [`OfLeAddMulLipschitzWithTheory.submonoidEndIdentity`]. -/
def LatEval (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M),
    phiCone s z (L2Filtration.ofLatticeElement x) = phiLat s z x

/-- Sequential continuity for the rank distance. -/
def SeqCont (F : submonoidEnd_2 Λ M → ℝ) : Prop :=
  ∀ (x : submonoidEnd_2 Λ M) (u : ℕ → submonoidEnd_2 Λ M), Tendsto (fun n => rankDistance x (u n)) atTop (𝓝 0) →
    Tendsto (fun n => F (u n)) atTop (𝓝 (F x))

theorem seqCont_of_sqrt {F : submonoidEnd_2 Λ M → ℝ} (C : ℝ) (h : ∀ x y, F x - F y ≤ C * √(rankDistance x y)) :
    SeqCont F := fun x u hu => by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using hu.sqrt.const_mul C))
  rw [Real.dist_eq]
  exact abs_sub_le_iff.2 ⟨rank_comm_of x (u n) ▸ h _ _, h _ _⟩

theorem seqCont_ofLat (odist : OfLatDist Λ M) {g : submonoidEnd Λ M → ℝ} (hg : Continuous g) :
    SeqCont fun x : submonoidEnd_2 Λ M => g (L2Filtration.ofLatticeElement x) := fun x u hu => by
  have d : ∀ n, dist (L2Filtration.ofLatticeElement (u n)) (L2Filtration.ofLatticeElement x) = √(rankDistance x (u n)) :=
    fun n => by rw [← odist, Real.sqrt_sq dist_nonneg, dist_comm]
  have t : Tendsto (fun n => L2Filtration.ofLatticeElement (u n)) atTop (𝓝 (L2Filtration.ofLatticeElement x)) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [d, Real.sqrt_zero] using hu.sqrt)
  exact (hg.tendsto _).comp t

/-- **Ours** [release private `OfLeAddMulLipschitzWithTheory.isClosedLeClosureSubsetLe`]: an inequality between
sequentially continuous functions on the lattice that holds on generators holds everywhere. -/
theorem latClosure_of (dense : LatDense Λ M) (stepc : StepConst Λ M) {F G : submonoidEnd_2 Λ M → ℝ}
    (hF : SeqCont F) (hG : SeqCont G)
    (h : ∀ (x : submonoidEnd_2 Λ M) (f : ℕ) (c : SaturatedFiltration M), c.submonoidEnd_3 Λ f = L2Filtration.ofLatticeElement x → F x ≤ G x)
    (x : submonoidEnd_2 Λ M) : F x ≤ G x := by
  choose f 𝔟 hb hd using fun n : ℕ => dense x (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hu : Tendsto (fun n => rankDistance x (submonoidEnd_2.gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => rank_nonneg_of _ _) hd tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_of_tendsto_of_tendsto' (hF x _ hu) (hG x _ hu) fun n => ?_
  obtain ⟨c, hc⟩ := stepc (𝔟 n) (hb n) (f n)
  exact h _ _ c hc

/-- The finite-level `z`-Lipschitz bound [`OfLeAddMulLipschitzWithTheory.subLeDist_17`]. -/
def FinLeftLip (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (c : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F),
    phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f) ≤
      dist z z' * radius (c.submonoidEnd_3 Λ f)

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.submonoidEndLeDist`]: the lattice weight is Lipschitz in the data. -/
theorem latLeftLip_of (dense : LatDense Λ M) (stepc : StepConst Λ M) (odist : OfLatDist Λ M) (eval : LatEval Λ M)
    (fin : FinLeftLip Λ M) (s : OnePoint K) (z z' : M.F) (x : submonoidEnd_2 Λ M) :
    phiLat s z x - phiLat s z' x ≤
      dist z z' * radius (L2Filtration.ofLatticeElement x) := by
  refine latClosure_of dense stepc (F := fun x => phiLat s z x - phiLat s z' x)
    (G := fun x => dist z z' * radius (L2Filtration.ofLatticeElement x : submonoidEnd Λ M))
    (seqCont_of_sqrt (radius z + radius z') fun x y => ?_)
    (seqCont_ofLat odist (g := fun ξ => dist z z' * radius ξ) (continuous_const.mul (continuous_id.dist continuous_const)))
    (fun x f c e => ?_) x
  · have h1 := phiLat_lip s z x y
    have h2 := phiLat_lip s z' y x
    rw [rank_comm_of y x] at h2
    linarith
  · have := fin c f s z z'
    rwa [e, eval, eval] at this

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.continuousGtSubmonoidEnd`]. -/
theorem latContZ_of (dense : LatDense Λ M) (stepc : StepConst Λ M) (odist : OfLatDist Λ M) (eval : LatEval Λ M)
    (fin : FinLeftLip Λ M) (s : OnePoint K) (x : submonoidEnd_2 Λ M) :
    Continuous fun z : M.F => phiLat s z x := by
  refine (LipschitzWith.of_le_add_mul' (radius (L2Filtration.ofLatticeElement x)) fun z z' => ?_).continuous
  linarith [latLeftLip_of dense stepc odist eval fin s z z' x]

/-- Superadditivity at finite level [`OfLeAddMulLipschitzWithTheory.piFiniteIccLe`]. -/
def FinSuper (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (c : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F),
    phiCone s z (c.submonoidEnd_3 Λ f) + conePairing (submonoidEnd.coeffEqSupport Λ z') (c.submonoidEnd_3 Λ f) ≤
      phiCone s (z ⊞₂ z') (c.submonoidEnd_3 Λ f)

/-- The lattice weight vanishes for zero data [`submonoidEnd_2.isConstructibleMemAsIdeal`]. -/
def LatZero (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (s : OnePoint K) (x : submonoidEnd_2 Λ M), phiLat s (0 : M.F) x = 0

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.matrixLeSubmonoidEnd_3`]: lower sandwich, the lattice weight dominates the
pairing with the constant (generic-fibre) filtration. -/
theorem lowerSandwich_of (dense : LatDense Λ M) (stepc : StepConst Λ M) (odist : OfLatDist Λ M) (eval : LatEval Λ M)
    (sup : FinSuper Λ M) (zero : LatZero Λ M) (box0 : ∀ z : M.F, (0 : M.F) ⊞₂ z = z) (s : OnePoint K) (z : M.F)
    (x : submonoidEnd_2 Λ M) :
    conePairing (L2Filtration.ofLatticeElement x) (submonoidEnd.coeffEqSupport Λ z) ≤ phiLat s z x := by
  refine latClosure_of dense stepc
    (seqCont_ofLat odist (g := fun ξ => conePairing ξ (submonoidEnd.coeffEqSupport Λ z)) (by unfold conePairing radius; fun_prop))
    (seqCont_of_sqrt (radius z) (phiLat_lip s z)) (fun x f c e => ?_) x
  have := sup c f s 0 z
  rwa [e, box0, eval, eval, zero, zero_add, pairing_comm_of] at this

/-- The finite-level upper bound by the fibre pairing [`OfLeAddMulLipschitzWithTheory.matrixBound_46`]. -/
def FinUpper (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (c : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z : M.F),
    phiCone s z (c.submonoidEnd_3 Λ f) ≤ conePairing z ((c.submonoidEnd_3 Λ f).ringHomBound s)

/-- Fibres of a one-step filtration [`L2Filtration.stepIdentityApplyIteEq`]. -/
def FibreOfLat (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (x : submonoidEnd_2 Λ M) (s : OnePoint K), submonoidEnd.ringHomBound (L2Filtration.ofLatticeElement x : submonoidEnd Λ M) s =
    L2Filtration.ofLatticeElement (x.1 s)

/-- Evaluation at a point is 1-Lipschitz [`submonoidEnd.distBound_21`]. -/
def EvLip (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (ξ η : submonoidEnd Λ M) (s : OnePoint K), dist (ξ.ringHomBound s) (η.ringHomBound s) ≤ dist ξ η

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.submonoidEndLeMatrix_4`]: upper sandwich, the lattice weight at `s` is at
most the pairing with the fibre at `s`. -/
theorem upperSandwich_of (dense : LatDense Λ M) (stepc : StepConst Λ M) (odist : OfLatDist Λ M) (eval : LatEval Λ M)
    (up : FinUpper Λ M) (fib : FibreOfLat Λ M) (ev : EvLip Λ M) (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) :
    phiLat s z x ≤ conePairing (L2Filtration.ofLatticeElement (x.1 s)) z := by
  have cont : Continuous fun ξ : submonoidEnd Λ M => conePairing (ξ.ringHomBound s) z := by
    have e : Continuous fun ξ : submonoidEnd Λ M => ξ.ringHomBound s :=
      (LipschitzWith.mk_one fun ξ η => ev ξ η s).continuous
    unfold conePairing radius; fun_prop
  rw [← fib]
  refine latClosure_of dense stepc (seqCont_of_sqrt (radius z) (phiLat_lip s z))
    (seqCont_ofLat odist (g := fun ξ => conePairing (ξ.ringHomBound s) z) cont) (fun x f c e => ?_) x
  have := up c f s z
  rwa [e, eval, pairing_comm_of] at this

/-- Monotonicity of the lattice weight in the data [`submonoidEnd_2.subBound_11`]. -/
def MonoZ (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (s : OnePoint K) {x y : submonoidEnd_2 Λ M}, y ≤ x → ∀ {z z' : M.F}, (∀ a, z.step a ≤ z'.step a) →
    phiLat s z x - phiLat s z y ≤
      phiLat s z' x - phiLat s z' y

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.measurableGtStep`]: `a ↦ Φ(z, ξ_a)` is a difference of antitone functions,
given any `w` above both `z` and `0`. -/
theorem measurable_of (mono : MonoZ Λ M) (zero : LatZero Λ M) (ξ : submonoidEnd Λ M) (s : OnePoint K) (z w : M.F)
    (hz : ∀ a, z.step a ≤ w.step a) (h0 : ∀ a, (0 : M.F).step a ≤ w.step a) :
    Measurable fun a => phiLat s z (ξ.step a) := by
  have anti : ∀ {y y' : M.F}, (∀ a, y.step a ≤ y'.step a) → Measurable fun a =>
      phiLat s y' (ξ.step a) - phiLat s y (ξ.step a) :=
    fun h => Antitone.measurable fun a b hab => by linarith [mono s (ξ.anti hab) h]
  have := (anti h0).sub (anti hz)
  convert this using 1
  funext a
  simp only [Pi.sub_apply]
  rw [zero s (ξ.step a)]
  ring

end Lattice

/-! ## Layer 3: the integral of the parabolic weight (dominated convergence in the data) -/
section Integral
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`L2Filtration.integrableStep`] (Mathlib only): a measurable step integrand sandwiched between two
integrable ones is integrable. -/
theorem integrableStep_of {L : Type*} [CompleteRankLattice L] {χ : L → ℝ} {x : L2Filtration L} {lo hi : ℝ → ℝ}
    (meas : Measurable fun a => χ (x.step a)) (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0) (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) :
    Integrable (L2Filtration.stepInProof_9 χ x) :=
  integrable_of_le_of_le (meas.sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)).aestronglyMeasurable
    (.of_forall fun a => sub_le_sub_right (le a).1 _) (.of_forall fun a => sub_le_sub_right (le a).2 _) hlo hhi

/-- The integral form of the point term for an integrable integrand [`L2Filtration.stepIdentity_30`]. -/
def IntForm (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (s : OnePoint K) (z : M.F) (ξ : submonoidEnd Λ M),
    Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ) →
      phiCone s z ξ = ∫ a, L2Filtration.stepInProof_9 (phiLat s z) ξ a

/-- **Ours** [release private `stepSubmonoidEnd`]: for `z₁ ≤ z ≤ z₂` the integrand at `z` is dominated by those at
`z₁, z₂`. -/
theorem dominate_of (mono : MonoZ Λ M) (bot : ∀ (s : OnePoint K) (z : M.F), phiLat s z (⊥ : submonoidEnd_2 Λ M) = 0)
    (ξ : submonoidEnd Λ M) (s : OnePoint K) {z₁ z z₂ : M.F} (h₁ : ∀ a, z₁.step a ≤ z.step a) (h₂ : ∀ a, z.step a ≤ z₂.step a) (a : ℝ) :
    |L2Filtration.stepInProof_9 (phiLat s z) ξ a| ≤
      |L2Filtration.stepInProof_9 (phiLat s z₁) ξ a| +
        |L2Filtration.stepInProof_9 (phiLat s z₂) ξ a| := by
  simp only [L2Filtration.stepInProof_9]
  split_ifs
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)) |>.trans_eq (add_comm _ _)
    · linarith [mono s (le_top : ξ.step a ≤ ⊤) h₂]
    · linarith [mono s (le_top : ξ.step a ≤ ⊤) h₁]
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [bot, sub_zero] using mono s (bot_le : ⊥ ≤ ξ.step a) h₁
    · simpa only [bot, sub_zero] using mono s (bot_le : ⊥ ≤ ξ.step a) h₂

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.tendstoGtAtTop_13`]: truncating the data converges in the point term,
by dominated convergence (Mathlib). -/
theorem truncLim_of (form : IntForm Λ M) (mono : MonoZ Λ M)
    (bot : ∀ (s : OnePoint K) (z : M.F), phiLat s z (⊥ : submonoidEnd_2 Λ M) = 0)
    (int : ∀ (s : OnePoint K) (z : M.F) (ξ : submonoidEnd Λ M), Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ))
    (contZ : ∀ (s : OnePoint K) (x : submonoidEnd_2 Λ M), Continuous fun z : M.F => phiLat s z x)
    (tto : TruncTo M) (lo hi : M.F → M.F) (icc : ∀ (A : ℝ≥0) (z : M.F) (a : ℝ),
      (lo z).step a ≤ (L2Filtration.truncate A z).step a ∧ (L2Filtration.truncate A z).step a ≤ (hi z).step a) :
    TruncLim Λ M := fun ξ s z => by
  simp only [form s _ ξ (int s _ ξ)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun A => (int s _ ξ).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => dominate_of mono bot ξ s (fun a => (icc A z a).1) (fun a => (icc A z a).2) a)
    ((int s (lo z) ξ).abs.add (int s (hi z) ξ).abs) (.of_forall fun a => ?_)
  have lim : ∀ x : submonoidEnd_2 Λ M, Tendsto (fun A : ℝ≥0 => phiLat s (L2Filtration.truncate A z) x)
      atTop (𝓝 (phiLat s z x)) := fun x => ((contZ s x).tendsto z).comp (tto z)
  simp only [L2Filtration.stepInProof_9]
  split_ifs
  exacts [(lim _).sub (lim _), (lim _).sub_const 0]

end Integral

section Integrable
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- The pairing integrands are integrable [`L2Filtration.integrableGtStep_2`, at the two lattices used]. -/
def IntPair (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  (∀ (ξ : submonoidEnd Λ M) (z : M.F), Integrable fun a => conePairing (L2Filtration.ofLatticeElement (ξ.step a))
      (submonoidEnd.coeffEqSupport Λ z) - if a ≤ 0 then (submonoidEnd.coeffEqSupport Λ z).firstMoment else 0) ∧
  ∀ (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F), Integrable fun a =>
    conePairing (L2Filtration.ofLatticeElement ((ξ.ringHomBound s).step a)) z - if a ≤ 0 then z.firstMoment else 0

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.integrableStep_2`]: the integrand of the point term is integrable, being
measurable and sandwiched between the generic-fibre and the special-fibre pairing integrands. -/
theorem integrable_of (mono : MonoZ Λ M) (zero : LatZero Λ M)
    (upper : ∀ z : M.F, ∃ w : M.F, (∀ a, z.step a ≤ w.step a) ∧ ∀ a, (0 : M.F).step a ≤ w.step a)
    (lower : ∀ (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M),
      conePairing (L2Filtration.ofLatticeElement x) (submonoidEnd.coeffEqSupport Λ z) ≤ phiLat s z x)
    (upperS : ∀ (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M),
      phiLat s z x ≤ conePairing (L2Filtration.ofLatticeElement (x.1 s)) z)
    (pairs : IntPair Λ M) (moment : ∀ z : M.F, (submonoidEnd.coeffEqSupport Λ z).firstMoment = z.firstMoment)
    (top : ∀ (s : OnePoint K) (z : M.F), phiLat s z (⊤ : submonoidEnd_2 Λ M) = z.firstMoment)
    (fibStep : ∀ (ξ : submonoidEnd Λ M) (s : OnePoint K) (a : ℝ), (ξ.ringHomBound s).step a = (ξ.step a).1 s)
    (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ) := by
  obtain ⟨w, hz, h0⟩ := upper z
  refine integrableStep_of (measurable_of mono zero ξ s z w hz h0) (lo := fun a => conePairing
      (L2Filtration.ofLatticeElement (ξ.step a)) (submonoidEnd.coeffEqSupport Λ z))
    (hi := fun a => conePairing (L2Filtration.ofLatticeElement ((ξ.step a).1 s)) z) ?_ ?_
    fun a => ⟨lower s z _, upperS s z _⟩
  · simpa only [top, moment] using pairs.1 ξ z
  · simpa only [top, fibStep] using pairs.2 ξ s z

/-- The level-0 one-sided bound at `toZeroMatrix t` [`SaturatedFiltration.subLeDist`]. -/
def SatLeft (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (t : OnePoint K) (c : SaturatedFiltration M) (z z' : M.F),
    c.isIntegralToSubring (toZeroMatrix t) z - c.isIntegralToSubring (toZeroMatrix t) z' ≤ dist z z' * √(c.limUnderCofinite c)

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.subLeDist_17`]. -/
theorem finLeftLip_of (resc : Rescale Λ M) (pair : PairEq Λ M) (sat : SatLeft M) : FinLeftLip Λ M := by
  intro c f s z z'
  have Q : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (qpos_of Λ f)
  have h := sat (Λ.down f s) c (Λ.Q f • z) (Λ.Q f • z')
  have r : √(c.limUnderCofinite c) = radius (c.submonoidEnd_3 Λ f) := by
    rw [← pair c c f, show conePairing (c.submonoidEnd_3 Λ f) (c.submonoidEnd_3 Λ f) = radius (c.submonoidEnd_3 Λ f) ^ 2 by
      simp [conePairing]]
    exact Real.sqrt_sq dist_nonneg
  rw [RadialMetricAction.dist_smul_eq_mul, r] at h
  rw [resc, resc, div_sub_div_same, div_le_iff₀ Q]
  linarith

end Integrable

/-! ## Layer 3: continuity of the point term for truncated data (`continuousInProof_16`) -/
section Trunc
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- Integrated degrees of `C·rd`-Lipschitz lattice functions are Lipschitz on L²-filtrations
[`L2Filtration.subLeDist_25`, with `K₀ = √(totalRank)`]. -/
def IntLip (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∃ K₀ : ℝ, ∀ (χ : submonoidEnd_2 Λ M → ℝ) (C : ℝ) (x y : submonoidEnd Λ M), 0 ≤ C →
    (∀ S T, χ S - χ T ≤ C * rankDistance S T) → Integrable (L2Filtration.stepInProof_9 χ x) →
      Integrable (L2Filtration.stepInProof_9 χ y) →
        L2Filtration.integratedDegree χ x - L2Filtration.integratedDegree χ y ≤ C * K₀ * dist x y

/-- **Ours** [`RealValuedLattice.subLeMul_3`]: a function with `|χ S − χ T| ≤ C·(val S − val T)` on comparable pairs is
`C·rd`-Lipschitz (through `S ⊓ T`). -/
theorem subLeMul_of {L : Type*} [Lattice L] [RealValuedLattice L] {χ : L → ℝ} {C : ℝ}
    (h : ∀ S T : L, T ≤ S → |χ S - χ T| ≤ C * (val S - val T)) (S T : L) : χ S - χ T ≤ C * rankDistance S T := by
  have h₁ := (abs_le.1 (h S (S ⊓ T) inf_le_left)).2
  have h₂ := (abs_le.1 (h T (S ⊓ T) inf_le_right)).1
  rw [rank_eq_of]
  linarith

/-- **Ours** [release private `submonoidEndConst`]: for data with steps in `[−R, R]` the lattice weight has slope at
most `R` in the rank, by monotonicity in the data between the constants `−R` and `R`. -/
theorem latConstLip_of (mono : MonoZ Λ M)
    (latConst : ∀ (s : OnePoint K) (c : ℝ) (x : submonoidEnd_2 Λ M),
      phiLat s (L2Filtration.const c : M.F) x = c * val x)
    (constStep : ∀ c a : ℝ, (L2Filtration.const c : M.F).step a = if a ≤ c then ⊤ else ⊥)
    {z : M.F} {R : ℝ} (hz : z.LowStepFtopData R) (s : OnePoint K) (x y : submonoidEnd_2 Λ M) (h : y ≤ x) :
    |phiLat s z x - phiLat s z y| ≤ R * (val x - val y) := by
  have low := mono s h (z := L2Filtration.const (-R)) (z' := z) fun a => by
    rw [constStep]
    split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have high := mono s h (z := z) (z' := L2Filtration.const R) fun a => by
    rw [constStep]
    split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  rw [latConst, latConst] at low high
  rw [abs_le]
  constructor <;> linarith

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.continuousInProof_16`]: for truncated data the point term is Lipschitz on
the cone with the crude constant `A·K₀`. -/
theorem truncCont_of (ilip : IntLip Λ M) (mono : MonoZ Λ M)
    (latConst : ∀ (s : OnePoint K) (c : ℝ) (x : submonoidEnd_2 Λ M),
      phiLat s (L2Filtration.const c : M.F) x = c * val x)
    (constStep : ∀ c a : ℝ, (L2Filtration.const c : M.F).step a = if a ≤ c then ⊤ else ⊥)
    (tb : ∀ (A : ℝ≥0) (z : M.F), (L2Filtration.truncate A z).LowStepFtopData A)
    (int : ∀ (s : OnePoint K) (z : M.F) (ξ : submonoidEnd Λ M), Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ)) :
    TruncCont Λ M := fun s z A => by
  obtain ⟨K₀, hK⟩ := ilip
  refine (LipschitzWith.of_le_add_mul' (A * K₀) fun ξ η => ?_).continuous
  have := hK (phiLat s (L2Filtration.truncate A z)) A ξ η A.coe_nonneg
    (subLeMul_of (latConstLip_of mono latConst constStep (tb A z) s)) (int s _ ξ) (int s _ η)
  simp only [phiCone]
  linarith

end Trunc

/-! ## Layer 1b: the finite-level sandwich bounds, from level 0 by rescaling -/
section FiniteSandwich
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- Pairing is homogeneous [`RadialMetricAction.matrixIdentity_4`]. -/
def PairSmul (X : Type*) [MetricSpace X] [RadialMetricAction X] : Prop :=
  ∀ (a : ℝ≥0) (x y : X), conePairing (a • x) y = a * conePairing x y

/-- The level-0 upper bound by the special fibre [`SaturatedFiltration.matrixBound_3`]. -/
def SatUpper (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (t : OnePoint K) (c : SaturatedFiltration M) (z : M.F),
    c.isIntegralToSubring (toZeroMatrix t) z ≤ conePairing z (c.fiber (onePointMatrix (toZeroMatrix t)))

/-- The special fibre of `c` at the moved point is the fibre of `c_f` [release `negOneSmulNegNeZeroEq` +
`SaturatedFiltration.matrixTendstoNhdsUniqueEq`]. -/
def FibreMatch (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (c : SaturatedFiltration M) (f : ℕ) (s : OnePoint K),
    c.fiber (onePointMatrix (toZeroMatrix (Λ.down f s))) = (c.submonoidEnd_3 Λ f).ringHomBound s

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.matrixBound_46`]. -/
theorem finUpper_of (resc : Rescale Λ M) (sat : SatUpper M) (fm : FibreMatch Λ M) (ps : PairSmul M.F) : FinUpper Λ M := by
  intro c f s z
  have Q : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (qpos_of Λ f)
  have h := sat (Λ.down f s) c (Λ.Q f • z)
  rw [fm, ps] at h
  rw [resc, div_le_iff₀ Q]
  linarith

/-- The level-0 superadditivity [`SaturatedFiltration.addBound_8`]. -/
def SatSuper (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (t : OnePoint K) (c : SaturatedFiltration M) (z z' : M.F) {r : ℝ},
    Tendsto (fun v : OnePoint K => conePairing z' (c.fiber (homogeneousCoords v))) cofinite (𝓝 r) →
      c.isIntegralToSubring (toZeroMatrix t) z + r ≤ c.isIntegralToSubring (toZeroMatrix t) (z ⊞₂ z')

/-- The generic-fibre pairing is the pairing with the constant filtration [release private `tendstoGtMatrix_22`]. -/
def CofLim (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (c : SaturatedFiltration M) (f : ℕ) (z : M.F),
    Tendsto (fun v : OnePoint K => conePairing z (c.fiber (homogeneousCoords v))) cofinite
      (𝓝 (conePairing (submonoidEnd.coeffEqSupport Λ z) (c.submonoidEnd_3 Λ f)))

/-- **Ours** [`OfLeAddMulLipschitzWithTheory.piFiniteIccLe`]. -/
theorem finSuper_of (resc : Rescale Λ M) (sat : SatSuper M) (cof : CofLim Λ M)
    (box : ∀ (a : ℝ≥0) (z z' : M.F), a • (z ⊞₂ z') = a • z ⊞₂ a • z')
    (coeff : ∀ (a : ℝ≥0) (z : M.F), submonoidEnd.coeffEqSupport Λ (a • z) = a • submonoidEnd.coeffEqSupport Λ z)
    (ps : PairSmul (submonoidEnd Λ M)) : FinSuper Λ M := by
  intro c f s z z'
  have Q : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (qpos_of Λ f)
  have h := sat (Λ.down f s) c (Λ.Q f • z) (Λ.Q f • z') (cof c f _)
  rw [← box, coeff, ps] at h
  rw [resc, resc, div_add' _ _ _ Q.ne', div_le_div_iff_of_pos_right Q]
  linarith

end FiniteSandwich
/-! ## Part 2: the compatibility `subLeGen`, layer by layer -/
section SubLeGen
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

end SubLeGen

/-! ## Imported versions: release leaves plugged in (Φ'-leaves by the transfer Φ' = Φ) -/
section Imported
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

-- leaves that do not mention the weight (as in round 7)
theorem lifts_imported : Lifts Λ M := fun h hfg => by
  obtain ⟨𝔠, hc, e, -, w⟩ := BiSupAddNonemptyIoiTheory.exists_liftImpl (Λ := Λ) h hfg
  exact ⟨𝔠, hc, e, w⟩
theorem satFamLip_imported : SatFamLip M := fun t 𝔞 𝔟 ha hb z =>
  SaturatedFamily.subLeMatrix (BiSupAddNonemptyIoiTheory.matrixNeZero_4 t) 𝔞 𝔟 ha hb z
theorem latDense_imported : LatDense Λ M := fun x _ hε => by
  obtain ⟨f, 𝔟, -, hb, -, h, -⟩ := submonoidEnd_2.genBound_4 x x hε
  exact ⟨f, 𝔟, hb, h⟩
theorem pairEq_imported : PairEq Λ M := fun c c' f => SaturatedFiltration.matrixIdentity_123 c c' f
theorem qLim_imported : QLim M := fun c _ hg z z' => c.tendstoGtAtTop_33 hg z z'
theorem jetGram_imported : JetGram M := fun hg c c' q =>
  ⟨SaturatedFiltration.powEqMul_10 hg c q, SaturatedFiltration.mulLeMatrix_7 hg c c' q⟩
theorem satMixed_imported_deep : SatMixed M := fun t c c' z z' =>
  satMixed_of qLim_imported quad_imported scale_imported jetGram_imported (BiSupAddNonemptyIoiTheory.matrixNeZero_4 t) c c' z z'
theorem evDense_imported : EvDense Λ M := fun ξ _ hε => MonotoneOnToRealTheory.distBound_134 ξ hε
theorem finStepApprox_imported : FinStepApprox Λ M := fun ξ _ hε => MonotoneOnToRealTheory.existsIsAlgebraicEval ξ hε
theorem finStepLevel_imported : FinStepLevel Λ M := fun _ fin hy _ hε =>
  (MonotoneOnToRealTheory.distLeAdd_34 fin hy hε).mono fun _ ⟨c, h, _⟩ => ⟨c, h⟩
theorem truncTo_imported : TruncTo M := fun z => L2Filtration.tendstoGeAtTop z
theorem stepConst_imported : StepConst Λ M := fun 𝔟 h f =>
  ⟨OfLeAddMulLipschitzWithTheory.stepConst 𝔟 h, OfLeAddMulLipschitzWithTheory.stepConstEqSubmonoidEnd 𝔟 h f⟩
theorem ofLatDist_imported : OfLatDist Λ M := fun x y => L2Filtration.distIdentity_19 x y
theorem satLeft_imported : SatLeft M := fun t c z z' =>
  SaturatedFiltration.subLeDist (BiSupAddNonemptyIoiTheory.matrixNeZero_4 t) c z z'
theorem fibreOfLat_imported : FibreOfLat Λ M := fun _ _ => L2Filtration.stepIdentityApplyIteEq ..
theorem evLip_imported : EvLip Λ M := fun ξ η s => submonoidEnd.distBound_21 ξ η s
theorem intPair_imported : IntPair Λ M :=
  ⟨fun ξ z => L2Filtration.integrableGtStep_2 ξ (submonoidEnd.coeffEqSupport Λ z),
    fun ξ s z => L2Filtration.integrableGtStep_2 (ξ.ringHomBound s) z⟩
theorem intLip_imported : IntLip Λ M :=
  ⟨√(totalRank (submonoidEnd_2 Λ M)), fun _ _ _ _ hC h hx hy => L2Filtration.subLeDist_25 hC h hx hy⟩
theorem cofLim_imported : CofLim Λ M := fun c f z => by
  have := (submonoidEnd.tendstoGtMatrix (submonoidEnd.coeffEqSupport Λ z) (c.submonoidEnd_3 Λ f)).comp
    (Function.LeftInverse.injective (Λ.sIdentity_7 f)).tendsto_cofinite
  simpa only [Function.comp_def, submonoidEnd.zIdentity_3, SaturatedFiltration.matrixTendstoNhdsUniqueEq, Λ.sIdentity_7] using this

/-- **Ours, with Φ'**: the integral form needs no transfer (a generic fact about integrated degrees). -/
theorem intForm_imported : IntForm Λ M := fun _ _ _ h => L2Filtration.stepIdentity_30 h

-- the compatibility: release `subLeGen`, or ours with release leaves
theorem compat_imported : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  fun s z _ _ _ _ ha hb => BiSupAddNonemptyIoiTheory.subLeGen ha hb s z
theorem compat_own : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_of pullFin_imported pullFib_imported pullWeight_imported famQLim_imported quad_imported scale_imported
    oneStepPair_imported jetRank_imported meetLe_imported toZeroDet_imported genLattice_imported
/-- `subLeGen` itself, ours with release leaves plugged in (same statement as the release). -/
theorem subLeGen_own {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  compat_own s z f g 𝔞 𝔟 ha hb
/-- `subLeGen` with only the lifting and the same-level glue ours (round 7's split). -/
theorem subLeGen_r7 {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤
      radius z * √(rankDistance (submonoidEnd_2.gen Λ f 𝔞 ha) (submonoidEnd_2.gen Λ g 𝔟 hb)) :=
  genCompat_of s z lifts_imported (sameLevel_of s z satFamLip_imported genLattice_imported) f g 𝔞 𝔟 ha hb
/-- The level-0 family bound, ours with release leaves. -/
theorem famLip_own {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔞 𝔟 : SaturatedFamily M) (z : M.F) :
    𝔞.isIntegralToSubring g z - 𝔟.isIntegralToSubring g z ≤ radius z * √(𝔞.rank + 𝔟.rank - 2 * (𝔞.degreeOfLeN 𝔟).rank) :=
  famLip_of famQLim_imported quad_imported scale_imported oneStepPair_imported jetRank_imported meetLe_imported hg 𝔞 𝔟 z
theorem lifts_own : Lifts Λ M := lifts_of pullFin_imported pullFib_imported pullWeight_imported

theorem latEq_imported : LatEq Λ M := latEq_of compat_imported latDense_imported
theorem latEq_own : LatEq Λ M := latEq_of compat_own latDense_imported
/-- Φ' = Φ with release leaves (statement: the function equality). -/
theorem phiLat_eq_imported (s : OnePoint K) (z : M.F) : phiLat (Λ := Λ) (M := M) s z = submonoidEnd_2.isIntegralToSubring s z := by
  have e : (phiLat : OnePoint K → M.F → submonoidEnd_2 Λ M → ℝ) = submonoidEnd_2.isIntegralToSubring := latEq_own
  rw [e]

-- Φ'-leaves, transferred from the release's Φ-leaves through `E : LatEq`
theorem rescale_tr (E : LatEq Λ M) : Rescale Λ M := by
  have e : (phiCone : OnePoint K → M.F → submonoidEnd Λ M → ℝ) = submonoidEnd.isIntegralToSubring := coneEq_of E
  unfold Rescale; rw [e]; exact fun c f s z => SaturatedFiltration.constSubmonoidEndEq c f s z
theorem truncCont_tr (E : LatEq Λ M) : TruncCont Λ M := by
  have e : (phiCone : OnePoint K → M.F → submonoidEnd Λ M → ℝ) = submonoidEnd.isIntegralToSubring := coneEq_of E
  unfold TruncCont; rw [e]; exact fun s z A => OfLeAddMulLipschitzWithTheory.continuousInProof_16 s z A
theorem zeroData_tr (E : LatEq Λ M) : ZeroData Λ M := by
  have e : (phiCone : OnePoint K → M.F → submonoidEnd Λ M → ℝ) = submonoidEnd.isIntegralToSubring := coneEq_of E
  unfold ZeroData; rw [e]; exact fun s ξ => OfLeAddMulLipschitzWithTheory.valueEqZero_29 ξ s
theorem oneStep_tr (E : LatEq Λ M) : OneStep Λ M := by
  have e : (phiCone : OnePoint K → M.F → submonoidEnd Λ M → ℝ) = submonoidEnd.isIntegralToSubring := coneEq_of E
  unfold OneStep; rw [e]; exact fun ξ η s z => submonoidEnd.matrixIdentity_252 ξ η s z
theorem latEval_tr (E : LatEq Λ M) : LatEval Λ M := by
  have e : (phiCone : OnePoint K → M.F → submonoidEnd Λ M → ℝ) = submonoidEnd.isIntegralToSubring := coneEq_of E
  have e' : (phiLat : OnePoint K → M.F → submonoidEnd_2 Λ M → ℝ) = submonoidEnd_2.isIntegralToSubring := E
  unfold LatEval; rw [e, e']; exact fun s z x => OfLeAddMulLipschitzWithTheory.submonoidEndIdentity s z x
theorem latZero_tr (E : LatEq Λ M) : LatZero Λ M := by
  have e' : (phiLat : OnePoint K → M.F → submonoidEnd_2 Λ M → ℝ) = submonoidEnd_2.isIntegralToSubring := E
  unfold LatZero; rw [e']; exact fun s x => submonoidEnd_2.isConstructibleMemAsIdeal s x
theorem monoZ_tr (E : LatEq Λ M) : MonoZ Λ M := by
  have e' : (phiLat : OnePoint K → M.F → submonoidEnd_2 Λ M → ℝ) = submonoidEnd_2.isIntegralToSubring := E
  unfold MonoZ; rw [e']; exact fun s _ _ h _ _ hz => submonoidEnd_2.subBound_11 s h hz
theorem top_tr (E : LatEq Λ M) (s : OnePoint K) (z : M.F) : phiLat s z (⊤ : submonoidEnd_2 Λ M) = z.firstMoment := by
  have e' : (phiLat : OnePoint K → M.F → submonoidEnd_2 Λ M → ℝ) = submonoidEnd_2.isIntegralToSubring := E
  rw [e']; exact OfLeAddMulLipschitzWithTheory.submonoidEndIdentity_2 s z
theorem bot_tr (E : LatEq Λ M) (s : OnePoint K) (z : M.F) : phiLat s z (⊥ : submonoidEnd_2 Λ M) = 0 := by
  have e' : (phiLat : OnePoint K → M.F → submonoidEnd_2 Λ M → ℝ) = submonoidEnd_2.isIntegralToSubring := E
  rw [e']; exact OfLeAddMulLipschitzWithTheory.submonoidEndEqZero s z
theorem latConst_tr (E : LatEq Λ M) (s : OnePoint K) (c : ℝ) (x : submonoidEnd_2 Λ M) :
    phiLat s (L2Filtration.const c : M.F) x = c * val x := by
  have e' : (phiLat : OnePoint K → M.F → submonoidEnd_2 Λ M → ℝ) = submonoidEnd_2.isIntegralToSubring := E
  rw [e', ← L2Filtration.natAbsEqConst, submonoidEnd_2.natAbsEqAdd_2, submonoidEnd_2.isConstructibleMemAsIdeal, zero_add]

-- the finite-level pieces from level 0 (round 7's deepest leaves), for Φ'
theorem finUpper_chain (E : LatEq Λ M) : FinUpper Λ M :=
  finUpper_of (rescale_tr E) (fun t c z => SaturatedFiltration.matrixBound_3 (BiSupAddNonemptyIoiTheory.matrixNeZero_4 t) c z)
    (fun c f s => (LeOfTendstoOfTendstoSqueezeZeroTheory.negOneSmulNegNeZeroEq c _).trans
      (SaturatedFiltration.matrixTendstoNhdsUniqueEq c f s).symm)
    fun a x y => RadialMetricAction.matrixIdentity_4 a x y
theorem finSuper_chain (E : LatEq Λ M) : FinSuper Λ M :=
  finSuper_of (rescale_tr E)
    (fun t c z z' _ hr => SaturatedFiltration.addBound_8 (BiSupAddNonemptyIoiTheory.matrixNeZero_4 t) c z z' hr)
    cofLim_imported (fun a z z' => RadialMetricAction.boxIdentity a z z')
    (fun a z => submonoidEnd.matrixLintegralCongrEq z a) fun a x y => RadialMetricAction.matrixIdentity_4 a x y
theorem integrable_chain (E : LatEq Λ M) (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ) :=
  integrable_of (monoZ_tr E) (latZero_tr E) (fun z => ⟨z ⊔ 0, fun a => (le_sup_left : z ≤ z ⊔ 0) a,
      fun a => (le_sup_right : 0 ≤ z ⊔ 0) a⟩)
    (lowerSandwich_of latDense_imported stepConst_imported ofLatDist_imported (latEval_tr E) (finSuper_chain E)
      (latZero_tr E) RadialMetricAction.xIdentity)
    (upperSandwich_of latDense_imported stepConst_imported ofLatDist_imported (latEval_tr E) (finUpper_chain E)
      fibreOfLat_imported evLip_imported)
    intPair_imported (fun z => L2Filtration.measurableSndEq ..) (top_tr E) (fun _ _ _ => rfl) ξ s z

theorem densePairs_chain : DensePairs Λ M := densePairs_of (evDense_of finStepApprox_imported finStepLevel_imported)
theorem finMixed_chain (E : LatEq Λ M) : FiniteMixedLip Λ M :=
  finiteMixedLip_of (rescale_tr E) pairEq_imported satMixed_imported_deep
theorem truncLim_chain (E : LatEq Λ M) : TruncLim Λ M :=
  truncLim_of intForm_imported (monoZ_tr E) (bot_tr E) (fun s z ξ => integrable_chain E ξ s z)
    (latContZ_of latDense_imported stepConst_imported ofLatDist_imported (latEval_tr E)
      (finLeftLip_of (rescale_tr E) pairEq_imported satLeft_imported))
    truncTo_imported (fun z => z ⊓ 0) (fun z => z ⊔ 0)
    fun A z a => ⟨(L2Filtration.iccMembership_6 A z).1 a, (L2Filtration.iccMembership_6 A z).2 a⟩
theorem truncCont_chain (E : LatEq Λ M) : TruncCont Λ M :=
  truncCont_of intLip_imported (monoZ_tr E) (latConst_tr E) (fun c a => L2Filtration.constEqBot c a)
    (fun A z => L2Filtration.lowIteEqLeft z A) fun s z ξ => integrable_chain E ξ s z
theorem rightLip_chain (E : LatEq Λ M) : RightLip Λ M := fun s z ξ η =>
  subLeDist_5_of (truncCont_chain E) (truncLim_chain E) truncTo_imported (zeroData_tr E) densePairs_chain (finMixed_chain E) ξ η s z

end Imported

/-! ## The round-7 statements, re-stated for Φ' -/
section Restated
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- [`OfLeAddMulLipschitzWithTheory.subLeDist_5` for Φ'] by direct transfer from the release (compatibility, density
explicit). -/
theorem phi_subLeDist_5_tr (compat : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z) (dense : LatDense Λ M)
    (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) : phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η := by
  have e : (phiCone : OnePoint K → M.F → submonoidEnd Λ M → ℝ) = submonoidEnd.isIntegralToSubring :=
    coneEq_of (latEq_of compat dense)
  rw [e]; exact OfLeAddMulLipschitzWithTheory.subLeDist_5 ξ η s z

/-- [`OfLeAddMulLipschitzWithTheory.subLeDist_5` for Φ'], release leaves plugged in at round 7's deepest level, and our
own `subLeGen` (`compat_own`) for the transfer. -/
theorem phi_subLeDist_5 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  rightLip_chain latEq_own s z ξ η

/-- Same, with the release `subLeGen` for the transfer. -/
theorem phi_subLeDist_5_rel (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  rightLip_chain latEq_imported s z ξ η

/-- [`submonoidEnd.subLeDist_7` for Φ']. -/
theorem phi_subLeDist_7 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  subLeDist_7_of (rightLip_chain latEq_own) densePairs_chain (finMixed_chain latEq_own) ξ η s z z'

theorem phi_subLeDist_7_tr (compat : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z) (dense : LatDense Λ M)
    (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η := by
  have e : (phiCone : OnePoint K → M.F → submonoidEnd Λ M → ℝ) = submonoidEnd.isIntegralToSubring :=
    coneEq_of (latEq_of compat dense)
  rw [e]; exact submonoidEnd.subLeDist_7 ξ η s z z'

/-- [`OfLeAddMulLipschitzWithTheory.subLeDist_14` for Φ']. -/
theorem phi_subLeDist_14 (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) :=
  subLeDist_14_of (rescale_tr latEq_own) pairEq_imported satMixed_imported_deep c c' f s z z'

/-- [`submonoidEnd.isAdmissibleEqRange`]: the statement does not mention the weight; unchanged. -/
theorem phi_isAdmissibleEqRange (ξ η : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ dist η (c'.submonoidEnd_3 Λ f) ≤ ε :=
  isAdmissibleEqRange_of (evDense_of finStepApprox_imported finStepLevel_imported) ξ η hε f₀

/-- [`LeOfTendstoOfTendstoSqueezeZeroTheory.matrixIdentity_709` for Φ']. -/
theorem phi_matrixIdentity_709 (f : ℕ) (ξ η : submonoidEnd Λ M) (s : OnePoint K) (x : M.F) :
    conePairing (submonoidEnd.valuationBound_3^[f] ξ) (submonoidEnd.valuationBound_3^[f] η) = conePairing ξ η ∧
      (submonoidEnd.valuationBound_3^[f] ξ).matrixInProof_16 = Λ.Q f * ξ.matrixInProof_16 ∧
      phiCone s (Λ.Q f • x) (submonoidEnd.valuationBound_3^[f] ξ) = Λ.Q f * phiCone (Λ.up f s) x ξ :=
  matrixIdentity_709_of (oneStep_tr latEq_own) f ξ η s x

end Restated

end OwnAbc.S07R16Meet

/-! # Round 14: the level-0 saturated-filtration facts under the parabolic Lipschitz calculus

Plain math: `research/step7-core/round14/level0-memo.md`. Notation: `S_q c = c.supportMemIdeal g hg q` (jet module of a
saturated filtration), `Z_q z = subInProof_25 z q` (diagonal shifted jets), `J_q(𝔟, z) = 𝔟.matrixInProof_209 g z q`
(family jet pairing `⟨Z_q z, 1_{S_q 𝔟}⟩ − ⟨Z_q 0, 1_{S_q 𝔟}⟩`), `Φ_c(g, z) = c.isIntegralToSubring g z`
(`= ∫ (Φ_{c_a}(g, z) − [a < 0] m(z)) da` by definition, `m` = first moment). -/
namespace OwnAbc.S07R16Meet
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms
  RealValuedLattice

/-! ## Step functions of the step variable (Mathlib only) -/
section StepFn
variable {α : Type*} [PartialOrder α] {s : ℝ → α}

/-- **Ours** (Mathlib only) [`measurableGt_15`]: a function of an antitone finite-range step map is measurable (each
fibre is an interval). -/
theorem stepMeas14_of (anti : Antitone s) (fin : (Set.range s).Finite) {β : Type*} [MeasurableSpace β] (χ : α → β) :
    Measurable fun a => χ (s a) := fun t _ => by
  have : (fun a => χ (s a)) ⁻¹' t = ⋃ S ∈ Set.range s ∩ χ ⁻¹' t, s ⁻¹' {S} := by ext; simp
  rw [this]
  exact (fin.subset Set.inter_subset_left).measurableSet_biUnion fun S _ =>
    (Set.ordConnected_singleton.preimage_anti anti).measurableSet

/-- **Ours** (Mathlib only) [`integrableGtSub`, `MonotoneOnToRealTheory.integrableGtStep_4`]: the integrand of an
integrated degree along an antitone finite-range step map, constant `T` far left and `B` far right with `χ B = 0`, is
integrable (bounded, supported on a compact interval). -/
theorem stepInt14_of (anti : Antitone s) (fin : (Set.range s).Finite) {T B : α} {lo hi : ℝ}
    (low : ∀ a ≤ lo, s a = T) (high : ∀ a ≥ hi, s a = B) (χ : α → ℝ) (h₀ : χ B = 0) :
    Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun S => |χ S|).bddAbove
  have meas : Measurable fun a => χ (s a) - if a ≤ 0 then χ T else 0 :=
    (stepMeas14_of anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have bounded : IntegrableOn (fun a => χ (s a) - if a ≤ 0 then χ T else 0) (Set.Icc (min lo 0) (max hi 1)) :=
    Measure.integrableOn_of_bounded (M := C + |χ T|) measure_Icc_lt_top.ne meas.aestronglyMeasurable
      (.of_forall fun a => (abs_sub _ _).trans
        (add_le_add (hC ⟨_, Set.mem_range_self a, rfl⟩) (by split_ifs <;> simp)))
  refine bounded.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [not_le, lt_min_iff] at h
    rw [low a h.1.le, if_pos h.2.le, sub_self]
  · rw [not_le, max_lt_iff] at h
    rw [high a h.1.le, if_neg (by linarith [h.2]), h₀, sub_self]

/-- **Ours** (Mathlib only): `[a ≤ 0]` and `[a < 0]` agree almost everywhere. -/
theorem iteSub14_ae (u : ℝ → ℝ) (r : ℝ) :
    (fun a : ℝ => u a - if a ≤ 0 then r else 0) =ᵐ[volume] fun a => u a - if a < 0 then r else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  have ha' : ¬ a = 0 := ha
  simp only [le_iff_lt_or_eq, ha', or_false]

/-- **Ours** (Mathlib only, the definition unfolded) [`L2Filtration.degIdentity_2`]. -/
theorem intDeg14_of {L : Type*} [CompleteRankLattice L] {deg : L → ℝ} {x : L2Filtration L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    L2Filtration.integratedDegree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, Set.compl_Ioi, L2Filtration.integratedDegree]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(Set.mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [Set.mem_Iic.1 ha]

/-- **Ours** (Mathlib only): `q·r/q → r`. -/
theorem qdiv14_of (r : ℝ) : Tendsto (fun q : ℕ => (q : ℝ) * r / q) atTop (𝓝 r) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [mul_div_cancel_left₀ _ (by positivity)]
end StepFn

/-! ## The hypotheses (release facts below the five targets) -/
section Level0Defs
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

variable (M) in
/-- The jet limit defining the filtration weight [`SaturatedFiltration.tendstoGtMatrix_2`]:
`(⟨Z_q z, S_q c⟩ − ⟨Z_q 0, S_q c⟩)/q → Φ_c(g, z)`. -/
def FiltLim : Prop := ∀ (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F),
  Tendsto (fun q : ℕ => (conePairing (subInProof_25 z q) (c.supportMemIdeal g hg q) -
    conePairing (subInProof_25 (0 : M.F) q) (c.supportMemIdeal g hg q)) / q) atTop (𝓝 (c.isIntegralToSubring g z))

variable (M) in
/-- The jet pairing of a filtration is the integral of the family jet pairings of its steps
[`SaturatedFiltration.integrableEqStep_2`]. -/
def FiltLayer : Prop := ∀ (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ),
  Integrable (fun a => (c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0) ∧
  conePairing (subInProof_25 z q) (c.supportMemIdeal g hg q) - conePairing (subInProof_25 (0 : M.F) q) (c.supportMemIdeal g hg q) =
    ∫ a, ((c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0)

variable (M) in
/-- Every family has rank at most the mass [`SaturatedFamily.monotoneLeTopLe`]. -/
def RankLeMass : Prop := ∀ 𝔟 : SaturatedFamily M, 𝔟.rank ≤ M.mass

variable (M) in
/-- Jet pairings of the constant families `⊤`, `⊥` [`SaturatedFamily.constEqMatrix_3` + `L2Filtration.topEqConst`,
`matrixEqMul`, `botEqZero`]. -/
def ConstJetTB : Prop := ∀ {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ),
  (SaturatedFamily.const (⊤ : M.Sub Unit)).matrixInProof_209 g z q = z.firstMoment * q ∧
    (SaturatedFamily.const (⊥ : M.Sub Unit)).matrixInProof_209 g z q = 0

variable (M) in
/-- The constant families `⊤`, `⊥` bound every family [`SaturatedFamily.constBound`, `constBound_2`]. -/
def ConstBounds : Prop := ∀ 𝔟 : SaturatedFamily M, 𝔟 ≤ SaturatedFamily.const ⊤ ∧ SaturatedFamily.const ⊥ ≤ 𝔟

variable (L : Type*) [CompleteRankLattice L] in
/-- The signed layer cake for the L² pairing [`L2Filtration.integrableEqStep`, `L2Filtration.integrableGtStep_2`]. -/
def LayerCake : Prop := ∀ x y : L2Filtration L,
  Integrable (fun a => conePairing (L2Filtration.ofLatticeElement (x.step a)) y - if a ≤ 0 then y.firstMoment else 0) ∧
  conePairing x y = ∫ a, (conePairing (L2Filtration.ofLatticeElement (x.step a)) y - if a ≤ 0 then y.firstMoment else 0)

variable (L : Type*) [CompleteRankLattice L] in
/-- Pairing with `1_⊤` is the first moment [`L2Filtration.topIdentity_3`]. -/
def TopPair : Prop := ∀ x : L2Filtration L, conePairing (L2Filtration.ofLatticeElement ⊤) x = x.firstMoment

variable (M) in
/-- The jet module of the constant family `⊤` is everything [`SaturatedFamily.constIdentity` + `subEqTop`]. -/
def JetTop : Prop := ∀ {g : Matrix (Fin 2) (Fin 2) K} (_ : g.det ≠ 0) (q : ℕ),
  (SaturatedFamily.const (⊤ : M.Sub Unit)).supportMemIdeal g q = ⊤

variable (M) in
/-- CAT(0) superadditivity of the pairing under `⊞` on the jet cones [`RadialMetricAction.matrixBound`]. -/
def JetSuper : Prop := ∀ (q : ℕ) (w x y : L2Filtration (M.Sub (Fin q))),
  conePairing w x + conePairing w y ≤ conePairing w (x ⊞₂ y)

variable (M) in
/-- The jets of `z ⊞ z'` are the jets of `z` boxed with the constant jet of `z'` [`distDistIdentityGt`]. -/
def JetBox : Prop := ∀ (z z' : M.F) (q : ℕ),
  subInProof_25 (z ⊞₂ z') q = subInProof_25 z q ⊞₂ subInProof_42 (fun _ : Fin q => z')

variable (M) in
/-- The jet module pairs with the constant jet of `z` at least `q` times the generic-fibre pairing
[`SaturatedFiltration.mulLeMatrix_5`]. -/
def JetGeneric : Prop := ∀ (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ},
  Tendsto (fun s : OnePoint K => conePairing z (c.fiber (homogeneousCoords s))) cofinite (𝓝 r) →
    ∀ q : ℕ, (q : ℝ) * r ≤ conePairing (c.supportMemIdeal g hg q) (subInProof_42 fun _ : Fin q => z)

variable (M) in
/-- The family weight is bounded by the special-fibre pairing [`SaturatedFamily.matrixBound_3`]. -/
def FamUpper : Prop := ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (_ : g.det ≠ 0) (z : M.F),
  𝔟.isIntegralToSubring g z ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z

variable (M) in
/-- The jet-level special-fibre bound `J_q(𝔟, z) ≤ q·⟨1_{𝔟(p)}, z⟩` [`SaturatedFamily.matrixBound_138`]. -/
def JetUpper : Prop := ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (_ : g.det ≠ 0) (z : M.F) (q : ℕ),
  𝔟.matrixInProof_209 g z q ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z * q

variable (M) in
/-- The weights of the constant families `⊤`, `⊥` [`SaturatedFamily.constEqMatrix_2` + `topIdentity_3`, `botEqZero`]. -/
def ConstW : Prop := ∀ {g : Matrix (Fin 2) (Fin 2) K} (_ : g.det ≠ 0) (z : M.F),
  (SaturatedFamily.const (⊤ : M.Sub Unit)).isIntegralToSubring g z = z.firstMoment ∧
    (SaturatedFamily.const (⊥ : M.Sub Unit)).isIntegralToSubring g z = 0

variable (Λ M) in
/-- The generator of the constant family `⊤` is `⊤` [`MonotoneOnToRealTheory.submonoidEndIdentity_8` + `subEqTop_4`]. -/
def GenTop : Prop := ∀ (f : ℕ) (h : (SaturatedFamily.const (⊤ : M.Sub Unit)).HasFiniteDegree),
  submonoidEnd_2.gen Λ f _ h = ⊤

variable (M) in
/-- The norm of the jet module: `|S_q c|² = q·⟨c, c⟩_∞` [`SaturatedFiltration.powEqMul_10`]. -/
def JetNorm : Prop := ∀ {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : SaturatedFiltration M) (q : ℕ),
  radius (c.supportMemIdeal g hg q) ^ 2 = q * c.limUnderCofinite c

variable (M) in
/-- The generic-fibre pairing with a finite-range datum `y` is the asymptotic pairing of the constant filtration of `y`
with `c` [`SaturatedFiltration.tendstoGtMatrix_21` ← `tendstoGtMatrix_5`]. -/
def ConstLim : Prop := ∀ (c : SaturatedFiltration M) (y : M.F) (hy : (Set.range y.step).Finite),
  Tendsto (fun s : OnePoint K => conePairing y (c.fiber (homogeneousCoords s))) cofinite
    (𝓝 ((SaturatedFiltration.stepConst_2 y hy).valEq c))

variable (M) in
/-- The jet Gram inequality for the constant filtration of `y` against `c`: the jet module of the constant filtration is
the constant jet `C_q y` [`stepConstIdentity`], and `q·⟨y, c⟩_∞ ≤ ⟨S_q y, S_q c⟩`
[`MonoMonotoneTopValEqData.mulLeMatrix_3` at `constIdentityMulIdentityGt`]. -/
def ConstGram : Prop := ∀ (c : SaturatedFiltration M) (y : M.F) (hy : (Set.range y.step).Finite)
  {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ),
  (q : ℝ) * (SaturatedFiltration.stepConst_2 y hy).valEq c ≤ conePairing (subInProof_42 fun _ : Fin q => y) (c.supportMemIdeal g hg q)

variable (M) in
/-- Cauchy–Schwarz against a fibre, `|c(s)| = √⟨c, c⟩_∞` [`SaturatedFiltration.matrixLeDist_9`]. -/
def FibreCS : Prop := ∀ (c : SaturatedFiltration M) (z z' : M.F) (s : OnePoint K),
  conePairing z (c.fiber (homogeneousCoords s)) - conePairing z' (c.fiber (homogeneousCoords s)) ≤
    √(c.valEq c) * dist z z'

variable (M) in
/-- Constant jets: `d(C_q y, C_q z) = √q·d(y, z)` [`distIdentity_61`]. -/
def ConstJetDist : Prop := ∀ (y z : M.F) (q : ℕ),
  dist (subInProof_42 fun _ : Fin q => y) (subInProof_42 fun _ : Fin q => z) ≤ √q * dist y z

end Level0Defs

/-! ## The `_of` layers -/
section Level0
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`SaturatedFiltration.tendstoGtAtTop_33`]: the difference quotient of two jet limits. -/
theorem qLim_of (lim : FiltLim M) : QLim M := by
  intro c g hg z z'
  refine ((lim c hg z').sub (lim c hg z)).congr fun q => ?_
  simp only [SaturatedFiltration.botValBotGt]
  ring

/-- **Ours** [`SaturatedFiltration.integrableEqStep_2`]: the layer cake on the jet cone, steps of `S_q c` being the jet
modules of the steps of `c`, and the first moments of the diagonal jets differ by `q·m(z)`. -/
theorem filtLayer_of (lc : ∀ q : ℕ, LayerCake (M.Sub (Fin q))) (cj : ConstJetTB M) (jt : JetTop M)
    (tp : ∀ q : ℕ, TopPair (M.Sub (Fin q))) : FiltLayer M := by
  intro c g hg z q
  have mean : (subInProof_25 z q).firstMoment - (subInProof_25 (0 : M.F) q).firstMoment = z.firstMoment * q := by
    have h := (cj hg z q).1
    rw [SaturatedFamily.matrixInProof_209, jt hg, pairing_comm_of (subInProof_25 z q),
      pairing_comm_of (subInProof_25 0 q), tp, tp] at h
    exact h
  have e : ∀ a, ((c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0) =
      (conePairing (L2Filtration.ofLatticeElement ((c.supportMemIdeal g hg q).step a)) (subInProof_25 z q) -
          if a ≤ 0 then (subInProof_25 z q).firstMoment else 0) -
        (conePairing (L2Filtration.ofLatticeElement ((c.supportMemIdeal g hg q).step a)) (subInProof_25 0 q) -
          if a ≤ 0 then (subInProof_25 (0 : M.F) q).firstMoment else 0) := by
    intro a
    rw [SaturatedFamily.matrixInProof_209, pairing_comm_of (subInProof_25 z q), pairing_comm_of (subInProof_25 0 q),
      ← mean]
    change _ = conePairing (L2Filtration.ofLatticeElement ((c.step a).supportMemIdeal g q)) _ - _ -
      (conePairing (L2Filtration.ofLatticeElement ((c.step a).supportMemIdeal g q)) _ - _)
    split_ifs <;> ring
  simp only [e]
  have l₁ := lc q (c.supportMemIdeal g hg q) (subInProof_25 z q)
  have l₀ := lc q (c.supportMemIdeal g hg q) (subInProof_25 0 q)
  refine ⟨l₁.1.sub l₀.1, ?_⟩
  rw [integral_sub l₁.1 l₀.1, ← l₁.2, ← l₀.2, pairing_comm_of (subInProof_25 z q), pairing_comm_of (subInProof_25 0 q)]

/-- **Ours** [`SaturatedFiltration.tendstoGtMatrix_2` ← `tendstoGtStep_8`]: dominated convergence in the step
variable. Each step converges by the family jet limit; the family jet pairings are `√rk·|z|`-Lipschitz uniformly in `q`
(`jetLip_of`) and rk ≤ mass; outside `[min lo 0, max hi 1]` the integrand vanishes (constant families `⊤`, `⊥`). -/
theorem filtLim_of (layer : FiltLayer M) (lim : FamQLim M) (quad : Quad M) (scale : Scale M) (pair : OneStepPair M)
    (jet : JetRank M) (rk : RankLeMass M) (cj : ConstJetTB M) (cb : ConstBounds M) : FiltLim M := by
  intro c g hg z
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have e : c.isIntegralToSubring g z =
      ∫ a, ((c.step a).isIntegralToSubring g z - if a ≤ 0 then z.firstMoment else 0) :=
    (integral_congr_ae (iteSub14_ae (fun a => (c.step a).isIntegralToSubring g z) z.firstMoment)).symm
  have div : ∀ q : ℕ, 0 < q → ∀ a, ((c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0) / q =
      (c.step a).matrixInProof_209 g z q / q - if a ≤ 0 then z.firstMoment else 0 := fun q hq a => by
    rw [sub_div, ite_div, zero_div, mul_div_cancel_right₀ _ (by positivity)]
  have top : ∀ a, a < lo → c.step a = SaturatedFamily.const ⊤ := fun a h => le_antisymm (cb _).1 (hlo ▸ c.anti h.le)
  have bot : ∀ a, hi < a → c.step a = SaturatedFamily.const ⊥ := fun a h => le_antisymm (hhi ▸ c.anti h.le) (cb _).2
  have zero0 : ∀ (𝔟 : SaturatedFamily M) (q : ℕ), 𝔟.matrixInProof_209 g 0 q = 0 := fun 𝔟 q => sub_self _
  have conv : Tendsto (fun q : ℕ => ∫ a, ((c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0) / q)
      atTop (𝓝 (c.isIntegralToSubring g z)) := by
    rw [e]
    refine tendsto_integral_filter_of_dominated_convergence
      ((Set.Icc (min lo 0) (max hi 1)).indicator fun _ => √M.mass * radius z + |z.firstMoment|)
      (.of_forall fun q => ((layer c hg z q).1.div_const _).aestronglyMeasurable) ?_
      ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (.of_forall fun a => ?_)
    · filter_upwards [eventually_gt_atTop 0] with q hq
      refine .of_forall fun a => ?_
      by_cases ha : a ∈ Set.Icc (min lo 0) (max hi 1)
      · have b := jetLip_of quad scale pair jet hg (c.step a) z 0 q
        rw [zero0, zero_div, sub_zero] at b
        rw [div q hq, Set.indicator_of_mem ha, Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add (b.trans ?_) (by split_ifs <;> simp))
        exact mul_le_mul (Real.sqrt_le_sqrt (rk _)) le_rfl dist_nonneg (Real.sqrt_nonneg _)
      · rw [Set.indicator_of_notMem ha, norm_le_zero_iff, div_eq_zero_iff]
        left
        rcases not_and_or.1 ha with h | h
        · rw [not_le, lt_min_iff] at h
          rw [top a h.1, (cj hg z q).1, if_pos h.2.le, sub_self]
        · rw [not_le, max_lt_iff] at h
          rw [bot a h.1, (cj hg z q).2, if_neg (by linarith [h.2]), sub_self]
    · refine ((lim (c.step a) hg z).sub_const _).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with q hq using (div q hq a).symm
  refine conv.congr fun q => ?_
  rw [integral_div, ← (layer c hg z q).2]

/-- **Ours** [`SaturatedFiltration.subLeDist`], any `g`: the `q`-limit of Cauchy–Schwarz on the jet cone,
`⟨S_q c, Z_q z⟩ − ⟨S_q c, Z_q z'⟩ ≤ |S_q c|·d(Z_q z, Z_q z') = √q·√⟨c,c⟩_∞ · √q·d(z,z')`. -/
theorem satLeftG_of (lim : QLim M) (quad : Quad M) (scale : Scale M) (gram : JetNorm M) (c : SaturatedFiltration M)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    c.isIntegralToSubring g z - c.isIntegralToSubring g z' ≤ dist z z' * √(c.limUnderCofinite c) := by
  refine le_of_tendsto_of_tendsto' (lim c hg z' z) (qdiv14_of _) fun q => div_le_div_of_nonneg_right ?_ q.cast_nonneg
  have h := pairLip_of quad q (c.supportMemIdeal g hg q) (subInProof_25 z q) (subInProof_25 z' q)
  have rad : radius (c.supportMemIdeal g hg q) = √q * √(c.limUnderCofinite c) := by
    rw [← Real.sqrt_mul q.cast_nonneg, ← gram hg c q, Real.sqrt_sq (radius_nonneg_of _)]
  rw [rad, scale] at h
  have e : √(q : ℝ) * √(c.limUnderCofinite c) * (√q * dist z z') = q * (dist z z' * √(c.limUnderCofinite c)) := by
    linear_combination (dist z z' * √(c.limUnderCofinite c)) * Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) q)
  rw [e] at h
  simp only [SaturatedFiltration.botValBotGt]
  rw [pairing_comm_of (subInProof_25 z q), pairing_comm_of (subInProof_25 z' q)]
  exact (le_abs_self _).trans h

/-- **Ours** [`SaturatedFiltration.subLeDist` at the matrices `toZeroMatrix t`]. -/
theorem satLeft_of (lim : QLim M) (quad : Quad M) (scale : Scale M) (gram : JetNorm M) (det : ToZeroDet K) :
    SatLeft M := fun t c z z' => satLeftG_of lim quad scale gram c (det t) z z'

/-- **Ours** [`SaturatedFiltration.addBound_8`], any `g`: the `q`-limit of CAT(0) superadditivity on the jet cone,
`⟨S, Z_q z⟩ + ⟨S, C_q z'⟩ ≤ ⟨S, Z_q z ⊞ C_q z'⟩ = ⟨S, Z_q (z ⊞ z')⟩`, with `⟨S, C_q z'⟩ ≥ q·r` (constant jet against the
jet module, `r` the generic-fibre pairing). -/
theorem satSuperG_of (lim : QLim M) (sup : JetSuper M) (box : JetBox M) (gen : JetGeneric M) (c : SaturatedFiltration M)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') := by
  refine le_sub_iff_add_le'.1 (le_of_tendsto_of_tendsto' (qdiv14_of r) (lim c hg z (z ⊞₂ z'))
    fun q => div_le_div_of_nonneg_right ?_ q.cast_nonneg)
  have h := sup q (c.supportMemIdeal g hg q) (subInProof_25 z q) (subInProof_42 fun _ : Fin q => z')
  have h2 := gen c hg hr q
  simp only [SaturatedFiltration.botValBotGt]
  rw [box, pairing_comm_of (subInProof_25 z q ⊞₂ subInProof_42 fun _ : Fin q => z'), pairing_comm_of (subInProof_25 z q)]
  linarith

/-- **Ours** [`SaturatedFiltration.addBound_8` at the matrices `toZeroMatrix t`]. -/
theorem satSuper_of (lim : QLim M) (sup : JetSuper M) (box : JetBox M) (gen : JetGeneric M) (det : ToZeroDet K) :
    SatSuper M := fun t c z z' _ hr => satSuperG_of lim sup box gen c (det t) z z' hr

/-- **Ours** [`SaturatedFamily.matrixBound_3`]: the `q`-limit of the jet-level special-fibre bound. -/
theorem famUpper_of (lim : FamQLim M) (ju : JetUpper M) : FamUpper M := fun 𝔟 g hg z => by
  refine le_of_tendsto (lim 𝔟 hg z) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (div_le_iff₀ (by exact_mod_cast hq)).2 (ju 𝔟 hg z q)

/-- **Ours** [`SaturatedFiltration.matrixBound_3`], any `g`: integrate the family bound over the steps; the special-fibre
pairing is the same integral by the layer cake, the steps of `c(p)` being the fibres of the steps of `c`. -/
theorem satUpperG_of (fu : FamUpper M) (lc : LayerCake (M.Sub Unit)) (cw : ConstW M) (cb : ConstBounds M)
    (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have int := stepInt14_of c.anti c.fin (T := SaturatedFamily.const ⊤) (B := SaturatedFamily.const ⊥) (lo := lo)
    (hi := hi) (fun a h => le_antisymm (cb _).1 (hlo ▸ c.anti h)) (fun a h => le_antisymm (hhi ▸ c.anti h) (cb _).2)
    (fun 𝔟 => 𝔟.isIntegralToSubring g z) (cw hg z).2
  rw [(cw hg z).1] at int
  have l := lc (c.fiber (onePointMatrix g)) z
  rw [pairing_comm_of, l.2]
  unfold SaturatedFiltration.isIntegralToSubring
  refine integral_mono_ae (int.congr (iteSub14_ae _ _)) l.1 ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  have ha' : ¬ a = 0 := ha
  have hb := fu (c.step a) hg z
  change _ ≤ conePairing (L2Filtration.ofLatticeElement ((c.step a).fiber (onePointMatrix g))) z - _
  rcases lt_or_gt_of_ne ha' with h | h
  · rw [if_pos h, if_pos h.le]; linarith
  · rw [if_neg (not_lt.2 h.le), if_neg (not_le.2 h)]; linarith

/-- **Ours** [`SaturatedFiltration.matrixBound_3` at the matrices `toZeroMatrix t`]. -/
theorem satUpper_of (fu : FamUpper M) (lc : LayerCake (M.Sub Unit)) (cw : ConstW M) (cb : ConstBounds M)
    (det : ToZeroDet K) : SatUpper M := fun t c z => satUpperG_of fu lc cw cb c (det t) z

/-- **Ours** [`SaturatedFiltration.constSubmonoidEndEq`, for Φ']: the cone weight of `c_f` is the integral of the
lattice weight over its steps `gen_f(c_a)`; on generators the weight is the rescaled family weight (`phiLat_gen`, from
the compatibility), on `⊤ = gen_f(const ⊤)` it is the rescaled first moment; this is the rescaled level-0 integral. -/
theorem rescale_of (compat : ∀ s z, GenCompat Λ M s z) (gt : GenTop Λ M) (cw : ConstW M) (cb : ConstBounds M)
    (det : ToZeroDet K) : Rescale Λ M := by
  intro c f s z
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have stepEq : ∀ a, phiLat s z ((c.submonoidEnd_3 Λ f).step a) =
      (c.step a).isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) / Λ.Q f := fun a =>
    phiLat_gen s z (compat s z) f (c.step a) (c.deg a)
  have topEq : phiLat s z (⊤ : submonoidEnd_2 Λ M) =
      (SaturatedFamily.const (⊤ : M.Sub Unit)).isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) / Λ.Q f := by
    have h := phiLat_gen s z (compat s z) f (SaturatedFamily.const ⊤) (hlo ▸ c.deg lo)
    rw [gt] at h
    exact h
  have int := stepInt14_of c.anti c.fin (T := SaturatedFamily.const ⊤) (B := SaturatedFamily.const ⊥) (lo := lo)
    (hi := hi) (fun a h => le_antisymm (cb _).1 (hlo ▸ c.anti h)) (fun a h => le_antisymm (hhi ▸ c.anti h) (cb _).2)
    (fun 𝔟 => 𝔟.isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) / Λ.Q f)
    (by simp only [(cw (det _) _).2, zero_div])
  have int2 : Integrable fun a => phiLat s z ((c.submonoidEnd_3 Λ f).step a) -
      if a ≤ 0 then phiLat s z (⊤ : submonoidEnd_2 Λ M) else 0 := by
    simp only [stepEq, topEq]; exact int
  unfold phiCone
  rw [intDeg14_of int2]
  simp only [stepEq, topEq]
  rw [integral_congr_ae (iteSub14_ae _ _)]
  unfold SaturatedFiltration.isIntegralToSubring
  rw [← integral_div]
  congr 1
  funext a
  rw [(cw (det _) _).1, sub_div, ite_div, zero_div]

/-- **Ours** [`SaturatedFiltration.mulLeMatrix_5`]: approximate `z` by finite-range `y` (`d(z, y) < δ`); for the constant
filtration of `y` the generic-fibre limit is the asymptotic pairing `⟨y, c⟩_∞`, and the jet Gram inequality gives
`q⟨y, c⟩_∞ ≤ ⟨C_q y, S_q c⟩`; the errors are `q·√⟨c,c⟩_∞·δ` (fibres) and `|S_q c|·√q·δ` (jets); let `δ → 0`. -/
theorem jetGeneric_of (dense : DenseFin (M.Sub Unit)) (cl : ConstLim M) (cg : ConstGram M) (cs : FibreCS M)
    (cjd : ConstJetDist M) (quad : Quad M) : JetGeneric M := by
  intro c g hg z r hr q
  set S := c.supportMemIdeal g hg q
  set C := (q : ℝ) * √(c.valEq c) + radius S * √q
  have hC : 0 ≤ C := add_nonneg (mul_nonneg q.cast_nonneg (Real.sqrt_nonneg _))
    (mul_nonneg (radius_nonneg_of _) (Real.sqrt_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hCδ : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  set δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 (dense z) δ hδ
  have hy' : (Set.range y.step).Finite := hy
  have h₁ : r - (SaturatedFiltration.stepConst_2 y hy').valEq c ≤ √(c.valEq c) * δ :=
    le_of_tendsto' (hr.sub (cl c y hy')) fun s =>
      (cs c z y s).trans (mul_le_mul_of_nonneg_left hyd.le (Real.sqrt_nonneg _))
  have h₂ := cg c y hy' hg q
  have h₃ := pairLip_of quad q S (subInProof_42 fun _ : Fin q => y) (subInProof_42 fun _ : Fin q => z)
  have h₄ : radius S * dist (subInProof_42 fun _ : Fin q => y) (subInProof_42 fun _ : Fin q => z) ≤
      radius S * (√q * δ) := by
    rw [dist_comm] at hyd
    exact mul_le_mul_of_nonneg_left ((cjd y z q).trans (mul_le_mul_of_nonneg_left hyd.le (Real.sqrt_nonneg _)))
      (radius_nonneg_of _)
  have h₅ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  have h₅' := mul_sub (q : ℝ) r ((SaturatedFiltration.stepConst_2 y hy').valEq c)
  rw [pairing_comm_of (subInProof_42 fun _ : Fin q => y)] at h₂
  have h₆ := (le_abs_self _).trans (h₃.trans h₄)
  have eC : C * δ = (q : ℝ) * (√(c.valEq c) * δ) + radius S * (√q * δ) := by simp only [C]; ring
  linarith

/-- **Ours** [`SaturatedFamily.constEqMatrix_2` at `⊤`, `⊥`]: the weights of the constant families are the limits of
their jet pairings `q·m(z)/q` and `0`. -/
theorem constW_of (lim : FamQLim M) (cj : ConstJetTB M) : ConstW M := fun hg z => by
  refine ⟨tendsto_nhds_unique (lim _ hg z) ((qdiv14_of z.firstMoment).congr fun q => ?_),
    tendsto_nhds_unique (lim _ hg z) (tendsto_const_nhds.congr fun q => ?_)⟩
  · rw [(cj hg z q).1, mul_comm]
  · rw [(cj hg z q).2, zero_div]

end Level0
end OwnAbc.S07R16Meet

/-! ## Round 14: release leaves plugged in; round 13's family leaves; the consumers -/
namespace OwnAbc.S07R16Meet
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms
  RealValuedLattice

section Fam13
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

set_option maxHeartbeats 1600000 in
/-- **Ours** (round 13's chain, the part below the family jet limit): `FamQLim`, `Quad`, `Scale`, `OneStepPair`,
`JetRank` from the same leaves as `subLeGen_r13_of` (the pullback leaves, `MeetLe`, `GenLattice` are not needed). -/
theorem famLeaves13_of (jfl : JetFilt M) (cmc : ComapComp M) (sint : SymInter K)
    (rml : RankMapLe M) (strunc : StdTrunc M) (smono : StdMono M) (sup : SupVal M) (ks : KerSplit M) (sd : SatDiv M)
    (hs : HilbSlope M) (into : StdMulInto M) (mle : MapLeIff M) (eq : EqOfLeRank M) (nul : TruncNullity M)
    (proj : ProjFormula M) (cm : ComapMono M) (tpi : TruncPi M) (spi : ShiftPi M) (mr : MulRank M) (rz : RankZero M)
    (sm : ∀ (ι : Type) [Fintype ι], SqIntL (M.Sub ι))
    (md : ∀ q, MomDist (M.Sub (Fin q))) (mz : ∀ q, MomZero (M.Sub (Fin q))) (mdil : ∀ q, MomDil (M.Sub (Fin q)))
    (isd : ∀ (ι : Type) [Fintype ι], InfSupDir (M.Sub ι)) (rm : ∀ (ι : Type) [Fintype ι], RankMono (M.Sub ι))
    (ra : ∀ q, RankAnti (M.Sub (Fin q))) (jfin : ∀ (ι : Type) [Fintype ι], JointFinite (M.Sub ι))
    (jq : ∀ (ι : Type) [Fintype ι], JointQuad (M.Sub ι)) (qu : ∀ (ι : Type) [Fintype ι], QuadUnique (M.Sub ι))
    (mf : ∀ q, MomFst (M.Sub (Fin q))) (ms : ∀ q, MomSnd (M.Sub (Fin q)))
    (jl : ∀ (ι : Type) [Fintype ι], JointL2 (M.Sub ι)) (dj : ∀ (ι : Type) [Fintype ι], DistJoint (M.Sub ι))
    (jd : ∀ (ι : Type) [Fintype ι], JointDiag (M.Sub ι)) (ru : ∀ (ι : Type) [Fintype ι], RankUniv (M.Sub ι))
    (rf : ∀ (ι : Type) [Fintype ι], RankFinite (M.Sub ι)) (pr : PiRank M) (jmono : JetMono M) :
    FamQLim M ∧ Quad M ∧ Scale M ∧ OneStepPair M ∧ JetRank M :=
  have jc : ∀ (ι : Type) [Fintype ι], JointComp (M.Sub ι) := fun ι _ =>
    jointComp_of (jfin ι) (qu ι) (jq ι) (rm ι) (isd ι)
  have dc : ∀ (ι : Type) [Fintype ι], DistComp (M.Sub ι) := fun ι _ => distComp_of (dj ι) (jc ι) (jd ι)
  have sf : ∀ q, StepForm (M.Sub (Fin q)) := fun q => stepForm_of (jc _) (jfin _) (jl _) (jq _) (rm _) (isd _)
  have cn : JetCN M := fun q =>
    have : ConvWD (M.Sub (Fin q)) := convWD_of (isd _) (supInfDir_of (ra q))
    have jcv := jointConv13_of (jfin _) (qu _) (ra q) (quadDiag_of (jfin _) (jq _) (rm _) (isd _))
    cn13_of (md q) (mz q) (mdil q) (momConv13_of jcv (mf q) (ms q) (jl _)) (momConvSq13_of jcv (mf q) (ms q) (jl _))
      convComm13_of (superFin13_of (degForm_of (jc _) (jfin _) (jl _)) (sf q) (degBound13_of (supInfDir_of (ra q))))
      (denseFin13_of (distMaxL13_of (dc _)) (sm _) (discDist13_of (dc _) (ru _) (rf _)))
  have ps := pairStep_of md mz sf
  have si := jetStepInt_of sf jfl
  have ch := chartFam_of (chartSat_of cmc sint) (chartRkPieces_of symMul_of rml)
  have srk := stdRk_of smono sup ks sd hs
  have rk := jetRk_of ch srk
  have sh := jetShift_of ch (stdShift_of srk strunc into mle ks eq)
  have tr := jetTrunc_of ch strunc
  have intF := jetIntForm_of ps si
  have integ := jetIntegrable_of si
  have quad : Quad M := quad_of cn
  have scale : Scale M := scale_of dj (jc Unit) qu (jq Unit) (jfin Unit) (jl Unit) pr
  have pair : OneStepPair M := oneStepPair_of md mz sf
  have jet : JetRank M := jetRank_of rk jmono
  ⟨famQLim13_of (jetArith_of (truncTop_of rk tr nul proj cm tpi) (truncShift_of sh proj mr spi) (truncZero_of rz) intF integ)
    (truncSeq_of (distMaxL13_of (dc Unit)) (sm Unit)) quad scale pair jet, quad, scale, pair, jet⟩

/-- Round 13's family leaves, with its release leaves plugged in (the same arguments as `compat_r13`). -/
theorem famLeaves_r13 : FamQLim M ∧ Quad M ∧ Scale M ∧ OneStepPair M ∧ JetRank M :=
  famLeaves13_of jetFilt_imported (fun _ _ _ s t C => comap_comap_of s t C)
    symInter_of rankMapLe_imported stdTrunc13_of (stdMono13_of polyMulComp_imported satMulLe_imported)
    supVal_imported (kerSplit13_of rankNull_imported projFormula_imported) satDiv_of hilbSlope_imported
    (stdMulInto13_of polyMulComp_imported satMulLe_imported) mapLeIff_imported eqOfLeRank_imported
    truncNullity_imported projFormula_imported comapMono_imported truncPi13_of shiftPi13_of
    (mulRank13_of rankNull_imported) rankZero_imported (fun _ _ => sqIntL_imported)
    (fun _ => momDist_imported) (fun _ => momZero_imported) (fun _ => momDil_imported)
    (fun _ _ => infSupDir_imported) (fun _ _ => rankMono_imported) (fun _ => rankAnti_imported)
    (fun _ _ => jointFinite_imported) (fun _ _ => jointQuad_imported) (fun _ _ => quadUnique_imported)
    (fun _ => momFst_imported) (fun _ => momSnd_imported) (fun _ _ => jointL2_imported)
    (fun _ _ => distJoint_imported) (fun _ _ => jointDiag_imported) (fun _ _ => rankUniv_imported)
    (fun _ _ => rankFinite_imported) piRank_imported jetMono13_of

theorem famQLim_r13 : FamQLim M := famLeaves_r13.1
theorem quad_r13 : Quad M := famLeaves_r13.2.1
theorem scale_r13 : Scale M := famLeaves_r13.2.2.1
theorem oneStepPair_r13 : OneStepPair M := famLeaves_r13.2.2.2.1
theorem jetRank_r13 : JetRank M := famLeaves_r13.2.2.2.2
end Fam13

section ImportedR14
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

-- the release facts, as the round-14 hypotheses
theorem filtLim_imported : FiltLim M := fun c _ hg z => c.tendstoGtMatrix_2 hg z
theorem filtLayer_imported : FiltLayer M := fun c _ hg z q => c.integrableEqStep_2 hg z q
theorem layerCake_imported (L : Type*) [CompleteRankLattice L] : LayerCake L := fun x y =>
  ⟨L2Filtration.integrableGtStep_2 x y, L2Filtration.integrableEqStep x y⟩
theorem topPair_imported (L : Type*) [CompleteRankLattice L] : TopPair L := fun x => L2Filtration.topIdentity_3 x
theorem rankLeMass_imported : RankLeMass M := fun 𝔟 => 𝔟.monotoneLeTopLe
theorem constJetTB_imported : ConstJetTB M := fun hg z q =>
  ⟨by rw [SaturatedFamily.constEqMatrix_3 hg, L2Filtration.topEqConst, L2Filtration.matrixEqMul, one_mul],
    by rw [SaturatedFamily.constEqMatrix_3 hg, L2Filtration.botEqZero, matrixEqZero_2, zero_mul]⟩
theorem constBounds_imported : ConstBounds M := fun 𝔟 =>
  ⟨MonotoneOnToRealTheory.constBound 𝔟, MonotoneOnToRealTheory.constBound_2 𝔟⟩
theorem jetTop_imported : JetTop M := fun hg q => (SaturatedFamily.constIdentity _ hg q).trans subEqTop
theorem jetSuper_imported : JetSuper M := fun _ w x y => RadialMetricAction.matrixBound w x y
theorem jetBox_imported : JetBox M := fun z z' q => distDistIdentityGt z z' q
theorem jetGeneric_imported : JetGeneric M := fun c _ hg _ _ hr q => c.mulLeMatrix_5 hg hr q
theorem jetUpper_imported : JetUpper M := fun 𝔟 _ hg z q => 𝔟.matrixBound_138 hg z q
theorem famUpper_imported : FamUpper M := fun 𝔟 _ hg z => 𝔟.matrixBound_3 hg z
theorem constW_imported : ConstW M := fun hg z =>
  ⟨by rw [SaturatedFamily.constEqMatrix_2 hg, L2Filtration.topIdentity_3],
    by rw [SaturatedFamily.constEqMatrix_2 hg, L2Filtration.botEqZero, matrixEqZero_2]⟩
theorem dense_finiteRange_imported : DenseFin (M.Sub Unit) := L2Filtration.dense_finiteRange
theorem jetNorm_imported : JetNorm M := fun hg c q => SaturatedFiltration.powEqMul_10 hg c q
theorem constLim_imported : ConstLim M := fun c y hy => c.tendstoGtMatrix_21 y hy
theorem constGram_imported : ConstGram M := fun c y hy _ hg q => by
  have h := (constIdentityMulIdentityGt hg q).mulLeMatrix_3 (c := SaturatedFiltration.stepConst_2 y hy) (c' := c)
    (x := (SaturatedFiltration.stepConst_2 y hy).supportMemIdeal _ hg q) (y := c.supportMemIdeal _ hg q) (fun _ => rfl) fun _ => rfl
  rwa [SaturatedFiltration.stepConstIdentity] at h
theorem fibreCS_imported : FibreCS M := fun c z z' s => c.matrixLeDist_9 z z' s
theorem constJetDist_imported : ConstJetDist M := fun y z q => by
  rw [← Real.sqrt_sq dist_nonneg, distIdentity_61, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]
/-- Round 13's density of finite-range filtrations on `M.F` (`denseFin13_of`), with its release leaves. -/
theorem denseFin_r13 : DenseFin (M.Sub Unit) :=
  have jc := jointComp_of (jointFinite_imported (L := M.Sub Unit)) quadUnique_imported jointQuad_imported
    rankMono_imported infSupDir_imported
  have dc := distComp_of distJoint_imported jc jointDiag_imported
  denseFin13_of (distMaxL13_of dc) sqIntL_imported (discDist13_of dc rankUniv_imported rankFinite_imported)
theorem jetGeneric_r14 : JetGeneric M :=
  jetGeneric_of (dense_finiteRange_imported) constLim_imported constGram_imported fibreCS_imported constJetDist_imported
    quad_imported
theorem jetGeneric_r14d : JetGeneric M :=
  jetGeneric_of denseFin_r13 constLim_imported constGram_imported fibreCS_imported constJetDist_imported quad_r13
theorem constW_r14d : ConstW M := constW_of famQLim_r13 constJetTB_imported
theorem genTop_imported : GenTop Λ M := fun f h =>
  (MonotoneOnToRealTheory.submonoidEndIdentity_8 rfl h).trans submonoidEnd_2.subEqTop_4

-- the filtration jet limit, three ways
/-- `FiltLim` from the release family limit and release layer cake. -/
theorem filtLim_r14 : FiltLim M :=
  filtLim_of filtLayer_imported famQLim_imported quad_imported scale_imported oneStepPair_imported jetRank_imported
    rankLeMass_imported constJetTB_imported constBounds_imported
/-- Same, with our layer (`filtLayer_of`). -/
theorem filtLim_r14L : FiltLim M :=
  filtLim_of (filtLayer_of (fun _ => layerCake_imported _) constJetTB_imported jetTop_imported (fun _ => topPair_imported _))
    famQLim_imported quad_imported scale_imported oneStepPair_imported jetRank_imported
    rankLeMass_imported constJetTB_imported constBounds_imported
/-- Same, with round 13's family leaves (our family jet limit `famQLim13_of` and its whole chain). -/
theorem filtLim_r14d : FiltLim M :=
  filtLim_of (filtLayer_of (fun _ => layerCake_imported _) constJetTB_imported jetTop_imported (fun _ => topPair_imported _))
    famQLim_r13 quad_r13 scale_r13 oneStepPair_r13 jetRank_r13
    rankLeMass_imported constJetTB_imported constBounds_imported

theorem qLim_r14 : QLim M := qLim_of filtLim_r14L
theorem qLim_r14d : QLim M := qLim_of filtLim_r14d

/-! ### The five targets, in the release's statements, with release leaves (`_r14`) and with round 13's family leaves
(`_r14d`) -/

/-- [`SaturatedFiltration.tendstoGtAtTop_33`] -/
theorem tendstoGtAtTop_33_r14 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    Tendsto (fun q : ℕ => c.botValBotGt hg z z' q / q) atTop (𝓝 (c.isIntegralToSubring g z' - c.isIntegralToSubring g z)) :=
  qLim_r14 c hg z z'
theorem tendstoGtAtTop_33_r14d (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    Tendsto (fun q : ℕ => c.botValBotGt hg z z' q / q) atTop (𝓝 (c.isIntegralToSubring g z' - c.isIntegralToSubring g z)) :=
  qLim_r14d c hg z z'

/-- [`SaturatedFiltration.subLeDist`] -/
theorem subLeDist_r14 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    c.isIntegralToSubring g z - c.isIntegralToSubring g z' ≤ dist z z' * √(c.limUnderCofinite c) :=
  satLeftG_of qLim_r14 quad_imported scale_imported jetNorm_imported c hg z z'
theorem subLeDist_r14d (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    c.isIntegralToSubring g z - c.isIntegralToSubring g z' ≤ dist z z' * √(c.limUnderCofinite c) :=
  satLeftG_of qLim_r14d quad_r13 scale_r13 jetNorm_imported c hg z z'

/-- [`SaturatedFiltration.addBound_8`] -/
theorem addBound_8_r14 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') :=
  satSuperG_of qLim_r14 jetSuper_imported jetBox_imported jetGeneric_r14 c hg z z' hr
theorem addBound_8_r14d (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') :=
  satSuperG_of qLim_r14d jetSuper_imported jetBox_imported jetGeneric_r14d c hg z z' hr

/-- [`SaturatedFiltration.matrixBound_3`] -/
theorem matrixBound_3_r14 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) :=
  satUpperG_of (famUpper_of famQLim_imported jetUpper_imported) (layerCake_imported _) constW_imported
    constBounds_imported c hg z
theorem matrixBound_3_r14d (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) :=
  satUpperG_of (famUpper_of famQLim_r13 jetUpper_imported) (layerCake_imported _) constW_r14d
    constBounds_imported c hg z

/-- [`SaturatedFiltration.constSubmonoidEndEq`, for Φ'] with round 13's compatibility. -/
theorem rescale_r14 : Rescale Λ M :=
  rescale_of compat_r13 genTop_imported constW_r14d constBounds_imported toZeroDet_of
theorem constSubmonoidEndEq_r14 (c : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    phiCone s z (c.submonoidEnd_3 Λ f) = c.isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) / Λ.Q f :=
  rescale_r14 c f s z
/-- [`SaturatedFiltration.constSubmonoidEndEq`, the release's statement for Φ] by the transfer Φ' = Φ. -/
theorem constSubmonoidEndEq_r14Φ (c : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) =
      c.isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) / Λ.Q f := by
  rw [← coneEq_of (latEq_of compat_r13 latDense_imported)]
  exact rescale_r14 c f s z
/-- The Φ' statement with the release's `constSubmonoidEndEq` (by transfer; the baseline). -/
theorem constSubmonoidEndEq_rel (c : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    phiCone s z (c.submonoidEnd_3 Λ f) = c.isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) / Λ.Q f :=
  rescale_tr (latEq_of compat_r13 latDense_imported) c f s z

/-! ### The round-7 consumers with the round-14 level-0 layers (and round 13's compatibility) -/

theorem latEq_r13 : LatEq Λ M := latEq_of compat_r13 latDense_imported

theorem satMixed_r14 : SatMixed M := fun t c c' z z' =>
  satMixed_of qLim_r14d quad_r13 scale_r13 jetGram_imported (toZeroDet_of t) c c' z z'
theorem satLeft_r14 : SatLeft M := satLeft_of qLim_r14d quad_r13 scale_r13 jetNorm_imported toZeroDet_of
theorem satUpper_r14 : SatUpper M :=
  satUpper_of (famUpper_of famQLim_r13 jetUpper_imported) (layerCake_imported _) constW_r14d constBounds_imported
    toZeroDet_of
theorem satSuper_r14 : SatSuper M :=
  satSuper_of qLim_r14d jetSuper_imported jetBox_imported jetGeneric_r14d toZeroDet_of

theorem finUpper_r14 : FinUpper Λ M :=
  finUpper_of rescale_r14 satUpper_r14
    (fun c f s => (LeOfTendstoOfTendstoSqueezeZeroTheory.negOneSmulNegNeZeroEq c _).trans
      (SaturatedFiltration.matrixTendstoNhdsUniqueEq c f s).symm)
    fun a x y => RadialMetricAction.matrixIdentity_4 a x y
theorem finSuper_r14 : FinSuper Λ M :=
  finSuper_of rescale_r14 satSuper_r14 cofLim_imported (fun a z z' => RadialMetricAction.boxIdentity a z z')
    (fun a z => submonoidEnd.matrixLintegralCongrEq z a) fun a x y => RadialMetricAction.matrixIdentity_4 a x y
theorem integrable_r14 (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ) :=
  integrable_of (monoZ_tr latEq_r13) (latZero_tr latEq_r13) (fun z => ⟨z ⊔ 0, fun a => (le_sup_left : z ≤ z ⊔ 0) a,
      fun a => (le_sup_right : 0 ≤ z ⊔ 0) a⟩)
    (lowerSandwich_of latDense_imported stepConst_imported ofLatDist_imported (latEval_tr latEq_r13) finSuper_r14
      (latZero_tr latEq_r13) RadialMetricAction.xIdentity)
    (upperSandwich_of latDense_imported stepConst_imported ofLatDist_imported (latEval_tr latEq_r13) finUpper_r14
      fibreOfLat_imported evLip_imported)
    intPair_imported (fun z => L2Filtration.measurableSndEq ..) (top_tr latEq_r13) (fun _ _ _ => rfl) ξ s z
theorem finMixed_r14 : FiniteMixedLip Λ M := finiteMixedLip_of rescale_r14 pairEq_imported satMixed_r14
theorem truncLim_r14 : TruncLim Λ M :=
  truncLim_of intForm_imported (monoZ_tr latEq_r13) (bot_tr latEq_r13) (fun s z ξ => integrable_r14 ξ s z)
    (latContZ_of latDense_imported stepConst_imported ofLatDist_imported (latEval_tr latEq_r13)
      (finLeftLip_of rescale_r14 pairEq_imported satLeft_r14))
    truncTo_imported (fun z => z ⊓ 0) (fun z => z ⊔ 0)
    fun A z a => ⟨(L2Filtration.iccMembership_6 A z).1 a, (L2Filtration.iccMembership_6 A z).2 a⟩
theorem truncCont_r14 : TruncCont Λ M :=
  truncCont_of intLip_imported (monoZ_tr latEq_r13) (latConst_tr latEq_r13) (fun c a => L2Filtration.constEqBot c a)
    (fun A z => L2Filtration.lowIteEqLeft z A) fun s z ξ => integrable_r14 ξ s z
theorem rightLip_r14 : RightLip Λ M := fun s z ξ η =>
  subLeDist_5_of truncCont_r14 truncLim_r14 truncTo_imported (zeroData_tr latEq_r13) densePairs_chain finMixed_r14 ξ η s z

/-- [`OfLeAddMulLipschitzWithTheory.subLeDist_5` for Φ'], round 14. -/
theorem phi_subLeDist_5_r14 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  rightLip_r14 s z ξ η
/-- [`submonoidEnd.subLeDist_7` for Φ'], round 14. -/
theorem phi_subLeDist_7_r14 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  subLeDist_7_of rightLip_r14 densePairs_chain finMixed_r14 ξ η s z z'
/-- [`OfLeAddMulLipschitzWithTheory.subLeDist_14` for Φ'], round 14. -/
theorem phi_subLeDist_14_r14 (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) :=
  subLeDist_14_of rescale_r14 pairEq_imported satMixed_r14 c c' f s z z'

/-! Baselines: the same consumers with the release level-0 leaves, and round 13's compatibility. -/
theorem phi_subLeDist_5_r13base (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  rightLip_chain latEq_r13 s z ξ η
theorem phi_subLeDist_7_r13base (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  subLeDist_7_of (rightLip_chain latEq_r13) densePairs_chain (finMixed_chain latEq_r13) ξ η s z z'
theorem phi_subLeDist_14_r13base (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) :=
  subLeDist_14_of (rescale_tr latEq_r13) pairEq_imported satMixed_imported_deep c c' f s z z'

end ImportedR14
end OwnAbc.S07R16Meet

/-! # Round 14: density lemmas of the perfected parabolic cone -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OwnAbc.S07R16Density
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms RealValuedLattice

/-! ## 1. Rank-lattice algebra (class fields and Mathlib only) -/
section Lat
variable {L : Type*} [Lattice L] [RealValuedLattice L]

theorem val_mono_of : Monotone (val : L → ℝ) := RealValuedLattice.strict.monotone

theorem rank_self_of (a : L) : rankDistance a a = 0 := by simp [rankDistance]

theorem rank_comm_of (a b : L) : rankDistance a b = rankDistance b a := by
  unfold rankDistance; rw [sup_comm, inf_comm]

/-- **Ours** [`RealValuedLattice.relBound_4`] (round 7). -/
theorem rank_tri_of (a b c : L) : rankDistance a c ≤ rankDistance a b + rankDistance b c := by
  have mono : Monotone (val : L → ℝ) := val_mono_of
  have h1 := RealValuedLattice.val_sup_add_val_inf (a ⊔ b) (b ⊔ c)
  have h2 := RealValuedLattice.val_sup_add_val_inf (a ⊓ b) (b ⊓ c)
  have m1 : val (a ⊔ c) ≤ val ((a ⊔ b) ⊔ (b ⊔ c)) :=
    mono (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have m2 : val b ≤ val ((a ⊔ b) ⊓ (b ⊔ c)) := mono (le_inf le_sup_right le_sup_left)
  have m3 : val ((a ⊓ b) ⊔ (b ⊓ c)) ≤ val b := mono (sup_le inf_le_right inf_le_left)
  have m4 : val ((a ⊓ b) ⊓ (b ⊓ c)) ≤ val (a ⊓ c) :=
    mono (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  simp only [rankDistance]
  linarith

theorem rank_nonneg_of (a b : L) : 0 ≤ rankDistance a b := by
  have := rank_tri_of a b a
  rw [rank_self_of, rank_comm_of b a] at this
  linarith

/-- **Ours** [`RealValuedLattice.relBound_10`]. -/
theorem rel_le_rank_of (a b : L) : rel a b ≤ rankDistance a b := by
  unfold rel rankDistance; linarith [val_mono_of (le_sup_left : a ≤ a ⊔ b)]

/-- **Ours** [`RealValuedLattice.relNonneg`]. -/
theorem rel_nonneg_of (a b : L) : 0 ≤ rel a b := by
  unfold rel; linarith [val_mono_of (inf_le_left : a ⊓ b ≤ a)]

/-- **Ours** [`RealValuedLattice.relEqZero`]. -/
theorem rel_zero_of {a b : L} (h : a ≤ b) : rel a b = 0 := by
  unfold rel; rw [inf_eq_left.2 h]; ring

/-- **Ours** [`RealValuedLattice.relBound`]. -/
theorem rel_anti_of (a : L) {b c : L} (h : b ≤ c) : rel a c ≤ rel a b := by
  unfold rel; linarith [val_mono_of (inf_le_inf_left a h)]

/-- **Ours** [`RealValuedLattice.relBound_13`]. -/
theorem rel_sup_of (a b c : L) : rel (a ⊔ b) c ≤ rel a c + rel b c := by
  have h1 := RealValuedLattice.val_sup_add_val_inf a b
  have h2 := RealValuedLattice.val_sup_add_val_inf (a ⊓ c) (b ⊓ c)
  have m1 : val ((a ⊓ c) ⊓ (b ⊓ c)) ≤ val (a ⊓ b) :=
    val_mono_of (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
  have m2 : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    val_mono_of (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  unfold rel; linarith

/-- **Ours** [`RealValuedLattice.aEqB_3`]: strict monotonicity of the rank. -/
theorem eq_of_le_val_of {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b := by
  by_contra ne
  exact absurd (RealValuedLattice.strict (lt_of_le_of_ne h ne)) (not_lt.2 h')

/-- **Ours** [`RealValuedLattice.addBound_330`]: one-sided quadrilateral. -/
theorem quad1_of (a b c : L) : rankDistance (a ⊔ c) (b ⊔ c) + rankDistance (a ⊓ c) (b ⊓ c) ≤ rankDistance a b := by
  have h1 := RealValuedLattice.val_sup_add_val_inf (a ⊔ b) c
  have h2 := RealValuedLattice.val_sup_add_val_inf (a ⊓ b) c
  have m1 : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    val_mono_of (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have m2 : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    val_mono_of (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have e1 : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := (sup_sup_distrib_right a b c).symm
  have e2 : (a ⊓ c) ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c := (inf_inf_distrib_right a b c).symm
  unfold rankDistance; rw [e1, e2]; linarith

/-- **Ours** [`RealValuedLattice.addBound_35`]: the quadrilateral inequality of the rank metric. -/
theorem quad_of (a b a' b' : L) :
    rankDistance (a ⊔ a') (b ⊔ b') + rankDistance (a ⊓ a') (b ⊓ b') ≤ rankDistance a b + rankDistance a' b' := by
  have h₁ := quad1_of a b a'
  have h₂ := quad1_of a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := rank_tri_of (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := rank_tri_of (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith
end Lat

section LatBot
variable {L : Type*} [Lattice L] [OrderBot L] [RealValuedLattice L]
/-- **Ours** [`RealValuedLattice.relBound_42`]. -/
theorem rel_finsetSup_of {J : Type*} (s : Finset J) (a : J → L) (c : L) :
    rel (s.sup a) c ≤ ∑ j ∈ s, rel (a j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rel_zero_of (bot_le : (⊥ : L) ≤ c)]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (rel_sup_of _ _ _).trans (add_le_add le_rfl ih)
end LatBot

/-! ## 2. Generic L² layer over a complete rank lattice -/
section L2
universe u
variable {L : Type u} [CompleteRankLattice L]

/-- Two filtrations supported in `[−R, R]` whose steps are pointwise `ε`-close (both relative ranks) are
`√(16R²ε)`-close in the L² metric [`L2Filtration.distBound_35`]. -/
def DistSupp (L : Type u) [CompleteRankLattice L] : Prop :=
  ∀ (x y : L2Filtration L) (R ε : ℝ), 0 ≤ R → L2Filtration.LowStepFtopData x R → L2Filtration.LowStepFtopData y R →
    (∀ a, rel (x.step a) (y.step a) ≤ ε) → (∀ a, rel (y.step a) (x.step a) ≤ ε) → dist x y ≤ √(16 * R ^ 2 * ε)

/-- Finite-range filtrations supported in a bounded window are dense (truncate, then discretise)
[`L2Filtration.rangeStrictBound`]. -/
def FinApprox (L : Type u) [CompleteRankLattice L] : Prop :=
  ∀ (x : L2Filtration L) (ε : ℝ), 0 < ε → ∃ (y : L2Filtration L) (R : ℝ≥0), (range y.step).Finite ∧
    L2Filtration.LowStepFtopData y R ∧ dist x y < ε

/-- **Ours** [`L2Filtration.stepIdentity_19`]: a finite-range filtration is constant just left of every point. -/
theorem stepLeft_of (y : L2Filtration L) (hy : (range y.step).Finite) (a : ℝ) : ∃ b < a, y.step b = y.step a := by
  obtain ⟨b, hb, hmin⟩ := Set.Finite.exists_minimalFor' y.step (Iio a) (hy.subset (image_subset_range _ _))
    ⟨a - 1, by simp⟩
  refine ⟨b, hb, le_antisymm ?_ (y.anti (le_of_lt hb))⟩
  rw [y.left a]
  refine le_iInf₂ fun c hc => ?_
  rcases le_total b c with h | h
  · exact hmin hc (y.anti h)
  · exact y.anti h

/-- **Ours** [`L2Filtration.integrableOnGtIoi`]: a step function constant `⊤` below `−R` and `⊥` above `R` has
the two L² moment integrability properties. -/
theorem intOn_of {s : ℝ → L} (anti : Antitone s) {R : ℝ} (low : ∀ a ≤ -R, s a = ⊤) (high : ∀ a > R, s a = ⊥) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧ IntegrableOn (fun a => a * (totalRank L - val (s a))) (Iio 0) := by
  have hv : Antitone fun a => val (s a) := fun a b h => val_mono_of (anti h)
  have hI : IntegrableOn (fun a => val (s a)) (Icc (-|R|) |R|) := (hv.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have hR := le_abs_self R
  constructor
  · refine (hI.continuousOn_mul continuousOn_id isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi fun a ha => ?_
    have : |R| < a := by
      by_contra h
      exact ha.2 ⟨by linarith [abs_nonneg R, mem_Ioi.1 ha.1], not_lt.1 h⟩
    rw [high a (hR.trans_lt this), CompleteRankLattice.val_bot, mul_zero]
  · have hI' : IntegrableOn (fun a => totalRank L - val (s a)) (Icc (-|R|) |R|) :=
      (integrableOn_const measure_Icc_lt_top.ne).sub hI
    refine (hI'.continuousOn_mul continuousOn_id isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Iio fun a ha => ?_
    have : a < -|R| := by
      by_contra h
      exact ha.2 ⟨not_lt.1 h, by linarith [abs_nonneg R, mem_Iio.1 ha.1]⟩
    rw [low a (by linarith)]
    show a * (val (⊤ : L) - val (⊤ : L)) = 0
    rw [sub_self, mul_zero]

/-- **Ours** [`L2Filtration.stepGt_20`]: a monotone, `⊤`/`⊥`-preserving map applied to the steps of a finite-range
filtration supported in `[−R, R]` is again an L²-filtration. -/
theorem compIs_of {y : L2Filtration L} (hy : (range y.step).Finite) {R : ℝ} (hR : L2Filtration.LowStepFtopData y R)
    {f : L → L} (hf : Monotone f) (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥) : IsL2Filtration fun a => f (y.step a) := by
  have anti : Antitone fun a => f (y.step a) := hf.comp_antitone y.anti
  have low : ∀ a ≤ -R, f (y.step a) = ⊤ := fun a ha => by rw [hR.low a ha, top]
  have high : ∀ a > R, f (y.step a) = ⊥ := fun a ha => by rw [hR.high a ha, bot]
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R + 1) (high _ (by simp)).le),
    (intOn_of anti low high).1, (intOn_of anti low high).2⟩
  obtain ⟨b, hb, e⟩ := stepLeft_of y hy a
  exact iInf₂_le_of_le b hb (congrArg f e).le

/-- **Ours** [`L2Filtration.monotoneEqRel`]: a finite set of lattice elements containing `⊤` is moved monotonically into
a `⊔`-closed dense set `𝒟`, `⊤`/`⊥` fixed, each element moving by at most `ε` in both relative ranks. -/
theorem monoApprox_of {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, rankDistance a b < ε) (s : Finset L) (hs : ⊤ ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : L → L, Monotone f ∧ f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ a, f a ∈ 𝒟) ∧
      ∀ a ∈ s, rel a (f a) ≤ ε ∧ rel (f a) a ≤ ε := by
  classical
  have hcard : (1 : ℝ) ≤ s.card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨_, hs⟩)
  have hε' : 0 < ε / s.card := by positivity
  have near : ∀ a, ∃ b ∈ 𝒟, rankDistance a b ≤ ε / s.card ∧ (a = ⊤ → b = ⊤) ∧ (a = ⊥ → b = ⊥) := fun a => by
    by_cases h : a = ⊤ ∨ a = ⊥
    · exact ⟨a, by rcases h with rfl | rfl <;> assumption, by rw [rank_self_of]; exact hε'.le, id, id⟩
    · obtain ⟨b, hb, hab⟩ := dense a _ hε'
      exact ⟨b, hb, hab.le, fun e => absurd (.inl e) h, fun e => absurd (.inr e) h⟩
  choose w hw hd htop hbot using near
  refine ⟨fun a => (s.filter (· ≤ a)).sup w, fun a b h => Finset.sup_mono fun c hc => ?_, ?_, ?_, fun a => ?_,
    fun a ha => ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2.trans h⟩
  · exact top_le_iff.1 ((htop ⊤ rfl).ge.trans (Finset.le_sup (Finset.mem_filter.2 ⟨hs, le_rfl⟩)))
  · exact le_bot_iff.1 (Finset.sup_le fun c hc => (hbot c (le_bot_iff.1 (Finset.mem_filter.1 hc).2)).le)
  · exact Finset.sup_induction bot (fun a ha b hb => sup a ha b hb) fun c _ => hw c
  · calc rel a ((s.filter (· ≤ a)).sup w) ≤ rel a (w a) :=
          rel_anti_of a (Finset.le_sup (f := w) (Finset.mem_filter.2 ⟨ha, le_rfl⟩))
      _ ≤ ε / s.card := (rel_le_rank_of _ _).trans (hd a)
      _ ≤ ε := div_le_self hε.le hcard
  · calc rel ((s.filter (· ≤ a)).sup w) a ≤ ∑ c ∈ s.filter (· ≤ a), rel (w c) a := rel_finsetSup_of _ _ _
      _ ≤ ∑ c ∈ s.filter (· ≤ a), ε / s.card := Finset.sum_le_sum fun c hc =>
          (rel_anti_of _ (Finset.mem_filter.1 hc).2).trans ((rel_le_rank_of _ _).trans (rank_comm_of c _ ▸ hd c))
      _ ≤ ∑ _c ∈ s, ε / s.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hε'.le
      _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

/-- **Ours** [`L2Filtration.denseMembership`]: if `𝒟 ∋ ⊤, ⊥` is `⊔`-closed and dense in `L`, then finite-range
filtrations with all steps in `𝒟` are dense in `L2Filtration L`. -/
theorem denseMem_of (fa : FinApprox L) (ds : DistSupp L) {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟) (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, rankDistance a b < ε)
    (x : L2Filtration L) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : L2Filtration L, (range z.step).Finite ∧ (∀ a, z.step a ∈ 𝒟) ∧ dist x z < ε := by
  obtain ⟨y, R, hy, hR, hxy⟩ := fa x (ε / 2) (half_pos hε)
  have hpos : 0 < 16 * (R : ℝ) ^ 2 + 1 := by positivity
  have hη : 0 < (ε / 2) ^ 2 / (16 * (R : ℝ) ^ 2 + 1) := by positivity
  obtain ⟨f, mono, ftop, fbot, fmem, close⟩ := monoApprox_of top bot sup dense hy.toFinset
    (hy.mem_toFinset.2 ⟨-R, hR.low _ le_rfl⟩) hη
  let z : L2Filtration L := L2Filtration.ofIsL2Filtration _ (compIs_of hy hR mono ftop fbot)
  have hz : L2Filtration.LowStepFtopData z R := ⟨fun a ha => (congrArg f (hR.low a ha)).trans ftop,
    fun a ha => (congrArg f (hR.high a ha)).trans fbot⟩
  have hyz : dist y z ≤ ε / 2 := by
    refine (ds y z R _ R.coe_nonneg hR hz (fun a => (close _ (hy.mem_toFinset.2 ⟨a, rfl⟩)).1)
      fun a => (close _ (hy.mem_toFinset.2 ⟨a, rfl⟩)).2).trans (Real.sqrt_le_iff.2 ⟨(half_pos hε).le, ?_⟩)
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith [sq_nonneg (ε / 2)]
  refine ⟨z, (hy.image f).subset (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => fmem _, ?_⟩
  linarith [dist_triangle x y z]
end L2

end OwnAbc.S07R16Density

namespace OwnAbc.S07R16Density
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms RealValuedLattice

/-! ## 3. Step functions: support, measurability, integrability (Mathlib only) -/
section Step
universe u
variable {L : Type u} [CompleteRankLattice L]

/-- **Ours** [`L2Filtration.existsHxStep`]: a finite-range filtration is `⊤` below `−R` and `⊥` above `R` for some
`R ≥ 0` (the extreme values of a finite chain are attained). -/
theorem support_of (y : L2Filtration L) (hy : (range y.step).Finite) :
    ∃ R : ℝ, 0 ≤ R ∧ L2Filtration.LowStepFtopData y R := by
  have chain : ∀ a b, y.step a ≤ y.step b ∨ y.step b ≤ y.step a := fun a b =>
    (le_total a b).elim (fun h => .inr (y.anti h)) (fun h => .inl (y.anti h))
  obtain ⟨a₀, -, hmax⟩ := Set.Finite.exists_maximalFor' y.step univ (by rw [image_univ]; exact hy) univ_nonempty
  obtain ⟨a₁, -, hmin⟩ := Set.Finite.exists_minimalFor' y.step univ (by rw [image_univ]; exact hy) univ_nonempty
  have top : y.step a₀ = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    exact (chain a a₀).elim id fun h => hmax (mem_univ a) h
  have bot : y.step a₁ = ⊥ := by
    refine le_bot_iff.1 (y.bot ▸ le_iInf fun a => ?_)
    exact (chain a₁ a).elim id fun h => hmin (mem_univ a) h
  refine ⟨|a₀| + |a₁|, by positivity, fun a ha => top_le_iff.1 (top ▸ y.anti ?_), fun a ha => le_bot_iff.1 (bot ▸ y.anti ?_)⟩
  · linarith [neg_abs_le a₀, abs_nonneg a₁]
  · linarith [le_abs_self a₁, abs_nonneg a₀]

/-- **Ours** (Mathlib only): a function of the steps of an antitone finite-range family is measurable
(each level set is an interval). -/
theorem stepMeas_of {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite) (φ : α → ℝ) :
    Measurable fun a => φ (s a) := by
  classical
  have hfib : ∀ S, MeasurableSet (s ⁻¹' {S}) := fun S => by
    refine Set.OrdConnected.measurableSet ⟨fun a ha b hb c hc => ?_⟩
    simp only [mem_preimage, mem_singleton_iff] at ha hb ⊢
    exact le_antisymm (by rw [← ha]; exact anti hc.1) (by rw [← hb]; exact anti hc.2)
  have e : (fun a => φ (s a)) = fun a => ∑ S ∈ fin.toFinset, (s ⁻¹' {S}).indicator (fun _ => φ S) a := funext fun a => by
    rw [Finset.sum_eq_single (s a)]
    · simp [indicator]
    · intro S _ hS
      simp only [indicator, mem_preimage, mem_singleton_iff]
      exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hS)
    · intro h; exact absurd (fin.mem_toFinset.2 (mem_range_self a)) h
  rw [e]
  exact Finset.measurable_sum _ fun S _ => measurable_const.indicator (hfib S)

/-- **Ours** (Mathlib only): such a function vanishing outside `(−R, R]` is integrable. -/
theorem stepInt_of {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite) (φ : α → ℝ)
    {R : ℝ} (h : ∀ a, a ∉ Ioc (-R) R → φ (s a) = 0) : Integrable fun a => φ (s a) := by
  classical
  have bound : ∀ a, ‖φ (s a)‖ ≤ ∑ S ∈ fin.toFinset, |φ S| := fun a =>
    Finset.single_le_sum (f := fun S => |φ S|) (fun _ _ => abs_nonneg _) (fin.mem_toFinset.2 (mem_range_self a))
  exact (Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne (stepMeas_of anti fin φ).aestronglyMeasurable
    (ae_of_all _ bound)).integrable_of_forall_notMem_eq_zero h
end Step

/-! ## 4. The lattice `submonoidEnd_2`: lifting, degree approximation, degree bounds -/
section ConeBasic
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem qpos_of (Λ : Frobenius K) (f : ℕ) : (0 : ℝ) < Λ.Q f := by
  unfold Frobenius.Q; exact_mod_cast pow_pos Λ.q_pos f

theorem q_succ_of (Λ : Frobenius K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [Frobenius.Q, pow_succ']

theorem coords_ne_of (s : OnePoint K) : homogeneousCoords s ≠ 0 := by
  cases s <;> simp [homogeneousCoords]

theorem coords_up_of (Λ : Frobenius K) (s : OnePoint K) :
    homogeneousCoords (Λ.up 1 s) = (Λ.φ (homogeneousCoords s).1, Λ.φ (homogeneousCoords s).2) := by
  cases s <;> simp [homogeneousCoords, Frobenius.up]

theorem up_down_of (Λ : Frobenius K) (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.down (f + 1) s) = Λ.down f s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ ((congrArg Λ.φ (Function.iterate_succ_apply' _ f a)).trans (Λ.φ.apply_symm_apply _))

/-- The pullback keeps finite degree [`SaturatedFamily.pullIdentity_2`, middle clause]. -/
def PullFin (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ 𝔟 : SaturatedFamily M, 𝔟.HasFiniteDegree → (𝔟.pull Λ).HasFiniteDegree

/-- The fibre of the pullback is the fibre at the Frobenius-moved point [`SaturatedFamily.pullIdentity_3`]. -/
def PullFib (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) (p : K × K), p ≠ 0 → (𝔟.pull Λ).fiber p = 𝔟.fiber (Λ.φ p.1, Λ.φ p.2)

/-- One pullback multiplies the degree by `q` [`SaturatedFamily.pullIdentity_2`, last clause]. -/
def PullDeg (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ 𝔟 : SaturatedFamily M, (𝔟.pull Λ).degree = Λ.q * 𝔟.degree

/-- **Ours** [`CofiniteLatticeTheory.pullIdentity_14`] (round 8). -/
theorem pullAt_of (fib : PullFib Λ M) (𝔟 : SaturatedFamily M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := funext fun s => by
  unfold SaturatedFamily.at
  rw [fib _ _ (coords_ne_of _), ← coords_up_of, up_down_of]

/-- **Ours** [`CofiniteLatticeTheory.existsReflStep`]: lift a generator from level `f` to any `g ≥ f`. -/
theorem liftGen_of (fin : PullFin Λ M) (fib : PullFib Λ M) {f g : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree)
    (hfg : f ≤ g) : ∃ 𝔠 hc, submonoidEnd_2.gen Λ g 𝔠 hc = submonoidEnd_2.gen Λ f 𝔟 h := by
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e⟩ := ih
    exact ⟨𝔠.pull Λ, fin 𝔠 hc, (Subtype.ext (pullAt_of fib 𝔠 _)).trans e⟩

/-- **Ours** [`BiSupAddNonemptyIoiTheory.exists_liftImpl`, *weight clause dropped*]: lifting keeps the lattice element
and the normalised degree `deg/Q`. -/
theorem lift_of (fin : PullFin Λ M) (fib : PullFib Λ M) (pdeg : PullDeg Λ M) {f g : ℕ} {𝔟 : SaturatedFamily M}
    (h : 𝔟.HasFiniteDegree) (hfg : f ≤ g) :
    ∃ 𝔠 hc, submonoidEnd_2.gen Λ g 𝔠 hc = submonoidEnd_2.gen Λ f 𝔟 h ∧ 𝔠.degree / Λ.Q g = 𝔟.degree / Λ.Q f := by
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl, rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e, deg⟩ := ih
    refine ⟨𝔠.pull Λ, fin 𝔠 hc, (Subtype.ext (pullAt_of fib 𝔠 _)).trans e, ?_⟩
    have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
    rw [pdeg, q_succ_of, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]
    exact deg

/-- The lattice distance is the supremum of the fibre distances [`submonoidEnd_2.iffSubBoundMonotone`]. -/
def PtDist (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (x y : submonoidEnd_2 Λ M) (ε : ℝ), rankDistance x y ≤ ε ↔ ∀ s, rankDistance (x.1 s) (y.1 s) ≤ ε

/-- **Ours** [`BiSupAddNonemptyIoiTheory.genIff`]. -/
theorem genIff_of (pd : PtDist Λ M) {x : submonoidEnd_2 Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {ε : ℝ} :
    CondSuccCondition Λ x.1 f 𝔟 ε ↔ rankDistance x (submonoidEnd_2.gen Λ f 𝔟 h) ≤ ε := by
  have e : (submonoidEnd_2.gen Λ f 𝔟 h).1 = 𝔟.at Λ f := rfl
  have := pd x (submonoidEnd_2.gen Λ f 𝔟 h) ε
  rw [e] at this
  exact ⟨fun h' => this.2 h'.2, fun h' => ⟨h, this.1 h'⟩⟩

theorem gen_congr_of {f : ℕ} {𝔞 𝔟 : SaturatedFamily M} (e : 𝔞 = 𝔟) (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) :
    submonoidEnd_2.gen Λ f 𝔞 ha = submonoidEnd_2.gen Λ f 𝔟 hb := by subst e; rfl

/-- **Ours** [`submonoidEnd_2.genBound_4`]: two lattice elements are approximated by generators at one common
level (definition of the lattice + lifting). -/
theorem genBound4_of (pd : PtDist Λ M) (fin : PullFin Λ M) (fib : PullFib Λ M) (x y : submonoidEnd_2 Λ M) {ε : ℝ}
    (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb, rankDistance x (submonoidEnd_2.gen Λ f 𝔞 ha) ≤ ε ∧
      rankDistance y (submonoidEnd_2.gen Λ f 𝔟 hb) ≤ ε := by
  obtain ⟨f, 𝔞, ha⟩ := x.2 ε hε
  obtain ⟨g, 𝔟, hb⟩ := y.2 ε hε
  obtain ⟨𝔞', ha', ea⟩ := liftGen_of fin fib ha.1 (le_max_left f g)
  obtain ⟨𝔟', hb', eb⟩ := liftGen_of fin fib hb.1 (le_max_right f g)
  exact ⟨max f g, 𝔞', 𝔟', ha', hb', by rw [ea]; exact (genIff_of pd ha.1).1 ha, by rw [eb]; exact (genIff_of pd hb.1).1 hb⟩

/-- The inner infimum in the definition of the lattice degree. -/
noncomputable def degAt (x : submonoidEnd_2 Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : SaturatedFamily M) (_ : CondSuccCondition Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degree / Λ.Q f)

theorem deg_eq_of (x : submonoidEnd_2 Λ M) :
    submonoidEnd_2.ringHomEqSupport x = ⨆ (ε : ℝ) (_ : 0 < ε), degAt x ε := rfl

/-- **Ours** [`BiSupAddNonemptyIoiTheory.genEqAeval`]: a finite-degree lattice element is approximated, at every large
level, by generators of almost no larger normalised degree (definition of the degree + lifting; the release proof
lifts with `exists_liftImpl`, which also carries the parabolic weight). -/
theorem degApprox_of (pd : PtDist Λ M) (fin : PullFin Λ M) (fib : PullFib Λ M) (pdeg : PullDeg Λ M)
    (x : submonoidEnd_2 Λ M) (hx : submonoidEnd_2.ringHomEqSupport x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, rankDistance x (submonoidEnd_2.gen Λ g 𝔠 hc) ≤ ε ∧
      𝔠.degree / Λ.Q g ≤ (submonoidEnd_2.ringHomEqSupport x).toReal + ε := by
  have lt : degAt x ε < ENNReal.ofReal ((submonoidEnd_2.ringHomEqSupport x).toReal + ε) :=
    calc degAt x ε ≤ submonoidEnd_2.ringHomEqSupport x := by rw [deg_eq_of]; exact le_iSup₂_of_le ε hε le_rfl
      _ = ENNReal.ofReal (submonoidEnd_2.ringHomEqSupport x).toReal := (ENNReal.ofReal_toReal hx).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
  simp only [degAt, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, hb, deg⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, d⟩ := lift_of fin fib pdeg hb.1 hg
  refine ⟨𝔠, hc, by rw [e]; exact (genIff_of pd hb.1).1 hb, ?_⟩
  rw [d]; exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 deg).le

/-- **Ours** [`BiSupAddNonemptyIoiTheory.eNNRealBound_23`]: degree upper bound from approximations (definition). -/
theorem degLe_of (pd : PtDist Λ M) {x : submonoidEnd_2 Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, rankDistance x (submonoidEnd_2.gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.degree / Λ.Q f ≤ c + ε) :
    submonoidEnd_2.ringHomEqSupport x ≤ ENNReal.ofReal c := by
  rw [deg_eq_of]
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, d1, d2⟩ := h (min ε δ) (lt_min hε hδ)
  calc degAt x ε ≤ ENNReal.ofReal (𝔟.degree / Λ.Q f) :=
        iInf_le_of_le f (iInf_le_of_le 𝔟 (iInf_le_of_le ((genIff_of pd hb).2 (d1.trans (min_le_left ..))) le_rfl))
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

/-- **Ours** [`BiSupAddNonemptyIoiTheory.genLeENNReal`]. -/
theorem genDeg_of (pd : PtDist Λ M) (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    submonoidEnd_2.ringHomEqSupport (submonoidEnd_2.gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degree / Λ.Q f) := by
  rw [deg_eq_of]
  exact iSup₂_le fun ε hε => iInf_le_of_le f (iInf_le_of_le 𝔟
    (iInf_le_of_le ((genIff_of pd h).2 ((rank_self_of _).trans_le hε.le)) le_rfl))

/-- **Ours** [`BiSupAddNonemptyIoiTheory.cBound_2`]: the lattice degree is lower semicontinuous along sequences. -/
theorem degLsc_of (pd : PtDist Λ M) (fin : PullFin Λ M) (fib : PullFib Λ M) (pdeg : PullDeg Λ M)
    (x : ℕ → submonoidEnd_2 Λ M) (y : submonoidEnd_2 Λ M) (c : ℝ≥0∞)
    (h : Tendsto (fun i => rankDistance (x i) y) atTop (𝓝 0)) (hc : ∀ i, submonoidEnd_2.ringHomEqSupport (x i) ≤ c) :
    submonoidEnd_2.ringHomEqSupport y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hfin
  · exact le_top
  refine (degLe_of pd fun ε hε => ?_).trans_eq (ENNReal.ofReal_toReal hfin)
  obtain ⟨i, hi⟩ := (h.eventually_lt_const (half_pos hε)).exists
  obtain ⟨f, 𝔟, hb, d1, d2⟩ :=
    (degApprox_of pd fin fib pdeg (x i) (ne_top_of_le_ne_top hfin (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, ?_⟩
  · linarith [rank_tri_of y (x i) (submonoidEnd_2.gen Λ f 𝔟 hb), rank_comm_of y (x i)]
  · linarith [ENNReal.toReal_mono hfin (hc i)]

/-! Facts about saturated families, as hypotheses. -/

/-- Meets and joins of finite-degree families have finite degree [`HasFiniteDegree.degreeOfLeN`,
`HasFiniteDegree.algebraicIndependentAlgebraic`]. -/
def FamFin (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ 𝔞 𝔟 : SaturatedFamily M, 𝔞.HasFiniteDegree → 𝔟.HasFiniteDegree →
    (𝔞.degreeOfLeN 𝔟).HasFiniteDegree ∧ (𝔞.algebraicIndependentAlgebraic 𝔟).HasFiniteDegree

/-- Generators commute with meets [`submonoidEnd_2.genIdentity_2`]. -/
def GenMeet (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (f : ℕ) (𝔞 𝔟 : SaturatedFamily M) (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree)
    (hab : (𝔞.degreeOfLeN 𝔟).HasFiniteDegree),
    submonoidEnd_2.gen Λ f (𝔞.degreeOfLeN 𝔟) hab = submonoidEnd_2.gen Λ f 𝔞 ha ⊓ submonoidEnd_2.gen Λ f 𝔟 hb

/-- Generators commute with joins [`submonoidEnd_2.genIdentity_8`]. -/
def GenJoin (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (f : ℕ) (𝔞 𝔟 : SaturatedFamily M) (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree)
    (hab : (𝔞.algebraicIndependentAlgebraic 𝔟).HasFiniteDegree),
    submonoidEnd_2.gen Λ f (𝔞.algebraicIndependentAlgebraic 𝔟) hab = submonoidEnd_2.gen Λ f 𝔞 ha ⊔ submonoidEnd_2.gen Λ f 𝔟 hb

/-- Submodularity of the degree of saturated families [`SaturatedFamily.drop`, `T = ∅`]. -/
def FamDrop (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ 𝔞 𝔟 : SaturatedFamily M, 𝔞.HasFiniteDegree → 𝔟.HasFiniteDegree →
    (𝔞.algebraicIndependentAlgebraic 𝔟).degree + (𝔞.degreeOfLeN 𝔟).degree ≤ 𝔞.degree + 𝔟.degree

/-- Degrees are nonnegative [`SaturatedFamily.valueNonneg_33`]. -/
def DegNonneg (M : FiniteMassSubmoduleSystem.{0} K) : Prop := ∀ 𝔟 : SaturatedFamily M, 0 ≤ 𝔟.degree

/-- Constant families have degree `0` [`SaturatedFamily.constEqZero`]. -/
def ConstDeg (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ S : M.Sub Unit, (SaturatedFamily.const S).HasFiniteDegree ∧ (SaturatedFamily.const S).degree = 0

/-- Fibres of a constant family [`SaturatedFamily.constEqS`]. -/
def ConstFib (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (S : M.Sub Unit) (p : K × K), (SaturatedFamily.const S).fiber p = S

/-- The top and bottom of the lattice are the constant functions [`submonoidEnd_2.submonoidEndEqTop`, `…EqBot`]. -/
def TopBotFib (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ s, (⊤ : submonoidEnd_2 Λ M).1 s = ⊤ ∧ (⊥ : submonoidEnd_2 Λ M).1 s = ⊥

theorem genTop_of (cf : ConstFib M) (tb : TopBotFib Λ M) (f : ℕ) (h : (SaturatedFamily.const (⊤ : M.Sub Unit)).HasFiniteDegree) :
    submonoidEnd_2.gen Λ f (SaturatedFamily.const ⊤) h = ⊤ :=
  Subtype.ext (funext fun s => (cf ⊤ _).trans (tb s).1.symm)

theorem genBot_of (cf : ConstFib M) (tb : TopBotFib Λ M) (f : ℕ) (h : (SaturatedFamily.const (⊥ : M.Sub Unit)).HasFiniteDegree) :
    submonoidEnd_2.gen Λ f (SaturatedFamily.const ⊥) h = ⊥ :=
  Subtype.ext (funext fun s => (cf ⊥ _).trans (tb s).2.symm)

/-- **Ours** [`MonotoneOnToRealTheory.submonoidEndEqZero_2`, `botIdentity_7`]: `⊤` and `⊥` have degree `0`. -/
theorem degTop_of (pd : PtDist Λ M) (cd : ConstDeg M) (cf : ConstFib M) (tb : TopBotFib Λ M) :
    submonoidEnd_2.ringHomEqSupport (⊤ : submonoidEnd_2 Λ M) = 0 := by
  refine le_antisymm ?_ bot_le
  have := genDeg_of pd (Λ := Λ) 0 _ (cd ⊤).1
  rwa [genTop_of cf tb, (cd ⊤).2, zero_div, ENNReal.ofReal_zero] at this

theorem degBot_of (pd : PtDist Λ M) (cd : ConstDeg M) (cf : ConstFib M) (tb : TopBotFib Λ M) :
    submonoidEnd_2.ringHomEqSupport (⊥ : submonoidEnd_2 Λ M) = 0 := by
  refine le_antisymm ?_ bot_le
  have := genDeg_of pd (Λ := Λ) 0 _ (cd ⊥).1
  rwa [genBot_of cf tb, (cd ⊥).2, zero_div, ENNReal.ofReal_zero] at this

/-- **Ours** [`BiSupAddNonemptyIoiTheory.genBound_7`]: approximants of `x`, `y` give approximants of `x ⊔ y`, `x ⊓ y`. -/
theorem genSupInf_of (gj : GenJoin Λ M) (gm : GenMeet Λ M) {x y : submonoidEnd_2 Λ M} {f : ℕ} {𝔞 𝔟 : SaturatedFamily M}
    {ha : 𝔞.HasFiniteDegree} {hb : 𝔟.HasFiniteDegree} (hm : (𝔞.degreeOfLeN 𝔟).HasFiniteDegree)
    (hj : (𝔞.algebraicIndependentAlgebraic 𝔟).HasFiniteDegree) {η : ℝ}
    (h1 : rankDistance x (submonoidEnd_2.gen Λ f 𝔞 ha) ≤ η) (h2 : rankDistance y (submonoidEnd_2.gen Λ f 𝔟 hb) ≤ η) :
    rankDistance (x ⊔ y) (submonoidEnd_2.gen Λ f _ hj) ≤ 2 * η ∧ rankDistance (x ⊓ y) (submonoidEnd_2.gen Λ f _ hm) ≤ 2 * η := by
  have := quad_of x (submonoidEnd_2.gen Λ f 𝔞 ha) y (submonoidEnd_2.gen Λ f 𝔟 hb)
  rw [← gj f 𝔞 𝔟 ha hb hj, ← gm f 𝔞 𝔟 ha hb hm] at this
  constructor <;> linarith [rank_nonneg_of (x ⊔ y) (submonoidEnd_2.gen Λ f _ hj), rank_nonneg_of (x ⊓ y) (submonoidEnd_2.gen Λ f _ hm)]

/-- **Ours** [half of `submonoidEnd_2.addBound_63`]: `deg (x ⊔ y) ≤ deg x + deg y` (approximate both at one level,
join the approximants, submodularity of the family degree). -/
theorem degSup_of (pd : PtDist Λ M) (fin : PullFin Λ M) (fib : PullFib Λ M) (pdeg : PullDeg Λ M) (ff : FamFin M)
    (gj : GenJoin Λ M) (gm : GenMeet Λ M) (dr : FamDrop M) (dn : DegNonneg M) (x y : submonoidEnd_2 Λ M)
    (hx : submonoidEnd_2.ringHomEqSupport x ≠ ∞) (hy : submonoidEnd_2.ringHomEqSupport y ≠ ∞) :
    submonoidEnd_2.ringHomEqSupport (x ⊔ y) ≤
      ENNReal.ofReal ((submonoidEnd_2.ringHomEqSupport x).toReal + (submonoidEnd_2.ringHomEqSupport y).toReal) := by
  refine degLe_of pd fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, d1, e1⟩, 𝔟, hb, d2, e2⟩ :=
    ((degApprox_of pd fin fib pdeg x hx (half_pos hε)).and (degApprox_of pd fin fib pdeg y hy (half_pos hε))).exists
  obtain ⟨hm, hj⟩ := ff 𝔞 𝔟 ha hb
  refine ⟨f, _, hj, (genSupInf_of gj gm hm hj d1 d2).1.trans (by linarith), ?_⟩
  have q := qpos_of Λ f
  have : (𝔞.algebraicIndependentAlgebraic 𝔟).degree / Λ.Q f ≤ 𝔞.degree / Λ.Q f + 𝔟.degree / Λ.Q f := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [dr 𝔞 𝔟 ha hb, dn (𝔞.degreeOfLeN 𝔟)]) q.le
  linarith

end ConeBasic

end OwnAbc.S07R16Density

namespace OwnAbc.S07R16Density
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms RealValuedLattice

/-! ## 5. The three density lemmas -/
section Density
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`MonotoneOnToRealTheory.existsIsAlgebraicEval`]: L²-filtrations of the perfected lattice with finitely
many steps, each of finite degree, are dense. Finite-degree elements contain `⊤, ⊥`, are closed under `⊔`
(`degSup_of`) and are dense (generators), so the generic `denseMem_of` applies. -/
theorem existsIsAlgebraicEval_of (fa : FinApprox (submonoidEnd_2 Λ M)) (ds : DistSupp (submonoidEnd_2 Λ M))
    (pd : PtDist Λ M) (fin : PullFin Λ M) (fib : PullFib Λ M) (pdeg : PullDeg Λ M) (ff : FamFin M) (gj : GenJoin Λ M)
    (gm : GenMeet Λ M) (dr : FamDrop M) (dn : DegNonneg M) (cd : ConstDeg M) (cf : ConstFib M) (tb : TopBotFib Λ M)
    (ξ : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : submonoidEnd Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).ringHomEqSupport ≠ ∞) ∧ dist ξ y < ε := by
  refine denseMem_of fa ds (𝒟 := {x : submonoidEnd_2 Λ M | x.ringHomEqSupport ≠ ∞})
    (by simp only [mem_ofPred_eq, degTop_of pd cd cf tb]; exact ENNReal.zero_ne_top)
    (by simp only [mem_ofPred_eq, degBot_of pd cd cf tb]; exact ENNReal.zero_ne_top)
    (fun x hx y hy => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (degSup_of pd fin fib pdeg ff gj gm dr dn x y hx hy))
    (fun x δ hδ => ?_) ξ hε
  obtain ⟨f, 𝔟, hb⟩ := x.2 (δ / 2) (half_pos hδ)
  exact ⟨submonoidEnd_2.gen Λ f 𝔟 hb.1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (genDeg_of pd f 𝔟 hb.1),
    ((genIff_of pd hb.1).1 hb).trans_lt (half_lt_self hδ)⟩

/-- Approximation of a lattice element at level `f` with degree control [`MonotoneOnToRealTheory.ValuationCondition`]. -/
structure VC (x : submonoidEnd_2 Λ M) (f : ℕ) (𝔟 : SaturatedFamily M) (ε : ℝ) : Prop where
  fin : 𝔟.HasFiniteDegree
  near : rankDistance x (submonoidEnd_2.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.degree / Λ.Q f ≤ (submonoidEnd_2.ringHomEqSupport x).toReal + ε

theorem VC.mono {x : submonoidEnd_2 Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {ε ε' : ℝ} (h : VC x f 𝔟 ε) (le : ε ≤ ε') :
    VC x f 𝔟 ε' := ⟨h.fin, h.near.trans le, h.dg.trans (by linarith)⟩

theorem vcTop_of (pd : PtDist Λ M) (cd : ConstDeg M) (cf : ConstFib M) (tb : TopBotFib Λ M) (f : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    VC (⊤ : submonoidEnd_2 Λ M) f (SaturatedFamily.const ⊤) δ :=
  ⟨(cd ⊤).1, by rw [genTop_of cf tb, rank_self_of]; exact hδ,
    by rw [(cd ⊤).2, zero_div]; exact add_nonneg ENNReal.toReal_nonneg hδ⟩

theorem vcBot_of (pd : PtDist Λ M) (cd : ConstDeg M) (cf : ConstFib M) (tb : TopBotFib Λ M) (f : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    VC (⊥ : submonoidEnd_2 Λ M) f (SaturatedFamily.const ⊥) δ :=
  ⟨(cd ⊥).1, by rw [genBot_of cf tb, rank_self_of]; exact hδ,
    by rw [(cd ⊥).2, zero_div]; exact add_nonneg ENNReal.toReal_nonneg hδ⟩

/-- **Ours** [`MonotoneOnToRealTheory.toRealBound`]: generators close to `x` have normalised degree at least
`deg x − ε` (lower semicontinuity, from the definition of the degree). -/
theorem toRealBound_of (pd : PtDist Λ M) (dn : DegNonneg M) {x : submonoidEnd_2 Λ M}
    (hx : submonoidEnd_2.ringHomEqSupport x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ f 𝔡 (h : 𝔡.HasFiniteDegree),
    rankDistance x (submonoidEnd_2.gen Λ f 𝔡 h) ≤ η → (submonoidEnd_2.ringHomEqSupport x).toReal - ε ≤ 𝔡.degree / Λ.Q f := by
  have nonneg : ∀ f (𝔡 : SaturatedFamily M), 0 ≤ 𝔡.degree / Λ.Q f := fun f 𝔡 => div_nonneg (dn 𝔡) (qpos_of Λ f).le
  rcases le_or_gt ((submonoidEnd_2.ringHomEqSupport x).toReal - ε) 0 with h₀ | h₀
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h₀.trans (nonneg f 𝔡)⟩
  have lt : ENNReal.ofReal ((submonoidEnd_2.ringHomEqSupport x).toReal - ε) < submonoidEnd_2.ringHomEqSupport x :=
    (ENNReal.ofReal_lt_iff_lt_toReal h₀.le hx).2 (by linarith)
  have lt2 := lt.trans_eq (deg_eq_of x)
  obtain ⟨η, lt3⟩ := lt_iSup_iff.1 lt2
  obtain ⟨hη, lt4⟩ := lt_iSup_iff.1 lt3
  refine ⟨η, hη, fun f 𝔡 h hn => (ENNReal.ofReal_le_ofReal_iff (nonneg f 𝔡)).1 (lt4.le.trans ?_)⟩
  exact iInf₂_le_of_le f 𝔡 (iInf_le _ ((genIff_of pd h).2 hn))

/-- **Ours** [`MonotoneOnToRealTheory.appEqRel`]: given `y ≤ x` and a good approximant `𝔠` of `x`, the meet of `𝔠`
with a good approximant of `y` is a good approximant of `y` below `𝔠` (quadrilateral inequality + submodularity of
the family degree + lower semicontinuity of the degree). -/
theorem appEqRel_of (pd : PtDist Λ M) (fin : PullFin Λ M) (fib : PullFib Λ M) (pdeg : PullDeg Λ M) (ff : FamFin M)
    (gj : GenJoin Λ M) (gm : GenMeet Λ M) (dr : FamDrop M) (dn : DegNonneg M)
    {x y : submonoidEnd_2 Λ M} (le : y ≤ x) (hx : submonoidEnd_2.ringHomEqSupport x ≠ ∞)
    (hy : submonoidEnd_2.ringHomEqSupport y ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, VC x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, VC y f 𝔟 ε := by
  obtain ⟨η, hη, env⟩ := toRealBound_of pd dn hx (ε := ε / 3) (by positivity)
  have hδ : 0 < min (ε / 3) (η / 2) := by positivity
  have δ₁ := min_le_left (ε / 3) (η / 2)
  have δ₂ := min_le_right (ε / 3) (η / 2)
  refine ⟨_, hδ, (degApprox_of pd fin fib pdeg y hy hδ).mono fun f ⟨𝔟, hbf, nb, db⟩ 𝔠 hc => ?_⟩
  obtain ⟨hm, hj⟩ := ff 𝔟 𝔠 hbf hc.fin
  have both := quad_of y (submonoidEnd_2.gen Λ f 𝔟 hbf) x (submonoidEnd_2.gen Λ f 𝔠 hc.fin)
  rw [sup_eq_right.2 le, inf_eq_left.2 le, ← gm f 𝔟 𝔠 hbf hc.fin hm, ← gj f 𝔟 𝔠 hbf hc.fin hj] at both
  have n1 := rank_nonneg_of x (submonoidEnd_2.gen Λ f _ hj)
  have n2 := rank_nonneg_of y (submonoidEnd_2.gen Λ f _ hm)
  have nc := hc.near
  refine ⟨𝔟.degreeOfLeN 𝔠, fun _ => inf_le_right, hm, by linarith, ?_⟩
  have join := env f _ hj (by linarith)
  have sub := div_le_div_of_nonneg_right (dr 𝔟 𝔠 hbf hc.fin) (qpos_of Λ f).le
  rw [add_div, add_div] at sub
  linarith [hc.dg]

/-- **Ours** [`MonotoneOnToRealTheory.monotoneOnMemValuationCondition`]: a finite chain of finite-degree lattice
elements is approximated, at every large level, by a monotone family of good approximants (induction on the chain
from the top, using `appEqRel_of`). -/
theorem chain_of (pd : PtDist Λ M) (fin : PullFin Λ M) (fib : PullFib Λ M) (pdeg : PullDeg Λ M) (ff : FamFin M)
    (gj : GenJoin Λ M) (gm : GenMeet Λ M) (dr : FamDrop M) (dn : DegNonneg M) (cd : ConstDeg M) (cf : ConstFib M)
    (tb : TopBotFib Λ M) (s : Finset (submonoidEnd_2 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (submonoidEnd_2 Λ M)))
    (hs : ∀ x ∈ s, submonoidEnd_2.ringHomEqSupport x ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ F : submonoidEnd_2 Λ M → SaturatedFamily M, MonotoneOn F s ∧ ∀ x ∈ s, VC x f (F x) ε := by
  classical
  induction s using Finset.induction_on_min_value (val : submonoidEnd_2 Λ M → ℝ) generalizing ε with
  | empty => exact .of_forall fun f => ⟨fun _ => SaturatedFamily.const ⊤, monotoneOn_const, by simp⟩
  | insert y s hy low ih =>
    have hs' : ∀ x ∈ s, submonoidEnd_2.ringHomEqSupport x ≠ ∞ := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have ch' : IsChain (· ≤ ·) (s : Set (submonoidEnd_2 Λ M)) := chain.mono (by simp)
    have cmp : ∀ x ∈ insert y s, ∀ x' ∈ insert y s, val x ≤ val x' → x ≤ x' := fun x hx x' hx' h =>
      (chain.total hx hx').elim id fun h' => (eq_of_le_val_of h' h).ge
    obtain ⟨x, hx, le, least⟩ : ∃ x : submonoidEnd_2 Λ M, submonoidEnd_2.ringHomEqSupport x ≠ ∞ ∧ y ≤ x ∧
        ∀ f δ (F : submonoidEnd_2 Λ M → SaturatedFamily M), 0 ≤ δ → MonotoneOn F s → (∀ x ∈ s, VC x f (F x) δ) →
          ∃ 𝔠, VC x f 𝔠 δ ∧ ∀ x' ∈ s, 𝔠 ≤ F x' := by
      rcases s.eq_empty_or_nonempty with rfl | ne
      · exact ⟨⊤, by rw [degTop_of pd cd cf tb]; exact ENNReal.zero_ne_top, le_top,
          fun f δ F hδ _ _ => ⟨_, vcTop_of pd cd cf tb f hδ, by simp⟩⟩
      · obtain ⟨x, hx, min⟩ := s.exists_min_image val ne
        exact ⟨x, hs' x hx, cmp _ (by simp) _ (by simp [hx]) (low x hx), fun f δ F _ mono good =>
          ⟨F x, good x hx, fun x' hx' => mono hx hx' (cmp _ (by simp [hx]) _ (by simp [hx']) (min x' hx'))⟩⟩
    obtain ⟨δ, hδ, ext⟩ := appEqRel_of pd fin fib pdeg ff gj gm dr dn le hx (hs y (by simp)) hε
    filter_upwards [ext, ih ch' hs' (lt_min hδ hε)] with f ext ⟨F, mono, good⟩
    obtain ⟨𝔠, hc, below⟩ := least f δ F hδ.le mono fun x hx => (good x hx).mono (min_le_left _ _)
    obtain ⟨𝔟, hle, hb⟩ := ext 𝔠 hc
    have upd : ∀ x ∈ s, Function.update F y 𝔟 x = F x := fun x hx =>
      Function.update_of_ne (ne_of_mem_of_not_mem hx hy) _ _
    refine ⟨Function.update F y 𝔟, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact le_rfl
      · rw [upd b hb', Function.update_self]; exact hle.trans (below b hb')
      · rw [hab.antisymm (cmp _ hb _ ha (low a ha'))]
      · rw [upd a ha', upd b hb']; exact mono ha' hb' hab
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · rwa [Function.update_self]
      · rw [upd a ha']; exact (good a ha').mono (min_le_right _ _)

/-- Every family lies between the constant families `⊥` and `⊤` [`MonotoneOnToRealTheory.constBound`, `constBound_2`]. -/
def ConstBounds (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ 𝔟 : SaturatedFamily M, 𝔟 ≤ SaturatedFamily.const ⊤ ∧ SaturatedFamily.const ⊥ ≤ 𝔟

/-- **Ours** [`MonotoneOnToRealTheory.monotoneOnEqConst`]: as `chain_of`, with `⊤ ↦ const ⊤`, `⊥ ↦ const ⊥`. -/
theorem monoFam_of (pd : PtDist Λ M) (fin : PullFin Λ M) (fib : PullFib Λ M) (pdeg : PullDeg Λ M) (ff : FamFin M)
    (gj : GenJoin Λ M) (gm : GenMeet Λ M) (dr : FamDrop M) (dn : DegNonneg M) (cd : ConstDeg M) (cf : ConstFib M)
    (tb : TopBotFib Λ M) (cb : ConstBounds M) (s : Finset (submonoidEnd_2 Λ M))
    (chain : IsChain (· ≤ ·) (s : Set (submonoidEnd_2 Λ M)))
    (hs : ∀ x ∈ s, submonoidEnd_2.ringHomEqSupport x ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ F : submonoidEnd_2 Λ M → SaturatedFamily M, MonotoneOn F s ∧ (∀ x ∈ s, VC x f (F x) ε) ∧
      F ⊤ = SaturatedFamily.const ⊤ ∧ F ⊥ = SaturatedFamily.const ⊥ := by
  classical
  filter_upwards [chain_of pd fin fib pdeg ff gj gm dr dn cd cf tb s chain hs hε] with f ⟨F, mono, good⟩
  let G : submonoidEnd_2 Λ M → SaturatedFamily M := fun x =>
    if x = ⊤ ∨ x = ⊥ then SaturatedFamily.const (x.1 OnePoint.infty) else F x
  have top : G ⊤ = SaturatedFamily.const ⊤ := by simp [G, (tb OnePoint.infty).1]
  have bot : G ⊥ = SaturatedFamily.const ⊥ := by simp [G, (tb OnePoint.infty).2]
  refine ⟨G, fun a ha b hb hab => ?_, fun a ha => ?_, top, bot⟩
  · by_cases hb' : b = ⊤
    · rw [hb', top]; exact (cb _).1
    by_cases ha' : a = ⊥
    · rw [ha', bot]; exact (cb _).2
    have h₁ : ¬(a = ⊤ ∨ a = ⊥) := not_or.2 ⟨fun e => hb' (top_le_iff.1 (e ▸ hab)), ha'⟩
    have h₂ : ¬(b = ⊤ ∨ b = ⊥) := not_or.2 ⟨hb', fun e => ha' (le_bot_iff.1 (e ▸ hab))⟩
    simpa only [G, ite_eq_right h₁, ite_eq_right h₂] using mono ha hb hab
  · by_cases h : a = ⊤ ∨ a = ⊥
    · rcases h with rfl | rfl
      · rw [top]; exact vcTop_of pd cd cf tb f hε.le
      · rw [bot]; exact vcBot_of pd cd cf tb f hε.le
    · simpa only [G, ite_eq_right h] using good a ha

end Density
end OwnAbc.S07R16Density

namespace OwnAbc.S07R16Density
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms RealValuedLattice

section Density2
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`MonotoneOnToRealTheory.rootSharpMordellConjecture_4`]: a monotone family of finite-degree saturated
families on the steps of a finite-range filtration (with `⊤ ↦ const ⊤`, `⊥ ↦ const ⊥`) is a saturated filtration. -/
noncomputable def satFilt (y : submonoidEnd Λ M) (hy : (range y.step).Finite) {R : ℝ} (hR : L2Filtration.LowStepFtopData y R)
    (F : submonoidEnd_2 Λ M → SaturatedFamily M) (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).HasFiniteDegree) (top : F ⊤ = SaturatedFamily.const ⊤)
    (bot : F ⊥ = SaturatedFamily.const ⊥) : SaturatedFiltration M where
  step a := F (y.step a)
  fin := (hy.image F).subset (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := stepLeft_of y hy a
    refine ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F (le_antisymm (e ▸ y.anti ?_) (y.anti hs.2))⟩
    have := hs.1
    linarith
  low := ⟨-R, by rw [hR.low _ le_rfl, top]⟩
  high := ⟨R + 1, by rw [hR.high _ (by linarith), bot]⟩

/-- **Ours** [`MonotoneOnToRealTheory.distLeAdd_34`]: a finite-range, finite-degree filtration is approximated at every
large Frobenius level by a saturated filtration, with degree control. Distance: pointwise closeness of the steps
(`monoFam_of`) on a bounded window (`DistSupp`). Degree: integrate the pointwise degree bound over the window. -/
theorem distLeAdd34_of (ds : DistSupp (submonoidEnd_2 Λ M)) (pd : PtDist Λ M) (fin : PullFin Λ M) (fib : PullFib Λ M)
    (pdeg : PullDeg Λ M) (ff : FamFin M) (gj : GenJoin Λ M) (gm : GenMeet Λ M) (dr : FamDrop M) (dn : DegNonneg M)
    (cd : ConstDeg M) (cf : ConstFib M) (tb : TopBotFib Λ M) (cb : ConstBounds M)
    {y : submonoidEnd Λ M} (fy : (range y.step).Finite) (hy : ∀ a, (y.step a).ringHomEqSupport ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist y (c.submonoidEnd_3 Λ f) ≤ ε ∧
      c.ringHomEqSupport / Λ.Q f ≤ y.ringHomEqSupport + ε := by
  obtain ⟨R, hR0, hR⟩ := support_of y fy
  have p1 : 0 < 16 * R ^ 2 + 1 := by positivity
  have p2 : 0 < 2 * R + 1 := by positivity
  have hδ : 0 < min (ε ^ 2 / (16 * R ^ 2 + 1)) (ε / (2 * R + 1)) := lt_min (by positivity) (by positivity)
  set δ := min (ε ^ 2 / (16 * R ^ 2 + 1)) (ε / (2 * R + 1)) with hδdef
  have δ₁ : 16 * R ^ 2 * δ ≤ ε ^ 2 := by
    have h := min_le_left (ε ^ 2 / (16 * R ^ 2 + 1)) (ε / (2 * R + 1))
    rw [← hδdef, le_div_iff₀ p1] at h
    nlinarith
  have δ₂ : 2 * R * δ ≤ ε := by
    have h := min_le_right (ε ^ 2 / (16 * R ^ 2 + 1)) (ε / (2 * R + 1))
    rw [← hδdef, le_div_iff₀ p2] at h
    nlinarith
  have mem : ∀ a, y.step a ∈ fy.toFinset := fun a => fy.mem_toFinset.2 (mem_range_self a)
  filter_upwards [monoFam_of pd fin fib pdeg ff gj gm dr dn cd cf tb cb fy.toFinset
    (by rw [fy.coe_toFinset]; exact y.anti.isChain_range)
    (fun x hx => by obtain ⟨a, rfl⟩ := fy.mem_toFinset.1 hx; exact hy a) hδ] with f ⟨F, mono, good, top, bot⟩
  let c := satFilt y fy hR F (fy.coe_toFinset ▸ mono) (fun a => (good _ (mem a)).fin) top bot
  have stepc : ∀ a, (c.submonoidEnd_3 Λ f).step a = submonoidEnd_2.gen Λ f (F (y.step a)) ((good _ (mem a)).fin) :=
    fun a => rfl
  have hc : L2Filtration.LowStepFtopData (c.submonoidEnd_3 Λ f) R :=
    ⟨fun a ha => by rw [stepc, gen_congr_of ((congrArg F (hR.low a ha)).trans top) _ (cd ⊤).1, genTop_of cf tb],
      fun a ha => by rw [stepc, gen_congr_of ((congrArg F (hR.high a ha)).trans bot) _ (cd ⊥).1, genBot_of cf tb]⟩
  have near : ∀ a, rankDistance (y.step a) ((c.submonoidEnd_3 Λ f).step a) ≤ δ := fun a => (good _ (mem a)).near
  refine ⟨c, (ds y _ R δ hR0 hR hc (fun a => (rel_le_rank_of _ _).trans (near a))
    fun a => (rel_le_rank_of _ _).trans ((rank_comm_of _ _).trans_le (near a))).trans
      (Real.sqrt_le_iff.2 ⟨hε.le, δ₁⟩), ?_⟩
  let gf : ℝ → ℝ := fun a => (F (y.step a)).degree / Λ.Q f
  let hf : ℝ → ℝ := fun a => (submonoidEnd_2.ringHomEqSupport (y.step a)).toReal
  have outside : ∀ a, a ∉ Ioc (-R) R → gf a = 0 ∧ hf a = 0 := fun a ha => by
    rcases le_or_gt a (-R) with h1 | h1
    · have e := hR.low a h1
      simp only [gf, hf, e, top, (cd ⊤).2, zero_div, degTop_of pd cd cf tb, ENNReal.toReal_zero, and_self]
    · have h2 : R < a := by
        by_contra h2
        exact ha ⟨h1, not_lt.1 h2⟩
      have e := hR.high a h2
      simp only [gf, hf, e, bot, (cd ⊥).2, zero_div, degBot_of pd cd cf tb, ENNReal.toReal_zero, and_self]
  have gi : Integrable gf := stepInt_of y.anti fy (fun S => (F S).degree / Λ.Q f) (fun a ha => (outside a ha).1)
  have hi : Integrable hf :=
    stepInt_of y.anti fy (fun S => (submonoidEnd_2.ringHomEqSupport S).toReal) (fun a ha => (outside a ha).2)
  have ii : Integrable ((Ioc (-R) R).indicator fun _ => δ) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have pt : ∀ a, gf a ≤ hf a + (Ioc (-R) R).indicator (fun _ => δ) a := fun a => by
    by_cases ha : a ∈ Ioc (-R) R
    · rw [indicator_of_mem ha]; exact (good _ (mem a)).dg
    · rw [indicator_of_notMem ha, (outside a ha).1, (outside a ha).2, add_zero]
  have hii : ∫ a, (Ioc (-R) R).indicator (fun _ => δ) a = 2 * R * δ := by
    rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring
  have int_le : ∫ a, gf a ≤ ∫ a, (hf a + (Ioc (-R) R).indicator (fun _ => δ) a) := integral_mono gi (hi.add ii) pt
  rw [integral_add hi ii, hii] at int_le
  have cdeg : c.ringHomEqSupport / Λ.Q f = ∫ a, gf a := by
    show (∫ a, (F (y.step a)).degree) / Λ.Q f = _
    rw [integral_div]
  have ydeg : y.ringHomEqSupport = ∫ a, hf a := by
    show (∫⁻ a, submonoidEnd_2.ringHomEqSupport (y.step a)).toReal = _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => ENNReal.toReal_nonneg) hi.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun a => (ENNReal.ofReal_toReal (hy a)).symm
  rw [cdeg, ydeg]
  linarith

/-- Generic L² density with an integrated lower semicontinuous weight that does not increase: truncate, and
discretise at a well-chosen offset (an averaging argument over the offset)
[`ValBotLintegralLiminfLeTheory.BotTopRankBoundLiminfData.existsIsAlgebraicEval`]. -/
def AvgApprox (L : Type) [CompleteRankLattice L] : Prop :=
  ∀ (e : L → ℝ≥0∞), ValBotLintegralLiminfLeTheory.BotTopRankBoundLiminfData e → ∀ (x : L2Filtration L) (η : ℝ), 0 < η →
    ∃ y : L2Filtration L, (range y.step).Finite ∧ dist x y < η ∧ ∫⁻ a, e (y.step a) ≤ ∫⁻ a, e (x.step a)

/-- **Ours** [`MonotoneOnToRealTheory.eRealSubmonoidEnd_2`, the part used]: the lattice degree vanishes at `⊤`, `⊥`
and is lower semicontinuous. -/
theorem degData_of (pd : PtDist Λ M) (fin : PullFin Λ M) (fib : PullFib Λ M) (pdeg : PullDeg Λ M) (cd : ConstDeg M)
    (cf : ConstFib M) (tb : TopBotFib Λ M) :
    ValBotLintegralLiminfLeTheory.BotTopRankBoundLiminfData (submonoidEnd_2.ringHomEqSupport : submonoidEnd_2 Λ M → ℝ≥0∞) := by
  refine ⟨degBot_of pd cd cf tb, degTop_of pd cd cf tb, ?_⟩
  let _ := RealValuedLattice.metricSpaceInProof (L := submonoidEnd_2 Λ M)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
  exact degLsc_of pd fin fib pdeg x y c (tendsto_iff_dist_tendsto_zero.1 lim) hx

/-- **Ours** [`MonotoneOnToRealTheory.stepDistinct_3`]: finite total degree forces finite degree of every step of a
finite-range filtration (each step is held on an interval of positive length). -/
theorem stepFin_of {ξ : submonoidEnd Λ M} (fξ : (range ξ.step).Finite) (h : ξ.MatrixSubmonoidEndCondition) (a : ℝ) :
    (ξ.step a).ringHomEqSupport ≠ ∞ := by
  obtain ⟨b, hb, e⟩ := stepLeft_of ξ fξ a
  intro top
  apply h
  show ∫⁻ a, submonoidEnd_2.ringHomEqSupport (ξ.step a) = ∞
  refine top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Icc b a) _))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [← top, le_antisymm (ξ.anti hc.1 |>.trans e.le) (ξ.anti hc.2)]]
  simp [hb]

/-- **Ours** [`MonotoneOnToRealTheory.rangeStrictBound_3`]: finite-degree filtrations are approximated by
finite-range ones of no larger degree. -/
theorem rangeStrictBound3_of (avg : AvgApprox (submonoidEnd_2 Λ M)) (pd : PtDist Λ M) (fin : PullFin Λ M)
    (fib : PullFib Λ M) (pdeg : PullDeg Λ M) (cd : ConstDeg M) (cf : ConstFib M) (tb : TopBotFib Λ M)
    {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) {ε : ℝ} (hε : 0 < ε) : ∃ y : submonoidEnd Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).ringHomEqSupport ≠ ∞) ∧ dist ξ y < ε ∧ y.ringHomEqSupport ≤ ξ.ringHomEqSupport := by
  obtain ⟨y, fy, close, le⟩ := avg _ (degData_of pd fin fib pdeg cd cf tb) ξ ε hε
  have le' : submonoidEnd.matrixInProof_16 (Λ := Λ) y ≤ ξ.matrixInProof_16 := le
  exact ⟨y, fy, stepFin_of fy (ne_top_of_le_ne_top h le'), close, ENNReal.toReal_mono h le'⟩

/-- **Ours** [`MonotoneOnToRealTheory.distLeAdd_24`]: density with degree control for every finite-degree element. -/
theorem distLeAdd24_of (avg : AvgApprox (submonoidEnd_2 Λ M)) (ds : DistSupp (submonoidEnd_2 Λ M)) (pd : PtDist Λ M)
    (fin : PullFin Λ M) (fib : PullFib Λ M) (pdeg : PullDeg Λ M) (ff : FamFin M) (gj : GenJoin Λ M) (gm : GenMeet Λ M)
    (dr : FamDrop M) (dn : DegNonneg M) (cd : ConstDeg M) (cf : ConstFib M) (tb : TopBotFib Λ M) (cb : ConstBounds M)
    {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧
      c.ringHomEqSupport / Λ.Q f ≤ ξ.ringHomEqSupport + ε := by
  obtain ⟨y, fy, hy, close, le⟩ := rangeStrictBound3_of avg pd fin fib pdeg cd cf tb h (half_pos hε)
  filter_upwards [distLeAdd34_of ds pd fin fib pdeg ff gj gm dr dn cd cf tb cb fy hy (half_pos hε)] with f ⟨c, hc, dg⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.submonoidEnd_3 Λ f)], by linarith⟩

end Density2
end OwnAbc.S07R16Density

namespace OwnAbc.S07R16Density
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms RealValuedLattice

/-! ## 6. Consumers: the round-7 / round-8 hypotheses that the density lemmas supply -/
section Consumers
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- Round 7 (`S07R7Lip`): density of the finite-level elements, in pairs [`submonoidEnd.isAdmissibleEqRange`]. -/
def DensePairs (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (ξ η : submonoidEnd Λ M) (ε : ℝ), 0 < ε → ∃ f : ℕ, ∃ c c' : SaturatedFiltration M,
    dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ dist η (c'.submonoidEnd_3 Λ f) ≤ ε

/-- Round 7: eventual density of finite-level elements [`MonotoneOnToRealTheory.distBound_134`]. -/
def EvDense (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (ξ : submonoidEnd Λ M) (ε : ℝ), 0 < ε → ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε

/-- Round 7 (copied): **ours** [`submonoidEnd.isAdmissibleEqRange`]. -/
theorem isAdmissibleEqRange_of (ev : EvDense Λ M) (ξ η : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ dist η (c'.submonoidEnd_3 Λ f) ≤ ε := by
  obtain ⟨f, hf, ⟨c, hc⟩, c', hc'⟩ := ((eventually_ge_atTop f₀).and ((ev ξ ε hε).and (ev η ε hε))).exists
  exact ⟨f, hf, c, c', hc, hc'⟩

theorem densePairs_of (ev : EvDense Λ M) : DensePairs Λ M := fun ξ η ε hε => by
  obtain ⟨f, -, c, c', h₁, h₂⟩ := isAdmissibleEqRange_of ev ξ η hε 0
  exact ⟨f, c, c', h₁, h₂⟩

/-- Round 7: finite-step, finite-degree filtrations are dense [`MonotoneOnToRealTheory.existsIsAlgebraicEval`]. -/
def FinStepApprox (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (ξ : submonoidEnd Λ M) (ε : ℝ), 0 < ε → ∃ y : submonoidEnd Λ M,
    (Set.range y.step).Finite ∧ (∀ a, (y.step a).ringHomEqSupport ≠ ⊤) ∧ dist ξ y < ε

/-- Round 7: [`MonotoneOnToRealTheory.distLeAdd_34`, degree part dropped]. -/
def FinStepLevel (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (y : submonoidEnd Λ M), (Set.range y.step).Finite → (∀ a, (y.step a).ringHomEqSupport ≠ ⊤) →
    ∀ (ε : ℝ), 0 < ε → ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist y (c.submonoidEnd_3 Λ f) ≤ ε

/-- Round 7 (copied): **ours** [`MonotoneOnToRealTheory.distBound_134`]. -/
theorem evDense_of (app : FinStepApprox Λ M) (lev : FinStepLevel Λ M) : EvDense Λ M := fun ξ ε hε => by
  obtain ⟨y, fin, hy, h⟩ := app ξ (ε / 2) (half_pos hε)
  filter_upwards [lev y fin hy (ε / 2) (half_pos hε)] with f ⟨c, hc⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.submonoidEnd_3 Λ f)]⟩

/-- Round 7 (`S07R7HN`): density with degree control [`submonoidEnd.distLeAdd_15`]. -/
def DegDense (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ ξ : submonoidEnd Λ M, ξ.MatrixSubmonoidEndCondition → ∀ (ε : ℝ), 0 < ε → ∀ f₀ : ℕ,
    ∃ f ≥ f₀, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧
      c.ringHomEqSupport / Λ.Q f ≤ ξ.ringHomEqSupport + ε

/-- Round 8 (`S07R8Phi`): generators are dense in the lattice [`submonoidEnd_2.genBound_4`]. -/
def LatDense (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (x : submonoidEnd_2 Λ M) (ε : ℝ), 0 < ε → ∃ (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
    rankDistance x (submonoidEnd_2.gen Λ f 𝔟 h) ≤ ε

theorem latDense_of (pd : PtDist Λ M) (fin : PullFin Λ M) (fib : PullFib Λ M) : LatDense Λ M := fun x ε hε => by
  obtain ⟨f, 𝔞, -, ha, -, h, -⟩ := genBound4_of pd fin fib x x hε
  exact ⟨f, 𝔞, ha, h⟩

theorem degDense_of (avg : AvgApprox (submonoidEnd_2 Λ M)) (ds : DistSupp (submonoidEnd_2 Λ M)) (pd : PtDist Λ M)
    (fin : PullFin Λ M) (fib : PullFib Λ M) (pdeg : PullDeg Λ M) (ff : FamFin M) (gj : GenJoin Λ M) (gm : GenMeet Λ M)
    (dr : FamDrop M) (dn : DegNonneg M) (cd : ConstDeg M) (cf : ConstFib M) (tb : TopBotFib Λ M) (cb : ConstBounds M) :
    DegDense Λ M := fun ξ h ε hε f₀ => by
  obtain ⟨f, hf, c, hc⟩ :=
    ((eventually_ge_atTop f₀).and (distLeAdd24_of avg ds pd fin fib pdeg ff gj gm dr dn cd cf tb cb h hε)).exists
  exact ⟨f, hf, c, hc⟩

theorem finStepApprox_of (fa : FinApprox (submonoidEnd_2 Λ M)) (ds : DistSupp (submonoidEnd_2 Λ M)) (pd : PtDist Λ M)
    (fin : PullFin Λ M) (fib : PullFib Λ M) (pdeg : PullDeg Λ M) (ff : FamFin M) (gj : GenJoin Λ M) (gm : GenMeet Λ M)
    (dr : FamDrop M) (dn : DegNonneg M) (cd : ConstDeg M) (cf : ConstFib M) (tb : TopBotFib Λ M) :
    FinStepApprox Λ M := fun ξ _ hε =>
  existsIsAlgebraicEval_of fa ds pd fin fib pdeg ff gj gm dr dn cd cf tb ξ hε

theorem finStepLevel_of (ds : DistSupp (submonoidEnd_2 Λ M)) (pd : PtDist Λ M) (fin : PullFin Λ M) (fib : PullFib Λ M)
    (pdeg : PullDeg Λ M) (ff : FamFin M) (gj : GenJoin Λ M) (gm : GenMeet Λ M) (dr : FamDrop M) (dn : DegNonneg M)
    (cd : ConstDeg M) (cf : ConstFib M) (tb : TopBotFib Λ M) (cb : ConstBounds M) : FinStepLevel Λ M :=
  fun _ fy hy _ hε => (distLeAdd34_of ds pd fin fib pdeg ff gj gm dr dn cd cf tb cb fy hy hε).mono fun _ ⟨c, h, _⟩ => ⟨c, h⟩

end Consumers

/-! ## 7. Release leaves plugged in -/
section Imported
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem distSupp_imported : DistSupp (submonoidEnd_2 Λ M) := fun _ _ _ _ hR hx hy h h' => L2Filtration.distBound_35 hR hx hy h h'
theorem finApprox_imported : FinApprox (submonoidEnd_2 Λ M) := fun x _ hε => L2Filtration.rangeStrictBound x hε
theorem avgApprox_imported : AvgApprox (submonoidEnd_2 Λ M) := fun _ he x _ hη => by
  obtain ⟨y, fy, -, d, le⟩ := he.existsIsAlgebraicEval x hη
  exact ⟨y, fy, d, le⟩
theorem ptDist_imported : PtDist Λ M := fun x y ε => submonoidEnd_2.iffSubBoundMonotone x y ε
theorem pullFin_imported : PullFin Λ M := fun 𝔟 h => (𝔟.pullIdentity_2 Λ).2.1.2 h
theorem pullFib_imported : PullFib Λ M := fun 𝔟 p hp => 𝔟.pullIdentity_3 Λ p hp
theorem pullDeg_imported : PullDeg Λ M := fun 𝔟 => (𝔟.pullIdentity_2 Λ).2.2
theorem famFin_imported : FamFin M := fun _ _ ha hb => ⟨ha.degreeOfLeN hb, ha.algebraicIndependentAlgebraic hb⟩
theorem genMeet_imported : GenMeet Λ M := fun f _ _ ha hb _ => submonoidEnd_2.genIdentity_2 f ha hb
theorem genJoin_imported : GenJoin Λ M := fun f _ _ ha hb _ => submonoidEnd_2.genIdentity_8 f ha hb
theorem famDrop_imported : FamDrop M := fun _ _ ha hb => by
  have := SaturatedFamily.drop ha hb ∅
  rwa [Finset.sum_empty, add_zero] at this
theorem degNonneg_imported : DegNonneg M := fun 𝔟 => 𝔟.valueNonneg_33
theorem constDeg_imported : ConstDeg M := fun S => SaturatedFamily.constEqZero S
theorem constFib_imported : ConstFib M := fun S p => SaturatedFamily.constEqS S p
theorem topBotFib_imported : TopBotFib Λ M := fun s => ⟨submonoidEnd_2.submonoidEndEqTop s, submonoidEnd_2.submonoidEndEqBot s⟩
theorem constBounds_imported : ConstBounds M := fun 𝔟 => ⟨MonotoneOnToRealTheory.constBound 𝔟, MonotoneOnToRealTheory.constBound_2 𝔟⟩

/-- `existsIsAlgebraicEval`, all layers ours, release leaves plugged in. -/
theorem existsIsAlgebraicEval_r14 (ξ : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : submonoidEnd Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).ringHomEqSupport ≠ ∞) ∧ dist ξ y < ε :=
  existsIsAlgebraicEval_of finApprox_imported distSupp_imported ptDist_imported pullFin_imported pullFib_imported
    pullDeg_imported famFin_imported genJoin_imported genMeet_imported famDrop_imported degNonneg_imported
    constDeg_imported constFib_imported topBotFib_imported ξ hε

/-- `distLeAdd_34`, all layers ours, release leaves plugged in. -/
theorem distLeAdd34_r14 {y : submonoidEnd Λ M} (fy : (range y.step).Finite) (hy : ∀ a, (y.step a).ringHomEqSupport ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist y (c.submonoidEnd_3 Λ f) ≤ ε ∧
      c.ringHomEqSupport / Λ.Q f ≤ y.ringHomEqSupport + ε :=
  distLeAdd34_of distSupp_imported ptDist_imported pullFin_imported pullFib_imported pullDeg_imported famFin_imported
    genJoin_imported genMeet_imported famDrop_imported degNonneg_imported constDeg_imported constFib_imported
    topBotFib_imported constBounds_imported fy hy hε

/-- `rangeStrictBound_3`, all layers ours, release leaves plugged in. -/
theorem rangeStrictBound3_r14 {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : submonoidEnd Λ M, (range y.step).Finite ∧ (∀ a, (y.step a).ringHomEqSupport ≠ ∞) ∧ dist ξ y < ε ∧
      y.ringHomEqSupport ≤ ξ.ringHomEqSupport :=
  rangeStrictBound3_of avgApprox_imported ptDist_imported pullFin_imported pullFib_imported pullDeg_imported
    constDeg_imported constFib_imported topBotFib_imported h hε

/-- `distLeAdd_24`, all layers ours, release leaves plugged in. -/
theorem distLeAdd24_r14 {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧
      c.ringHomEqSupport / Λ.Q f ≤ ξ.ringHomEqSupport + ε :=
  distLeAdd24_of avgApprox_imported distSupp_imported ptDist_imported pullFin_imported pullFib_imported pullDeg_imported
    famFin_imported genJoin_imported genMeet_imported famDrop_imported degNonneg_imported constDeg_imported
    constFib_imported topBotFib_imported constBounds_imported h hε

/-- `genBound_4`, ours, release leaves plugged in. -/
theorem genBound4_r14 (x y : submonoidEnd_2 Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    rankDistance x (submonoidEnd_2.gen Λ f 𝔞 ha) ≤ ε ∧ rankDistance y (submonoidEnd_2.gen Λ f 𝔟 hb) ≤ ε :=
  genBound4_of ptDist_imported pullFin_imported pullFib_imported x y hε

theorem finStepApprox_r14 : FinStepApprox Λ M :=
  finStepApprox_of finApprox_imported distSupp_imported ptDist_imported pullFin_imported pullFib_imported
    pullDeg_imported famFin_imported genJoin_imported genMeet_imported famDrop_imported degNonneg_imported
    constDeg_imported constFib_imported topBotFib_imported

theorem finStepLevel_r14 : FinStepLevel Λ M :=
  finStepLevel_of distSupp_imported ptDist_imported pullFin_imported pullFib_imported pullDeg_imported famFin_imported
    genJoin_imported genMeet_imported famDrop_imported degNonneg_imported constDeg_imported constFib_imported
    topBotFib_imported constBounds_imported

/-- `distBound_134` (eventual density), ours with release leaves. -/
theorem evDense_r14 : EvDense Λ M := evDense_of finStepApprox_r14 finStepLevel_r14

/-- Consumer `submonoidEnd.isAdmissibleEqRange` (round 7's `isAdmissibleEqRange_of`) on our density. -/
theorem isAdmissibleEqRange_r14 (ξ η : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ dist η (c'.submonoidEnd_3 Λ f) ≤ ε :=
  isAdmissibleEqRange_of evDense_r14 ξ η hε f₀

/-- Round-7 `isAdmissibleEqRange_imported_deep` (leaves `existsIsAlgebraicEval`, `distLeAdd_34`), for comparison. -/
theorem isAdmissibleEqRange_r7 (ξ η : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ dist η (c'.submonoidEnd_3 Λ f) ≤ ε :=
  isAdmissibleEqRange_of (evDense_of (fun ξ _ hε => MonotoneOnToRealTheory.existsIsAlgebraicEval ξ hε)
    (fun _ fin hy _ hε => (MonotoneOnToRealTheory.distLeAdd_34 fin hy hε).mono fun _ ⟨c, h, _⟩ => ⟨c, h⟩)) ξ η hε f₀

/-- Consumer `DegDense` (round 7 HN's hypothesis for `tendstoBound_9`) on our density. -/
theorem degDense_r14 : DegDense Λ M :=
  degDense_of avgApprox_imported distSupp_imported ptDist_imported pullFin_imported pullFib_imported pullDeg_imported
    famFin_imported genJoin_imported genMeet_imported famDrop_imported degNonneg_imported constDeg_imported
    constFib_imported topBotFib_imported constBounds_imported

/-- Consumer `LatDense` (round 8's hypothesis for `Φ' = Φ`) on our `genBound4_of`. -/
theorem latDense_r14 : LatDense Λ M := latDense_of ptDist_imported pullFin_imported pullFib_imported

end Imported
end OwnAbc.S07R16Density

/-! # Round 15: the lattice properties of Φ' directly, and the consumers -/
namespace OwnAbc.S07R16Meet
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms RealValuedLattice

/-! ## Round 15: the lattice properties of Φ' directly -/
section Direct15
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-! ### Definitional bookkeeping (Mathlib and the definitions only) -/

/-- **Ours**: two L²-filtrations with the same steps are equal (the other fields are propositions). -/
theorem filt_ext_of {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} (h : ∀ a, x.step a = y.step a) :
    x = y := by
  obtain ⟨sx, _, _, _, _, _, _⟩ := x
  obtain ⟨sy, _, _, _, _, _, _⟩ := y
  have e : sx = sy := funext h
  subst e
  rfl

/-- **Ours** [`L2Filtration.stepBoundInProof`]: steps of a dilation. -/
theorem smulStep15_of {L : Type*} [CompleteRankLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : L2Filtration L) (a : ℝ) :
    (t • x).step a = x.step (a / t) := ite_eq_right ht

theorem const_step_of {L : Type*} [CompleteRankLattice L] (c a : ℝ) :
    (L2Filtration.const c : L2Filtration L).step a = if a ≤ c then ⊤ else ⊥ := rfl

theorem zero_step_of {L : Type*} [CompleteRankLattice L] (a : ℝ) :
    (0 : L2Filtration L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl

theorem shift_step_of {L : Type*} [CompleteRankLattice L] (x : L2Filtration L) (c a : ℝ) :
    (x.shift c).step a = x.step (a - c) := rfl

theorem ofLat_step_of {L : Type*} [CompleteRankLattice L] (S : L) (a : ℝ) :
    (L2Filtration.ofLatticeElement S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl

/-- **Ours** [`L2Filtration.natAbsEqConst`]: the constant filtration is the shifted zero filtration. -/
theorem const_shift_of {L : Type*} [CompleteRankLattice L] (c : ℝ) :
    (L2Filtration.const c : L2Filtration L) = (0 : L2Filtration L).shift c :=
  filt_ext_of fun a => by rw [const_step_of, shift_step_of, zero_step_of]; simp only [sub_nonpos]

/-- **Ours**: dilating a constant filtration. -/
theorem smul_const_of {L : Type*} [CompleteRankLattice L] {t : ℝ≥0} (ht : t ≠ 0) (c : ℝ) :
    t • (L2Filtration.const c : L2Filtration L) = L2Filtration.const (t * c) :=
  filt_ext_of fun a => by
    have tp : (0 : ℝ) < t := lt_of_le_of_ne t.coe_nonneg (Ne.symm (NNReal.coe_ne_zero.2 ht))
    rw [smulStep15_of ht, const_step_of, const_step_of]; simp only [div_le_iff₀ tp, mul_comm c]

/-- **Ours** [`L2Filtration.stepIocEq`]: the integrated degree of a one-step filtration is the value at its step, for a
degree vanishing at `⊥`. -/
theorem intDegOfLat_of {L : Type*} [CompleteRankLattice L] {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) :
    L2Filtration.integratedDegree χ (L2Filtration.ofLatticeElement S) = χ S := by
  have pos : ∫ a in Set.Ioi (0 : ℝ), χ ((L2Filtration.ofLatticeElement S).step a) = ∫ _ in Set.Ioc (0 : ℝ) 1, χ S := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun a ha => ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_)
    · have h1 : ¬ a ≤ 0 := not_le.2 ha.1
      have h2 : ¬ a ≤ 1 := fun h => ha.2 ⟨ha.1, h⟩
      rw [ofLat_step_of, ite_eq_right h1, ite_eq_right h2, h₀]
    · rw [ofLat_step_of, ite_eq_right (not_le.2 ha.1), ite_eq_left ha.2]
  have neg : ∫ a in Set.Iic (0 : ℝ), (χ ((L2Filtration.ofLatticeElement S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [ofLat_step_of, ite_eq_left (Set.mem_Iic.1 ha), sub_self]
  unfold L2Filtration.integratedDegree
  rw [pos, neg]
  simp

omit [Infinite K] in
/-- **Ours** [`SaturatedFamily.isConstructibleMemAsIdeal`]: the family weight vanishes at zero data — the jet sequence
is identically `0`, so its limit is `0`. -/
theorem famZero_of (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) : 𝔟.isIntegralToSubring g 0 = 0 := by
  unfold SaturatedFamily.isIntegralToSubring
  simp only [sub_self, zero_div]
  exact tendsto_const_nhds.limUnder_eq

omit [Infinite K] in
theorem q_zero_of (Λ : Frobenius K) : Λ.Q 0 = 1 := by
  unfold Frobenius.Q; simp only [pow_zero, Nat.cast_one]

omit [Infinite K] in
theorem down_zero_of (Λ : Frobenius K) (s : OnePoint K) : Λ.down 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
/-- **Ours** [`BiSupAddNonemptyIoiTheory.matrixIdentity_801`]: the level-0 weight is the family weight. -/
theorem w0_of (𝔟 : SaturatedFamily M) (s : OnePoint K) (z : M.F) :
    𝔟.submonoidEndSupportMonomial Λ 0 s z = 𝔟.isIntegralToSubring (toZeroMatrix s) z := by
  unfold SaturatedFamily.submonoidEndSupportMonomial
  rw [q_zero_of, one_smul, down_zero_of, NNReal.coe_one, div_one]

omit [Infinite K] in
/-- **Ours** [`BiSupAddNonemptyIoiTheory.valueEqZero_560`]. -/
theorem wZero_of (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : 𝔟.submonoidEndSupportMonomial Λ f s 0 = 0 := by
  unfold SaturatedFamily.submonoidEndSupportMonomial
  rw [smul_zero_of, famZero_of, zero_div]

/-! ### Zero data: no hypothesis at all -/

/-- **Ours, no hypothesis** [`latZero_tr`, release `submonoidEnd_2.isConstructibleMemAsIdeal`]: every McShane term is
`0 + 0·√rd = 0`. -/
theorem latZero_of : LatZero Λ M := fun s x => by
  unfold phiLat
  have e : ∀ i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree},
      i.2.1.submonoidEndSupportMonomial Λ i.1 s (0 : M.F) +
        radius (0 : M.F) * √(rankDistance x (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2)) = 0 := fun i => by
    rw [wZero_of]; unfold radius; rw [dist_self, zero_mul, add_zero]
  simp only [e]
  exact Real.iInf_const_zero

/-- **Ours, no hypothesis** [`zeroData_tr`, release `OfLeAddMulLipschitzWithTheory.valueEqZero_29`]. -/
theorem zeroData_of : ZeroData Λ M := fun s ξ => by
  unfold phiCone L2Filtration.integratedDegree
  simp only [latZero_of s, sub_self, MeasureTheory.integral_zero, add_zero]

end Direct15

/-! ### Hypotheses: the genuinely deeper inputs -/
section Hyp15
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- Jet pairings: increments along `𝔞 ≤ 𝔟` are monotone in the data [`SaturatedFamily.matrixBound_94`]. -/
def JetInc (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔞 𝔟 : SaturatedFamily M), 𝔞 ≤ 𝔟 → ∀ {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ {z z' : M.F},
    (∀ a, z.step a ≤ z'.step a) → ∀ q : ℕ,
      𝔞.matrixInProof_209 g z' q - 𝔞.matrixInProof_209 g z q ≤ 𝔟.matrixInProof_209 g z' q - 𝔟.matrixInProof_209 g z q

/-- Jet pairings of shifted data [`SaturatedFamily.matrixIdentity_352`]. -/
def JetShiftW (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ (z : M.F) (a : ℝ) (q : ℕ),
    𝔟.matrixInProof_209 g (z.shift a) q = 𝔟.matrixInProof_209 g z q + a * 𝔟.rank * q

/-- Constant families have finite degree [`SaturatedFamily.constEqZero`]. -/
def ConstFin (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ S : M.Sub Unit, (SaturatedFamily.const S).HasFiniteDegree

/-- Fibres of a constant family [`SaturatedFamily.constEqS`]. -/
def ConstFib (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (S : M.Sub Unit) (p : K × K), (SaturatedFamily.const S).fiber p = S

/-- The top and bottom of the lattice are the constant functions [`submonoidEnd_2.submonoidEndEqTop`, `…EqBot`]. -/
def TopBotFib (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ s, (⊤ : submonoidEnd_2 Λ M).1 s = ⊤ ∧ (⊥ : submonoidEnd_2 Λ M).1 s = ⊥

/-- Two lattice elements are approximated by generators at one common level [`submonoidEnd_2.genBound_4`]. -/
def PairDense (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (x y : submonoidEnd_2 Λ M) (ε : ℝ), 0 < ε → ∃ (f : ℕ) (𝔞 𝔟 : SaturatedFamily M) (ha : 𝔞.HasFiniteDegree)
    (hb : 𝔟.HasFiniteDegree), rankDistance x (submonoidEnd_2.gen Λ f 𝔞 ha) ≤ ε ∧ rankDistance y (submonoidEnd_2.gen Λ f 𝔟 hb) ≤ ε

/-- Meets of finite-degree families have finite degree [`HasFiniteDegree.degreeOfLeN`]. -/
def MeetFin (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ 𝔞 𝔟 : SaturatedFamily M, 𝔞.HasFiniteDegree → 𝔟.HasFiniteDegree → (𝔞.degreeOfLeN 𝔟).HasFiniteDegree

/-- Generators commute with meets [`submonoidEnd_2.genIdentity_2`]. -/
def GenMeet (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (f : ℕ) (𝔞 𝔟 : SaturatedFamily M) (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree)
    (hab : (𝔞.degreeOfLeN 𝔟).HasFiniteDegree),
    submonoidEnd_2.gen Λ f (𝔞.degreeOfLeN 𝔟) hab = submonoidEnd_2.gen Λ f 𝔞 ha ⊓ submonoidEnd_2.gen Λ f 𝔟 hb

/-- The rank of a generator [`submonoidEnd_2.genIdentity_7`]. -/
def GenVal (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree), val (submonoidEnd_2.gen Λ f 𝔟 h) = 𝔟.rank

end Hyp15

/-! ### Family layer: monotone increments and shifts from the jet sequence -/
section Fam15
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

omit [Infinite K] in
/-- **Ours** [`SaturatedFamily.subBound_11`]: for `𝔞 ≤ 𝔟` the increment `w(𝔟) − w(𝔞)` is monotone in the data
(limit of the jet inequality). -/
theorem famMono_of (lim : FamQLim M) (inc : JetInc M) {𝔞 𝔟 : SaturatedFamily M} (h : 𝔞 ≤ 𝔟)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.isIntegralToSubring g z - 𝔞.isIntegralToSubring g z ≤ 𝔟.isIntegralToSubring g z' - 𝔞.isIntegralToSubring g z' := by
  have := le_of_tendsto_of_tendsto' ((lim 𝔞 hg z').sub (lim 𝔞 hg z)) ((lim 𝔟 hg z').sub (lim 𝔟 hg z)) fun q => by
    simpa only [← sub_div] using div_le_div_of_nonneg_right (inc 𝔞 𝔟 h hg hz q) q.cast_nonneg
  linarith

omit [Infinite K] in
/-- **Ours** [`SaturatedFamily.natAbsEqAdd_2`]: shifting the data by `a` adds `a·rk 𝔟` (limit of the jet identity). -/
theorem famShift_of (lim : FamQLim M) (sh : JetShiftW M) (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (z : M.F) (a : ℝ) :
    𝔟.isIntegralToSubring g (z.shift a) = 𝔟.isIntegralToSubring g z + a * 𝔟.rank := by
  refine tendsto_nhds_unique (lim 𝔟 hg (z.shift a)) (((lim 𝔟 hg z).add tendsto_const_nhds).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with q hq
  have : (q : ℝ) ≠ 0 := by positivity
  rw [sh 𝔟 hg z a q, add_div, mul_div_assoc, div_self this, mul_one]

omit [Infinite K] in
/-- **Ours** [release private, inside `submonoidEnd_2.natAbsEqAdd_2`]: the family weight of constant data. -/
theorem famConst_of (lim : FamQLim M) (sh : JetShiftW M) (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (c : ℝ) : 𝔟.isIntegralToSubring g (L2Filtration.const c) = c * 𝔟.rank := by
  rw [const_shift_of, famShift_of lim sh 𝔟 hg, famZero_of, zero_add]

omit [Infinite K] in
/-- **Ours** [`BiSupAddNonemptyIoiTheory.natAbsEqAdd_4` at constants]: the Frobenius-level weight of constant data. -/
theorem wConst_of (lim : FamQLim M) (sh : JetShiftW M) (det : ToZeroDet K) (𝔟 : SaturatedFamily M) (f : ℕ)
    (s : OnePoint K) (c : ℝ) : 𝔟.submonoidEndSupportMonomial Λ f s (L2Filtration.const c) = c * 𝔟.rank := by
  have Q : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (qpos_of Λ f)
  unfold SaturatedFamily.submonoidEndSupportMonomial
  rw [smul_const_of (qpos_of Λ f).ne', famConst_of lim sh 𝔟 (det _), mul_assoc, mul_div_cancel_left₀ _ Q.ne']

omit [Infinite K] in
/-- **Ours** [`BiSupAddNonemptyIoiTheory.subBound_38`]: monotone increments of the Frobenius-level weight. -/
theorem wMono_of (lim : FamQLim M) (inc : JetInc M) (det : ToZeroDet K) {𝔞 𝔟 : SaturatedFamily M} (h : 𝔞 ≤ 𝔟)
    (f : ℕ) (s : OnePoint K) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.submonoidEndSupportMonomial Λ f s z - 𝔞.submonoidEndSupportMonomial Λ f s z ≤
      𝔟.submonoidEndSupportMonomial Λ f s z' - 𝔞.submonoidEndSupportMonomial Λ f s z' := by
  simp only [SaturatedFamily.submonoidEndSupportMonomial, ← sub_div]
  refine div_le_div_of_nonneg_right (famMono_of lim inc h (det _) fun a => ?_) (qpos_of Λ f).le
  rw [smulStep15_of (qpos_of Λ f).ne', smulStep15_of (qpos_of Λ f).ne']
  exact hz _

end Fam15

/-! ### Lattice layer: values at ⊤, ⊥, one-step filtrations, constants, and monotonicity -/
section Lat15
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** (copied from round 14's density, `genTop_of`). -/
theorem genTop_of (cf : ConstFib M) (tb : TopBotFib Λ M) (f : ℕ) (h : (SaturatedFamily.const (⊤ : M.Sub Unit)).HasFiniteDegree) :
    submonoidEnd_2.gen Λ f (SaturatedFamily.const ⊤) h = ⊤ :=
  Subtype.ext (funext fun s => (cf ⊤ _).trans (tb s).1.symm)

/-- **Ours** (copied from round 14's density, `genBot_of`). -/
theorem genBot_of (cf : ConstFib M) (tb : TopBotFib Λ M) (f : ℕ) (h : (SaturatedFamily.const (⊥ : M.Sub Unit)).HasFiniteDegree) :
    submonoidEnd_2.gen Λ f (SaturatedFamily.const ⊥) h = ⊥ :=
  Subtype.ext (funext fun s => (cf ⊥ _).trans (tb s).2.symm)

/-- **Ours** [`top_tr`, release `OfLeAddMulLipschitzWithTheory.submonoidEndIdentity_2`]: `Φ'(⊤) = ∫ a dμ_z`, since
`⊤` is the level-0 generator of the constant family `⊤`. -/
theorem top_of (compat : ∀ s z, GenCompat Λ M s z) (cw : ConstW M) (det : ToZeroDet K) (cfin : ConstFin M)
    (cf : ConstFib M) (tb : TopBotFib Λ M) (s : OnePoint K) (z : M.F) :
    phiLat s z (⊤ : submonoidEnd_2 Λ M) = z.firstMoment := by
  rw [← genTop_of cf tb 0 (cfin ⊤), phiLat_gen s z (compat s z), w0_of, (cw (det s) z).1]

/-- **Ours** [`bot_tr`, release `OfLeAddMulLipschitzWithTheory.submonoidEndEqZero`]. -/
theorem bot_of (compat : ∀ s z, GenCompat Λ M s z) (cw : ConstW M) (det : ToZeroDet K) (cfin : ConstFin M)
    (cf : ConstFib M) (tb : TopBotFib Λ M) (s : OnePoint K) (z : M.F) :
    phiLat s z (⊥ : submonoidEnd_2 Λ M) = 0 := by
  rw [← genBot_of cf tb 0 (cfin ⊥), phiLat_gen s z (compat s z), w0_of, (cw (det s) z).2]

/-- **Ours** [`latEval_tr`]: given `Φ'(⊥) = 0`, the integrated degree of `1_x` is `Φ'(x)`. -/
theorem latEval_of (bot : ∀ (s : OnePoint K) (z : M.F), phiLat s z (⊥ : submonoidEnd_2 Λ M) = 0) : LatEval Λ M :=
  fun s z x => intDegOfLat_of (bot s z) x

/-- **Ours** [`RealValuedLattice.subBound`]: `|val a − val b| ≤ rd(a, b)` (class fields only). -/
theorem val_lip_of {L : Type*} [Lattice L] [RealValuedLattice L] (a b : L) : |val a - val b| ≤ rankDistance a b := by
  have mono : Monotone (val : L → ℝ) := RealValuedLattice.strict.monotone
  have h₁ := mono (inf_le_left : a ⊓ b ≤ a)
  have h₂ := mono (inf_le_right : a ⊓ b ≤ b)
  rw [rank_eq_of, abs_le]
  constructor <;> linarith

/-- **Ours** [`BiSupAddNonemptyIoiTheory.GenCondition_4.tendstoGtAtTop_5`]: along generators converging to `x`, the
weights converge to `Φ'(x)` (values on generators + the Lipschitz bound). -/
theorem phi_tendsto_of {s : OnePoint K} {z : M.F} (compat : GenCompat Λ M s z) {x : submonoidEnd_2 Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → SaturatedFamily M}
    {ha : ∀ n, (𝔞 n).HasFiniteDegree} (lim : Tendsto (fun n => rankDistance x (submonoidEnd_2.gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).submonoidEndSupportMonomial Λ (f n) s z) atTop (𝓝 (phiLat s z x)) := by
  refine Tendsto.congr (fun n => phiLat_gen s z compat (f n) (𝔞 n) (ha n)) ?_
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using lim.sqrt.const_mul (radius z)))
  have h1 := phiLat_lip s z (submonoidEnd_2.gen Λ (f n) (𝔞 n) (ha n)) x
  have h2 := phiLat_lip s z x (submonoidEnd_2.gen Λ (f n) (𝔞 n) (ha n))
  rw [rank_comm_of] at h1
  rw [Real.dist_eq]
  exact abs_sub_le_iff.2 ⟨h1, h2⟩

/-- **Ours** [`latConst_tr`, release `natAbsEqConst` + `submonoidEnd_2.natAbsEqAdd_2` + `isConstructibleMemAsIdeal`]:
`Φ'(const c, x) = c·val x` — on generators `c·rk 𝔟 = c·val(gen 𝔟)`, then by density. -/
theorem latConst_of (compat : ∀ s z, GenCompat Λ M s z) (dense : LatDense Λ M) (lim : FamQLim M) (sh : JetShiftW M)
    (det : ToZeroDet K) (gv : GenVal Λ M) (s : OnePoint K) (c : ℝ) (x : submonoidEnd_2 Λ M) :
    phiLat s (L2Filtration.const c : M.F) x = c * val x := by
  choose f 𝔟 hb hd using fun n : ℕ => dense x (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hu : Tendsto (fun n => rankDistance x (submonoidEnd_2.gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => rank_nonneg_of _ _) hd tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun n => c * val (submonoidEnd_2.gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 (c * val x)) := by
    refine (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hu)).const_mul c
    rw [Real.dist_eq, abs_sub_comm]
    exact val_lip_of _ _
  refine tendsto_nhds_unique (phi_tendsto_of (compat s _) hu) (hv.congr fun n => ?_)
  rw [wConst_of lim sh det, gv]

/-- **Ours** [`quad_of` of round 14's density, half]: `rd(a ⊓ a', b ⊓ b') ≤ rd(a, b) + rd(a', b')`. -/
theorem meet_rd_of {L : Type*} [Lattice L] [RealValuedLattice L] (a b a' b' : L) :
    rankDistance (a ⊓ a') (b ⊓ b') ≤ rankDistance a b + rankDistance a' b' := by
  have mono : Monotone (val : L → ℝ) := RealValuedLattice.strict.monotone
  have q1 : ∀ a b c : L, rankDistance (a ⊔ c) (b ⊔ c) + rankDistance (a ⊓ c) (b ⊓ c) ≤ rankDistance a b := by
    intro a b c
    have h1 := RealValuedLattice.val_sup_add_val_inf (a ⊔ b) c
    have h2 := RealValuedLattice.val_sup_add_val_inf (a ⊓ b) c
    have m1 : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
      mono (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
    have m2 : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
      mono (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
    have e1 : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := (sup_sup_distrib_right a b c).symm
    have e2 : (a ⊓ c) ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c := (inf_inf_distrib_right a b c).symm
    unfold rankDistance; rw [e1, e2]; linarith
  have h₁ := q1 a b a'
  have h₂ := q1 a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₄ := rank_tri_of (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith [rank_nonneg_of (a ⊔ a') (b ⊔ a'), rank_nonneg_of (b ⊔ a') (b ⊔ b')]

/-- **Ours** [`BiSupAddNonemptyIoiTheory.tendstoBound_24`]: a comparable pair `y ≤ x` is approximated by comparable
generators `𝔠 ≤ 𝔞` at one level (approximate both, replace `𝔟` by `𝔞 ⊓ 𝔟`). -/
theorem pairLe_of (dense : PairDense Λ M) (mf : MeetFin M) (gm : GenMeet Λ M) (ml : MeetLe M)
    {x y : submonoidEnd_2 Λ M} (hxy : y ≤ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℕ) (𝔞 𝔠 : SaturatedFamily M) (ha : 𝔞.HasFiniteDegree) (hc : 𝔠.HasFiniteDegree), 𝔠 ≤ 𝔞 ∧
      rankDistance x (submonoidEnd_2.gen Λ f 𝔞 ha) ≤ 2 * ε ∧ rankDistance y (submonoidEnd_2.gen Λ f 𝔠 hc) ≤ 2 * ε := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, h₁, h₂⟩ := dense x y ε hε
  have hm := mf 𝔞 𝔟 ha hb
  refine ⟨f, 𝔞, _, ha, hm, (ml 𝔞 𝔟).1, by linarith [rank_nonneg_of x (submonoidEnd_2.gen Λ f 𝔞 ha)], ?_⟩
  rw [gm f 𝔞 𝔟 ha hb hm]
  have := meet_rd_of x (submonoidEnd_2.gen Λ f 𝔞 ha) y (submonoidEnd_2.gen Λ f 𝔟 hb)
  rw [inf_eq_right.2 hxy] at this
  linarith

/-- **Ours** [`monoZ_tr`, release `submonoidEnd_2.subBound_11` = `GenCondition_4.monotoneGtAdd`]: approximate `y ≤ x` by
comparable generators, use monotone increments of the family weight there, pass to the limit. -/
theorem monoZ_of (compat : ∀ s z, GenCompat Λ M s z) (dense : PairDense Λ M) (mf : MeetFin M) (gm : GenMeet Λ M)
    (ml : MeetLe M) (lim : FamQLim M) (inc : JetInc M) (det : ToZeroDet K) : MonoZ Λ M := by
  intro s x y hxy z z' hz
  choose f 𝔞 𝔠 ha hc le hx hy using fun n : ℕ => pairLe_of dense mf gm ml hxy (Nat.one_div_pos_of_nat (n := n))
  have lim0 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have lx : Tendsto (fun n => rankDistance x (submonoidEnd_2.gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => rank_nonneg_of _ _) hx lim0
  have ly : Tendsto (fun n => rankDistance y (submonoidEnd_2.gen Λ (f n) (𝔠 n) (hc n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => rank_nonneg_of _ _) hy lim0
  exact le_of_tendsto_of_tendsto' ((phi_tendsto_of (compat s z) lx).sub (phi_tendsto_of (compat s z) ly))
    ((phi_tendsto_of (compat s z') lx).sub (phi_tendsto_of (compat s z') ly))
    fun n => wMono_of lim inc det (le n) (f n) s hz

end Lat15

/-! ### `PairEq` and `CofLim`: one layer (both are the cofinite limit of fibre pairings) -/
section Pair15
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- The pairing on the cone is the cofinite limit of the fibre pairings [`submonoidEnd.tendstoGtMatrix`]. -/
def ConePairCof (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ ξ η : submonoidEnd Λ M,
    Tendsto (fun s => conePairing (ξ.ringHomBound s) (η.ringHomBound s)) cofinite (𝓝 (conePairing ξ η))

/-- The asymptotic fibre pairing of two saturated filtrations is a cofinite limit [`SaturatedFiltration.tendstoGtMatrix_7`]
(jet Gram territory: not touched here). -/
def FibLim (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ c c' : SaturatedFiltration M, Tendsto (fun s : OnePoint K => conePairing (c.fiber (homogeneousCoords s))
    (c'.fiber (homogeneousCoords s))) cofinite (𝓝 (c.limUnderCofinite c'))

omit [Infinite K] in
/-- **Ours** [`Frobenius.sIdentity_5`] (Mathlib only). -/
theorem upDown_of (Λ : Frobenius K) (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.down f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f a)

omit [Infinite K] in
/-- **Ours** [`Frobenius.sIdentity_7`] (Mathlib only). -/
theorem downUp_of (Λ : Frobenius K) (f : ℕ) (s : OnePoint K) : Λ.down f (Λ.up f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f a)

/-- **Ours** [`SaturatedFiltration.matrixIdentity_123`]: the fibres of `c_f` at `s` are those of `c` at `down_f s`, and
`down_f` is injective, so both cofinite limits are the same; uniqueness of limits. -/
theorem pairEq_of (cof : ConePairCof Λ M) (fib : FibLim M) : PairEq Λ M := fun c c' f =>
  tendsto_nhds_unique (cof _ _)
    ((fib c c').comp (Function.LeftInverse.injective (upDown_of Λ f)).tendsto_cofinite)

/-- **Ours** [`cofLim_imported`, release private `tendstoGtMatrix_22`]: the generic-fibre pairing, by reindexing the
cofinite limit along `up_f`. -/
theorem cofLim_of (cof : ConePairCof Λ M) : CofLim Λ M := fun c f z => by
  have := (cof (submonoidEnd.coeffEqSupport Λ z) (c.submonoidEnd_3 Λ f)).comp
    (Function.LeftInverse.injective (downUp_of Λ f)).tendsto_cofinite
  have e : ∀ v : OnePoint K, (submonoidEnd.coeffEqSupport Λ z).ringHomBound (Λ.up f v) = z := fun v => rfl
  have e' : ∀ v : OnePoint K, (c.submonoidEnd_3 Λ f).ringHomBound (Λ.up f v) = c.fiber (homogeneousCoords v) := fun v => by
    show c.fiber (homogeneousCoords (Λ.down f (Λ.up f v))) = _
    rw [downUp_of]
  simpa only [Function.comp_def, e, e'] using this

end Pair15

/-! ## Round 15: release leaves for the new hypotheses, and the composites -/
section Composite15
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem jetInc_imported : JetInc M := fun 𝔞 𝔟 h _ _ _ _ hz q => SaturatedFamily.matrixBound_94 𝔟 𝔞 h hz q
theorem jetShiftW_imported : JetShiftW M := fun 𝔟 _ hg z a q => 𝔟.matrixIdentity_352 hg z a q
theorem constFin_imported : ConstFin M := fun S => (SaturatedFamily.constEqZero S).1
theorem constFib_imported : ConstFib M := fun S p => SaturatedFamily.constEqS S p
theorem topBotFib_imported : TopBotFib Λ M := fun s =>
  ⟨submonoidEnd_2.submonoidEndEqTop s, submonoidEnd_2.submonoidEndEqBot s⟩
theorem meetFin_imported : MeetFin M := fun _ _ ha hb => ha.degreeOfLeN hb
theorem genMeet_r15 : GenMeet Λ M := fun f _ _ ha hb _ => genMeet_of f ha hb
theorem genVal_r15 : GenVal Λ M := fun f 𝔟 h => genVal_of f 𝔟 h
theorem pairDense_imported : PairDense Λ M := fun x y _ hε => submonoidEnd_2.genBound_4 x y hε
/-- Round 14's density (`genBound4_of`) for the two-point form. -/
theorem pairDense_r14 : PairDense Λ M := fun x y _ hε => OwnAbc.S07R16Density.genBound4_r14 x y hε
theorem latDense_r14 : LatDense Λ M := OwnAbc.S07R16Density.latDense_r14
theorem evDense_r14 : EvDense Λ M := OwnAbc.S07R16Density.evDense_r14
theorem densePairs_r14 : DensePairs Λ M := densePairs_of evDense_r14
theorem conePairCof_imported : ConePairCof Λ M := fun ξ η => submonoidEnd.tendstoGtMatrix ξ η
theorem fibLim_imported : FibLim M := fun c c' => c.tendstoGtMatrix_7 c'
theorem pairEq_r15 : PairEq Λ M := pairEq_of conePairCof_imported fibLim_imported
theorem cofLim_r15 : CofLim Λ M := cofLim_of conePairCof_imported

/-! ### The seven lattice properties of Φ', round 15 (no transfer from the release Φ) -/
theorem monoZ_r15 : MonoZ Λ M :=
  monoZ_of compat_r13 pairDense_r14 meetFin_imported genMeet_r15 meetLe_of famQLim_r13 jetInc_imported toZeroDet_of
theorem latZero_r15 : LatZero Λ M := latZero_of
theorem zeroData_r15 : ZeroData Λ M := zeroData_of
theorem top_r15 (s : OnePoint K) (z : M.F) : phiLat s z (⊤ : submonoidEnd_2 Λ M) = z.firstMoment :=
  top_of compat_r13 constW_r14d toZeroDet_of constFin_imported constFib_imported topBotFib_imported s z
theorem bot_r15 (s : OnePoint K) (z : M.F) : phiLat s z (⊥ : submonoidEnd_2 Λ M) = 0 :=
  bot_of compat_r13 constW_r14d toZeroDet_of constFin_imported constFib_imported topBotFib_imported s z
theorem latEval_r15 : LatEval Λ M := latEval_of bot_r15
theorem latConst_r15 (s : OnePoint K) (c : ℝ) (x : submonoidEnd_2 Λ M) :
    phiLat s (L2Filtration.const c : M.F) x = c * val x :=
  latConst_of compat_r13 latDense_r14 famQLim_r13 jetShiftW_imported toZeroDet_of genVal_r15 s c x
/-- The seven, with the release leaves for the new hypotheses but the release `genBound_4` for density
(to separate the effect of density). -/
theorem monoZ_r15rel : MonoZ Λ M :=
  monoZ_of compat_r13 pairDense_imported meetFin_imported genMeet_r15 meetLe_of famQLim_r13 jetInc_imported toZeroDet_of
theorem latConst_r15rel (s : OnePoint K) (c : ℝ) (x : submonoidEnd_2 Λ M) :
    phiLat s (L2Filtration.const c : M.F) x = c * val x :=
  latConst_of compat_r13 latDense_imported famQLim_r13 jetShiftW_imported toZeroDet_of genVal_r15 s c x

/-! ### The round-7 consumers for Φ', round 15 -/
theorem finSuper_r15 : FinSuper Λ M :=
  finSuper_of rescale_r14 satSuper_r14 cofLim_r15 (fun a z z' => RadialMetricAction.boxIdentity a z z')
    (fun a z => submonoidEnd.matrixLintegralCongrEq z a) fun a x y => RadialMetricAction.matrixIdentity_4 a x y
theorem integrable_r15 (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ) :=
  integrable_of monoZ_r15 latZero_r15 (fun z => ⟨z ⊔ 0, fun a => (le_sup_left : z ≤ z ⊔ 0) a,
      fun a => (le_sup_right : 0 ≤ z ⊔ 0) a⟩)
    (lowerSandwich_of latDense_r14 stepConst_imported ofLatDist_imported latEval_r15 finSuper_r15
      latZero_r15 RadialMetricAction.xIdentity)
    (upperSandwich_of latDense_r14 stepConst_imported ofLatDist_imported latEval_r15 finUpper_r14
      fibreOfLat_imported evLip_imported)
    intPair_imported (fun z => L2Filtration.measurableSndEq ..) top_r15 (fun _ _ _ => rfl) ξ s z
theorem finMixed_r15 : FiniteMixedLip Λ M := finiteMixedLip_of rescale_r14 pairEq_r15 satMixed_r14
theorem truncLim_r15 : TruncLim Λ M :=
  truncLim_of intForm_imported monoZ_r15 bot_r15 (fun s z ξ => integrable_r15 ξ s z)
    (latContZ_of latDense_r14 stepConst_imported ofLatDist_imported latEval_r15
      (finLeftLip_of rescale_r14 pairEq_r15 satLeft_r14))
    truncTo_imported (fun z => z ⊓ 0) (fun z => z ⊔ 0)
    fun A z a => ⟨(L2Filtration.iccMembership_6 A z).1 a, (L2Filtration.iccMembership_6 A z).2 a⟩
theorem truncCont_r15 : TruncCont Λ M :=
  truncCont_of intLip_imported monoZ_r15 latConst_r15 (fun c a => const_step_of c a)
    (fun A z => by rw [← trunc13_eq]; exact truncLow13_of z A) fun s z ξ => integrable_r15 ξ s z
theorem rightLip_r15 : RightLip Λ M := fun s z ξ η =>
  subLeDist_5_of truncCont_r15 truncLim_r15 truncTo_imported zeroData_r15 densePairs_r14 finMixed_r15 ξ η s z

/-- [`OfLeAddMulLipschitzWithTheory.subLeDist_5` for Φ'], round 15. -/
theorem phi_subLeDist_5_r15 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  rightLip_r15 s z ξ η
/-- [`submonoidEnd.subLeDist_7` for Φ'], round 15. -/
theorem phi_subLeDist_7_r15 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  subLeDist_7_of rightLip_r15 densePairs_r14 finMixed_r15 ξ η s z z'
/-- [`OfLeAddMulLipschitzWithTheory.subLeDist_14` for Φ'], round 15. -/
theorem phi_subLeDist_14_r15 (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) :=
  subLeDist_14_of rescale_r14 pairEq_r15 satMixed_r14 c c' f s z z'
/-- [`submonoidEnd.isAdmissibleEqRange`], round 15 (= round 14 density's `isAdmissibleEqRange_r14`). -/
theorem phi_isAdmissibleEqRange_r15 (ξ η : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ dist η (c'.submonoidEnd_3 Λ f) ≤ ε :=
  isAdmissibleEqRange_of evDense_r14 ξ η hε f₀

/-! Intermediate stages, to attribute the drop: (a) only the seven transfer leaves replaced (round-14 density and
pairings as before); (b) (a) + round 14's density. -/
theorem integrable_r15a (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ) :=
  integrable_of monoZ_r15rel latZero_r15 (fun z => ⟨z ⊔ 0, fun a => (le_sup_left : z ≤ z ⊔ 0) a,
      fun a => (le_sup_right : 0 ≤ z ⊔ 0) a⟩)
    (lowerSandwich_of latDense_imported stepConst_imported ofLatDist_imported latEval_r15 finSuper_r14
      latZero_r15 RadialMetricAction.xIdentity)
    (upperSandwich_of latDense_imported stepConst_imported ofLatDist_imported latEval_r15 finUpper_r14
      fibreOfLat_imported evLip_imported)
    intPair_imported (fun z => L2Filtration.measurableSndEq ..) top_r15 (fun _ _ _ => rfl) ξ s z
theorem rightLip_r15a : RightLip Λ M := fun s z ξ η =>
  subLeDist_5_of
    (truncCont_of intLip_imported monoZ_r15rel latConst_r15rel (fun c a => const_step_of c a)
      (fun A z => L2Filtration.lowIteEqLeft z A) fun s z ξ => integrable_r15a ξ s z)
    (truncLim_of intForm_imported monoZ_r15rel bot_r15 (fun s z ξ => integrable_r15a ξ s z)
      (latContZ_of latDense_imported stepConst_imported ofLatDist_imported latEval_r15
        (finLeftLip_of rescale_r14 pairEq_imported satLeft_r14))
      truncTo_imported (fun z => z ⊓ 0) (fun z => z ⊔ 0)
      fun A z a => ⟨(L2Filtration.iccMembership_6 A z).1 a, (L2Filtration.iccMembership_6 A z).2 a⟩)
    truncTo_imported zeroData_r15 densePairs_chain finMixed_r14 ξ η s z
theorem phi_subLeDist_5_r15a (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  rightLip_r15a s z ξ η
theorem phi_subLeDist_7_r15a (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  subLeDist_7_of rightLip_r15a densePairs_chain finMixed_r14 ξ η s z z'

end Composite15

end OwnAbc.S07R16Meet

/-! ## Round 15: the transfer versions (round 8), as constants for measurement -/
namespace OwnAbc.S07R16Meet
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms RealValuedLattice
section Tr14
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
theorem monoZ_tr14 : MonoZ Λ M := monoZ_tr latEq_r13
theorem latZero_tr14 : LatZero Λ M := latZero_tr latEq_r13
theorem latEval_tr14 : LatEval Λ M := latEval_tr latEq_r13
theorem zeroData_tr14 : ZeroData Λ M := zeroData_tr latEq_r13
theorem top_tr14 (s : OnePoint K) (z : M.F) : phiLat s z (⊤ : submonoidEnd_2 Λ M) = z.firstMoment := top_tr latEq_r13 s z
theorem bot_tr14 (s : OnePoint K) (z : M.F) : phiLat s z (⊥ : submonoidEnd_2 Λ M) = 0 := bot_tr latEq_r13 s z
theorem latConst_tr14 (s : OnePoint K) (c : ℝ) (x : submonoidEnd_2 Λ M) :
    phiLat s (L2Filtration.const c : M.F) x = c * val x := latConst_tr latEq_r13 s c x
end Tr14
end OwnAbc.S07R16Meet
/-! ## Round 15 audit (strict direct-citation check `#r16_direct2`, copied from round 14) -/
open Lean Meta Elab Command in
/-- `#r16_direct2 c₁ …`: release theorems cited directly by the local closure of `c` (equation lemmas, projections,
instances and internal names skipped). -/
elab "#r16_direct2 " ids:ident* : command => do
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

namespace OwnAbc.S07R16Gram
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms
  RealValuedLattice
open OwnAbc.S07R16Meet

/-! ## Round 15: the jet Gram / asymptotic-fibre facts -/
section Gram
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

/-! ### Hypotheses: the release facts below the Gram theory -/

variable (M) in
/-- Lattice bookkeeping for the meet of two families [`SaturatedFamily.infLeLeftInfLeRightLe`,
`infLeRightInfEqLeftLe`, `infEqLeftInfEqRightEq`, `infEqRightConstEq`]. -/
def MeetLat : Prop := ∀ 𝔞 𝔟 : SaturatedFamily M,
  (𝔞.degreeOfLeN 𝔟 ≤ 𝔞 ∧ 𝔞.degreeOfLeN 𝔟 ≤ 𝔟) ∧ (𝔞 ≤ 𝔟 → 𝔞.degreeOfLeN 𝔟 = 𝔞) ∧ (𝔟 ≤ 𝔞 → 𝔞.degreeOfLeN 𝔟 = 𝔟)

variable (M) in
/-- The constant family `⊥` has rank 0 [`SaturatedFamily.constEqZero_6`]. -/
def BotRank : Prop := (SaturatedFamily.const (⊥ : M.Sub Unit)).rank = 0

variable (M) in
/-- Fibres are monotone in the family [`SaturatedFamily.iSupMonoSubmoduleSystemLe`]. -/
def FibreMono : Prop := ∀ {𝔞 𝔟 : SaturatedFamily M}, 𝔞 ≤ 𝔟 → ∀ p : K × K, 𝔞.fiber p ≤ 𝔟.fiber p

variable (M) in
/-- The fibre of a constant family [`SaturatedFamily.constEqS`]. -/
def ConstFibre : Prop := ∀ (S : M.Sub Unit) (p : K × K), (SaturatedFamily.const S).fiber p = S

variable (M) in
/-- The rank of a fibre is the rank of the family [`SaturatedFamily.tendstoNhdsUniqueEq`]. -/
def FibreRank : Prop := ∀ (𝔟 : SaturatedFamily M) {p : K × K}, p ≠ 0 →
  FiniteMassSubmoduleSystem.rank (𝔟.fiber p) = 𝔟.rank

variable (M) in
/-- **The arithmetic input**: the rank of the meet of two fibres tends, cofinitely in the point, to the rank of the
meet of the two families [`SaturatedFamily.tendstoGt_2`]. -/
def MeetRankLim : Prop := ∀ {𝔞 𝔟 : SaturatedFamily M}, 𝔞.HasFiniteDegree → 𝔟.HasFiniteDegree →
  Tendsto (fun s : OnePoint K => FiniteMassSubmoduleSystem.rank
      (𝔞.fiber (homogeneousCoords s) ⊓ 𝔟.fiber (homogeneousCoords s))) cofinite (𝓝 (𝔞.degreeOfLeN 𝔟).rank)

variable (M) in
/-- The constant filtration of a finite-range datum: its fibres are `y` and its jet modules are the constant jets
[`SaturatedFiltration.stepConstEqY`, `stepConstIdentity`]. -/
def ConstFilt : Prop := ∀ (y : M.F) (hy : (Set.range y.step).Finite),
  (∀ p : K × K, (SaturatedFiltration.stepConst_2 y hy).fiber p = y) ∧
    ∀ {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ),
      (SaturatedFiltration.stepConst_2 y hy).supportMemIdeal g hg q = subInProof_42 fun _ : Fin q => y

/-- Our name for the data of `MonoMonotoneTopValEqData`: a monotone `f` from families to a rank lattice with
`f ⊤ = ⊤` and `val (f 𝔟) = q·rk 𝔟`. -/
def MonoTopVal {L : Type*} [CompleteRankLattice L] (f : SaturatedFamily M → L) (q : ℝ) : Prop :=
  Monotone f ∧ f (SaturatedFamily.const ⊤) = ⊤ ∧ ∀ 𝔟, val (f 𝔟) = q * 𝔟.rank

/-! ### Mathlib-only: the integrated step functional `natDegreeNeEval` -/

section NatDeg

/-- **Ours** (Mathlib only) [`SaturatedFiltration.integrableGtStep_14`]: the integrand of `natDegreeNeEval` is
integrable when `χ` vanishes on the constant family `⊥`. -/
theorem natDegInt_of (c : SaturatedFiltration M) (cb : ConstBounds M) {χ : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact stepInt14_of c.anti c.fin (T := SaturatedFamily.const ⊤) (B := SaturatedFamily.const ⊥) (lo := lo) (hi := hi)
    (fun a h => le_antisymm (cb _).1 (hlo ▸ c.anti h)) (fun a h => le_antisymm (hhi ▸ c.anti h) (cb _).2) χ h₀

/-- **Ours** (Mathlib only) [`SaturatedFiltration.lEqZero`]. -/
theorem natDegZero_of (c : SaturatedFiltration M) {χ : SaturatedFamily M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.natDegreeNeEval χ = 0 := by
  simp [SaturatedFiltration.natDegreeNeEval, h]

/-- **Ours** (Mathlib only) [`SaturatedFiltration.lowEq`]: only the values of `χ` on the steps matter. -/
theorem natDegCongr_of (c : SaturatedFiltration M) {χ χ' : SaturatedFamily M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) :
    c.natDegreeNeEval χ = c.natDegreeNeEval χ' := by
  obtain ⟨lo, hlo⟩ := c.low
  simp only [SaturatedFiltration.natDegreeNeEval, ← hlo, h]

/-- **Ours** (Mathlib only) [`SaturatedFiltration.integralMonoTopLe`]. -/
theorem natDegMono_of (c : SaturatedFiltration M) (cb : ConstBounds M) {χ χ' : SaturatedFamily M → ℝ}
    (h₀ : χ (SaturatedFamily.const ⊥) = 0) (h₀' : χ' (SaturatedFamily.const ⊥) = 0)
    (top : χ (SaturatedFamily.const ⊤) = χ' (SaturatedFamily.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) :
    c.natDegreeNeEval χ ≤ c.natDegreeNeEval χ' :=
  integral_mono (natDegInt_of c cb h₀) (natDegInt_of c cb h₀') fun a => by
    simp only [top]
    exact sub_le_sub_right (h a) _

/-- **Ours** (Mathlib only) [`SaturatedFiltration.mulIdentity_280`]. -/
theorem natDegMul_of (c : SaturatedFiltration M) (r : ℝ) (χ : SaturatedFamily M → ℝ) :
    r * c.natDegreeNeEval χ = c.natDegreeNeEval fun 𝔟 => r * χ 𝔟 := by
  simp only [SaturatedFiltration.natDegreeNeEval, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

open Classical in
/-- **Ours** (Mathlib only) [`SaturatedFiltration.finIdentity_7`]: a finite-range step functional is the finite
combination of the indicator functionals of the steps. -/
theorem natDegFin_of (c : SaturatedFiltration M) (cb : ConstBounds M) {χ : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    c.natDegreeNeEval χ = ∑ S ∈ c.fin.toFinset, χ S * c.natDegreeNeEval fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have split : ∀ a, ∑ S ∈ c.fin.toFinset, χ S * (if c.step a = S then 1 else 0) = χ (c.step a) := fun a => by simp
  obtain ⟨lo, hlo⟩ := c.low
  simp only [natDegMul_of c]
  simp only [SaturatedFiltration.natDegreeNeEval]
  rw [← integral_finsetSum _ fun S _ => natDegInt_of c cb (χ := fun 𝔟 => χ S * if 𝔟 = S then 1 else 0)
    (by split_ifs with h; exacts [by rw [← h, h₀, zero_mul], mul_zero _])]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Finset.sum_sub_distrib, split, ← hlo]
  split_ifs
  · rw [split]
  · rw [Finset.sum_const_zero]

/-- **Ours** (Mathlib only) [`SaturatedFiltration.tendstoGt_27`]: limits pass through the step functional (it is a
finite combination of the values on the steps). -/
theorem natDegLim_of (c : SaturatedFiltration M) (cb : ConstBounds M) {ι : Type*} {l : Filter ι} {χ : ι → SaturatedFamily M → ℝ}
    {χ₀ : SaturatedFamily M → ℝ} (h₀ : ∀ i, χ i (SaturatedFamily.const ⊥) = 0)
    (h₀' : χ₀ (SaturatedFamily.const ⊥) = 0) (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.natDegreeNeEval (χ i)) l (𝓝 (c.natDegreeNeEval χ₀)) := by
  simp only [fun i => natDegFin_of c cb (h₀ i), natDegFin_of c cb h₀']
  refine tendsto_finsetSum _ fun S hS => Tendsto.mul_const _ ?_
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact lim a
end NatDeg

/-! ### The two-variable layer cake and the Gram inequality for `MonoTopVal` data -/

section MTV
variable {L : Type*} [CompleteRankLattice L] {f : SaturatedFamily M → L} {q : ℝ}
  {c c' : SaturatedFiltration M} {x y : L2Filtration L}

/-- **Ours** (Mathlib only) [`CompleteRankLattice.aEqBot`, `RealValuedLattice.aEqB_3`]. -/
theorem botOfVal_of {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (bot_le.eq_or_lt (b := a)).elim Eq.symm fun lt =>
    absurd h (not_le.2 (by simpa [CompleteRankLattice.val_bot] using RealValuedLattice.strict lt))

/-- **Ours** (Mathlib only): `val` is monotone [`RealValuedLattice.strictMonotoneLe`]. -/
theorem valMono_of {a b : L} (h : a ≤ b) : val a ≤ val b := RealValuedLattice.strict.monotone h

/-- **Ours** [`MonoMonotoneTopValEqData.numberFieldEqOne`]: `f` sends the constant family `⊥` to `⊥`. -/
theorem mtvBot_of (h : MonoTopVal f q) (br : BotRank M) : f (SaturatedFamily.const ⊥) = ⊥ :=
  botOfVal_of (by rw [h.2.2, br, mul_zero])

/-- **Ours** [`MonoMonotoneTopValEqData.leInfInfLeLeftLe_2`]: `q·rk(𝔞 ∧ 𝔟) ≤ val (f 𝔞 ⊓ f 𝔟)`. -/
theorem mtvMeetLe_of (h : MonoTopVal f q) (ml : MeetLat M) (𝔞 𝔟 : SaturatedFamily M) :
    q * (𝔞.degreeOfLeN 𝔟).rank ≤ val (f 𝔞 ⊓ f 𝔟) :=
  (h.2.2 _).ge.trans (valMono_of (le_inf (h.1 (ml 𝔞 𝔟).1.1) (h.1 (ml 𝔞 𝔟).1.2)))

/-- **Ours** [`MonoMonotoneTopValEqData.mulIdentity_690`, `mulIdentity_696`]: equality for comparable families. -/
theorem mtvMeetEq_of (h : MonoTopVal f q) (ml : MeetLat M) {𝔞 𝔟 : SaturatedFamily M} (le : 𝔞 ≤ 𝔟) :
    q * (𝔞.degreeOfLeN 𝔟).rank = val (f 𝔞 ⊓ f 𝔟) := by
  rw [(ml 𝔞 𝔟).2.1 le, inf_eq_left.2 (h.1 le), h.2.2]

theorem mtvMeetEq'_of (h : MonoTopVal f q) (ml : MeetLat M) {𝔞 𝔟 : SaturatedFamily M} (le : 𝔟 ≤ 𝔞) :
    q * (𝔞.degreeOfLeN 𝔟).rank = val (f 𝔞 ⊓ f 𝔟) := by
  rw [(ml 𝔞 𝔟).2.2 le, inf_eq_right.2 (h.1 le), h.2.2]

/-- **Ours** [`MonoMonotoneTopValEqData.matrixIdentity_270`]: the layer cake in the first variable. -/
theorem mtvForm1_of (h : MonoTopVal f q) (lc : LayerCake L) (tp : TopPair L) (hx : ∀ a, x.step a = f (c.step a))
    (y : L2Filtration L) :
    conePairing x y = c.natDegreeNeEval fun 𝔟 => conePairing (L2Filtration.ofLatticeElement (f 𝔟)) y := by
  rw [(lc x y).2, SaturatedFiltration.natDegreeNeEval]
  simp only [hx, h.2.1, tp y]

/-- **Ours** [`MonoMonotoneTopValEqData.matrixIdentity_770`]: the layer cake in both variables. -/
theorem mtvForm2_of (h : MonoTopVal f q) (lc : LayerCake L) (tp : TopPair L) (osp : ∀ S T : L,
      conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    conePairing x y = c.natDegreeNeEval fun 𝔞 => c'.natDegreeNeEval fun 𝔟 => val (f 𝔞 ⊓ f 𝔟) := by
  rw [mtvForm1_of h lc tp hx]
  refine congrArg _ (funext fun 𝔞 => ?_)
  rw [pairing_comm_of, mtvForm1_of h lc tp hy]
  exact congrArg _ (funext fun 𝔟 => by rw [pairing_comm_of, osp, inf_comm])

/-- **Ours** [`MonoMonotoneTopValEqData.mulLeMatrix_3`]: the Gram inequality `q·⟨c, c'⟩ ≤ ⟨x, y⟩`. -/
theorem mtvGramLe_of (h : MonoTopVal f q) (lc : LayerCake L) (tp : TopPair L) (osp : ∀ S T : L,
      conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M)
    (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.valEq c' ≤ conePairing x y := by
  have hbot := mtvBot_of h br
  have botL : ∀ 𝔟 : SaturatedFamily M, q * ((SaturatedFamily.const ⊥).degreeOfLeN 𝔟).rank = 0 := fun 𝔟 => by
    rw [(ml _ 𝔟).2.1 (cb 𝔟).2, br, mul_zero]
  have botR : ∀ 𝔞 : SaturatedFamily M, q * (𝔞.degreeOfLeN (SaturatedFamily.const ⊥)).rank = 0 := fun 𝔞 => by
    rw [(ml 𝔞 _).2.2 (cb 𝔞).2, br, mul_zero]
  have valBotL : ∀ S : L, val (f (SaturatedFamily.const ⊥) ⊓ S) = 0 := fun S => by
    rw [hbot, bot_inf_eq, CompleteRankLattice.val_bot]
  have valBotR : ∀ S : L, val (S ⊓ f (SaturatedFamily.const ⊥)) = 0 := fun S => by
    rw [hbot, inf_bot_eq, CompleteRankLattice.val_bot]
  rw [mtvForm2_of h lc tp osp hx hy, SaturatedFiltration.valEq, natDegMul_of c]
  simp only [natDegMul_of c']
  refine natDegMono_of c cb (natDegZero_of c' botL) (natDegZero_of c' fun 𝔟 => valBotL (f 𝔟))
    (natDegCongr_of c' fun b => mtvMeetEq'_of h ml (cb _).1) fun a =>
    natDegMono_of c' cb (botR _) (valBotR _) (mtvMeetEq_of h ml (cb _).1) fun b => mtvMeetLe_of h ml _ _

/-- **Ours** [`MonoMonotoneTopValEqData.mulEqPow_7`]: `q·⟨c, c⟩ = |x|²`. -/
theorem mtvGramEq_of (h : MonoTopVal f q) (lc : LayerCake L) (tp : TopPair L) (osp : ∀ S T : L,
      conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (ml : MeetLat M) (hx : ∀ a, x.step a = f (c.step a)) : q * c.valEq c = radius x ^ 2 := by
  have self : conePairing x x = radius x ^ 2 := by
    unfold conePairing; rw [dist_self]; ring
  rw [← self, mtvForm2_of h lc tp osp hx hx, SaturatedFiltration.valEq, natDegMul_of c]
  simp only [natDegMul_of c]
  refine natDegCongr_of c fun a => natDegCongr_of c fun b => ?_
  rcases le_total a b with le | le
  exacts [mtvMeetEq'_of h ml (c.anti le), mtvMeetEq_of h ml (c.anti le)]
end MTV

/-! ### The asymptotic fibre pairing -/

/-- **Ours** [`SaturatedFiltration.tendstoGtMatrix_5`]: the fibre pairings tend cofinitely to `⟨c, c'⟩ = valEq`.
Fibres are `MonoTopVal` data with `q = 1`; the limit passes through the step functional in both variables, and on
families the meet ranks converge by the arithmetic input `MeetRankLim`. -/
theorem fibreLim_of (lc : LayerCake (M.Sub Unit)) (tp : TopPair (M.Sub Unit))
    (osp : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (fm : FibreMono M) (cf : ConstFibre M) (fr : FibreRank M)
    (mrl : MeetRankLim M) (c c' : SaturatedFiltration M) :
    Tendsto (fun s : OnePoint K => conePairing (c.fiber (homogeneousCoords s)) (c'.fiber (homogeneousCoords s)))
      cofinite (𝓝 (c.valEq c')) := by
  have mtv : ∀ s : OnePoint K, MonoTopVal (fun 𝔟 : SaturatedFamily M => 𝔟.fiber (homogeneousCoords s)) 1 :=
    fun s => ⟨fun _ _ h => fm h _, cf _ _, fun 𝔟 => (fr 𝔟 (coords_ne_of s)).trans (one_mul _).symm⟩
  have form : ∀ s : OnePoint K, conePairing (c.fiber (homogeneousCoords s)) (c'.fiber (homogeneousCoords s)) =
      c.natDegreeNeEval fun 𝔞 => c'.natDegreeNeEval fun 𝔟 =>
        FiniteMassSubmoduleSystem.rank (𝔞.fiber (homogeneousCoords s) ⊓ 𝔟.fiber (homogeneousCoords s)) :=
    fun s => mtvForm2_of (mtv s) lc tp osp (fun _ => rfl) fun _ => rfl
  simp only [form]
  have botL : ∀ (s : OnePoint K) (𝔟 : SaturatedFamily M),
      FiniteMassSubmoduleSystem.rank ((SaturatedFamily.const (⊥ : M.Sub Unit)).fiber (homogeneousCoords s) ⊓
        𝔟.fiber (homogeneousCoords s)) = 0 := fun s 𝔟 => by
    rw [cf, bot_inf_eq]
    exact CompleteRankLattice.val_bot (L := M.Sub Unit)
  have botR : ∀ (s : OnePoint K) (𝔞 : SaturatedFamily M),
      FiniteMassSubmoduleSystem.rank (𝔞.fiber (homogeneousCoords s) ⊓
        (SaturatedFamily.const (⊥ : M.Sub Unit)).fiber (homogeneousCoords s)) = 0 := fun s 𝔞 => by
    rw [cf, inf_bot_eq]
    exact CompleteRankLattice.val_bot (L := M.Sub Unit)
  refine natDegLim_of c cb (fun s => natDegZero_of c' (botL s)) (natDegZero_of c' ?_) fun a => ?_
  · intro 𝔟
    rw [(ml _ 𝔟).2.1 (cb 𝔟).2, br]
  · refine natDegLim_of c' cb (fun s => botR s _) ?_ fun b => mrl (c.deg a) (c'.deg b)
    rw [(ml _ _).2.2 (cb _).2, br]

/-- **Ours** [`SaturatedFiltration.matrixLimUnderEqEq`]: the `limUnder` in the definition of `⟨c, c'⟩_∞` is the
`valEq` integral (the cofinite limit exists by `fibreLim_of`, restricted along `K ↪ ℙ¹`). -/
theorem limEq_of (lc : LayerCake (M.Sub Unit)) (tp : TopPair (M.Sub Unit))
    (osp : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (fm : FibreMono M) (cf : ConstFibre M) (fr : FibreRank M)
    (mrl : MeetRankLim M) (c c' : SaturatedFiltration M) : c.limUnderCofinite c' = c.valEq c' :=
  ((fibreLim_of lc tp osp cb ml br fm cf fr mrl c c').comp
    OnePoint.coe_injective.tendsto_cofinite).limUnder_eq

/-! ### The five Gram facts -/

/-- **Ours** [`SaturatedFiltration.powEqMul_10`, hypothesis `JetNorm`]: `|S_q c|² = q·⟨c, c⟩_∞`. -/
theorem jetNorm_of (lc : ∀ q : ℕ, LayerCake (M.Sub (Fin q))) (lcU : LayerCake (M.Sub Unit))
    (tp : ∀ q : ℕ, TopPair (M.Sub (Fin q))) (tpU : TopPair (M.Sub Unit)) (osp : OneStepPair M)
    (ospU : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (fm : FibreMono M) (cf : ConstFibre M) (fr : FibreRank M)
    (mrl : MeetRankLim M) (jr : JetRank M) (jt : JetTop M) : JetNorm M := by
  intro g hg c q
  have mtv : MonoTopVal (fun 𝔟 : SaturatedFamily M => 𝔟.supportMemIdeal g q) (q : ℝ) :=
    ⟨(jr hg q).2, jt hg q, (jr hg q).1⟩
  rw [limEq_of lcU tpU ospU cb ml br fm cf fr mrl]
  exact (mtvGramEq_of mtv (lc q) (tp q) (osp q) ml fun _ => rfl).symm

/-- **Ours** [`SaturatedFiltration.mulLeMatrix_7` + `powEqMul_10`, hypothesis `JetGram`]. -/
theorem jetGram_of (lc : ∀ q : ℕ, LayerCake (M.Sub (Fin q))) (lcU : LayerCake (M.Sub Unit))
    (tp : ∀ q : ℕ, TopPair (M.Sub (Fin q))) (tpU : TopPair (M.Sub Unit)) (osp : OneStepPair M)
    (ospU : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (fm : FibreMono M) (cf : ConstFibre M) (fr : FibreRank M)
    (mrl : MeetRankLim M) (jr : JetRank M) (jt : JetTop M) : JetGram M := by
  intro g hg c c' q
  have mtv : MonoTopVal (fun 𝔟 : SaturatedFamily M => 𝔟.supportMemIdeal g q) (q : ℝ) :=
    ⟨(jr hg q).2, jt hg q, (jr hg q).1⟩
  refine ⟨jetNorm_of lc lcU tp tpU osp ospU cb ml br fm cf fr mrl jr jt hg c q, ?_⟩
  rw [limEq_of lcU tpU ospU cb ml br fm cf fr mrl]
  exact mtvGramLe_of mtv (lc q) (tp q) (osp q) cb ml br (fun _ => rfl) fun _ => rfl

/-- **Ours** [`SaturatedFiltration.oneMulSqrtSqEq`]: `|c(p)| = √⟨c, c⟩`. -/
theorem fibreRad_of (lcU : LayerCake (M.Sub Unit)) (tpU : TopPair (M.Sub Unit))
    (ospU : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (ml : MeetLat M) (fm : FibreMono M) (cf : ConstFibre M) (fr : FibreRank M)
    (c : SaturatedFiltration M) {p : K × K} (hp : p ≠ 0) : radius (c.fiber p) = √(c.valEq c) := by
  have mtv : MonoTopVal (fun 𝔟 : SaturatedFamily M => 𝔟.fiber p) 1 :=
    ⟨fun _ _ h => fm h _, cf _ _, fun 𝔟 => (fr 𝔟 hp).trans (one_mul _).symm⟩
  have h := mtvGramEq_of mtv lcU tpU ospU ml (x := c.fiber p) fun _ => rfl
  rw [one_mul] at h
  rw [h, Real.sqrt_sq (radius_nonneg_of _)]

/-- **Ours** [`SaturatedFiltration.matrixLeDist_9`, hypothesis `FibreCS`]: Cauchy–Schwarz against a fibre. -/
theorem fibreCS_of (lcU : LayerCake (M.Sub Unit)) (tpU : TopPair (M.Sub Unit))
    (ospU : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (ml : MeetLat M) (fm : FibreMono M) (cf : ConstFibre M) (fr : FibreRank M)
    (csL : ∀ x y y' : M.F, conePairing x y - conePairing x y' ≤ radius x * dist y y') : FibreCS M := by
  intro c z z' s
  rw [pairing_comm_of z, pairing_comm_of z', ← fibreRad_of lcU tpU ospU ml fm cf fr c (coords_ne_of s)]
  exact csL _ z z'

/-- **Ours** [`SaturatedFiltration.tendstoGtMatrix_21`, hypothesis `ConstLim`]: the generic-fibre pairing with a
finite-range datum is the asymptotic pairing of its constant filtration. -/
theorem constLim_of (lcU : LayerCake (M.Sub Unit)) (tpU : TopPair (M.Sub Unit))
    (ospU : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (fm : FibreMono M) (cf : ConstFibre M) (fr : FibreRank M)
    (mrl : MeetRankLim M) (cfl : ConstFilt M) : ConstLim M := by
  intro c y hy
  have h := fibreLim_of lcU tpU ospU cb ml br fm cf fr mrl (SaturatedFiltration.stepConst_2 y hy) c
  simpa only [(cfl y hy).1] using h

/-- **Ours** [the jet Gram inequality for a constant filtration, hypothesis `ConstGram`]. -/
theorem constGram_of (lc : ∀ q : ℕ, LayerCake (M.Sub (Fin q))) (lcU : LayerCake (M.Sub Unit))
    (tp : ∀ q : ℕ, TopPair (M.Sub (Fin q))) (tpU : TopPair (M.Sub Unit)) (osp : OneStepPair M)
    (ospU : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (jr : JetRank M) (jt : JetTop M) (cfl : ConstFilt M) :
    ConstGram M := by
  intro c y hy g hg q
  have mtv : MonoTopVal (fun 𝔟 : SaturatedFamily M => 𝔟.supportMemIdeal g q) (q : ℝ) :=
    ⟨(jr hg q).2, jt hg q, (jr hg q).1⟩
  have h := mtvGramLe_of mtv (lc q) (tp q) (osp q) cb ml br
    (c := SaturatedFiltration.stepConst_2 y hy) (c' := c)
    (x := (SaturatedFiltration.stepConst_2 y hy).supportMemIdeal g hg q) (y := c.supportMemIdeal g hg q)
    (fun _ => rfl) fun _ => rfl
  rwa [(cfl y hy).2 hg q] at h

end Gram

/-! ### Constant jets -/
section ConstJet
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

variable (M) in
/-- The jet module of a constant family is the constant product [`SaturatedFamily.constIdentity`]. -/
def JetConstPi : Prop := ∀ (S : M.Sub Unit) {g : Matrix (Fin 2) (Fin 2) K} (_ : g.det ≠ 0) (q : ℕ),
  (SaturatedFamily.const S).supportMemIdeal g q = piSubspace fun _ : Fin q => S

variable (M) in
/-- One-step filtration of a product is the product of the one-step filtrations [`stepExactsGt`]. -/
def PiOfLat : Prop := ∀ (J : Type) [Fintype J] (S : J → M.Sub Unit),
  L2Filtration.ofLatticeElement (piSubspace S) = subInProof_42 fun j => L2Filtration.ofLatticeElement (S j)

variable (M) in
/-- Pairings of products add coordinatewise [`matrixIdentity_142`]. -/
def PiPair : Prop := ∀ (J : Type) [Fintype J] (x y : J → M.F),
  conePairing (subInProof_42 x) (subInProof_42 y) = ∑ j, conePairing (x j) (y j)

variable (M) in
/-- Shifting one argument adds a multiple of the first moment [`L2Filtration.matrixIdentity_33`]. -/
def ShiftPair : Prop := ∀ (x y : M.F) (c : ℝ), conePairing (x.shift c) y = conePairing x y + c * y.firstMoment

variable (M) in
/-- `piSubspace ⊤ = ⊤`, `1_⊥ = 0` [`subEqTop`, `L2Filtration.botEqZero`]. -/
def PiTopBot : Prop := (∀ q : ℕ, piSubspace (fun _ : Fin q => (⊤ : M.Sub Unit)) = ⊤) ∧
  L2Filtration.ofLatticeElement (⊥ : M.Sub Unit) = 0

/-- **Ours** [`SaturatedFamily.constEqMatrix_3`]: the jet pairing of a constant family is `q·⟨1_S, z⟩`. The jet module
of `const S` is the `q`-fold product of `S`, whose one-step filtration is the product of the one-step filtrations; the
pairing splits into `q` coordinates, and the shifts `z[i]` only add `i·m(1_S)`, which cancels against `Z_q 0`. -/
theorem constJet_of (jcp : JetConstPi M) (pol : PiOfLat M) (pp : PiPair M) (sp : ShiftPair M)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (SaturatedFamily.const S).matrixInProof_209 g z q = conePairing (L2Filtration.ofLatticeElement S) z * q := by
  have z0 : conePairing (0 : M.F) (L2Filtration.ofLatticeElement S) = 0 := by
    unfold conePairing radius; rw [dist_self, dist_comm]; ring
  unfold SaturatedFamily.matrixInProof_209
  rw [jcp S hg q, pol _ fun _ : Fin q => S, show subInProof_25 z q = subInProof_42 fun i : Fin q => z.shift (i : ℕ) from rfl,
    show subInProof_25 (0 : M.F) q = subInProof_42 fun i : Fin q => (0 : M.F).shift (i : ℕ) from rfl,
    pp _ (fun i : Fin q => z.shift (i : ℕ)), pp _ (fun i : Fin q => (0 : M.F).shift (i : ℕ))]
  have e : ∀ i : Fin q, conePairing (z.shift (i : ℕ)) (L2Filtration.ofLatticeElement S) -
      conePairing ((0 : M.F).shift (i : ℕ)) (L2Filtration.ofLatticeElement S) =
        conePairing z (L2Filtration.ofLatticeElement S) := fun i => by
    rw [sp, sp, z0]; ring
  rw [← Finset.sum_sub_distrib]
  simp only [e, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    pairing_comm_of (L2Filtration.ofLatticeElement S) z, mul_comm]

/-- **Ours** [`SaturatedFamily.constEqMatrix_3` at `⊤`, `⊥`, round 14's `ConstJetTB`]. -/
theorem constJetTB_of (jcp : JetConstPi M) (pol : PiOfLat M) (pp : PiPair M) (sp : ShiftPair M) (tpU : TopPair (M.Sub Unit))
    (tb : PiTopBot M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    (SaturatedFamily.const (⊤ : M.Sub Unit)).matrixInProof_209 g z q = z.firstMoment * q ∧
      (SaturatedFamily.const (⊥ : M.Sub Unit)).matrixInProof_209 g z q = 0 := by
  refine ⟨by rw [constJet_of jcp pol pp sp hg, tpU z], ?_⟩
  rw [constJet_of jcp pol pp sp hg, tb.2]
  have : conePairing (0 : M.F) z = 0 := by unfold conePairing radius; rw [dist_self, dist_comm]; ring
  rw [this, zero_mul]

/-- **Ours** [`SaturatedFamily.constIdentity` + `subEqTop`, round 14's `JetTop`]. -/
theorem jetTop_of (jcp : JetConstPi M) (tb : PiTopBot M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (SaturatedFamily.const (⊤ : M.Sub Unit)).supportMemIdeal g q = ⊤ := (jcp _ hg q).trans (tb.1 q)
end ConstJet

section Imp
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem meetLat_imported : MeetLat M := fun 𝔞 𝔟 =>
  ⟨⟨𝔞.infLeLeftInfLeRightLe 𝔟, 𝔞.infLeRightInfEqLeftLe 𝔟⟩,
    fun h => SaturatedFamily.infEqLeftInfEqRightEq h, fun h => SaturatedFamily.infEqRightConstEq h⟩
theorem botRank_imported : BotRank M := SaturatedFamily.constEqZero_6
theorem fibreMono_imported : FibreMono M := fun h p => SaturatedFamily.iSupMonoSubmoduleSystemLe h p
theorem constFibre_imported : ConstFibre M := fun S p => SaturatedFamily.constEqS S p
theorem fibreRank_imported : FibreRank M := fun 𝔟 _ hp => 𝔟.tendstoNhdsUniqueEq hp
theorem meetRankLim_imported : MeetRankLim M := fun h h' => SaturatedFamily.tendstoGt_2 h h'
theorem constFilt_imported : ConstFilt M := fun y hy =>
  ⟨SaturatedFiltration.stepConstEqY y hy, fun hg q => SaturatedFiltration.stepConstIdentity y hy hg q⟩
theorem csL_imported : ∀ x y y' : M.F, conePairing x y - conePairing x y' ≤ radius x * dist y y' :=
  fun x y y' => RadialMetricAction.matrixLeDist x y y'
theorem ospU_imported : ∀ S T : M.Sub Unit,
    conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T) :=
  fun S T => L2Filtration.matrixIdentity_29 S T
/-- The whole Gram bundle with release leaves. -/
theorem jetNorm_r15 : JetNorm M :=
  jetNorm_of (fun _ => layerCake_imported _) (layerCake_imported _) (fun _ => topPair_imported _)
    (topPair_imported _) oneStepPair_imported ospU_imported constBounds_imported meetLat_imported
    botRank_imported fibreMono_imported constFibre_imported fibreRank_imported meetRankLim_imported
    jetRank_imported jetTop_imported
theorem jetGram_r15 : JetGram M :=
  jetGram_of (fun _ => layerCake_imported _) (layerCake_imported _) (fun _ => topPair_imported _)
    (topPair_imported _) oneStepPair_imported ospU_imported constBounds_imported meetLat_imported
    botRank_imported fibreMono_imported constFibre_imported fibreRank_imported meetRankLim_imported
    jetRank_imported jetTop_imported
theorem fibreCS_r15 : FibreCS M :=
  fibreCS_of (layerCake_imported _) (topPair_imported _) ospU_imported meetLat_imported fibreMono_imported
    constFibre_imported fibreRank_imported csL_imported
theorem constLim_r15 : ConstLim M :=
  constLim_of (layerCake_imported _) (topPair_imported _) ospU_imported constBounds_imported meetLat_imported
    botRank_imported fibreMono_imported constFibre_imported fibreRank_imported meetRankLim_imported
    constFilt_imported
theorem constGram_r15 : ConstGram M :=
  constGram_of (fun _ => layerCake_imported _) (layerCake_imported _) (fun _ => topPair_imported _)
    (topPair_imported _) oneStepPair_imported ospU_imported constBounds_imported meetLat_imported
    botRank_imported jetRank_imported jetTop_imported constFilt_imported
theorem limEq_r15 (c c' : SaturatedFiltration M) : c.limUnderCofinite c' = c.valEq c' :=
  limEq_of (layerCake_imported _) (topPair_imported _) ospU_imported constBounds_imported meetLat_imported
    botRank_imported fibreMono_imported constFibre_imported fibreRank_imported meetRankLim_imported c c'

theorem jetConstPi_imported : JetConstPi M := fun S _ hg q => SaturatedFamily.constIdentity S hg q
theorem piOfLat_imported : PiOfLat M := fun J _ S => stepExactsGt S
theorem piPair_imported : PiPair M := fun J _ x y => matrixIdentity_142 x y
theorem shiftPair_imported : ShiftPair M := fun x y c => L2Filtration.matrixIdentity_33 x y c
theorem piTopBot_imported : PiTopBot M := ⟨fun _ => subEqTop, L2Filtration.botEqZero⟩
theorem constJetTB_r15 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    (SaturatedFamily.const (⊤ : M.Sub Unit)).matrixInProof_209 g z q = z.firstMoment * q ∧
      (SaturatedFamily.const (⊥ : M.Sub Unit)).matrixInProof_209 g z q = 0 :=
  constJetTB_of jetConstPi_imported piOfLat_imported piPair_imported shiftPair_imported (topPair_imported _)
    piTopBot_imported hg z q
end Imp

/-! ### The five targets with the round-15 Gram leaves -/
section Five15
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem jetTop_r15 : JetTop M := fun hg q => jetTop_of jetConstPi_imported piTopBot_imported hg q
theorem constJetTB_r15' : ConstJetTB M := fun hg z q => constJetTB_r15 hg z q
theorem constW_r15 : ConstW M := constW_of famQLim_r13 constJetTB_r15'
theorem filtLim_r15 : FiltLim M :=
  filtLim_of (filtLayer_of (fun _ => layerCake_imported _) constJetTB_r15' jetTop_r15 (fun _ => topPair_imported _))
    famQLim_r13 quad_r13 scale_r13 oneStepPair_r13 jetRank_r13 rankLeMass_imported constJetTB_r15' constBounds_imported
theorem qLim_r15 : QLim M := qLim_of filtLim_r15
theorem jetGeneric_r15 : JetGeneric M :=
  jetGeneric_of denseFin_r13 constLim_r15 constGram_r15 fibreCS_r15 constJetDist_imported quad_r13

/-- [`SaturatedFiltration.tendstoGtAtTop_33`] -/
theorem tendstoGtAtTop_33_r15 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    Tendsto (fun q : ℕ => c.botValBotGt hg z z' q / q) atTop (𝓝 (c.isIntegralToSubring g z' - c.isIntegralToSubring g z)) :=
  qLim_r15 c hg z z'
/-- [`SaturatedFiltration.subLeDist`] -/
theorem subLeDist_r15 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    c.isIntegralToSubring g z - c.isIntegralToSubring g z' ≤ dist z z' * √(c.limUnderCofinite c) :=
  satLeftG_of qLim_r15 quad_r13 scale_r13 jetNorm_r15 c hg z z'
/-- [`SaturatedFiltration.addBound_8`] -/
theorem addBound_8_r15 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') :=
  satSuperG_of qLim_r15 jetSuper_imported jetBox_imported jetGeneric_r15 c hg z z' hr
/-- [`SaturatedFiltration.matrixBound_3`] -/
theorem matrixBound_3_r15 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) :=
  satUpperG_of (famUpper_of famQLim_r13 jetUpper_imported) (layerCake_imported _) constW_r15 constBounds_imported c hg z
theorem rescale_r15 : Rescale Λ M :=
  rescale_of compat_r13 genTop_imported constW_r15 constBounds_imported toZeroDet_of
/-- [`SaturatedFiltration.constSubmonoidEndEq`, for Φ'] -/
theorem constSubmonoidEndEq_r15 (c : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    phiCone s z (c.submonoidEnd_3 Λ f) = c.isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) / Λ.Q f :=
  rescale_r15 c f s z

theorem satMixed_r15 : SatMixed M := fun t c c' z z' =>
  satMixed_of qLim_r15 quad_r13 scale_r13 jetGram_r15 (toZeroDet_of t) c c' z z'
theorem satLeft_r15 : SatLeft M := satLeft_of qLim_r15 quad_r13 scale_r13 jetNorm_r15 toZeroDet_of
theorem satUpper_r15 : SatUpper M :=
  satUpper_of (famUpper_of famQLim_r13 jetUpper_imported) (layerCake_imported _) constW_r15 constBounds_imported
    toZeroDet_of
theorem satSuper_r15 : SatSuper M :=
  satSuper_of qLim_r15 jetSuper_imported jetBox_imported jetGeneric_r15 toZeroDet_of

theorem finUpper_r15 : FinUpper Λ M :=
  finUpper_of rescale_r15 satUpper_r15
    (fun c f s => (LeOfTendstoOfTendstoSqueezeZeroTheory.negOneSmulNegNeZeroEq c _).trans
      (SaturatedFiltration.matrixTendstoNhdsUniqueEq c f s).symm)
    fun a x y => RadialMetricAction.matrixIdentity_4 a x y
theorem finSuper_r15 : FinSuper Λ M :=
  finSuper_of rescale_r15 satSuper_r15 cofLim_imported (fun a z z' => RadialMetricAction.boxIdentity a z z')
    (fun a z => submonoidEnd.matrixLintegralCongrEq z a) fun a x y => RadialMetricAction.matrixIdentity_4 a x y
theorem integrable_r15 (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ) :=
  integrable_of (monoZ_tr latEq_r13) (latZero_tr latEq_r13) (fun z => ⟨z ⊔ 0, fun a => (le_sup_left : z ≤ z ⊔ 0) a,
      fun a => (le_sup_right : 0 ≤ z ⊔ 0) a⟩)
    (lowerSandwich_of latDense_imported stepConst_imported ofLatDist_imported (latEval_tr latEq_r13) finSuper_r15
      (latZero_tr latEq_r13) RadialMetricAction.xIdentity)
    (upperSandwich_of latDense_imported stepConst_imported ofLatDist_imported (latEval_tr latEq_r13) finUpper_r15
      fibreOfLat_imported evLip_imported)
    intPair_imported (fun z => L2Filtration.measurableSndEq ..) (top_tr latEq_r13) (fun _ _ _ => rfl) ξ s z
theorem finMixed_r15 : FiniteMixedLip Λ M := finiteMixedLip_of rescale_r15 pairEq_imported satMixed_r15
theorem truncLim_r15 : TruncLim Λ M :=
  truncLim_of intForm_imported (monoZ_tr latEq_r13) (bot_tr latEq_r13) (fun s z ξ => integrable_r15 ξ s z)
    (latContZ_of latDense_imported stepConst_imported ofLatDist_imported (latEval_tr latEq_r13)
      (finLeftLip_of rescale_r15 pairEq_imported satLeft_r15))
    truncTo_imported (fun z => z ⊓ 0) (fun z => z ⊔ 0)
    fun A z a => ⟨(L2Filtration.iccMembership_6 A z).1 a, (L2Filtration.iccMembership_6 A z).2 a⟩
theorem truncCont_r15 : TruncCont Λ M :=
  truncCont_of intLip_imported (monoZ_tr latEq_r13) (latConst_tr latEq_r13) (fun c a => L2Filtration.constEqBot c a)
    (fun A z => L2Filtration.lowIteEqLeft z A) fun s z ξ => integrable_r15 ξ s z
theorem rightLip_r15 : RightLip Λ M := fun s z ξ η =>
  subLeDist_5_of truncCont_r15 truncLim_r15 truncTo_imported (zeroData_tr latEq_r13) densePairs_chain finMixed_r15 ξ η s z

/-- [`OfLeAddMulLipschitzWithTheory.subLeDist_5` for Φ'], round 14. -/
theorem phi_subLeDist_5_r15 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  rightLip_r15 s z ξ η
/-- [`submonoidEnd.subLeDist_7` for Φ'], round 14. -/
theorem phi_subLeDist_7_r15 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  subLeDist_7_of rightLip_r15 densePairs_chain finMixed_r15 ξ η s z z'
/-- [`OfLeAddMulLipschitzWithTheory.subLeDist_14` for Φ'], round 14. -/
theorem phi_subLeDist_14_r15 (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) :=
  subLeDist_14_of rescale_r15 pairEq_imported satMixed_r15 c c' f s z z'

end Five15
end OwnAbc.S07R16Gram

/-! # Round 16: the arithmetic meet-rank limit, the jet shift and increment, the constant weights

Plain math: `research/step7-core/round16/meet-memo.md`. Every layer below is ours: 0 release theorems cited under the
strict `#r16_direct2`, 0 beyond its statement's vocabulary.
-/
namespace OwnAbc.S07R16Gram
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms
  RealValuedLattice
open OwnAbc.S07R16Meet

/-! ## (a) `MeetRankLim`: the one arithmetic leaf of the Gram theory -/
section MeetA16
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable (M) in
/-- Interpolation at order `|T|` [`ValCastSuccValSuccTheory.rangeBound_14`]: a space of binary forms of degree `|T| − 1`
(coefficient vectors indexed by `Fin |T|`) injects into its values at the `|T|` distinct points of `T`. -/
def Interp0 : Prop := ∀ (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)),
  FiniteMassSubmoduleSystem.rank A ≤ ∑ s ∈ T, FiniteMassSubmoduleSystem.rank (A.map (monomialRow (homogeneousCoords s) T.card))

/-- **Ours** [`FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe`]: the class field `strict`. -/
theorem rank16_mono {ι : Type} [Fintype ι] {A B : M.Sub ι} (h : A ≤ B) :
    FiniteMassSubmoduleSystem.rank A ≤ FiniteMassSubmoduleSystem.rank B :=
  (RealValuedLattice.strict (L := M.Sub ι)).monotone h

/-- **Ours** [`FiniteMassSubmoduleSystem.rank_sup_add_rank_inf`]: the class field `val_sup_add_val_inf`. -/
theorem rank16_mod {ι : Type} [Fintype ι] (A B : M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (A ⊔ B) + FiniteMassSubmoduleSystem.rank (A ⊓ B) =
      FiniteMassSubmoduleSystem.rank A + FiniteMassSubmoduleSystem.rank B :=
  RealValuedLattice.val_sup_add_val_inf (L := M.Sub ι) A B

/-- **Ours** [`SubmoduleSystem.Sub.monoIdentity`] (Mathlib): images are monotone. -/
theorem map16_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) {A B : M.Sub ι} (h : A ≤ B) :
    A.map t ≤ B.map t := Submodule.map_mono h

/-- **Ours** [`SubmoduleSystem.Sub.subDirectSumSubmodules`] (Mathlib): images commute with joins. -/
theorem map16_sup {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A B : M.Sub ι) :
    (A ⊔ B).map t = A.map t ⊔ B.map t := Subtype.ext (Submodule.map_sup _ _ _)

/-- **Ours** [release private `leISupSubLe`] (definition of the fibre). -/
theorem le_fiber16 (𝔟 : SaturatedFamily M) (p : K × K) (e : ℕ) : (𝔟.b e).map (monomialRow p e) ≤ 𝔟.fiber p :=
  le_iSup (α := M.Sub Unit) (fun e => (𝔟.b e).map (monomialRow p e)) e

/-- **Ours** [`SaturatedFamily.leInfInfLeLeftLe_2`]: the fibre of the meet sits in the meet of the fibres, so the meet
rank is at most the rank of the meet of the fibres. -/
theorem meetFibre16_le (fr : FibreRank M) (𝔞 𝔟 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) :
    (𝔞.degreeOfLeN 𝔟).rank ≤ FiniteMassSubmoduleSystem.rank (𝔞.fiber p ⊓ 𝔟.fiber p) := by
  rw [← fr _ hp]
  refine rank16_mono (le_inf (iSup_le fun e => ?_) (iSup_le fun e => ?_))
  · exact (map16_mono _ (inf_le_left : 𝔞.b e ⊓ 𝔟.b e ≤ 𝔞.b e)).trans (le_fiber16 𝔞 p e)
  · exact (map16_mono _ (inf_le_right : 𝔞.b e ⊓ 𝔟.b e ≤ 𝔟.b e)).trans (le_fiber16 𝔟 p e)

/-- **Ours** [release private `HasFiniteDegree.adjoinBound`] (definition of the degree). -/
theorem rank16_ge {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (e : ℕ) :
    e * 𝔟.rank - 𝔟.degree ≤ FiniteMassSubmoduleSystem.rank (𝔟.b e) := by
  have := le_ciSup h e
  unfold SaturatedFamily.degree
  linarith

/-- **Ours** [`SaturatedFamily.drop`, the part used by `tendstoGt_2`]: **the excess of the meet of the fibres over the
meet is summable**, `Σ_{s ∈ T} (rk(𝔞(s) ⊓ 𝔟(s)) − rk(𝔞 ∧ 𝔟)) ≤ deg 𝔞 + deg 𝔟` for every finite `T`. Interpolate the
degree-`|T|` piece of `𝔞 + 𝔟` at the points of `T`. -/
theorem drop16_of (ip : Interp0 M) (fr : FibreRank M) {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree)
    (hb : 𝔟.HasFiniteDegree) (T : Finset (OnePoint K)) :
    ∑ s ∈ T, (FiniteMassSubmoduleSystem.rank (𝔞.fiber (homogeneousCoords s) ⊓ 𝔟.fiber (homogeneousCoords s)) -
      (𝔞.degreeOfLeN 𝔟).rank) ≤ 𝔞.degree + 𝔟.degree := by
  set t := T.card
  set A := 𝔞.b t
  set B := 𝔟.b t
  have hmod := rank16_mod A B
  -- the join: interpolation, then each value sits in the join of the fibres
  have hN := ip T (A ⊔ B)
  have hNs : ∀ s ∈ T, FiniteMassSubmoduleSystem.rank ((A ⊔ B).map (monomialRow (homogeneousCoords s) t)) ≤
      𝔞.rank + 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔞.fiber (homogeneousCoords s) ⊓ 𝔟.fiber (homogeneousCoords s)) := by
    intro s _
    have h₁ := rank16_mod (𝔞.fiber (homogeneousCoords s)) (𝔟.fiber (homogeneousCoords s))
    have h₂ : FiniteMassSubmoduleSystem.rank ((A ⊔ B).map (monomialRow (homogeneousCoords s) t)) ≤
        FiniteMassSubmoduleSystem.rank (𝔞.fiber (homogeneousCoords s) ⊔ 𝔟.fiber (homogeneousCoords s)) := by
      rw [map16_sup]
      exact rank16_mono (sup_le_sup (le_fiber16 𝔞 _ t) (le_fiber16 𝔟 _ t))
    have e₁ := fr 𝔞 (coords_ne_of s)
    have e₂ := fr 𝔟 (coords_ne_of s)
    linarith
  -- the meet: interpolation, then each value sits in the fibre of the meet
  have hC := ip T (A ⊓ B)
  have hCs : ∀ s ∈ T, FiniteMassSubmoduleSystem.rank ((A ⊓ B).map (monomialRow (homogeneousCoords s) t)) ≤
      (𝔞.degreeOfLeN 𝔟).rank := fun s _ =>
    (rank16_mono (le_fiber16 (𝔞.degreeOfLeN 𝔟) (homogeneousCoords s) t)).trans_eq
      (fr _ (coords_ne_of s))
  have sN := Finset.sum_le_sum hNs
  have sC := Finset.sum_le_sum hCs
  have la := rank16_ge ha t
  have lb := rank16_ge hb t
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at sN sC ⊢
  linarith

/-- **Ours** [`ValCastSuccValSuccTheory.tendstoCofinite`] (Mathlib): bounded finite sums of a nonnegative function force
it to `0` cofinitely. -/
theorem cof16_of {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) :
    Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

/-- **Ours** [`SaturatedFamily.tendstoGt_2`]: `MeetRankLim` from interpolation and the fibre rank. -/
theorem meetRankLim_of (ip : Interp0 M) (fr : FibreRank M) : MeetRankLim M := fun {𝔞 𝔟} ha hb => by
  have := cof16_of (fun s => sub_nonneg.2 (meetFibre16_le fr 𝔞 𝔟 (coords_ne_of s))) (drop16_of ip fr ha hb)
  simpa using this.add_const (𝔞.degreeOfLeN 𝔟).rank

variable (M) in
/-- Evaluation at a point splits off the forms divisible by its linear form [`ValCastSuccValSuccTheory.comapSubmoduleEq`]:
`rk A = rk A(p) + rk (A : ℓ_p)` (rank–nullity for `ev_p`, whose kernel is `ℓ_p · (forms of one degree less)`). -/
def EvalSplit : Prop := ∀ {p : K × K}, p ≠ 0 → ∀ {e : ℕ} (A : M.Sub (Fin (e + 1))),
  FiniteMassSubmoduleSystem.rank A = FiniteMassSubmoduleSystem.rank (A.map (monomialRow p (e + 1))) +
    FiniteMassSubmoduleSystem.rank (A.comap (linearMulMatrix p.2 (-p.1) e))

variable (M) in
/-- Values of `ℓ·f` at a point where `ℓ ≠ 0` [`ValCastSuccValSuccTheory.comapSubmoduleLeAdd`]. -/
def EvalMul : Prop := ∀ {p : K × K} {α β : K}, α * p.1 + β * p.2 ≠ 0 → ∀ {e : ℕ} (A : M.Sub (Fin (e + 1))),
  (A.comap (linearMulMatrix α β e)).map (monomialRow p e) ≤ A.map (monomialRow p (e + 1))

/-- **Ours** [`ValCastSuccValSuccTheory.addNeZero_14`] (Mathlib only): the linear form of `s` does not vanish at `s' ≠ s`. -/
theorem addNe16_of {s s' : OnePoint K} (h : s' ≠ s) :
    (homogeneousCoords s).2 * (homogeneousCoords s').1 + -(homogeneousCoords s).1 * (homogeneousCoords s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec
  · exact absurd rfl h
  · simp [homogeneousCoords]
  · simp [homogeneousCoords]
  · simpa [homogeneousCoords, add_neg_eq_zero] using h

/-- **Ours** [`FiniteMassSubmoduleSystem.rank_bot`]: the class field `val_bot`. -/
theorem rank16_bot {ι : Type} [Fintype ι] : FiniteMassSubmoduleSystem.rank (⊥ : M.Sub ι) = 0 := by
  show val (⊥ : M.Sub ι) = 0
  exact CompleteRankLattice.val_bot

/-- **Ours** (class fields). -/
theorem rank16_nonneg {ι : Type} [Fintype ι] (A : M.Sub ι) : 0 ≤ FiniteMassSubmoduleSystem.rank A :=
  rank16_bot (M := M) (ι := ι) ▸ rank16_mono bot_le

/-- **Ours** [`ValCastSuccValSuccTheory.valueEqZero_77`] (Mathlib): forms of degree `−1` are `0`. -/
theorem rank16_zero (A : M.Sub (Fin 0)) : FiniteMassSubmoduleSystem.rank A = 0 := by
  have : A = ⊥ := Subtype.ext Submodule.eq_bot_of_subsingleton
  rw [this, rank16_bot]

/-- **Ours** [`ValCastSuccValSuccTheory.rangeBound_14` ← `cardIdentity_10`]: interpolation, by peeling one point at a
time. At order `|T|` the release's auxiliary vanishing polynomial `q_T` (and `ConsDirectedCases`, `polyMulMatrix`,
`eIdentity_2`) is not needed: the residual space after removing all points has order `0`. -/
theorem interp16_of (es : EvalSplit M) (em : EvalMul M) : Interp0 M := by
  classical
  intro T A
  suffices H : ∀ (n : ℕ) (T : Finset (OnePoint K)), T.card = n → ∀ A : M.Sub (Fin n),
      FiniteMassSubmoduleSystem.rank A ≤ ∑ s ∈ T, FiniteMassSubmoduleSystem.rank (A.map (monomialRow (homogeneousCoords s) n)) from
    H _ T rfl A
  intro n
  induction n with
  | zero => intro T _ A; rw [rank16_zero]; exact Finset.sum_nonneg fun _ _ => rank16_nonneg _
  | succ n ih =>
    intro T hT A
    obtain ⟨s, hs⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    have hT' : (T.erase s).card = n := by rw [Finset.card_erase_of_mem hs, hT]; rfl
    have h₁ := es (coords_ne_of s) (e := n) A
    have h₂ := ih (T.erase s) hT' (A.comap (linearMulMatrix (homogeneousCoords s).2 (-(homogeneousCoords s).1) n))
    have h₃ := Finset.sum_le_sum fun s' (hs' : s' ∈ T.erase s) =>
      rank16_mono (em (addNe16_of (Finset.ne_of_mem_erase hs')) (e := n) A)
    rw [← Finset.add_sum_erase T _ hs]
    linarith

/-- **Ours** [`ValCastSuccValSuccTheory.addIdentity_258`] (Mathlib only): evaluating `ℓ·f` at `p` is `ℓ(p)` times
evaluating `f`, as a matrix identity `ev_p^{e+1} · ℓ = ℓ(p) · ev_p^e`. -/
theorem evRow16_of (p : K × K) (α β : K) (e : ℕ) :
    monomialRow p (e + 1) * linearMulMatrix α β e = (α * p.1 + β * p.2) • monomialRow p e := by
  ext u j
  simp only [Matrix.mul_apply, monomialRow, linearMulMatrix, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j.succ (fun i _ hi => if_neg fun h => hi (Fin.ext (by simpa using h)))
      (by simp), Finset.sum_eq_single j.castSucc (fun i _ hi => if_neg fun h => hi (Fin.ext (by simpa using h)))
      (by simp)]
  have hj := j.2
  simp only [Fin.val_succ, Fin.val_castSucc, if_true]
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [h₁, h₂]
  ring

/-- **Ours** [`ValCastSuccValSuccTheory.comapSubmoduleLeAdd`]: if `ℓ(p) ≠ 0`, the values at `p` of `A : ℓ` lie in the
values of `A` (one degree up). -/
theorem evalMul16_of : EvalMul M := fun {p α β} h {e} A => by
  set c := α * p.1 + β * p.2
  calc (A.comap (linearMulMatrix α β e)).map (monomialRow p e)
      = (A.comap (linearMulMatrix α β e)).map (c⁻¹ • c • monomialRow p e) := by rw [smul_smul, inv_mul_cancel₀ h, one_smul]
    _ ≤ (A.comap (linearMulMatrix α β e)).map (c • monomialRow p e) := map_smul_le_of _ _ _
    _ = ((A.comap (linearMulMatrix α β e)).map (linearMulMatrix α β e)).map (monomialRow p (e + 1)) := by
        rw [map_map_of, evRow16_of]
    _ ≤ A.map (monomialRow p (e + 1)) := map16_mono _ ((gc_of _).l_u_le A)

variable (M) in
/-- The rank is continuous along increasing sequences of subobjects of `M.Sub Unit`
[`CompleteRankLattice.tendstoGtAtTop_7` at `Unit`; round 9's `SupVal` is the same at `Fin q`]. -/
def SupValU : Prop := ∀ a : ℕ → M.Sub Unit, Monotone a →
  Tendsto (fun e => FiniteMassSubmoduleSystem.rank (a e)) atTop (𝓝 (FiniteMassSubmoduleSystem.rank (⨆ e, a e)))

/-- **Ours** [`ValCastSuccValSuccTheory.valueNeZero_37`] (Mathlib only). -/
theorem swapNe16_of {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := fun h =>
  hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))

/-- **Ours** [`SaturatedFamily.depMemFinsupp_2`]: the values at `p` of the graded pieces increase with the degree
(multiply by a linear form not vanishing at `p`; saturation). -/
theorem valMono16_of (𝔟 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) :
    Monotone fun e => (𝔟.b e).map (monomialRow p e) := by
  obtain ⟨α, β, hl⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
    by_cases h₁ : p.1 = 0
    · exact ⟨0, 1, by simpa using fun h₂ => hp (Prod.ext h₁ h₂)⟩
    · exact ⟨1, 0, by simpa⟩
  have hαβ : (α, β) ≠ 0 := fun h => hl (by rw [show α = 0 from congrArg Prod.fst h, show β = 0 from congrArg Prod.snd h]; ring)
  refine monotone_nat_of_le_succ fun e => ?_
  have := evalMul16_of (M := M) hl (e := e) (𝔟.b (e + 1))
  rwa [𝔟.sat α β e hαβ] at this

/-- **Ours** [`SaturatedFamily.satAddSubCancelRight`]: the rank increment of a saturated family is the rank of the values
of the next piece at any point (evaluation splitting + saturation). -/
theorem incr16_of (es : EvalSplit M) (𝔟 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e) =
      FiniteMassSubmoduleSystem.rank ((𝔟.b (e + 1)).map (monomialRow p (e + 1))) := by
  rw [es hp (𝔟.b (e + 1)), 𝔟.sat _ _ e (swapNe16_of hp), add_sub_cancel_right]

/-- **Ours** [`SaturatedFamily.tendstoNhdsUniqueEq`]: every fibre has the generic rank. The increments
`rk b_{e+1} − rk b_e` are the ranks of the increasing values at `p` (`incr16_of`, `valMono16_of`), so they increase to
the rank of their union, the fibre; and `rk 𝔟` is their supremum. -/
theorem fibreRank16_of (es : EvalSplit M) (sv : SupValU M) : FibreRank M := fun 𝔟 {p} hp => by
  have mono := valMono16_of 𝔟 hp
  have lim : Tendsto (fun e => FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e))
      atTop (𝓝 (FiniteMassSubmoduleSystem.rank (𝔟.fiber p))) := by
    simp only [incr16_of es 𝔟 hp]
    exact (sv _ mono).comp (tendsto_add_atTop_nat 1)
  have dmono : Monotone fun e => FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e) :=
    fun e e' h => by simp only [incr16_of es 𝔟 hp]; exact rank16_mono (mono (Nat.succ_le_succ h))
  exact tendsto_nhds_unique lim (tendsto_atTop_ciSup dmono ⟨_, Set.forall_mem_range.2 (dmono.ge_of_tendsto lim)⟩)


end MeetA16

/-! ### (b) `JetShiftW`: the jets of shifted data -/
section ShiftB
variable (L : Type*) [CompleteRankLattice L] in
/-- Shifting one argument of the pairing adds a multiple of the first moment, on any rank lattice
[`L2Filtration.matrixIdentity_33`] (round 15's `ShiftPair` is the case `L = M.Sub Unit`). -/
def ShiftPairL : Prop := ∀ (x y : L2Filtration L) (c : ℝ),
  conePairing (x.shift c) y = conePairing x y + c * y.firstMoment

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** (Mathlib only; `L2Filtration` is a structure whose remaining fields are proofs): a filtration is its step
function. -/
theorem lext16_of {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} (h : x.step = y.step) : x = y := by
  cases x; cases y; cases h; rfl

/-- **Ours** [`BinaryForms.natAbsIdentity_11`] (definitions + Mathlib): the `q`-jet of a shifted datum is the shift of
the `q`-jet — both have step `a ↦ ⊓ᵢ z.step (a − c − i)`. -/
theorem jetShiftStep16_of (z : M.F) (c : ℝ) (q : ℕ) :
    subInProof_25 (z.shift c) q = (subInProof_25 z q).shift c := by
  refine lext16_of (funext fun a => ?_)
  show (piSubspace fun i : Fin q => z.step (a - (i : ℕ) - c)) =
    piSubspace fun i : Fin q => z.step (a - c - (i : ℕ))
  exact congrArg _ (funext fun i => by rw [sub_right_comm])

/-- **Ours** [`L2Filtration.matrixIdentityEq`]: the first moment of a one-step filtration is the value
(`m(1_S) = ⟨1_⊤, 1_S⟩ = val(⊤ ⊓ S) = val S`). -/
theorem momOfLat16_of {L : Type*} [CompleteRankLattice L] (tp : TopPair L)
    (osp : ∀ S T : L, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (S : L) : (L2Filtration.ofLatticeElement S).firstMoment = val S := by
  rw [← tp (L2Filtration.ofLatticeElement S), osp, top_inf_eq]

/-- **Ours** [`SaturatedFamily.matrixIdentity_352`]: shifting the datum by `a` adds `a·rk 𝔟·q` to the `q`-jet pairing.
The jet of the shift is the shift of the jet (`jetShiftStep16_of`); shifting one argument of the pairing adds
`a·m(1_{S_q 𝔟}) = a·val(S_q 𝔟) = a·q·rk 𝔟`; the subtracted `Z_q 0` term is untouched. -/
theorem jetShiftW16_of (sp : ∀ q : ℕ, ShiftPairL (M.Sub (Fin q))) (tp : ∀ q : ℕ, TopPair (M.Sub (Fin q)))
    (osp : OneStepPair M) (jr : JetRank M) : JetShiftW M := fun 𝔟 {g} hg z a q => by
  unfold SaturatedFamily.matrixInProof_209
  rw [jetShiftStep16_of z a q, sp q, momOfLat16_of (tp q) (osp q), (jr hg q).1 𝔟]
  ring

end ShiftB

/-! ### (c) `JetInc`: jet increments are monotone in the family -/
section IncC
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** (class fields only): in a modular rank lattice, for `A ≤ B` and `P ≤ P'`
`val(A ⊓ P') − val(A ⊓ P) ≤ val(B ⊓ P') − val(B ⊓ P)`. Put `X = A ⊓ P'`, `Y = B ⊓ P`: then `X ⊓ Y = A ⊓ P`,
`X ⊔ Y ≤ B ⊓ P'`, and modularity plus monotonicity give the claim. -/
theorem modInc16_of {L : Type*} [Lattice L] [RealValuedLattice L] {A B P P' : L} (hAB : A ≤ B) (hP : P ≤ P') :
    val (A ⊓ P') - val (A ⊓ P) ≤ val (B ⊓ P') - val (B ⊓ P) := by
  have hmod := RealValuedLattice.val_sup_add_val_inf (L := L) (A ⊓ P') (B ⊓ P)
  have hinf : (A ⊓ P') ⊓ (B ⊓ P) = A ⊓ P := by
    refine le_antisymm (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)) ?_
    exact le_inf (le_inf inf_le_left (inf_le_right.trans hP)) (le_inf (inf_le_left.trans hAB) inf_le_right)
  have hsup : (A ⊓ P') ⊔ (B ⊓ P) ≤ B ⊓ P' :=
    sup_le (inf_le_inf hAB le_rfl) (inf_le_inf le_rfl hP)
  have := RealValuedLattice.strict.monotone hsup
  rw [hinf] at hmod
  linarith

/-- **Ours**: the same for the rank of a submodule system (`val = rank` definitionally). -/
theorem rankInc16_of {ι : Type} [Fintype ι] {A B P P' : M.Sub ι} (hAB : A ≤ B) (hP : P ≤ P') :
    FiniteMassSubmoduleSystem.rank (A ⊓ P') - FiniteMassSubmoduleSystem.rank (A ⊓ P) ≤
      FiniteMassSubmoduleSystem.rank (B ⊓ P') - FiniteMassSubmoduleSystem.rank (B ⊓ P) :=
  modInc16_of (L := M.Sub ι) hAB hP

/-- **Ours** (Mathlib only): the jet constraint `P_q(z, a) = ⊓ᵢ z.step (a − i)` is monotone in the datum. -/
theorem piStep16_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) (a : ℝ) :
    (piSubspace fun i : Fin q => z.step (a - (i : ℕ))) ≤ piSubspace fun i : Fin q => z'.step (a - (i : ℕ)) :=
  iInf_mono fun i => (gc_of _).monotone_u (h _)

/-- **Ours** [`SaturatedFamily.matrixBound_94`]: for `𝔞 ≤ 𝔟` the jet increment in the datum is monotone in the family.
Pointwise in the layer variable this is the modular inequality `modInc16_of` at `A = S_q 𝔞 ≤ S_q 𝔟 = B` (jet
monotonicity) and `P = P_q(z) ≤ P_q(z') = P'`; integrate (`jetIntForm_of`, `jetIntegrable_of`). -/
theorem jetInc16_of (intF : JetIntForm M) (integ : JetIntegrable M) (jm : JetMono M) : JetInc M :=
  fun 𝔞 𝔟 h {g} _ {z z'} hz q => by
  have key : ∀ 𝔠 : SaturatedFamily M, 𝔠.matrixInProof_209 g z' q - 𝔠.matrixInProof_209 g z q =
      ∫ a, (𝔠.stepInProof_5 g q z' a - 𝔠.stepInProof_5 g q z a) := fun 𝔠 => by
    rw [intF, intF, ← integral_sub (integ 𝔠 g q z' 0) (integ 𝔠 g q z 0)]
    exact integral_congr_ae (.of_forall fun a => by ring)
  rw [key, key]
  refine integral_mono (integ 𝔞 g q z' z) (integ 𝔟 g q z' z) fun a => ?_
  have h2 := rankInc16_of (A := 𝔞.supportMemIdeal g q) (B := 𝔟.supportMemIdeal g q)
    (P := piSubspace fun i : Fin q => z.step (a - (i : ℕ)))
    (P' := piSubspace fun i : Fin q => z'.step (a - (i : ℕ))) (jm g q h) (piStep16_mono hz q a)
  show 𝔞.truncInProof g q (fun i => z'.step (a - i)) - 𝔞.truncInProof g q (fun i => z.step (a - i)) ≤
    𝔟.truncInProof g q (fun i => z'.step (a - i)) - 𝔟.truncInProof g q (fun i => z.step (a - i))
  simp only [SaturatedFamily.truncInProof]
  linarith

end IncC

/-! ### (d) `ConstW` at `⊥` without the constant-jet chart identity -/
section ConstD
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`SaturatedFamily.constEqZero_6`]: the constant family `⊥` has rank `0` — every graded piece is
`piSubspace ⊥ = ⊥`, so all increments vanish. -/
theorem botRank16_of (pib : ∀ q : ℕ, (piSubspace fun _ : Fin q => (⊥ : M.Sub Unit)) = ⊥) : BotRank M := by
  show (⨆ e, (FiniteMassSubmoduleSystem.rank ((SaturatedFamily.const (⊥ : M.Sub Unit)).b (e + 1)) -
    FiniteMassSubmoduleSystem.rank ((SaturatedFamily.const (⊥ : M.Sub Unit)).b e))) = 0
  have e0 : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank ((SaturatedFamily.const (⊥ : M.Sub Unit)).b e) = 0 := fun e => by
    show FiniteMassSubmoduleSystem.rank (piSubspace fun _ : Fin e => (⊥ : M.Sub Unit)) = 0
    rw [pib e]
    show val (⊥ : M.Sub (Fin e)) = 0
    exact CompleteRankLattice.val_bot
  simp only [e0, sub_self, ciSup_const]

/-- **Ours**: `piSubspace ⊥ = ⊥` on the jet lattices (a product of zero subobjects is zero). -/
theorem piBot16_of (q : ℕ) : (piSubspace fun _ : Fin q => (⊥ : M.Sub Unit)) = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  have key := (mem_piSub_of (fun _ : Fin q => (⊥ : M.Sub Unit)) x).1 hx
  show x ∈ (⊥ : M.Sub (Fin q)).1
  rw [mem_bot_of]
  funext i
  have h := key i
  rw [mem_bot_of] at h
  exact congrFun h ()

/-- **Ours** [`SaturatedFamily.constEqMatrix_3` at `⊥`, half of `ConstJetTB`]: the jet pairing of the constant family
`⊥` vanishes, because its jet module has value `q·0 = 0`, hence is `⊥`, whose one-step filtration is `0`. -/
theorem constJetBot16_of (jr : JetRank M) (br : BotRank M)
    (botLatQ : ∀ q : ℕ, L2Filtration.ofLatticeElement (⊥ : M.Sub (Fin q)) = 0)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    (SaturatedFamily.const (⊥ : M.Sub Unit)).matrixInProof_209 g z q = 0 := by
  have hbot : (SaturatedFamily.const (⊥ : M.Sub Unit)).supportMemIdeal g q = ⊥ :=
    botOfVal_of (by rw [(jr hg q).1, br, mul_zero])
  have hz : ∀ x : L2Filtration (M.Sub (Fin q)), conePairing x 0 = 0 := fun x => by
    unfold conePairing radius; rw [dist_self (0 : L2Filtration (M.Sub (Fin q)))]; ring
  unfold SaturatedFamily.matrixInProof_209
  rw [hbot, botLatQ q, hz, hz, sub_zero]

/-- **Ours** [`BinaryForms.subEqTop`]: a product of `⊤`s is `⊤`. -/
theorem piTop16_of {J : Type} [Fintype J] : (piSubspace fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  le_antisymm le_top fun x _ => (mem_piSub_of (fun _ : J => (⊤ : M.Sub Unit)) x).2 fun _ => trivial

/-- **Ours** (Mathlib only): `trunc K q q` is the identity matrix. -/
theorem truncSelf16_of (q : ℕ) : trunc K q q = 1 := by
  ext i j
  simp only [trunc, Matrix.one_apply, Fin.ext_iff]

/-- **Ours** (Mathlib only): preimages of `⊤` are `⊤`. -/
theorem comapTop16_of {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) :
    SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) t (⊤ : M.Sub κ) = ⊤ :=
  Subtype.ext (Submodule.comap_top _)

/-- **Ours** [`SaturatedFamily.constIdentity` + `subEqTop`, round 14's `JetTop`], **without the chart identity**: the
`q`-jets of the constant family `⊤` are everything. Only the `e = q` term of the defining supremum is needed: the
graded piece is `⊤`, its preimage under the chart is `⊤`, and `trunc K q q = 1` acts trivially. -/
theorem jetTop16_of {g : Matrix (Fin 2) (Fin 2) K} (q : ℕ) :
    (SaturatedFamily.const (⊤ : M.Sub Unit)).supportMemIdeal g q = ⊤ := by
  refine le_antisymm le_top (le_trans ?_ (le_iSup (α := M.Sub (Fin q))
    (fun e => (((SaturatedFamily.const (⊤ : M.Sub Unit)).b e).comap (symPowMatrix g e)).map (trunc K q e)) q))
  show (⊤ : M.Sub (Fin q)) ≤ ((piSubspace fun _ : Fin q => (⊤ : M.Sub Unit)).comap (symPowMatrix g q)).map (trunc K q q)
  rw [piTop16_of, comapTop16_of, truncSelf16_of, map_one_of]

/-- **Ours** [`SaturatedFamily.constEqMatrix_3` at `⊤`]: the jet pairing of the constant family `⊤` is `q·m(z)`.
The jet module is `⊤ = piSubspace ⊤` (`jetTop16_of`, `piTop16_of`), whose one-step filtration is the `q`-fold product of
`1_⊤`; the pairing splits into coordinates, the `i`-th being `m(z.shift i)`, and the shift terms cancel against
`Z_q 0`. -/
theorem constJetTop16_of (pol : PiOfLat M) (pp : PiPair M) (sp : ShiftPairL (M.Sub Unit))
    (tpU : TopPair (M.Sub Unit)) {g : Matrix (Fin 2) (Fin 2) K} (z : M.F) (q : ℕ) :
    (SaturatedFamily.const (⊤ : M.Sub Unit)).matrixInProof_209 g z q = z.firstMoment * q := by
  have z0 : conePairing (0 : M.F) (L2Filtration.ofLatticeElement (⊤ : M.Sub Unit)) = 0 := by
    unfold conePairing radius; rw [dist_self, dist_comm]; ring
  unfold SaturatedFamily.matrixInProof_209
  rw [jetTop16_of (M := M) (g := g) q, ← piTop16_of (J := Fin q), pol _ fun _ : Fin q => (⊤ : M.Sub Unit),
    show subInProof_25 z q = subInProof_42 fun i : Fin q => z.shift (i : ℕ) from rfl,
    show subInProof_25 (0 : M.F) q = subInProof_42 fun i : Fin q => (0 : M.F).shift (i : ℕ) from rfl,
    pp _ (fun i : Fin q => z.shift (i : ℕ)), pp _ (fun i : Fin q => (0 : M.F).shift (i : ℕ))]
  have e : ∀ i : Fin q, conePairing (z.shift (i : ℕ)) (L2Filtration.ofLatticeElement (⊤ : M.Sub Unit)) -
      conePairing ((0 : M.F).shift (i : ℕ)) (L2Filtration.ofLatticeElement (⊤ : M.Sub Unit)) = z.firstMoment := fun i => by
    rw [sp, sp, z0, pairing_comm_of, tpU z]; ring
  rw [← Finset.sum_sub_distrib]
  simp only [e, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]

/-- **Ours** [`SaturatedFamily.constEqMatrix_3` at `⊤`, `⊥` = round 14's `ConstJetTB`], **without `JetConstPi`**. -/
theorem constJetTB16_of (pol : PiOfLat M) (pp : PiPair M) (sp : ShiftPairL (M.Sub Unit)) (tpU : TopPair (M.Sub Unit))
    (jr : JetRank M) (botLatQ : ∀ q : ℕ, L2Filtration.ofLatticeElement (⊥ : M.Sub (Fin q)) = 0) : ConstJetTB M :=
  fun hg z q => ⟨constJetTop16_of pol pp sp tpU z q,
    constJetBot16_of jr (botRank16_of piBot16_of) botLatQ hg z q⟩

/-- **Ours** [`SaturatedFamily.constEqMatrix_2`]: the weights of the constant families `⊤`, `⊥`, as the `q → ∞` limits
of their jet pairings `q·m(z)/q` and `0`. -/
theorem constW16_of (lim : FamQLim M) (cj : ConstJetTB M) : ConstW M := fun hg z => by
  refine ⟨tendsto_nhds_unique (lim _ hg z) ((qdiv14_of z.firstMoment).congr fun q => ?_),
    tendsto_nhds_unique (lim _ hg z) (tendsto_const_nhds.congr fun q => ?_)⟩
  · rw [(cj hg z q).1, mul_comm]
  · rw [(cj hg z q).2, zero_div]



end ConstD
end OwnAbc.S07R16Gram

/-! ## Round 16: composites and the consumers -/
namespace OwnAbc.S07R16Gram
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms
  RealValuedLattice
open OwnAbc.S07R16Meet

section Comp16
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-! ### Release leaves for the new hypotheses of round 16 -/
theorem evalSplit_imported : EvalSplit M := fun hp _ A => ValCastSuccValSuccTheory.comapSubmoduleEq hp A
theorem evalMul_imported : EvalMul M := fun h _ A => ValCastSuccValSuccTheory.comapSubmoduleLeAdd h A
theorem interp0_imported : Interp0 M := fun T A => ValCastSuccValSuccTheory.rangeBound_14 T A
theorem supValU_imported : SupValU M := fun _ h => CompleteRankLattice.tendstoGtAtTop_7 (L := M.Sub Unit) h
theorem shiftPairL_imported (L : Type*) [CompleteRankLattice L] : ShiftPairL L :=
  fun x y c => L2Filtration.matrixIdentity_33 x y c
theorem botLatQ_imported : ∀ q : ℕ, L2Filtration.ofLatticeElement (⊥ : M.Sub (Fin q)) = 0 :=
  fun _ => L2Filtration.botEqZero
theorem jetMono_r13 : JetMono M := jetMono13_of
theorem jetIntForm_r11 : JetIntForm M := jetIntForm_of pairStep_r11 jetStepInt_r11
theorem jetIntegrable_r11 : JetIntegrable M := jetIntegrable_of jetStepInt_r11

/-! ### The four pieces of round 16 -/
theorem interp0_r16 : Interp0 M := interp16_of evalSplit_imported evalMul16_of
theorem fibreRank_r16 : FibreRank M := fibreRank16_of evalSplit_imported supValU_imported
/-- (a) `MeetRankLim` = `SaturatedFamily.tendstoGt_2`, ours modulo the evaluation splitting. -/
theorem meetRankLim_r16 : MeetRankLim M := meetRankLim_of interp0_r16 fibreRank_r16
/-- (b) `JetShiftW` = `SaturatedFamily.matrixIdentity_352`. -/
theorem jetShiftW_r16 : JetShiftW M :=
  jetShiftW16_of (fun _ => shiftPairL_imported _) (fun _ => topPair_imported _) oneStepPair_r13 jetRank_r13
/-- (c) `JetInc` = `SaturatedFamily.matrixBound_94`. -/
theorem jetInc_r16 : JetInc M := jetInc16_of jetIntForm_r11 jetIntegrable_r11 jetMono_r13
theorem botRank_r16 : BotRank M := botRank16_of piBot16_of
theorem jetTop_r16 : JetTop M := fun _ q => jetTop16_of q
theorem constJetTB_r16 : ConstJetTB M :=
  constJetTB16_of piOfLat_imported piPair_imported (shiftPairL_imported _) (topPair_imported _) jetRank_r13
    botLatQ_imported
/-- (d) `ConstW` = `SaturatedFamily.constEqMatrix_2`, without `JetConstPi` = `constIdentity`. -/
theorem constW_r16 : ConstW M := constW16_of famQLim_r13 constJetTB_r16

/-! ### The Gram family on the round-16 leaves -/
theorem jetNorm_r16 : JetNorm M :=
  jetNorm_of (fun _ => layerCake_imported _) (layerCake_imported _) (fun _ => topPair_imported _)
    (topPair_imported _) oneStepPair_r13 ospU_imported constBounds_imported meetLat_imported
    botRank_r16 fibreMono_imported constFibre_imported fibreRank_r16 meetRankLim_r16 jetRank_r13 jetTop_r16
theorem jetGram_r16 : JetGram M :=
  jetGram_of (fun _ => layerCake_imported _) (layerCake_imported _) (fun _ => topPair_imported _)
    (topPair_imported _) oneStepPair_r13 ospU_imported constBounds_imported meetLat_imported
    botRank_r16 fibreMono_imported constFibre_imported fibreRank_r16 meetRankLim_r16 jetRank_r13 jetTop_r16
theorem fibreCS_r16 : FibreCS M :=
  fibreCS_of (layerCake_imported _) (topPair_imported _) ospU_imported meetLat_imported fibreMono_imported
    constFibre_imported fibreRank_r16 csL_imported
theorem constLim_r16 : ConstLim M :=
  constLim_of (layerCake_imported _) (topPair_imported _) ospU_imported constBounds_imported meetLat_imported
    botRank_r16 fibreMono_imported constFibre_imported fibreRank_r16 meetRankLim_r16 constFilt_imported
theorem constGram_r16 : ConstGram M :=
  constGram_of (fun _ => layerCake_imported _) (layerCake_imported _) (fun _ => topPair_imported _)
    (topPair_imported _) oneStepPair_r13 ospU_imported constBounds_imported meetLat_imported
    botRank_r16 jetRank_r13 jetTop_r16 constFilt_imported
theorem limEq_r16 (c c' : SaturatedFiltration M) : c.limUnderCofinite c' = c.valEq c' :=
  limEq_of (layerCake_imported _) (topPair_imported _) ospU_imported constBounds_imported meetLat_imported
    botRank_r16 fibreMono_imported constFibre_imported fibreRank_r16 meetRankLim_r16 c c'
theorem filtLim_r16 : FiltLim M :=
  filtLim_of (filtLayer_of (fun _ => layerCake_imported _) constJetTB_r16 jetTop_r16 (fun _ => topPair_imported _))
    famQLim_r13 quad_r13 scale_r13 oneStepPair_r13 jetRank_r13 rankLeMass_imported constJetTB_r16
    constBounds_imported
theorem qLim_r16 : QLim M := qLim_of filtLim_r16
theorem jetGeneric_r16 : JetGeneric M :=
  jetGeneric_of denseFin_r13 constLim_r16 constGram_r16 fibreCS_r16 constJetDist_imported quad_r13

/-! ### The five saturated-filtration statements, round 16 -/
/-- [`SaturatedFiltration.tendstoGtAtTop_33`] -/
theorem tendstoGtAtTop_33_r16 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    Tendsto (fun q : ℕ => c.botValBotGt hg z z' q / q) atTop (𝓝 (c.isIntegralToSubring g z' - c.isIntegralToSubring g z)) :=
  qLim_r16 c hg z z'
/-- [`SaturatedFiltration.subLeDist`] -/
theorem subLeDist_r16 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    c.isIntegralToSubring g z - c.isIntegralToSubring g z' ≤ dist z z' * √(c.limUnderCofinite c) :=
  satLeftG_of qLim_r16 quad_r13 scale_r13 jetNorm_r16 c hg z z'
/-- [`SaturatedFiltration.addBound_8`] -/
theorem addBound_8_r16 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') :=
  satSuperG_of qLim_r16 jetSuper_imported jetBox_imported jetGeneric_r16 c hg z z' hr
/-- [`SaturatedFiltration.matrixBound_3`] -/
theorem matrixBound_3_r16 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) :=
  satUpperG_of (famUpper_of famQLim_r13 jetUpper_imported) (layerCake_imported _) constW_r16 constBounds_imported c hg z
theorem rescale_r16 : Rescale Λ M :=
  rescale_of compat_r13 genTop_imported constW_r16 constBounds_imported toZeroDet_of
/-- [`SaturatedFiltration.constSubmonoidEndEq`, for Φ'] -/
theorem constSubmonoidEndEq_r16 (c : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    phiCone s z (c.submonoidEnd_3 Λ f) = c.isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) / Λ.Q f :=
  rescale_r16 c f s z

/-! ### The level-0 sandwich and the Φ' consumers, round 16 (both halves combined) -/
theorem satMixed_r16 : SatMixed M := fun t c c' z z' =>
  satMixed_of qLim_r16 quad_r13 scale_r13 jetGram_r16 (toZeroDet_of t) c c' z z'
theorem satLeft_r16 : SatLeft M := satLeft_of qLim_r16 quad_r13 scale_r13 jetNorm_r16 toZeroDet_of
theorem satUpper_r16 : SatUpper M :=
  satUpper_of (famUpper_of famQLim_r13 jetUpper_imported) (layerCake_imported _) constW_r16 constBounds_imported
    toZeroDet_of
theorem satSuper_r16 : SatSuper M :=
  satSuper_of qLim_r16 jetSuper_imported jetBox_imported jetGeneric_r16 toZeroDet_of
theorem finUpper_r16 : FinUpper Λ M :=
  finUpper_of rescale_r16 satUpper_r16
    (fun c f s => (LeOfTendstoOfTendstoSqueezeZeroTheory.negOneSmulNegNeZeroEq c _).trans
      (SaturatedFiltration.matrixTendstoNhdsUniqueEq c f s).symm)
    fun a x y => RadialMetricAction.matrixIdentity_4 a x y
theorem finSuper_r16 : FinSuper Λ M :=
  finSuper_of rescale_r16 satSuper_r16 cofLim_r15 (fun a z z' => RadialMetricAction.boxIdentity a z z')
    (fun a z => submonoidEnd.matrixLintegralCongrEq z a) fun a x y => RadialMetricAction.matrixIdentity_4 a x y
/-- The seven lattice properties of Φ' (round 15) on the round-16 leaves. -/
theorem monoZ_r16 : MonoZ Λ M :=
  monoZ_of compat_r13 pairDense_r14 meetFin_imported genMeet_r15 meetLe_of famQLim_r13 jetInc_r16 toZeroDet_of
theorem top_r16 (s : OnePoint K) (z : M.F) : phiLat s z (⊤ : submonoidEnd_2 Λ M) = z.firstMoment :=
  top_of compat_r13 constW_r16 toZeroDet_of constFin_imported constFib_imported topBotFib_imported s z
theorem bot_r16 (s : OnePoint K) (z : M.F) : phiLat s z (⊥ : submonoidEnd_2 Λ M) = 0 :=
  bot_of compat_r13 constW_r16 toZeroDet_of constFin_imported constFib_imported topBotFib_imported s z
theorem latEval_r16 : LatEval Λ M := latEval_of bot_r16
theorem latConst_r16 (s : OnePoint K) (c : ℝ) (x : submonoidEnd_2 Λ M) :
    phiLat s (L2Filtration.const c : M.F) x = c * val x :=
  latConst_of compat_r13 latDense_r14 famQLim_r13 jetShiftW_r16 toZeroDet_of genVal_r15 s c x
theorem integrable_r16 (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ) :=
  integrable_of monoZ_r16 latZero_of (fun z => ⟨z ⊔ 0, fun a => (le_sup_left : z ≤ z ⊔ 0) a,
      fun a => (le_sup_right : 0 ≤ z ⊔ 0) a⟩)
    (lowerSandwich_of latDense_r14 stepConst_imported ofLatDist_imported latEval_r16 finSuper_r16
      latZero_of RadialMetricAction.xIdentity)
    (upperSandwich_of latDense_r14 stepConst_imported ofLatDist_imported latEval_r16 finUpper_r16
      fibreOfLat_imported evLip_imported)
    intPair_imported (fun z => L2Filtration.measurableSndEq ..) top_r16 (fun _ _ _ => rfl) ξ s z
theorem finMixed_r16 : FiniteMixedLip Λ M := finiteMixedLip_of rescale_r16 pairEq_r15 satMixed_r16
theorem truncLim_r16 : TruncLim Λ M :=
  truncLim_of intForm_imported monoZ_r16 bot_r16 (fun s z ξ => integrable_r16 ξ s z)
    (latContZ_of latDense_r14 stepConst_imported ofLatDist_imported latEval_r16
      (finLeftLip_of rescale_r16 pairEq_r15 satLeft_r16))
    truncTo_imported (fun z => z ⊓ 0) (fun z => z ⊔ 0)
    fun A z a => ⟨(L2Filtration.iccMembership_6 A z).1 a, (L2Filtration.iccMembership_6 A z).2 a⟩
theorem truncCont_r16 : TruncCont Λ M :=
  truncCont_of intLip_imported monoZ_r16 latConst_r16 (fun c a => const_step_of c a)
    (fun A z => by rw [← trunc13_eq]; exact truncLow13_of z A) fun s z ξ => integrable_r16 ξ s z
theorem rightLip_r16 : RightLip Λ M := fun s z ξ η =>
  subLeDist_5_of truncCont_r16 truncLim_r16 truncTo_imported zeroData_of densePairs_r14 finMixed_r16 ξ η s z
/-- [`OfLeAddMulLipschitzWithTheory.subLeDist_5` for Φ'], round 16. -/
theorem phi_subLeDist_5_r16 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  rightLip_r16 s z ξ η
/-- [`submonoidEnd.subLeDist_7` for Φ'], round 16. -/
theorem phi_subLeDist_7_r16 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  subLeDist_7_of rightLip_r16 densePairs_r14 finMixed_r16 ξ η s z z'
/-- [`OfLeAddMulLipschitzWithTheory.subLeDist_14` for Φ'], round 16. -/
theorem phi_subLeDist_14_r16 (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) :=
  subLeDist_14_of rescale_r16 pairEq_r15 satMixed_r16 c c' f s z z'

/-! ### Comparison constants: the same with the release leaves of round 16's four pieces -/
theorem meetRankLim_rel : MeetRankLim M := fun h h' => SaturatedFamily.tendstoGt_2 h h'
theorem jetShiftW_rel : JetShiftW M := fun 𝔟 _ hg z a q => 𝔟.matrixIdentity_352 hg z a q
theorem jetInc_rel : JetInc M := fun 𝔞 𝔟 h _ _ _ _ hz q => SaturatedFamily.matrixBound_94 𝔟 𝔞 h hz q
theorem constW_rel : ConstW M := constW_of famQLim_r13 constJetTB_imported
theorem meetRankLim_r16a : MeetRankLim M := meetRankLim_of interp0_imported fibreRank_r16
theorem meetRankLim_r16b : MeetRankLim M := meetRankLim_of interp0_r16 fibreRank_imported
end Comp16
end OwnAbc.S07R16Gram
/-! # Round 16: `JetUpper` + `JetConstPi` (the trunc/chart coordinate algebra), `ConePairCof` + `FibLim`, cone CS

Plain math: `research/step7-core/round16/upper-memo.md`. Everything above is round 15's `S07R16Gram/Gram.lean` (up to
its audit) followed by the mathematics of round 15's `S07R15Lattice/Lattice.lean` after its round-14 base (density and
the lattice part; namespace `S07R15Lattice` renamed `S07R16Meet`, identical base dropped). What follows is new. -/

namespace OwnAbc.S07R16Upper
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms RealValuedLattice
open OwnAbc.S07R16Meet OwnAbc.S07R16Gram
section H16
theorem dist_sq16_of {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * conePairing x y := by
  unfold conePairing; ring
theorem radius_nonneg16_of {X : Type*} [MetricSpace X] [RadialMetricAction X] (x : X) : 0 ≤ radius x := by
  unfold radius; exact dist_nonneg
theorem pairing_comm16_of {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : conePairing x y = conePairing y x := by
  unfold conePairing; rw [dist_comm, add_comm]
theorem botOfVal16_of {L : Type*} [CompleteRankLattice L] {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (bot_le.eq_or_lt (b := a)).elim Eq.symm fun lt =>
    absurd h (not_le.2 (by simpa [CompleteRankLattice.val_bot] using RealValuedLattice.strict lt))
end H16

/-! # Round 16, part (a): `JetUpper` (`matrixBound_138`) and `JetConstPi` (`constIdentity`) -/
section Upper16
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

/-! ### Hypotheses: the chart fact and the structural coordinate facts -/

variable (M) in
/-- Rank–nullity for the leading coordinate `Fin (q+1) → Unit`
[`FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker` at `coordImpl K (q+1) 0`]. -/
def CoordNullity : Prop := ∀ (q : ℕ) (A : M.Sub (Fin (q + 1))), FiniteMassSubmoduleSystem.rank A =
  FiniteMassSubmoduleSystem.rank (A.map (coordImpl K (q + 1) 0)) +
    FiniteMassSubmoduleSystem.rank (A ⊓ SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (coordImpl K (q + 1) 0) ⊥)

variable (M) in
/-- Image ≤ iff ≤ preimage, for row matrices [`SubmoduleSystem.Sub.comapSubmoduleIff`]. -/
def MapLeIffU : Prop := ∀ (q : ℕ) (t : Matrix Unit (Fin q) K) (A : M.Sub (Fin q)) (B : M.Sub Unit),
  A.map t ≤ B ↔ A ≤ B.comap t

variable (M) in
/-- Images compose, a row matrix after a matrix [`SubmoduleSystem.Sub.hIdentity`]. -/
def MapMulU : Prop := ∀ (q q' : ℕ) (s : Matrix Unit (Fin q) K) (t : Matrix (Fin q) (Fin q') K) (A : M.Sub (Fin q')),
  (A.map t).map s = A.map (s * t)

variable (M) in
/-- **The chart fact.** The fibre at the special point `p_g` is the image of the first-order jets under the constant
coefficient [`SaturatedFamily.coordIdentity` ← `ComapEqTruncTheory.coordIdentity`]. -/
def JetCoord : Prop := ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 →
  (𝔟.supportMemIdeal g 1).map (coordImpl K 1 0) = 𝔟.fiber (onePointMatrix g)

variable (M) in
/-- The leading-coefficient bound [`SaturatedFamily.addBound_426`]. -/
def TruncLead : Prop := ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ (q : ℕ)
  (X : ℕ → M.Sub Unit), 𝔟.truncInProof g (q + 1) X ≤
    FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g) ⊓ X 0) + 𝔟.truncInProof g q fun i => X (i + 1)

variable (M) in
/-- Pull-back along `Sym^e g` is push-forward along `Sym^e g⁻¹` [`ComapEqTruncTheory.comapSubmoduleEqMatrix`]. -/
def ComapSym : Prop := ∀ {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ (e : ℕ) (A : M.Sub (Fin e)),
  A.comap (symPowMatrix g e) = A.map (symPowMatrix g⁻¹ e)

variable (M) in
/-- Any matrix maps the power `S^n` into the power `S^m` (the sub-objects `S^n` are `K`-linear)
[`ComapEqTruncTheory.truncLe` ← `arithmeticActionSumMemLe`]. -/
def PiMapLe : Prop := ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit),
  (piSubspace fun _ : Fin n => S).map t ≤ piSubspace fun _ : Fin m => S

/-! ### Coordinate algebra (Mathlib and the definitions only) -/

/-- **Ours** [release private `coordIdentity_14`]: the constant coefficient factors through truncation to order 1. -/
theorem coordTrunc_of (q : ℕ) : coordImpl K (q + 1) 0 = coordImpl K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [Matrix.mul_apply, coordImpl, trunc, eq_comm]

/-- **Ours** (definitions only): the constant-coefficient row is the `0`-th coordinate row of `piSubspace`. -/
theorem coordRow_of (q : ℕ) : (coordImpl K (q + 1) 0 : Matrix Unit (Fin (q + 1)) K) =
    fun (_ : Unit) (i : Fin (q + 1)) => @ite K (i = 0) (Classical.propDecidable _) 1 0 := by
  funext u i
  have h : ((i : ℕ) = 0) ↔ i = 0 := by rw [Fin.ext_iff, Fin.val_zero]
  unfold coordImpl
  by_cases hi : i = 0
  · exact (if_pos (h.2 hi)).trans (if_pos hi).symm
  · exact (if_neg (fun e => hi (h.1 e))).trans (if_neg hi).symm

/-- **Ours** (definitions only): a product subspace lies in the preimage of its `0`-th factor. -/
theorem piLeCoord_of (q : ℕ) (X : ℕ → M.Sub Unit) :
    (piSubspace fun i : Fin (q + 1) => X i) ≤ (X 0).comap (coordImpl K (q + 1) 0) := by
  rw [coordRow_of]
  unfold piSubspace
  exact iInf_le (fun j : Fin (q + 1) => (X j).comap fun (_ : Unit) i => @ite K (i = j) (Classical.propDecidable _) 1 0) 0

/-- **Ours** (definitions only): the part of a product subspace killed by the constant coefficient lies in the product
with `0`-th factor `⊥`. -/
theorem piKerCoord_of (q : ℕ) (X : ℕ → M.Sub Unit) :
    (piSubspace fun i : Fin (q + 1) => X i) ⊓ SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (coordImpl K (q + 1) 0) ⊥
      ≤ piSubspace fun i : Fin (q + 1) => (fun n : ℕ => if n = 0 then (⊥ : M.Sub Unit) else X n) i := by
  rw [coordRow_of]
  unfold piSubspace
  refine le_iInf fun j => ?_
  by_cases hj : j = 0
  · subst hj
    refine inf_le_right.trans (le_of_eq ?_)
    exact congrArg _ (if_pos rfl).symm
  · have hj' : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext (by rw [e, Fin.val_zero]))
    refine inf_le_left.trans ((iInf_le _ j).trans (le_of_eq ?_))
    simp only [if_neg hj']

/-- **Ours** (class fields only): rank is monotone. -/
theorem rankMono16_of {ι : Type} [Fintype ι] {A B : M.Sub ι} (h : A ≤ B) :
    FiniteMassSubmoduleSystem.rank A ≤ FiniteMassSubmoduleSystem.rank B := RealValuedLattice.strict.monotone h

/-- **Ours** (Mathlib and the definition only): rank is nonnegative. -/
theorem rankNonneg16_of {ι : Type} [Fintype ι] (A : M.Sub ι) : 0 ≤ FiniteMassSubmoduleSystem.rank A := by
  unfold FiniteMassSubmoduleSystem.rank
  exact ENNReal.toReal_nonneg

/-! ### The leading-coefficient bound and its iterate -/

/-- **Ours** [`SaturatedFamily.addBound_426`]: peel the constant coefficient. Rank–nullity for the constant coefficient
splits the constrained `(q+1)`-jets into their image, which lies in `𝔟(p_g) ⊓ X₀` (the image of all `(q+1)`-jets is the
fibre: truncate to order 1, then the chart fact), and the kernel, which lies in the jets with `0`-th constraint `⊥`,
i.e. (by the shift identity) has the rank of the constrained `q`-jets with the constraints shifted down by one. -/
theorem truncLead_of (tr : JetTrunc M) (co : JetCoord M) (mm : MapMulU M) (cn : CoordNullity M) (mle : MapLeIffU M)
    (sh : TruncShift M) : TruncLead M := by
  intro 𝔟 g hg q X
  have lead : (𝔟.supportMemIdeal g (q + 1)).map (coordImpl K (q + 1) 0) = 𝔟.fiber (onePointMatrix g) := by
    rw [coordTrunc_of q, ← mm, tr 𝔟 hg (by omega : 1 ≤ q + 1), co 𝔟 hg]
  have s := sh 𝔟 hg (q := q) (X := fun n : ℕ => if n = 0 then (⊥ : M.Sub Unit) else X n) (if_pos rfl)
  have s' : (𝔟.truncInProof g q fun i => (fun n : ℕ => if n = 0 then (⊥ : M.Sub Unit) else X n) (i + 1)) =
      𝔟.truncInProof g q fun i => X (i + 1) := by
    simp only [Nat.add_one_ne_zero, if_false]
  change FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal g (q + 1) ⊓ piSubspace fun i : Fin (q + 1) => X i) ≤ _
  rw [cn q, ← s', ← s]
  refine add_le_add (rankMono16_of (le_inf ?_ ?_)) (rankMono16_of ?_)
  · exact (mle _ _ _ _).2 (inf_le_left.trans ((mle _ _ _ _).1 lead.le))
  · exact (mle _ _ _ _).2 (inf_le_right.trans (piLeCoord_of q X))
  · rw [inf_assoc]
    exact inf_le_inf_left _ (piKerCoord_of q X)

/-- **Ours** [`SaturatedFamily.sumBound_128`]: iterate the leading-coefficient bound. -/
theorem sumBound_of (lead : TruncLead M) (zero : TruncZero M) (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.truncInProof g q X ≤ ∑ i : Fin q, FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g) ⊓ X i) := by
  induction q generalizing X with
  | zero => rw [zero]; simp
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (lead 𝔟 hg q X).trans (add_le_add_right (ih _) _)

/-- **Ours** [`SaturatedFamily.mulIdentityEq_4`]: the special fibre has the generic rank. The order-1 jets map onto the
fibre with kernel inside `piSubspace ⊥`, which has rank 0. -/
theorem fibreRk_of (co : JetCoord M) (cn : CoordNullity M) (rk : JetRk M) (pr : PiRank M) (tb : PiTopBot M)
    (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g)) = 𝔟.rank := by
  have n := cn 0 (𝔟.supportMemIdeal g 1)
  rw [co 𝔟 hg, rk 𝔟 hg] at n
  have k := piKerCoord_of (M := M) 0 fun _ => ⊤
  rw [show (piSubspace fun i : Fin (0 + 1) => (fun _ : ℕ => (⊤ : M.Sub Unit)) (i : ℕ)) = ⊤ from tb.1 1] at k
  have kr := rankMono16_of ((inf_le_inf_right _ (le_top : 𝔟.supportMemIdeal g 1 ≤ ⊤)).trans k)
  rw [pr] at kr
  have b : FiniteMassSubmoduleSystem.rank (⊥ : M.Sub Unit) = 0 := (CompleteRankLattice.val_bot : val (⊥ : M.Sub Unit) = 0)
  simp only [Fin.sum_univ_one, Fin.val_zero, if_pos, b] at kr
  have nn := rankNonneg16_of (𝔟.supportMemIdeal g 1 ⊓ SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (coordImpl K (0 + 1) 0) ⊥)
  push_cast at n
  linarith

/-- **Ours** [`SaturatedFamily.sumIdentity_382`]: for constraints that are `⊥` up to some order and `⊤` after it (the
steps of the zero datum), the bound is an equality. -/
theorem sumEq_of (sh : TruncShift M) (zero : TruncZero M) (rk : JetRk M) (tb : PiTopBot M) (frk : ∀ (𝔟 : SaturatedFamily M)
    {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g)) = 𝔟.rank)
    (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit}
    (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.truncInProof g q X = ∑ i : Fin q, FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g) ⊓ X i) := by
  have b : FiniteMassSubmoduleSystem.rank (⊥ : M.Sub Unit) = 0 := (CompleteRankLattice.val_bot : val (⊥ : M.Sub Unit) = 0)
  induction q generalizing X with
  | zero => rw [zero]; simp
  | succ q ih =>
    rcases hX 0 with h | h
    · rw [sh 𝔟 hg h, Fin.sum_univ_succ, ih fun i => (hX (i + 1)).imp_right fun h' j hj => h' (j + 1) (by omega)]
      simp only [Fin.val_zero, h, inf_bot_eq, b, zero_add, Fin.val_succ]
    · have top : (piSubspace fun i : Fin (q + 1) => X i) = ⊤ := by
        rw [← tb.1 (q + 1)]
        exact congrArg piSubspace (funext fun i => h i (Nat.zero_le _))
      change FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal g (q + 1) ⊓ piSubspace fun i : Fin (q + 1) => X i) = _
      rw [top, inf_top_eq, rk 𝔟 hg]
      simp only [fun i : Fin (q + 1) => h i (Nat.zero_le _), inf_top_eq, frk 𝔟 hg, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]

/-- **Ours** [`SaturatedFamily.matrixBound_138`]: the jet-level special-fibre bound `J_q(𝔟, z) ≤ q·⟨1_{𝔟(p_g)}, z⟩`.
Both sides are step integrals of constrained jet counts (the right side as the jet pairing of the constant family
`𝔟(p_g)`, whose jet module is the product, so its count is `Σᵢ rk(𝔟(p_g) ⊓ Xᵢ)`); pointwise, the count for `z` is
bounded by the iterated leading-coefficient bound and the count for the zero datum is an equality. -/
theorem jetUpper_of (intF : JetIntForm M) (integ : JetIntegrable M) (jcp : JetConstPi M) (pol : PiOfLat M)
    (pp : PiPair M) (sp : ShiftPair M) (pr : PiRank M) (tb : PiTopBot M) (rk : JetRk M) (tr : JetTrunc M)
    (co : JetCoord M) (mm : MapMulU M) (cn : CoordNullity M) (mle : MapLeIffU M) (sh : TruncShift M)
    (zero : TruncZero M) : JetUpper M := by
  intro 𝔟 g hg z q
  have lead := truncLead_of tr co mm cn mle sh
  have frk : ∀ (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 →
      FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g)) = 𝔟.rank := fun 𝔟 _ hg => fibreRk_of co cn rk pr tb 𝔟 hg
  have cT : ∀ (y : M.F) (a : ℝ), (SaturatedFamily.const (𝔟.fiber (onePointMatrix g))).stepInProof_5 g q y a =
      ∑ i : Fin q, FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g) ⊓ y.step (a - (i : ℕ))) := fun y a => by
    change FiniteMassSubmoduleSystem.rank ((SaturatedFamily.const (𝔟.fiber (onePointMatrix g))).supportMemIdeal g q ⊓
      piSubspace fun i : Fin q => y.step (a - (i : ℕ))) = _
    rw [jcp _ hg q, piInf_of, pr]
  rw [← constJet_of jcp pol pp sp hg, intF, intF]
  refine integral_mono (integ 𝔟 g q z 0) (integ _ g q z 0) fun a => ?_
  simp only [cT]
  refine sub_le_sub (sumBound_of lead zero 𝔟 hg q fun i => z.step (a - i))
    (sumEq_of sh zero rk tb frk 𝔟 hg q (X := fun i => (0 : M.F).step (a - i)) fun i => ?_).ge
  rcases le_or_gt (a - i) 0 with h | h
  · exact .inr fun j hj => zero_top_of (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
  · exact .inl (zero_bot_of h)

/-! ### The constant jet module -/

/-- **Ours** [`SaturatedFamily.constIdentity_3`] (from the product rank): `rk(const S) = rk S`. -/
theorem constRank_of (pr : PiRank M) (S : M.Sub Unit) :
    (SaturatedFamily.const S).rank = FiniteMassSubmoduleSystem.rank S := by
  have h : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank ((SaturatedFamily.const S).b e) = e * FiniteMassSubmoduleSystem.rank S :=
    fun e => by
      change FiniteMassSubmoduleSystem.rank (piSubspace fun _ : Fin e => S) = _
      rw [pr]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold SaturatedFamily.rank
  have e : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank ((SaturatedFamily.const S).b (e + 1)) -
      FiniteMassSubmoduleSystem.rank ((SaturatedFamily.const S).b e) = FiniteMassSubmoduleSystem.rank S := fun e => by
    rw [h, h]; push_cast; ring
  simp only [e, ciSup_const]

/-- **Ours** [`SaturatedFamily.constIdentity` ← `ComapEqTruncTheory.constIdentity`]: the jet module of `const S` is
`S^q`. Each graded piece `(S^e)` pulled back along `Sym^e g` and truncated stays inside `S^q` (pull-back along the
invertible `Sym^e g` is push-forward along its inverse, and every matrix maps powers of `S` into powers of `S`), and
both sides have rank `q·rk S`. -/
theorem jetConstPi_of (rk : JetRk M) (pr : PiRank M) (cs : ComapSym M) (pml : PiMapLe M) (mle : MapLeIff M)
    (eq : EqOfLeRank M) : JetConstPi M := by
  intro S g hg q
  refine eq q (iSup_le fun e => ?_) ?_
  · change ((piSubspace fun _ : Fin e => S).comap (symPowMatrix g e)).map (trunc K q e) ≤ _
    rw [cs hg]
    exact (mle _ _ _ _ _).2 ((pml _ _ _ S).trans ((mle _ _ _ _ _).1 (pml _ _ _ S)))
  · rw [rk _ hg, constRank_of pr, pr]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]

end Upper16

/-! # Round 16, part (b): the cone-pairing cofinite limit (`ConePairCof`), generically -/
section ConeLim16
variable {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L']

variable (L) in
/-- The one-step pairing as a step integral, with integrability [`L2Filtration.stepIdentity_3`,
`L2Filtration.integrableGtStep`]. -/
def OneStepInt : Prop := ∀ (S : L) (x : L2Filtration L),
  Integrable (fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) ∧
    conePairing (L2Filtration.ofLatticeElement S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0)

variable (L) in
/-- A finite-range filtration is `⊤` far left and `⊥` far right [`L2Filtration.existsHxStep`]. -/
def FinTail : Prop := ∀ x : L2Filtration L, (Set.range x.step).Finite → ∃ R : ℝ, x.LowStepFtopData R

variable (L) in
/-- Finite-range filtrations are dense [`L2Filtration.rangeStrictBound`]. -/
def FinDense : Prop := ∀ (x : L2Filtration L) (ε : ℝ), 0 < ε → ∃ y : L2Filtration L, (Set.range y.step).Finite ∧ dist x y < ε

variable (X : Type*) [MetricSpace X] [RadialMetricAction X] in
/-- The cone Cauchy–Schwarz inequality `⟨x,y⟩ − ⟨x,y'⟩ ≤ |x|·d(y,y')` [`RadialMetricAction.matrixLeDist`]. -/
def ConeCS : Prop := ∀ x y y' : X, conePairing x y - conePairing x y' ≤ radius x * dist y y'

variable (L) in
/-- `1_⊥ = 0` [`L2Filtration.botEqZero`]. -/
def BotZero : Prop := L2Filtration.ofLatticeElement (⊥ : L) = 0

/-- **Ours** (Mathlib only): round 13's `DenseFin` (finite-range filtrations are dense) in the `ε` form
[`L2Filtration.rangeStrictBound`]. -/
theorem finDense_of (df : DenseFin L) : FinDense L := fun x ε hε => by
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.1 (df x) ε hε
  exact ⟨y, hy, d⟩

/-- **Ours** (definitions only): pairing with the cone point is 0. -/
theorem pairZero16_of {X : Type*} [MetricSpace X] [RadialMetricAction X] (z : X) : conePairing (0 : X) z = 0 := by
  unfold conePairing radius; rw [dist_self, dist_comm]; ring

/-- **Ours** (Mathlib only): the two-sided cone Cauchy–Schwarz inequality from the one-sided one. -/
theorem csAbs16_of {X : Type*} [MetricSpace X] [RadialMetricAction X] (cs : ConeCS X) (x y y' : X) :
    |conePairing x y - conePairing x y'| ≤ radius x * dist y y' :=
  abs_sub_le_iff.2 ⟨cs x y y', by rw [dist_comm]; exact cs x y' y⟩

/-- **Ours** (Mathlib only) [`L2Filtration.tendstoGtLam_8`]: for a finite-range filtration with steps `⊤` left of `−R`
and `⊥` right of `R`, and integrands vanishing at `⊤`, `⊥` and converging to 0 at every lattice element, the step
integrals converge to 0 (the integrand lives on `[−R, R]` and is bounded by the finite sum of `|χᵢ(S)|`). -/
theorem finIntLim16_of {ι : Type*} {l : Filter ι} {x : L2Filtration L} {R : ℝ} (hR : x.LowStepFtopData R)
    (hx : (Set.range x.step).Finite) (χ : ι → L → ℝ) (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0)
    (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) : Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  have hC : Tendsto (fun i => (∑ S ∈ hx.toFinset, |χ i S|) * (2 * |R| + 1)) l (𝓝 0) := by
    simpa using (tendsto_finset_sum hx.toFinset fun S _ => (lim S).abs).mul_const (2 * |R| + 1)
  refine squeeze_zero_norm (fun i => ?_) hC
  have supp : ∀ a, a ∉ Set.Icc (-R) R → χ i (x.step a) = 0 := fun a ha => by
    rcases not_and_or.1 ha with h | h
    · rw [hR.low a (not_le.1 h).le, h₁]
    · rw [hR.high a (not_le.1 h), h₀]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero supp]
  have bnd : ∀ a ∈ Set.Icc (-R) R, ‖χ i (x.step a)‖ ≤ ∑ S ∈ hx.toFinset, |χ i S| := fun a _ =>
    Finset.single_le_sum (f := fun S => |χ i S|) (fun _ _ => abs_nonneg _) (hx.mem_toFinset.2 (Set.mem_range_self a))
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top bnd).trans
    (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  rw [Real.volume_real_Icc]
  refine max_le ?_ (by positivity)
  linarith [le_abs_self R, neg_abs_le R]

/-- **Ours** [`L2Filtration.tendstoGtMatrix_24`]: one-step filtrations against a finite-range filtration. -/
theorem oneStepLim16_of (osL : OneStepInt L) (osL' : OneStepInt L') (ft : FinTail L) {ι : Type*} {l : Filter ι}
    (F : ι → L2Filtration L → L2Filtration L') (f : ι → L → L') (hs : ∀ i x a, (F i x).step a = f i (x.step a))
    (hv : ∀ i S, val (f i S) = val S) (ht : ∀ i, f i ⊤ = ⊤)
    (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T)))) (S : L) {y : L2Filtration L}
    (hy : (Set.range y.step).Finite) :
    Tendsto (fun i => conePairing (L2Filtration.ofLatticeElement (f i S)) (F i y) -
      conePairing (L2Filtration.ofLatticeElement S) y) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := ft y hy
  have fb : ∀ i, f i ⊥ = ⊥ := fun i => botOfVal16_of (by rw [hv, CompleteRankLattice.val_bot])
  refine (finIntLim16_of hR hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T)) (fun i => ?_) (fun i => ?_)
    fun T => by simpa using (lim S T).sub_const (val (S ⊓ T))).congr fun i => ?_
  · simp only [fb, inf_bot_eq, CompleteRankLattice.val_bot, sub_self]
  · simp only [ht, inf_top_eq, hv, sub_self]
  · rw [(osL' _ _).2, (osL _ _).2, ← integral_sub (osL' _ _).1 (osL _ _).1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [hs, hv]
    split_ifs <;> ring

/-- **Ours** [`L2Filtration.tendstoGtMatrix_26`]: two finite-range filtrations. Layer cake in the first variable on
both sides, then the one-step limit under the integral. -/
theorem finPairLim16_of (osL : OneStepInt L) (osL' : OneStepInt L') (ft : FinTail L) (lcL : LayerCake L)
    (lcL' : LayerCake L') (tpL : TopPair L) (tpL' : TopPair L') (bzL : BotZero L) (bzL' : BotZero L')
    {ι : Type*} {l : Filter ι} (F : ι → L2Filtration L → L2Filtration L') (f : ι → L → L')
    (hs : ∀ i x a, (F i x).step a = f i (x.step a)) (hv : ∀ i S, val (f i S) = val S) (ht : ∀ i, f i ⊤ = ⊤)
    (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T)))) {x y : L2Filtration L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    Tendsto (fun i => conePairing (F i x) (F i y) - conePairing x y) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := ft x hx
  have fb : ∀ i, f i ⊥ = ⊥ := fun i => botOfVal16_of (by rw [hv, CompleteRankLattice.val_bot])
  have mom : ∀ i, (F i y).firstMoment = y.firstMoment := fun i => by
    have vt : val (⊤ : L') = val (⊤ : L) := by rw [← ht i, hv]
    rw [← tpL' (F i y), ← tpL y, (osL' ⊤ (F i y)).2, (osL ⊤ y).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [hs, top_inf_eq, hv, vt]
  refine (finIntLim16_of hR hx (fun i S => conePairing (L2Filtration.ofLatticeElement (f i S)) (F i y) -
      conePairing (L2Filtration.ofLatticeElement S) y) (fun i => ?_) (fun i => ?_)
    fun S => oneStepLim16_of osL osL' ft F f hs hv ht lim S hy).congr fun i => ?_
  · rw [fb, bzL, bzL', pairZero16_of, pairZero16_of, sub_self]
  · rw [ht, tpL' (F i y), tpL y, mom, sub_self]
  · rw [(lcL' (F i x) (F i y)).2, (lcL x y).2, ← integral_sub (lcL' _ _).1 (lcL _ _).1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [hs, mom]
    split_ifs <;> ring

/-- **Ours** (Mathlib only): a map preserving radii and not decreasing pairings is 1-Lipschitz
[`L2Filtration.lipschitzWithInProof`]. -/
theorem isoLip16_of {X Y : Type*} [MetricSpace X] [RadialMetricAction X] [MetricSpace Y] [RadialMetricAction Y]
    (G : X → Y) (iso : ∀ x y, conePairing x y ≤ conePairing (G x) (G y) ∧ radius (G x) = radius x) (x y : X) :
    dist (G x) (G y) ≤ dist x y := by
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq16_of, dist_sq16_of, (iso x y).2, (iso y x).2]
  linarith [(iso x y).1]

/-- **Ours** (the push-forward's first moment): `m(F y) = m(y)` [`L2Filtration.measurableSndEq`], from the one-step
integral at `⊤`. -/
theorem pushMom16_of (osL : OneStepInt L) (osL' : OneStepInt L') (tpL : TopPair L) (tpL' : TopPair L')
    {ι : Type*} (F : ι → L2Filtration L → L2Filtration L') (f : ι → L → L')
    (hs : ∀ i x a, (F i x).step a = f i (x.step a)) (hv : ∀ i S, val (f i S) = val S) (ht : ∀ i, f i ⊤ = ⊤)
    (i : ι) (y : L2Filtration L) : (F i y).firstMoment = y.firstMoment := by
  have vt : val (⊤ : L') = val (⊤ : L) := by rw [← ht i, hv]
  rw [← tpL' (F i y), ← tpL y, (osL' ⊤ (F i y)).2, (osL ⊤ y).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [hs, top_inf_eq, hv, vt]

/-- **Ours** [`InfEqLeftStepTheory.matrixIdentity_18`, the one-step case]: for a monotone rank-preserving `f`,
`⟨1_S, y⟩ ≤ ⟨1_{f S}, F y⟩`, because `f(S ⊓ T) ≤ f S ⊓ f T` and `f` preserves rank. -/
theorem pushOneStep16_of (osL : OneStepInt L) (osL' : OneStepInt L') {ι : Type*}
    (F : ι → L2Filtration L → L2Filtration L') (f : ι → L → L') (hs : ∀ i x a, (F i x).step a = f i (x.step a))
    (hv : ∀ i S, val (f i S) = val S) (hm : ∀ i, Monotone (f i)) (i : ι) (S : L) (y : L2Filtration L) :
    conePairing (L2Filtration.ofLatticeElement S) y ≤ conePairing (L2Filtration.ofLatticeElement (f i S)) (F i y) := by
  rw [(osL' _ _).2, (osL _ _).2]
  refine integral_mono (osL _ _).1 (osL' _ _).1 fun a => ?_
  have h : val (S ⊓ y.step a) ≤ val (f i S ⊓ f i (y.step a)) := by
    rw [← hv i (S ⊓ y.step a)]
    exact RealValuedLattice.strict.monotone (le_inf ((hm i) inf_le_left) ((hm i) inf_le_right))
  simp only [hs, hv]
  split_ifs <;> linarith

/-- **Ours**: on the steps of the filtration itself the one-step pairing is preserved (steps are comparable, and a
monotone map preserves meets of comparable elements). -/
theorem pushOneStepEq16_of (osL : OneStepInt L) (osL' : OneStepInt L') {ι : Type*}
    (F : ι → L2Filtration L → L2Filtration L') (f : ι → L → L') (hs : ∀ i x a, (F i x).step a = f i (x.step a))
    (hv : ∀ i S, val (f i S) = val S) (hm : ∀ i, Monotone (f i)) (i : ι) (x : L2Filtration L) (a : ℝ) :
    conePairing (L2Filtration.ofLatticeElement (f i (x.step a))) (F i x) =
      conePairing (L2Filtration.ofLatticeElement (x.step a)) x := by
  rw [(osL' _ _).2, (osL _ _).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  have h : val (f i (x.step a) ⊓ f i (x.step b)) = val (x.step a ⊓ x.step b) := by
    rcases le_total a b with hab | hab
    · have e := x.anti hab
      rw [inf_eq_right.2 e, inf_eq_right.2 ((hm i) e), hv]
    · have e := x.anti hab
      rw [inf_eq_left.2 e, inf_eq_left.2 ((hm i) e), hv]
  simp only [hs, hv, h]

/-- **Ours** [`L2Filtration.matrixIdentity_18` ← `InfEqLeftStepTheory.matrixIdentity_18`]: push-forward along a
monotone rank-preserving map with `f ⊤ = ⊤` does not decrease pairings and preserves radii. Layer cake in the first
variable on both sides, then the one-step comparison (equality on the diagonal). -/
theorem pushIso16_of (osL : OneStepInt L) (osL' : OneStepInt L') (lcL : LayerCake L) (lcL' : LayerCake L')
    (tpL : TopPair L) (tpL' : TopPair L') {ι : Type*} (F : ι → L2Filtration L → L2Filtration L') (f : ι → L → L')
    (hs : ∀ i x a, (F i x).step a = f i (x.step a)) (hv : ∀ i S, val (f i S) = val S) (ht : ∀ i, f i ⊤ = ⊤)
    (hm : ∀ i, Monotone (f i)) (i : ι) (x y : L2Filtration L) :
    conePairing x y ≤ conePairing (F i x) (F i y) ∧ radius (F i x) = radius x := by
  have mom := pushMom16_of osL osL' tpL tpL' F f hs hv ht i
  constructor
  · rw [(lcL' (F i x) (F i y)).2, (lcL x y).2]
    refine integral_mono (lcL _ _).1 (lcL' _ _).1 fun a => ?_
    have h := pushOneStep16_of osL osL' F f hs hv hm i (x.step a) y
    simp only [hs, mom]
    split_ifs <;> linarith
  · have e : conePairing (F i x) (F i x) = conePairing x x := by
      rw [(lcL' (F i x) (F i x)).2, (lcL x x).2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      simp only [hs, mom, pushOneStepEq16_of osL osL' F f hs hv hm i x a]
    have sq : ∀ z : L2Filtration L', conePairing z z = radius z ^ 2 := fun z => by
      unfold conePairing; rw [dist_self]; ring
    have sq' : ∀ z : L2Filtration L, conePairing z z = radius z ^ 2 := fun z => by
      unfold conePairing; rw [dist_self]; ring
    rw [sq, sq'] at e
    exact (sq_eq_sq₀ (radius_nonneg16_of _) (radius_nonneg16_of _)).1 e

/-- **Ours** [`L2Filtration.tendstoGtMatrix_8`]: the pairing of the push-forwards converges to the pairing, for any
family of rank-preserving maps whose meet ranks converge. Approximate both filtrations by finite-range ones and
control the four error terms by the cone Cauchy–Schwarz inequality (push-forwards are 1-Lipschitz and preserve radii). -/
theorem coneLim16_of (osL : OneStepInt L) (osL' : OneStepInt L') (ft : FinTail L) (fd : FinDense L)
    (lcL : LayerCake L) (lcL' : LayerCake L') (tpL : TopPair L) (tpL' : TopPair L') (bzL : BotZero L)
    (bzL' : BotZero L') (csL : ConeCS (L2Filtration L)) (csL' : ConeCS (L2Filtration L'))
    {ι : Type*} {l : Filter ι} (F : ι → L2Filtration L → L2Filtration L') (f : ι → L → L')
    (hs : ∀ i x a, (F i x).step a = f i (x.step a)) (hv : ∀ i S, val (f i S) = val S) (ht : ∀ i, f i ⊤ = ⊤)
    (iso : ∀ i x y, conePairing x y ≤ conePairing (F i x) (F i y) ∧ radius (F i x) = radius x)
    (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T)))) (x y : L2Filtration L) :
    Tendsto (fun i => conePairing (F i x) (F i y)) l (𝓝 (conePairing x y)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have ry := radius_nonneg16_of y
  obtain ⟨x', hx', dx⟩ := fd x (ε / 5 / (radius y + 1)) (by positivity)
  have rx' := radius_nonneg16_of x'
  obtain ⟨y', hy', dy⟩ := fd y (ε / 5 / (radius x' + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at dx dy
  filter_upwards [Metric.tendsto_nhds.1 (finPairLim16_of osL osL' ft lcL lcL' tpL tpL' bzL bzL' F f hs hv ht lim hx' hy')
    (ε / 5) (by positivity)] with i hi
  have a1 := (csAbs16_of csL' (F i y) (F i x) (F i x')).trans
    (mul_le_mul_of_nonneg_left (isoLip16_of (F i) (iso i) x x') (radius_nonneg16_of _))
  have a2 := (csAbs16_of csL' (F i x') (F i y) (F i y')).trans
    (mul_le_mul_of_nonneg_left (isoLip16_of (F i) (iso i) y y') (radius_nonneg16_of _))
  have a4 := csAbs16_of csL x' y' y
  have a5 := csAbs16_of csL y x' x
  rw [(iso i y y).2] at a1
  rw [(iso i x' x').2] at a2
  rw [pairing_comm16_of (F i y), pairing_comm16_of (F i y)] at a1
  rw [pairing_comm16_of y, pairing_comm16_of y] at a5
  rw [Real.dist_eq, sub_zero, abs_lt] at hi
  rw [Real.dist_eq, abs_lt]
  rw [abs_le] at a1 a2 a4 a5
  have e1 : radius y * dist x x' ≤ ε / 5 := by nlinarith [dist_nonneg (x := x) (y := x')]
  have e2 : radius x' * dist y y' ≤ ε / 5 := by nlinarith [dist_nonneg (x := y) (y := y')]
  rw [dist_comm x' x] at a5
  rw [dist_comm y' y] at a4
  constructor <;> linarith
end ConeLim16

/-! # Round 16, part (c): the cone Cauchy–Schwarz inequality from round 13's CN inequality -/
section CS16
variable {L : Type*} [CompleteRankLattice L]

/-- **Ours** [`RadialMetricAction.matrixLeDist` ← `matrixLeDist_3` at `x' = 0`]: the CAT(0) quadrilateral inequality
(round 9/13's `quadPair_of`, from the CN inequality) at the cone point is Cauchy–Schwarz. -/
theorem coneCS_of {X : Type*} [MetricSpace X] [RadialMetricAction X] (cn : CNt X) : ConeCS X := fun x y y' => by
  have h := quadPair_of cn x 0 y y'
  rw [pairZero16_of, pairZero16_of, sub_zero, add_zero] at h
  exact h

/-- **Ours** (round 13's chain, at one lattice): the CN inequality on `L2Filtration L` from the joint-measure leaves —
the same composition as inside `famLeaves13_of`, at an arbitrary complete rank lattice. -/
theorem cnGen_of (md : MomDist L) (mz : MomZero L) (mdil : MomDil L) (jfin : JointFinite L) (qu : QuadUnique L)
    (jq : JointQuad L) (rm : RankMono L) (isd : InfSupDir L) (ra : RankAnti L) (mf : MomFst L) (ms : MomSnd L)
    (jl : JointL2 L) (dj : DistJoint L) (jd : JointDiag L) (sm : SqIntL L) (ru : RankUniv L) (rf : RankFinite L) :
    CNt (L2Filtration L) :=
  have jc : JointComp L := jointComp_of jfin qu jq rm isd
  have dc : DistComp L := distComp_of dj jc jd
  have sf : StepForm L := stepForm_of jc jfin jl jq rm isd
  have : ConvWD L := convWD_of isd (supInfDir_of ra)
  have jcv := jointConv13_of jfin qu ra (quadDiag_of jfin jq rm isd)
  cn13_of md mz mdil (momConv13_of jcv mf ms jl) (momConvSq13_of jcv mf ms jl)
    convComm13_of (superFin13_of (degForm_of jc jfin jl) sf (degBound13_of (supInfDir_of ra)))
    (denseFin13_of (distMaxL13_of dc) sm (discDist13_of dc ru rf))
end CS16


section Chart16
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}
set_option maxHeartbeats 1600000 in
/-- **Ours** (round 13's chain, the jet-module part): jet rank, truncation, the shift identity, order-0 jets, and the
step-integral form of the jet pairing, from the same leaves as `famLeaves13_of`. -/
theorem chart16_of (jfl : JetFilt M) (cmc : ComapComp M) (sint : SymInter K)
    (rml : RankMapLe M) (strunc : StdTrunc M) (smono : StdMono M) (sup : SupVal M) (ks : KerSplit M) (sd : SatDiv M)
    (hs : HilbSlope M) (into : StdMulInto M) (mle : MapLeIff M) (eq : EqOfLeRank M) (nul : TruncNullity M)
    (proj : ProjFormula M) (cm : ComapMono M) (tpi : TruncPi M) (spi : ShiftPi M) (mr : MulRank M) (rz : RankZero M)
    (sm : ∀ (ι : Type) [Fintype ι], SqIntL (M.Sub ι))
    (md : ∀ q, MomDist (M.Sub (Fin q))) (mz : ∀ q, MomZero (M.Sub (Fin q))) (mdil : ∀ q, MomDil (M.Sub (Fin q)))
    (isd : ∀ (ι : Type) [Fintype ι], InfSupDir (M.Sub ι)) (rm : ∀ (ι : Type) [Fintype ι], RankMono (M.Sub ι))
    (ra : ∀ q, RankAnti (M.Sub (Fin q))) (jfin : ∀ (ι : Type) [Fintype ι], JointFinite (M.Sub ι))
    (jq : ∀ (ι : Type) [Fintype ι], JointQuad (M.Sub ι)) (qu : ∀ (ι : Type) [Fintype ι], QuadUnique (M.Sub ι))
    (mf : ∀ q, MomFst (M.Sub (Fin q))) (ms : ∀ q, MomSnd (M.Sub (Fin q)))
    (jl : ∀ (ι : Type) [Fintype ι], JointL2 (M.Sub ι)) (dj : ∀ (ι : Type) [Fintype ι], DistJoint (M.Sub ι))
    (jd : ∀ (ι : Type) [Fintype ι], JointDiag (M.Sub ι)) (ru : ∀ (ι : Type) [Fintype ι], RankUniv (M.Sub ι))
    (rf : ∀ (ι : Type) [Fintype ι], RankFinite (M.Sub ι)) (pr : PiRank M) (jmono : JetMono M) :
    JetRk M ∧ JetTrunc M ∧ TruncShift M ∧ TruncZero M ∧ JetIntForm M ∧ JetIntegrable M :=
  have jc : ∀ (ι : Type) [Fintype ι], JointComp (M.Sub ι) := fun ι _ =>
    jointComp_of (jfin ι) (qu ι) (jq ι) (rm ι) (isd ι)
  have sf : ∀ q, StepForm (M.Sub (Fin q)) := fun q => stepForm_of (jc _) (jfin _) (jl _) (jq _) (rm _) (isd _)
  have ps := pairStep_of md mz sf
  have si := jetStepInt_of sf jfl
  have ch := chartFam_of (chartSat_of cmc sint) (chartRkPieces_of symMul_of rml)
  have srk := stdRk_of smono sup ks sd hs
  have rk := jetRk_of ch srk
  have sh := jetShift_of ch (stdShift_of srk strunc into mle ks eq)
  have tr := jetTrunc_of ch strunc
  ⟨rk, tr, truncShift_of sh proj mr spi, truncZero_of rz, jetIntForm_of ps si, jetIntegrable_of si⟩

/-- Round 13's leaves plugged in (the same arguments as `famLeaves_r13`). -/
theorem chart_r16 : JetRk M ∧ JetTrunc M ∧ TruncShift M ∧ TruncZero M ∧ JetIntForm M ∧ JetIntegrable M :=
  chart16_of jetFilt_imported (fun _ _ _ s t C => comap_comap_of s t C)
    symInter_of rankMapLe_imported stdTrunc13_of (stdMono13_of polyMulComp_imported satMulLe_imported)
    supVal_imported (kerSplit13_of rankNull_imported projFormula_imported) satDiv_of hilbSlope_imported
    (stdMulInto13_of polyMulComp_imported satMulLe_imported) mapLeIff_imported eqOfLeRank_imported
    truncNullity_imported projFormula_imported comapMono_imported truncPi13_of shiftPi13_of
    (mulRank13_of rankNull_imported) rankZero_imported (fun _ _ => sqIntL_imported)
    (fun _ => momDist_imported) (fun _ => momZero_imported) (fun _ => momDil_imported)
    (fun _ _ => infSupDir_imported) (fun _ _ => rankMono_imported) (fun _ => rankAnti_imported)
    (fun _ _ => jointFinite_imported) (fun _ _ => jointQuad_imported) (fun _ _ => quadUnique_imported)
    (fun _ => momFst_imported) (fun _ => momSnd_imported) (fun _ _ => jointL2_imported)
    (fun _ _ => distJoint_imported) (fun _ _ => jointDiag_imported) (fun _ _ => rankUniv_imported)
    (fun _ _ => rankFinite_imported) piRank_imported jetMono13_of

end Chart16
/-! # Round 16: instantiation at the parabolic cone, `FibLim`, and the composites -/
section Inst16
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

variable (Λ M) in
/-- Evaluation at a point preserves rank and `⊤` [`submonoidEnd_2.aevalEqEval_2`, `submonoidEnd_2.submonoidEndEqTop`]. -/
def ConeEval : Prop := (∀ (s : OnePoint K) (S : submonoidEnd_2 Λ M), val (S.1 s) = val S) ∧
  ∀ s : OnePoint K, (⊤ : submonoidEnd_2 Λ M).1 s = ⊤

variable (Λ M) in
/-- Evaluation at a point does not decrease pairings and preserves radii [`submonoidEnd.matrixBound_5`,
`submonoidEnd.matrixIdentityMatrixEq` ← `L2Filtration.matrixIdentity_18`]. -/
def ConeIso : Prop := ∀ (s : OnePoint K) (ξ η : submonoidEnd Λ M),
  conePairing ξ η ≤ conePairing (ξ.ringHomBound s) (η.ringHomBound s) ∧ radius (ξ.ringHomBound s) = radius ξ

variable (Λ M) in
/-- **The arithmetic input.** Meet ranks of the evaluations converge cofinitely to the meet rank in the parabolic
lattice [`submonoidEnd_2.tendstoGt_2` ← `CofiniteLatticeTheory.tendstoGtCofinite_5`]. -/
def ConeMeetLim : Prop := ∀ x y : submonoidEnd_2 Λ M,
  Tendsto (fun s => val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y)))

/-- **Ours** [`submonoidEnd.tendstoGtMatrix` ← `L2Filtration.tendstoGtMatrix_8`]: `coneLim16_of` at
`L = submonoidEnd_2 Λ M`, `L' = M.Sub Unit`, `f_s = ev s`, `l = cofinite`. -/
theorem conePairCof_of (osL : OneStepInt (submonoidEnd_2 Λ M)) (osU : OneStepInt (M.Sub Unit))
    (ft : FinTail (submonoidEnd_2 Λ M)) (fd : FinDense (submonoidEnd_2 Λ M)) (lcL : LayerCake (submonoidEnd_2 Λ M))
    (lcU : LayerCake (M.Sub Unit)) (tpL : TopPair (submonoidEnd_2 Λ M)) (tpU : TopPair (M.Sub Unit))
    (bzL : BotZero (submonoidEnd_2 Λ M)) (bzU : BotZero (M.Sub Unit)) (csL : ConeCS (submonoidEnd Λ M))
    (csU : ConeCS M.F) (ce : ConeEval Λ M) (ml : ConeMeetLim Λ M) : ConePairCof Λ M :=
  fun ξ η => coneLim16_of osL osU ft fd lcL lcU tpL tpU bzL bzU csL csU (fun s (ξ : submonoidEnd Λ M) => ξ.ringHomBound s)
    (fun s S => S.1 s) (fun _ _ _ => rfl) ce.1 ce.2
    (pushIso16_of osL osU lcL lcU tpL tpU (fun s (ξ : submonoidEnd Λ M) => ξ.ringHomBound s) (fun s S => S.1 s)
      (fun _ _ _ => rfl) ce.1 ce.2 fun s _ _ h => h s) ml ξ η

/-- **Ours** [`submonoidEnd.matrixBound_5`, `submonoidEnd.matrixIdentityMatrixEq`]: `pushIso16_of` at `ev s`. -/
theorem coneIso_of (osL : OneStepInt (submonoidEnd_2 Λ M)) (osU : OneStepInt (M.Sub Unit))
    (lcL : LayerCake (submonoidEnd_2 Λ M)) (lcU : LayerCake (M.Sub Unit)) (tpL : TopPair (submonoidEnd_2 Λ M))
    (tpU : TopPair (M.Sub Unit)) (ce : ConeEval Λ M) : ConeIso Λ M :=
  pushIso16_of osL osU lcL lcU tpL tpU (fun s (ξ : submonoidEnd Λ M) => ξ.ringHomBound s) (fun s S => S.1 s)
    (fun _ _ _ => rfl) ce.1 ce.2 fun s _ _ h => h s

/-- **Ours** [`SaturatedFiltration.tendstoGtMatrix_7` = `matrixLimUnderEqEq ▸ tendstoGtMatrix_5`]: round 15's
`fibreLim_of` and `limEq_of`. -/
theorem fibLim_of (lc : LayerCake (M.Sub Unit)) (tp : TopPair (M.Sub Unit))
    (osp : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (fm : FibreMono M) (cf : ConstFibre M) (fr : FibreRank M)
    (mrl : MeetRankLim M) : FibLim M := fun c c' => by
  rw [limEq_of lc tp osp cb ml br fm cf fr mrl c c']
  exact fibreLim_of lc tp osp cb ml br fm cf fr mrl c c'

/-! ### Release leaves for the new hypotheses -/
theorem jetCoord_imported : JetCoord M := fun 𝔟 _ hg => 𝔟.coordIdentity hg
theorem coordNullity_imported : CoordNullity M := fun q A =>
  FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (coordImpl K (q + 1) 0) A
theorem mapLeIffU_imported : MapLeIffU M := fun _ _ _ _ => SubmoduleSystem.Sub.comapSubmoduleIff
theorem mapMulU_imported : MapMulU M := fun _ _ s t A => SubmoduleSystem.Sub.hIdentity s t A
theorem comapSym_imported : ComapSym M := fun hg _ A => ComapEqTruncTheory.comapSubmoduleEqMatrix hg A
theorem piMapLe_imported : PiMapLe M := fun _ _ t S => ComapEqTruncTheory.truncLe t S
theorem oneStepInt_imported (L : Type*) [CompleteRankLattice L] : OneStepInt L := fun S x =>
  ⟨L2Filtration.integrableGtStep S x, L2Filtration.stepIdentity_3 S x⟩
theorem finTail_imported (L : Type*) [CompleteRankLattice L] : FinTail L := fun _ hx =>
  (L2Filtration.existsHxStep hx).elim fun R h => ⟨R, h⟩
theorem finDense_imported (L : Type*) [CompleteRankLattice L] : FinDense L := fun x _ hε =>
  (L2Filtration.rangeStrictBound x hε).elim fun y h => h.elim fun _ h => ⟨y, h.1, h.2.2⟩
theorem botZero_imported (L : Type*) [CompleteRankLattice L] : BotZero L := L2Filtration.botEqZero
theorem coneCSU_imported : ConeCS M.F := fun x y y' => RadialMetricAction.matrixLeDist x y y'
theorem coneCSL_imported : ConeCS (submonoidEnd Λ M) := fun x y y' => RadialMetricAction.matrixLeDist x y y'
theorem coneEval_imported : ConeEval Λ M :=
  ⟨fun s S => submonoidEnd_2.aevalEqEval_2 s S, fun s => submonoidEnd_2.submonoidEndEqTop s⟩
theorem coneIso_imported : ConeIso Λ M := fun s ξ η =>
  ⟨submonoidEnd.matrixBound_5 ξ η s, submonoidEnd.matrixIdentityMatrixEq ξ s⟩
theorem coneMeetLim_imported : ConeMeetLim Λ M := fun x y => submonoidEnd_2.tendstoGt_2 x y

/-! ### Part (c): the cone Cauchy–Schwarz inequality, round 13's leaves plugged in -/
theorem cnGen_r16 {L : Type*} [CompleteRankLattice L] : CNt (L2Filtration L) :=
  cnGen_of momDist_imported momZero_imported momDil_imported jointFinite_imported quadUnique_imported
    jointQuad_imported rankMono_imported infSupDir_imported rankAnti_imported momFst_imported momSnd_imported
    jointL2_imported distJoint_imported jointDiag_imported sqIntL_imported rankUniv_imported rankFinite_imported
theorem coneCS_r16 {L : Type*} [CompleteRankLattice L] : ConeCS (L2Filtration L) := coneCS_of cnGen_r16
/-- Round 13's finite-range density, at any lattice (the composition of `denseFin_r13`). -/
theorem finDense_r16 {L : Type*} [CompleteRankLattice L] : FinDense L :=
  have jc := jointComp_of (jointFinite_imported (L := L)) quadUnique_imported jointQuad_imported
    rankMono_imported infSupDir_imported
  have dc := distComp_of distJoint_imported jc jointDiag_imported
  finDense_of (denseFin13_of (distMaxL13_of dc) sqIntL_imported (discDist13_of dc rankUniv_imported rankFinite_imported))

/-! ### Part (a) with release leaves (one layer) and with round 13's chart chain -/
theorem jetConstPi_r16i : JetConstPi M :=
  jetConstPi_of jetRk_imported piRank_imported comapSym_imported piMapLe_imported mapLeIff_imported eqOfLeRank_imported
theorem jetUpper_r16i : JetUpper M :=
  jetUpper_of jetIntForm_imported jetIntegrable_imported jetConstPi_imported piOfLat_imported piPair_imported
    shiftPair_imported piRank_imported piTopBot_imported jetRk_imported jetTrunc_imported jetCoord_imported
    mapMulU_imported coordNullity_imported mapLeIffU_imported truncShift_imported truncZero_imported
theorem jetConstPi_r16 : JetConstPi M :=
  jetConstPi_of chart_r16.1 piRank_imported comapSym_imported piMapLe_imported mapLeIff_imported eqOfLeRank_imported
theorem jetUpper_r16 : JetUpper M :=
  jetUpper_of chart_r16.2.2.2.2.1 chart_r16.2.2.2.2.2 jetConstPi_r16 piOfLat_imported piPair_imported
    shiftPair_imported piRank_imported piTopBot_imported chart_r16.1 chart_r16.2.1 jetCoord_imported
    mapMulU_imported coordNullity_imported mapLeIffU_imported chart_r16.2.2.1 chart_r16.2.2.2.1

/-! ### Part (b) -/
theorem conePairCof_r16 : ConePairCof Λ M :=
  conePairCof_of (oneStepInt_imported _) (oneStepInt_imported _) (finTail_imported _) finDense_r16
    (layerCake_imported _) (layerCake_imported _) (topPair_imported _) (topPair_imported _) (botZero_imported _)
    (botZero_imported _) coneCS_r16 coneCS_r16 coneEval_imported coneMeetLim_imported
theorem conePairCof_r16i : ConePairCof Λ M :=
  conePairCof_of (oneStepInt_imported _) (oneStepInt_imported _) (finTail_imported _) (finDense_imported _)
    (layerCake_imported _) (layerCake_imported _) (topPair_imported _) (topPair_imported _) (botZero_imported _)
    (botZero_imported _) coneCSL_imported coneCSU_imported coneEval_imported coneMeetLim_imported
theorem coneIso_r16 : ConeIso Λ M :=
  coneIso_of (oneStepInt_imported _) (oneStepInt_imported _) (layerCake_imported _) (layerCake_imported _)
    (topPair_imported _) (topPair_imported _) coneEval_imported
theorem fibLim_r16 : FibLim M :=
  fibLim_of (layerCake_imported _) (topPair_imported _) ospU_imported constBounds_imported meetLat_imported
    botRank_imported fibreMono_imported constFibre_imported fibreRank_imported meetRankLim_imported

/-! ### The consumers, as functions of the four leaves of this round (everything else fixed at the best available:
round 13's family chain, round 15's Gram layer and lattice properties, round 14's density) -/

theorem upperLeaves16_of (jcp : JetConstPi M) (cs : ConeCS M.F) :
    ConstW M ∧ QLim M ∧ JetNorm M ∧ JetGram M ∧ JetGeneric M := by
  have jt : JetTop M := fun hg q => jetTop_of jcp piTopBot_imported hg q
  have ctb : ConstJetTB M := fun hg z q =>
    constJetTB_of jcp piOfLat_imported piPair_imported shiftPair_imported (topPair_imported _) piTopBot_imported hg z q
  have fl : FiltLim M := filtLim_of (filtLayer_of (fun _ => layerCake_imported _) ctb jt (fun _ => topPair_imported _))
    famQLim_r13 quad_r13 scale_r13 oneStepPair_r13 jetRank_r13 rankLeMass_imported ctb constBounds_imported
  have jg : JetGram M := jetGram_of (fun _ => layerCake_imported _) (layerCake_imported _) (fun _ => topPair_imported _)
    (topPair_imported _) oneStepPair_imported ospU_imported constBounds_imported meetLat_imported
    botRank_imported fibreMono_imported constFibre_imported fibreRank_imported meetRankLim_imported
    jetRank_r13 jt
  have cg : ConstGram M := constGram_of (fun _ => layerCake_imported _) (layerCake_imported _)
    (fun _ => topPair_imported _) (topPair_imported _) oneStepPair_imported ospU_imported constBounds_imported
    meetLat_imported botRank_imported jetRank_r13 jt constFilt_imported
  have fc : FibreCS M := fibreCS_of (layerCake_imported _) (topPair_imported _) ospU_imported meetLat_imported
    fibreMono_imported constFibre_imported fibreRank_imported cs
  exact ⟨constW_of famQLim_r13 ctb, qLim_of fl,
    jetNorm_of (fun _ => layerCake_imported _) (layerCake_imported _) (fun _ => topPair_imported _)
      (topPair_imported _) oneStepPair_imported ospU_imported constBounds_imported meetLat_imported
      botRank_imported fibreMono_imported constFibre_imported fibreRank_imported meetRankLim_imported
      jetRank_r13 jt, jg,
    jetGeneric_of denseFin_r13 constLim_r15 cg fc constJetDist_imported quad_r13⟩

/-- [`SaturatedFiltration.matrixBound_3`] as a function of `JetUpper`, `JetConstPi`. -/
theorem matrixBound_3_16of (ju : JetUpper M) (jcp : JetConstPi M) (c : SaturatedFiltration M)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) :=
  satUpperG_of (famUpper_of famQLim_r13 ju) (layerCake_imported _)
    (constW_of famQLim_r13 fun hg z q => constJetTB_of jcp piOfLat_imported piPair_imported shiftPair_imported
      (topPair_imported _) piTopBot_imported hg z q) constBounds_imported c hg z

/-- The round-7 consumer `subLeDist_5/7` for Φ' as a function of the round-16 leaves. -/
theorem phi_57_16of (ju : JetUpper M) (jcp : JetConstPi M) (cpc : ConePairCof Λ M) (fl : FibLim M)
    (cs : ConeCS M.F) : RightLip Λ M ∧ ∀ (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F),
      (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η := by
  obtain ⟨cw, ql, jn, jg, jgen⟩ := upperLeaves16_of jcp cs
  have pe : PairEq Λ M := pairEq_of cpc fl
  have cl : CofLim Λ M := cofLim_of cpc
  have resc : Rescale Λ M := rescale_of compat_r13 genTop_imported cw constBounds_imported toZeroDet_of
  have smx : SatMixed M := fun t c c' z z' => satMixed_of ql quad_r13 scale_r13 jg (toZeroDet_of t) c c' z z'
  have slf : SatLeft M := satLeft_of ql quad_r13 scale_r13 jn toZeroDet_of
  have sup : SatUpper M := satUpper_of (famUpper_of famQLim_r13 ju) (layerCake_imported _) cw constBounds_imported
    toZeroDet_of
  have ssp : SatSuper M := satSuper_of ql jetSuper_imported jetBox_imported jgen toZeroDet_of
  have fu : FinUpper Λ M := finUpper_of resc sup
    (fun c f s => (LeOfTendstoOfTendstoSqueezeZeroTheory.negOneSmulNegNeZeroEq c _).trans
      (SaturatedFiltration.matrixTendstoNhdsUniqueEq c f s).symm)
    fun a x y => RadialMetricAction.matrixIdentity_4 a x y
  have fs : FinSuper Λ M := finSuper_of resc ssp cl (fun a z z' => RadialMetricAction.boxIdentity a z z')
    (fun a z => submonoidEnd.matrixLintegralCongrEq z a) fun a x y => RadialMetricAction.matrixIdentity_4 a x y
  have tp : ∀ (s : OnePoint K) (z : M.F), phiLat s z (⊤ : submonoidEnd_2 Λ M) = z.firstMoment := fun s z =>
    top_of compat_r13 cw toZeroDet_of constFin_imported constFib_imported topBotFib_imported s z
  have bt : ∀ (s : OnePoint K) (z : M.F), phiLat s z (⊥ : submonoidEnd_2 Λ M) = 0 := fun s z =>
    bot_of compat_r13 cw toZeroDet_of constFin_imported constFib_imported topBotFib_imported s z
  have le : LatEval Λ M := latEval_of bt
  have integ : ∀ (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F),
      Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ) := fun ξ s z =>
    integrable_of monoZ_r15 latZero_r15 (fun z => ⟨z ⊔ 0, fun a => (le_sup_left : z ≤ z ⊔ 0) a,
        fun a => (le_sup_right : 0 ≤ z ⊔ 0) a⟩)
      (lowerSandwich_of latDense_r14 stepConst_imported ofLatDist_imported le fs
        latZero_r15 RadialMetricAction.xIdentity)
      (upperSandwich_of latDense_r14 stepConst_imported ofLatDist_imported le fu
        fibreOfLat_imported evLip_imported)
      intPair_imported (fun z => L2Filtration.measurableSndEq ..) tp (fun _ _ _ => rfl) ξ s z
  have fm : FiniteMixedLip Λ M := finiteMixedLip_of resc pe smx
  have tl : TruncLim Λ M :=
    truncLim_of intForm_imported monoZ_r15 bt (fun s z ξ => integ ξ s z)
      (latContZ_of latDense_r14 stepConst_imported ofLatDist_imported le (finLeftLip_of resc pe slf))
      truncTo_imported (fun z => z ⊓ 0) (fun z => z ⊔ 0)
      fun A z a => ⟨(L2Filtration.iccMembership_6 A z).1 a, (L2Filtration.iccMembership_6 A z).2 a⟩
  have tc : TruncCont Λ M :=
    truncCont_of intLip_imported monoZ_r15 latConst_r15 (fun c a => const_step_of c a)
      (fun A z => by rw [← trunc13_eq]; exact truncLow13_of z A) fun s z ξ => integ ξ s z
  have rl : RightLip Λ M := fun s z ξ η =>
    subLeDist_5_of tc tl truncTo_imported zeroData_r15 densePairs_r14 fm ξ η s z
  exact ⟨rl, fun ξ η s z z' => subLeDist_7_of rl densePairs_r14 fm ξ η s z z'⟩

/-- The round-7 consumer `subLeDist_14` for Φ' as a function of the round-16 leaves. -/
theorem phi_14_16of (jcp : JetConstPi M) (cpc : ConePairCof Λ M) (fl : FibLim M) (cs : ConeCS M.F)
    (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) := by
  obtain ⟨cw, ql, -, jg, -⟩ := upperLeaves16_of jcp cs
  exact subLeDist_14_of (rescale_of compat_r13 genTop_imported cw constBounds_imported toZeroDet_of)
    (pairEq_of cpc fl) (fun t c c' z z' => satMixed_of ql quad_r13 scale_r13 jg (toZeroDet_of t) c c' z z') c c' f s z z'

/-! Instances: release leaves of this round (the combined round-15 baseline) and ours. -/
theorem matrixBound_3_r15c (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) :=
  matrixBound_3_16of jetUpper_imported jetConstPi_imported c hg z
theorem matrixBound_3_r16 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) :=
  matrixBound_3_16of jetUpper_r16 jetConstPi_r16 c hg z
theorem phi_subLeDist_5_r15c (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  (phi_57_16of jetUpper_imported jetConstPi_imported conePairCof_imported fibLim_imported coneCSU_imported).1 s z ξ η
theorem phi_subLeDist_7_r15c (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  (phi_57_16of jetUpper_imported jetConstPi_imported conePairCof_imported fibLim_imported coneCSU_imported).2 ξ η s z z'
theorem phi_subLeDist_14_r15c (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) :=
  phi_14_16of jetConstPi_imported conePairCof_imported fibLim_imported coneCSU_imported c c' f s z z'
theorem phi_subLeDist_5_r16 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  (phi_57_16of jetUpper_r16 jetConstPi_r16 conePairCof_r16 fibLim_r16 coneCS_r16).1 s z ξ η
theorem phi_subLeDist_7_r16 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  (phi_57_16of jetUpper_r16 jetConstPi_r16 conePairCof_r16 fibLim_r16 coneCS_r16).2 ξ η s z z'
theorem phi_subLeDist_14_r16 (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) :=
  phi_14_16of jetConstPi_r16 conePairCof_r16 fibLim_r16 coneCS_r16 c c' f s z z'

end Inst16
end OwnAbc.S07R16Upper


/-! # Round 17 (a): the two round-16 halves merged; the consumers with both halves' leaves at once -/
namespace OwnAbc.S07R17Cone
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms
  RealValuedLattice
open OwnAbc.S07R16Meet OwnAbc.S07R16Gram

section Merge17
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- The Gram-half leaves that read the fibre Cauchy–Schwarz inequality, as functions of it. -/
theorem fibreCS17_of (cs : OwnAbc.S07R16Upper.ConeCS M.F) : FibreCS M :=
  fibreCS_of (layerCake_imported _) (topPair_imported _) ospU_imported meetLat_imported fibreMono_imported
    constFibre_imported fibreRank_r16 cs
theorem jetGeneric17_of (cs : OwnAbc.S07R16Upper.ConeCS M.F) : JetGeneric M :=
  jetGeneric_of denseFin_r13 constLim_r16 constGram_r16 (fibreCS17_of cs) constJetDist_imported quad_r13

/-- `FibLim` on the Gram half's meet-rank limit, fibre rank and `⊥` rank (Upper's `fibLim_of`). -/
theorem fibLim_r17 : FibLim M :=
  OwnAbc.S07R16Upper.fibLim_of (layerCake_imported _) (topPair_imported _) ospU_imported constBounds_imported
    meetLat_imported botRank_r16 fibreMono_imported constFibre_imported fibreRank_r16 meetRankLim_r16

/-- **The merged consumers**, as functions of the leaves still open after round 16 (all other leaves at the best
available: Gram half for `MeetRankLim`, `JetShiftW`, `JetInc`, `ConstW`; Upper half for `JetUpper`, `ConePairCof`,
`FibLim`, the cone CS). -/
theorem satMixed_r17 : SatMixed M := fun t c c' z z' =>
  satMixed_of qLim_r16 quad_r13 scale_r13 jetGram_r16 (toZeroDet_of t) c c' z z'
theorem satLeft_r17 : SatLeft M := satLeft_of qLim_r16 quad_r13 scale_r13 jetNorm_r16 toZeroDet_of
theorem satUpper17_of (ju : JetUpper M) : SatUpper M :=
  satUpper_of (famUpper_of famQLim_r13 ju) (layerCake_imported _) constW_r16 constBounds_imported toZeroDet_of
theorem satSuper17_of (cs : OwnAbc.S07R16Upper.ConeCS M.F) (jsup : JetSuper M) (jbox : JetBox M) : SatSuper M :=
  satSuper_of qLim_r16 jsup jbox (jetGeneric17_of cs) toZeroDet_of
theorem finUpper17_of (ju : JetUpper M) : FinUpper Λ M :=
  finUpper_of rescale_r16 (satUpper17_of ju)
    (fun c f s => (LeOfTendstoOfTendstoSqueezeZeroTheory.negOneSmulNegNeZeroEq c _).trans
      (SaturatedFiltration.matrixTendstoNhdsUniqueEq c f s).symm)
    fun a x y => RadialMetricAction.matrixIdentity_4 a x y

theorem phi17_of (ju : JetUpper M) (cs : OwnAbc.S07R16Upper.ConeCS M.F) (jsup : JetSuper M) (jbox : JetBox M)
    (cpc : ConePairCof Λ M) (fl : FibLim M) (dp : DensePairs Λ M) :
    RightLip Λ M ∧ FiniteMixedLip Λ M := by
  have smx := satMixed_r17 (M := M)
  have slf := satLeft_r17 (M := M)
  have ssp := satSuper17_of cs jsup jbox
  have pe : PairEq Λ M := pairEq_of cpc fl
  have cl : CofLim Λ M := cofLim_of cpc
  have fu : FinUpper Λ M := finUpper17_of ju
  have fs : FinSuper Λ M := finSuper_of rescale_r16 ssp cl (fun a z z' => RadialMetricAction.boxIdentity a z z')
    (fun a z => submonoidEnd.matrixLintegralCongrEq z a) fun a x y => RadialMetricAction.matrixIdentity_4 a x y
  have integ : ∀ (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F),
      Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ) := fun ξ s z =>
    integrable_of monoZ_r16 latZero_of (fun z => ⟨z ⊔ 0, fun a => (le_sup_left : z ≤ z ⊔ 0) a,
        fun a => (le_sup_right : 0 ≤ z ⊔ 0) a⟩)
      (lowerSandwich_of latDense_r14 stepConst_imported ofLatDist_imported latEval_r16 fs
        latZero_of RadialMetricAction.xIdentity)
      (upperSandwich_of latDense_r14 stepConst_imported ofLatDist_imported latEval_r16 fu
        fibreOfLat_imported evLip_imported)
      intPair_imported (fun z => L2Filtration.measurableSndEq ..) top_r16 (fun _ _ _ => rfl) ξ s z
  have fm : FiniteMixedLip Λ M := finiteMixedLip_of rescale_r16 pe smx
  have tl : TruncLim Λ M :=
    truncLim_of intForm_imported monoZ_r16 bot_r16 (fun s z ξ => integ ξ s z)
      (latContZ_of latDense_r14 stepConst_imported ofLatDist_imported latEval_r16 (finLeftLip_of rescale_r16 pe slf))
      truncTo_imported (fun z => z ⊓ 0) (fun z => z ⊔ 0)
      fun A z a => ⟨(L2Filtration.iccMembership_6 A z).1 a, (L2Filtration.iccMembership_6 A z).2 a⟩
  have tc : TruncCont Λ M :=
    truncCont_of intLip_imported monoZ_r16 latConst_r16 (fun c a => const_step_of c a)
      (fun A z => by rw [← trunc13_eq]; exact truncLow13_of z A) fun s z ξ => integ ξ s z
  exact ⟨fun s z ξ η => subLeDist_5_of tc tl truncTo_imported zeroData_of dp fm ξ η s z, fm⟩

/-! ### Release leaves for the round-17 targets -/
omit [Infinite K] in
theorem csL_rel : OwnAbc.S07R16Upper.ConeCS M.F := fun x y y' => RadialMetricAction.matrixLeDist x y y'

/-! ### The consumers, merged (`_r17m`: both round-16 halves, the round-17 targets at their release leaves) -/
theorem addBound_8_r17m (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') :=
  satSuperG_of qLim_r16 jetSuper_imported jetBox_imported (jetGeneric17_of (OwnAbc.S07R16Upper.coneCS_r16 (L := M.Sub Unit))) c hg z z' hr
theorem matrixBound_3_r17m (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) :=
  satUpperG_of (famUpper_of famQLim_r13 OwnAbc.S07R16Upper.jetUpper_r16) (layerCake_imported _) constW_r16
    constBounds_imported c hg z
theorem subLeDist_r17m (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    c.isIntegralToSubring g z - c.isIntegralToSubring g z' ≤ dist z z' * √(c.limUnderCofinite c) :=
  satLeftG_of qLim_r16 quad_r13 scale_r13 jetNorm_r16 c hg z z'
theorem satSuper_r17m : SatSuper M :=
  satSuper17_of (OwnAbc.S07R16Upper.coneCS_r16 (L := M.Sub Unit)) jetSuper_imported jetBox_imported
theorem finUpper_r17m : FinUpper Λ M := finUpper17_of OwnAbc.S07R16Upper.jetUpper_r16
theorem phi_subLeDist_5_r17m (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  (phi17_of OwnAbc.S07R16Upper.jetUpper_r16 (OwnAbc.S07R16Upper.coneCS_r16 (L := M.Sub Unit)) jetSuper_imported jetBox_imported
    OwnAbc.S07R16Upper.conePairCof_r16 fibLim_r17 densePairs_r14).1 s z ξ η
theorem phi_subLeDist_7_r17m (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  have h := phi17_of OwnAbc.S07R16Upper.jetUpper_r16 (OwnAbc.S07R16Upper.coneCS_r16 (L := M.Sub Unit)) jetSuper_imported jetBox_imported
    (Λ := Λ) OwnAbc.S07R16Upper.conePairCof_r16 fibLim_r17 densePairs_r14
  subLeDist_7_of h.1 densePairs_r14 h.2 ξ η s z z'
theorem phi_subLeDist_14_r17m (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) :=
  subLeDist_14_of rescale_r16 (pairEq_of OwnAbc.S07R16Upper.conePairCof_r16 fibLim_r17) satMixed_r17 c c' f s z z'
end Merge17
end OwnAbc.S07R17Cone



/-! # Round 17 (b): the CAT(0) cone leaves from the defining property of the chosen geodesic points

Everything in this section is generic over a metric space with a radial action and the CAT(0) class
(`RadialMetricAction X`, `IsCompleteCAT0 X`), and uses only the class fields, Mathlib, and one hypothesis `GeoSpec X`:
the CN inequality for the *chosen* geodesic points `geodesicPoint x y t` (the `choose_spec` of their definition). -/
namespace OwnAbc.S07R17Cone
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

section Geo17
variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

variable (X) in
/-- The chosen geodesic points satisfy the CN inequality [`IsCompleteCAT0.dist_sq_geodesicPoint_le`; definitionally
the `choose_spec` of `IsCompleteCAT0.distBound_37`, which is in the vocabulary of every statement about `⊞₂`]. -/
def GeoSpec [IsCompleteCAT0 X] : Prop := ∀ (x y : X) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ z : X,
  dist z (geodesicPoint x y t) ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

/-- **Ours** (class fields): `a • 0 = 0`. -/
theorem smulZero17 (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← RadialMetricAction.zero_smul' (0 : X), ← mul_smul, mul_zero]

/-- **Ours** (class fields): `|a • x| = a |x|`. -/
theorem radiusSmul17 (a : ℝ≥0) (x : X) : radius (a • x) = a * radius x := by
  unfold radius
  rw [← RadialMetricAction.dist_smul_eq_mul, smulZero17]

/-- **Ours** (definition): `d(x,y)² = |x|² + |y|² − 2⟨x,y⟩`. -/
theorem distSq17 (x y : X) : dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * conePairing x y := by
  unfold conePairing; ring

theorem pairComm17 (x y : X) : conePairing x y = conePairing y x := by
  unfold conePairing; rw [dist_comm, add_comm]

theorem pairSelf17 (x : X) : conePairing x x = radius x ^ 2 := by unfold conePairing; simp

/-- **Ours** (class fields): `⟨a x, a y⟩ = a² ⟨x, y⟩`. -/
theorem pairSmulSmul17 (a : ℝ≥0) (x y : X) : conePairing (a • x) (a • y) = a ^ 2 * conePairing x y := by
  unfold conePairing
  rw [radiusSmul17, radiusSmul17, RadialMetricAction.dist_smul_eq_mul]; ring

/-- **Ours** (Mathlib only): a quantity bounded by a constant after multiplication by every `T ≥ 0` is `≤ 0`. -/
theorem nonpos17 {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h0 : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C := h ⟨(C + 1) / d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith

variable [IsCompleteCAT0 X]

/-- **Ours**: a point at the right distances from both ends is the chosen geodesic point. -/
theorem geoUnique17 (gs : GeoSpec X) {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : dist x p ≤ t * dist x y) (h₂ : dist p y ≤ (1 - t) * dist x y) : p = geodesicPoint x y t := by
  have h := gs x y ht p
  have a₁ : dist p x ^ 2 ≤ (t * dist x y) ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg h₁ 2
  have a₂ : dist p y ^ 2 ≤ ((1 - t) * dist x y) ^ 2 := pow_le_pow_left₀ dist_nonneg h₂ 2
  have t0 := ht.1
  have t1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have : dist p (geodesicPoint x y t) ^ 2 ≤ 0 := by
    have e1 := mul_le_mul_of_nonneg_left a₁ t1
    have e2 := mul_le_mul_of_nonneg_left a₂ t0
    nlinarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := p) (y := geodesicPoint x y t)])

/-- **Ours**: on the ray of `x`, the chosen geodesic point from `0` is the dilate. -/
theorem geoRay17 (gs : GeoSpec X) (x : X) {a : ℝ≥0} (ha : a ≤ 1) : geodesicPoint 0 x a = a • x := by
  refine (geoUnique17 gs ⟨a.2, ha⟩ ?_ ?_).symm
  · have e := RadialMetricAction.dist_smul_eq_mul a 0 x
    rw [smulZero17] at e
    rw [e]
    exact le_rfl
  · have e := RadialMetricAction.dist_smul_smul_eq_abs_sub a 1 x
    have ha' : (a : ℝ) - 1 ≤ 0 := by have := NNReal.coe_le_coe.2 ha; rw [NNReal.coe_one] at this; linarith
    rw [one_smul, NNReal.coe_one, abs_of_nonpos ha', dist_comm x 0] at e
    rw [e]
    rw [neg_sub]
    exact le_rfl

/-- **Ours**: `a ⟨x, y⟩ ≤ ⟨a x, y⟩` for `a ≤ 1` (CN at the ray point). -/
theorem pairSmulGe17 (gs : GeoSpec X) {a : ℝ≥0} (ha : a ≤ 1) (x y : X) :
    a * conePairing x y ≤ conePairing (a • x) y := by
  have h := gs 0 x (t := a) ⟨a.2, ha⟩ y
  rw [geoRay17 gs x ha] at h
  have r := radiusSmul17 a x
  have e1 : dist y (0 : X) = radius y := rfl
  have e2 : dist (0 : X) x = radius x := dist_comm _ _
  rw [e1, e2, dist_comm y x, dist_comm y (a • x)] at h
  have e3 := distSq17 x y
  have e4 := distSq17 (a • x) y
  rw [r] at e4
  nlinarith

/-- **Ours**: `⟨a x, y⟩ = a ⟨x, y⟩` for `a ≤ 1`. -/
theorem pairSmulLe17 (gs : GeoSpec X) {a : ℝ≥0} (ha : a ≤ 1) (x y : X) :
    conePairing (a • x) y = a * conePairing x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp only [RadialMetricAction.zero_smul', NNReal.coe_zero, zero_mul]
    unfold conePairing radius; simp [dist_comm]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (pairSmulGe17 gs ha x y)
  have h := pairSmulGe17 gs ha y (a • x)
  rw [pairSmulSmul17, pairComm17 y, pairComm17 y] at h
  nlinarith

/-- **Ours** [`RadialMetricAction.matrixIdentity_4`]: `⟨a x, y⟩ = a ⟨x, y⟩`. -/
theorem pairSmul17 (gs : GeoSpec X) (a : ℝ≥0) (x y : X) : conePairing (a • x) y = a * conePairing x y := by
  rcases le_total a 1 with ha | ha
  · exact pairSmulLe17 gs ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := pairSmulLe17 gs (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

/-- **Ours** [`RadialMetricAction.matrixIdentity_2`]. -/
theorem pairSmulR17 (gs : GeoSpec X) (a : ℝ≥0) (x y : X) : conePairing x (a • y) = a * conePairing x y := by
  rw [pairComm17, pairSmul17 gs, pairComm17]

/-- **Ours** [`RadialMetricAction.matrixInProof_147`]: `⟨w, ·⟩` is concave along the chosen geodesics (CN at `T • w`
for every `T`, then `T → ∞`). -/
theorem concave17 (gs : GeoSpec X) (w x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * conePairing w x + t * conePairing w y ≤ conePairing w (geodesicPoint x y t) := by
  refine sub_nonpos.1 (nonpos17 (C := ((1 - t) * radius x ^ 2 + t * radius y ^ 2 - t * (1 - t) * dist x y ^ 2
    - radius (geodesicPoint x y t) ^ 2) / 2) fun T => ?_)
  have h := gs x y ht (T • w)
  rw [distSq17 (T • w), distSq17 (T • w), distSq17 (T • w), pairSmul17 gs, pairSmul17 gs, pairSmul17 gs] at h
  linarith

/-- **Ours** [`IsCompleteCAT0.distIdentity_13`]: `d(x, γ_t) = t·d(x,y)`. -/
theorem geoDist17 (gs : GeoSpec X) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist x (geodesicPoint x y t) = t * dist x y := by
  have h₁ := gs x y ht x
  have h₂ := gs x y ht y
  rw [dist_self] at h₁
  rw [dist_self, dist_comm y x] at h₂
  have t0 := ht.1
  have t1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have d0 := dist_nonneg (x := x) (y := y)
  have g0 := dist_nonneg (x := x) (y := geodesicPoint x y t)
  have g1 := dist_nonneg (x := y) (y := geodesicPoint x y t)
  have u₁ : dist x (geodesicPoint x y t) ≤ t * dist x y := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_self_lt_mul_self (by positivity) hc]
  have u₂ : dist y (geodesicPoint x y t) ≤ (1 - t) * dist x y := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_self_lt_mul_self (by positivity) hc]
  have tri := dist_triangle x (geodesicPoint x y t) y
  rw [dist_comm (geodesicPoint x y t) y] at tri
  linarith

/-- **Ours** [`ZeroSmulMetricSpaceTheory.powEqMatrix_5`]: `|γ_t|² = (1−t)²|x|² + t²|y|² + 2t(1−t)⟨x,y⟩`. -/
theorem geoRad17 (gs : GeoSpec X) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    radius (geodesicPoint x y t) ^ 2 =
      (1 - t) ^ 2 * radius x ^ 2 + t ^ 2 * radius y ^ 2 + 2 * t * (1 - t) * conePairing x y := by
  have hxy := distSq17 x y
  apply le_antisymm
  · have h := gs x y ht 0
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    unfold radius at h ⊢
    linarith
  · have h₁ := concave17 gs x x y ht
    have h₂ := distSq17 x (geodesicPoint x y t)
    rw [geoDist17 gs x y ht, mul_pow, hxy] at h₂
    rw [pairSelf17] at h₁
    nlinarith

/-- `x ⊞₂ y` is twice the chosen midpoint (definitions). -/
theorem boxEq17 (x y : X) : x ⊞₂ y = (2 : ℝ≥0) • geodesicPoint x y (1 / 2) := rfl

theorem half17 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

/-- **Ours** [`RadialMetricAction.matrixBound`, the leaf `JetSuper`]: `⟨w,x⟩ + ⟨w,y⟩ ≤ ⟨w, x ⊞₂ y⟩`. -/
theorem boxSuper17 (gs : GeoSpec X) (w x y : X) : conePairing w x + conePairing w y ≤ conePairing w (x ⊞₂ y) := by
  have h := concave17 gs w x y half17
  have e : conePairing w (x ⊞₂ y) = ((2 : ℝ≥0) : ℝ) * conePairing w (geodesicPoint x y (1 / 2)) :=
    pairSmulR17 gs 2 w _
  have two : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have e' := e.trans (congrArg (fun r : ℝ => r * conePairing _ (geodesicPoint x y (1 / 2))) two)
  generalize geodesicPoint x y (1 / 2) = m at h e'
  linarith

/-- **Ours** [`ZeroSmulMetricSpaceTheory.powEqMatrix`]: `|x ⊞₂ y|² = |x|² + |y|² + 2⟨x,y⟩`. -/
theorem boxRad17 (gs : GeoSpec X) (x y : X) :
    radius (x ⊞₂ y) ^ 2 = radius x ^ 2 + radius y ^ 2 + 2 * conePairing x y := by
  have e : radius (x ⊞₂ y) = ((2 : ℝ≥0) : ℝ) * radius (geodesicPoint x y (1 / 2)) := radiusSmul17 2 _
  have two : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have g := geoRad17 gs x y half17
  rw [e, two, mul_pow, g]; ring

/-- **Ours** [`ZeroSmulMetricSpaceTheory.matrixIdentity_31`]: `⟨x, x ⊞₂ y⟩ = |x|² + ⟨x,y⟩`. -/
theorem boxPairL17 (gs : GeoSpec X) (x y : X) : conePairing x (x ⊞₂ y) = radius x ^ 2 + conePairing x y := by
  have h := distSq17 x (geodesicPoint x y (1 / 2))
  have g1 := geoDist17 gs x y half17
  have g2 := geoRad17 gs x y half17
  have g3 := distSq17 x y
  rw [g1, mul_pow, g3, g2] at h
  have e : conePairing x (x ⊞₂ y) = ((2 : ℝ≥0) : ℝ) * conePairing x (geodesicPoint x y (1 / 2)) :=
    pairSmulR17 gs 2 x _
  have two : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have e' := e.trans (congrArg (fun r : ℝ => r * conePairing _ (geodesicPoint x y (1 / 2))) two)
  generalize geodesicPoint x y (1 / 2) = m at h e'
  linarith

/-- **Ours** [`ZeroSmulMetricSpaceTheory.wIdentity`]: `x ⊞₂ y` is the only point `w` with `|w| ≤ |x ⊞₂ y|` and
`|x ⊞₂ y|² ≤ ⟨w,x⟩ + ⟨w,y⟩`. -/
theorem boxChar17 (gs : GeoSpec X) {w x y : X} (h : radius w ≤ radius (x ⊞₂ y))
    (h' : radius (x ⊞₂ y) ^ 2 ≤ conePairing w x + conePairing w y) : w = x ⊞₂ y := by
  have s := boxSuper17 gs w x y
  have d := distSq17 w (x ⊞₂ y)
  have r0 : 0 ≤ radius w := dist_nonneg
  have hw : radius w ^ 2 ≤ radius (x ⊞₂ y) ^ 2 := pow_le_pow_left₀ r0 h 2
  have : dist w (x ⊞₂ y) ^ 2 ≤ 0 := by linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w) (y := x ⊞₂ y)])

/-- **Ours** (definition): `⟨0, x⟩ = 0`. -/
theorem pairZeroL17 (x : X) : conePairing (0 : X) x = 0 := by
  unfold conePairing radius; rw [dist_self, dist_comm]; ring

/-- **Ours** (Mathlib only). -/
theorem sqHalf17 {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : a ^ 2 ≤ (1 - 1 / 2) * d ^ 2 + 1 / 2 * 0 ^ 2 - 1 / 2 * (1 - 1 / 2) * d ^ 2) : a ≤ 1 / 2 * d := by
  nlinarith

/-- **Ours**: the midpoint is symmetric (uniqueness). -/
theorem midComm17 (gs : GeoSpec X) (x y : X) : geodesicPoint x y (1 / 2) = geodesicPoint y x (1 / 2) := by
  have h := gs x y half17 y
  rw [dist_self] at h
  have hd : dist x y = dist y x := dist_comm _ _
  rw [hd] at h
  have u : dist y (geodesicPoint x y (1 / 2)) ≤ 1 / 2 * dist y x := sqHalf17 dist_nonneg dist_nonneg h
  have v := geoDist17 gs x y half17
  refine geoUnique17 gs half17 u ?_
  rw [dist_comm _ x, v, hd]; norm_num

/-- **Ours** [`RadialMetricAction.boxMidIdentityEq`]: `x ⊞₂ y = y ⊞₂ x`. -/
theorem boxComm17 (gs : GeoSpec X) (x y : X) : x ⊞₂ y = y ⊞₂ x := by
  rw [boxEq17, boxEq17, midComm17 gs x y]

/-- **Ours**: `⟨x ⊞₂ y, x⟩ + ⟨x ⊞₂ y, y⟩ = |x ⊞₂ y|²`. -/
theorem boxPairSum17 (gs : GeoSpec X) (x y : X) :
    conePairing (x ⊞₂ y) x + conePairing (x ⊞₂ y) y = radius (x ⊞₂ y) ^ 2 := by
  have h1 := boxPairL17 gs x y
  have h2 := boxPairL17 gs y x
  rw [← boxComm17 gs x y, pairComm17 y x] at h2
  rw [pairComm17 (x ⊞₂ y) x, pairComm17 (x ⊞₂ y) y, h1, h2, boxRad17 gs]; ring

/-- **Ours** (Mathlib only): equal squares of nonnegative reals give `≤`. -/
theorem leOfSq17 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a ≤ b := by
  nlinarith

end Geo17

/-! ### `JetBox`: the shift and the product commute with `⊞₂` (pairing identities + uniqueness of `⊞₂`) -/
section Box17
variable {L : Type*} [CompleteRankLattice L]
open OwnAbc.S07R16Gram

/-- **Ours**: the first moment is the pairing with `0.shift 1` (`ShiftPairL` at `x = 0`). -/
theorem mom17 (sp : ShiftPairL L) (x : L2Filtration L) :
    x.firstMoment = conePairing ((0 : L2Filtration L).shift 1) x := by
  rw [sp, pairZeroL17]; ring

/-- **Ours**: minus the first moment is the pairing with `0.shift (−1)`. -/
theorem momNeg17 (sp : ShiftPairL L) (x : L2Filtration L) :
    -x.firstMoment = conePairing ((0 : L2Filtration L).shift (-1)) x := by
  rw [sp, pairZeroL17]; ring

/-- **Ours** [`L2Filtration.addIdentity`]: the first moment is additive under `⊞₂` (superadditivity of the
pairings with `0.shift 1` and with `0.shift (−1)`). -/
theorem momAdd17 (gs : GeoSpec (L2Filtration L)) (sp : ShiftPairL L) (x y : L2Filtration L) :
    (x ⊞₂ y).firstMoment = x.firstMoment + y.firstMoment := by
  have h₁ := boxSuper17 gs ((0 : L2Filtration L).shift 1) x y
  have h₂ := boxSuper17 gs ((0 : L2Filtration L).shift (-1)) x y
  rw [← mom17 sp, ← mom17 sp, ← mom17 sp] at h₁
  rw [← momNeg17 sp, ← momNeg17 sp, ← momNeg17 sp] at h₂
  linarith

/-- **Ours**: `⟨y, x.shift c⟩ = ⟨y, x⟩ + c·m(y)`. -/
theorem shiftPairR17 (sp : ShiftPairL L) (x y : L2Filtration L) (c : ℝ) :
    conePairing y (x.shift c) = conePairing y x + c * y.firstMoment := by
  rw [pairComm17, sp, pairComm17]

/-- **Ours**: `m(x.shift c) = m(x) + c·m(0.shift 1)`. -/
theorem momShift17 (sp : ShiftPairL L) (x : L2Filtration L) (c : ℝ) :
    (x.shift c).firstMoment = x.firstMoment + c * ((0 : L2Filtration L).shift 1).firstMoment := by
  rw [mom17 sp (x.shift c), shiftPairR17 sp, ← mom17 sp]

/-- **Ours** [`L2Filtration.natAbsIdentity_2`]: `(x ⊞₂ y).shift c = x.shift c ⊞₂ y`. -/
theorem shiftBox17 (gs : GeoSpec (L2Filtration L)) (sp : ShiftPairL L) (x y : L2Filtration L) (c : ℝ) :
    (x ⊞₂ y).shift c = x.shift c ⊞₂ y := by
  set T := ((0 : L2Filtration L).shift 1).firstMoment
  have ma := momAdd17 gs sp x y
  -- |u.shift c|² = |u|² + 2c m(u) + c² T
  have rs : ∀ u : L2Filtration L, radius (u.shift c) ^ 2 = radius u ^ 2 + 2 * c * u.firstMoment + c ^ 2 * T :=
    fun u => by
      rw [← pairSelf17, sp, shiftPairR17 sp, momShift17 sp, pairSelf17]; ring
  have b1 := boxRad17 gs (x.shift c) y
  have b0 := boxRad17 gs x y
  have p1 := sp x y c
  have s0 := boxPairSum17 gs x y
  refine boxChar17 gs (leOfSq17 dist_nonneg dist_nonneg ?_) ?_
  · change radius _ ^ 2 = radius _ ^ 2
    rw [rs, b1, rs, b0, p1, ma]; ring
  · have q1 : conePairing ((x ⊞₂ y).shift c) (x.shift c) =
        conePairing (x ⊞₂ y) x + c * (x ⊞₂ y).firstMoment + c * (x.firstMoment + c * T) := by
      rw [sp, shiftPairR17 sp, momShift17 sp]
    have q2 : conePairing ((x ⊞₂ y).shift c) y = conePairing (x ⊞₂ y) y + c * y.firstMoment := sp _ _ _
    rw [b1, rs x, p1, q1, q2, ma]
    linarith

end Box17

section BoxM17
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open OwnAbc.S07R16Gram OwnAbc.S07R16Meet

/-- **Ours** [`stepIdentitySumIdentityGt`]: the product of boxes is the box of the products. -/
theorem piBox17 {J : Type} [Fintype J] (gsJ : GeoSpec (L2Filtration (M.Sub J))) (gs : GeoSpec M.F)
    (pp : ∀ x y : J → M.F, conePairing (subInProof_42 x) (subInProof_42 y) = ∑ j, conePairing (x j) (y j))
    (x y : J → M.F) : subInProof_42 x ⊞₂ subInProof_42 y = subInProof_42 fun j => x j ⊞₂ y j := by
  have rb := boxRad17 gsJ (subInProof_42 x) (subInProof_42 y)
  have e1 : radius (subInProof_42 x) ^ 2 = ∑ j, radius (x j) ^ 2 := by
    rw [← pairSelf17, pp]; exact Finset.sum_congr rfl fun j _ => pairSelf17 _
  have e2 : radius (subInProof_42 y) ^ 2 = ∑ j, radius (y j) ^ 2 := by
    rw [← pairSelf17, pp]; exact Finset.sum_congr rfl fun j _ => pairSelf17 _
  have e3 : radius (subInProof_42 fun j => x j ⊞₂ y j) ^ 2 =
      ∑ j, (radius (x j) ^ 2 + radius (y j) ^ 2 + 2 * conePairing (x j) (y j)) := by
    rw [← pairSelf17, pp]; exact Finset.sum_congr rfl fun j _ => by rw [pairSelf17, boxRad17 gs]
  have e4 : conePairing (subInProof_42 fun j => x j ⊞₂ y j) (subInProof_42 x) +
      conePairing (subInProof_42 fun j => x j ⊞₂ y j) (subInProof_42 y) =
      ∑ j, (radius (x j) ^ 2 + radius (y j) ^ 2 + 2 * conePairing (x j) (y j)) := by
    rw [pp, pp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [boxPairSum17 gs, boxRad17 gs]
  have e5 : ∑ j, (radius (x j) ^ 2 + radius (y j) ^ 2 + 2 * conePairing (x j) (y j)) =
      ∑ j, radius (x j) ^ 2 + ∑ j, radius (y j) ^ 2 + 2 * ∑ j, conePairing (x j) (y j) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  refine (boxChar17 gsJ (leOfSq17 dist_nonneg dist_nonneg ?_) ?_).symm
  · change radius _ ^ 2 = radius _ ^ 2
    rw [rb, e1, e2, e3, e5, pp]
  · rw [rb, e1, e2, e4, e5, pp]

/-- **Ours** [`distDistIdentityGt`, the leaf `JetBox`]: the jets of `z ⊞₂ z'` are the jets of `z` boxed with the
constant jet of `z'` — shift commutes with `⊞₂` coordinatewise, and products commute with `⊞₂`. -/
theorem jetBox_of (gsJ : ∀ q : ℕ, GeoSpec (L2Filtration (M.Sub (Fin q)))) (gs : GeoSpec M.F)
    (sp : ShiftPairL (M.Sub Unit)) (pp : PiPair M) : JetBox M := fun z z' q => by
  change (subInProof_42 fun i : Fin q => (z ⊞₂ z').shift (i : ℕ)) = _
  rw [show (fun i : Fin q => (z ⊞₂ z').shift (i : ℕ)) = fun i : Fin q => z.shift (i : ℕ) ⊞₂ z' from
    funext fun i => shiftBox17 gs sp z z' _]
  exact (piBox17 (gsJ q) gs (pp (Fin q)) _ _).symm

end BoxM17


/-! ### The leaves `JetSuper`, `ConeCS` from `GeoSpec`; `GeoSpec` itself is the definition of the chosen points -/
section Inst17
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}
open OwnAbc.S07R16Meet

/-- **Ours** [`RadialMetricAction.matrixBound` on the jet cones]. -/
theorem jetSuper_of (gs : ∀ q : ℕ, GeoSpec (L2Filtration (M.Sub (Fin q)))) : JetSuper M :=
  fun q w x y => boxSuper17 (gs q) w x y

/-- The chosen geodesic points satisfy CN: the `choose_spec` of their definition (cites only
`IsCompleteCAT0.distBound_37`, which every statement mentioning `⊞₂` reaches). -/
theorem geoSpec_r17 {X : Type*} [MetricSpace X] [IsCompleteCAT0 X] [RadialMetricAction X] : GeoSpec X :=
  fun x y _ ht z => (IsCompleteCAT0.distBound_37 x y _).choose_spec ht z

theorem jetSuper_r17 : JetSuper M := jetSuper_of fun _ => geoSpec_r17

theorem jetBox_r17 : JetBox M :=
  jetBox_of (fun _ => geoSpec_r17) geoSpec_r17 (OwnAbc.S07R16Gram.shiftPairL_imported _) OwnAbc.S07R16Gram.piPair_imported

end Inst17
end OwnAbc.S07R17Cone



/-! # Round 17 (d): small leaves — `BotZero`, `FinTail`, `OneStepInt`, `ComapSym` -/
namespace OwnAbc.S07R17Cone
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms RadialMetricAction RealValuedLattice
open OwnAbc.S07R16Meet OwnAbc.S07R16Gram OwnAbc.S07R16Upper

section Small17
variable {L : Type*} [CompleteRankLattice L]

/-- **Ours** [`L2Filtration.botEqZero`] (definitions only): `1_⊥ = 0` — both have step `⊤` on `(−∞, 0]`, `⊥` after. -/
theorem botZero_of : BotZero L :=
  lext16_of (funext fun a => by
    change (if a ≤ 0 then ⊤ else if a ≤ 1 then (⊥ : L) else ⊥) = (if a ≤ 0 then ⊤ else ⊥)
    rw [ite_self])

/-- **Ours** [`L2Filtration.existsHxStep`] (structure fields + Mathlib): a finite-range filtration attains `⊥` and
`⊤` (at the minimum and maximum of its finitely many values), hence is `⊤` far left and `⊥` far right. -/
theorem finTail_of : FinTail L := fun x hx => by
  have hx' : (x.step '' univ).Finite := by rwa [image_univ]
  obtain ⟨b, -, hmin⟩ := Set.Finite.exists_minimalFor' x.step univ hx' univ_nonempty
  obtain ⟨c, -, hmax⟩ := Set.Finite.exists_maximalFor' x.step univ hx' univ_nonempty
  have hb : x.step b = ⊥ := by
    refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
    rcases le_total b a with h | h
    exacts [hmin trivial (x.anti h), x.anti h]
  have hc : x.step c = ⊤ := by
    refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
    rcases le_total c a with h | h
    exacts [x.anti h, hmax trivial (x.anti h)]
  refine ⟨|b| + |c|, fun a ha => top_le_iff.1 (hc ▸ x.anti ?_), fun a ha => le_bot_iff.1 (hb ▸ x.anti ?_)⟩
  · linarith [neg_abs_le c, abs_nonneg b]
  · change |b| + |c| < a at ha
    linarith [le_abs_self b, abs_nonneg c]

/-- **Ours** [`L2Filtration.stepIdentity_3`, `L2Filtration.integrableGtStep`]: the one-step pairing as a step integral
is round 12's `StepForm` at `z = x` read through `conePairing = mixedMoment` and symmetry. -/
theorem oneStepInt_of (md : MomDist L) (mz : MomZero L) (sf : StepForm L) : OneStepInt L := fun S x => by
  have h := sf x S
  have e : ∀ a, val (x.step a ⊓ S) = val (S ⊓ x.step a) := fun a => by rw [inf_comm]
  simp only [e] at h
  refine ⟨h.1, ?_⟩
  rw [pairComm17, cone_eq_mom_of md mz, h.2]

end Small17

section Comap17
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** (definitions + Mathlib): `C.comap 1 = C`. -/
theorem comap_one17 {ι : Type} [Fintype ι] [DecidableEq ι] (C : M.Sub ι) : C.comap (1 : Matrix ι ι K) = C := by
  refine Subtype.ext ?_
  change C.1.comap (arithmeticAction M.W (1 : Matrix ι ι K)) = C.1
  have e : arithmeticAction M.W (1 : Matrix ι ι K) = LinearMap.id := LinearMap.ext fun x => act_one_of x
  rw [e, Submodule.comap_id]

/-- **Ours** [`ComapEqTruncTheory.comapSubmoduleEqMatrix`]: pulling back along `Sym^e g` is pushing forward along
`Sym^e g⁻¹` — the two are inverse (`symMul_of`, `symOne_of`), and image/preimage form a Galois connection. -/
theorem comapSym_of (mli : MapLeIff M) : ComapSym M := fun {g} hg e A => by
  have hu : IsUnit g.det := isUnit_iff_ne_zero.2 hg
  have pq : symPowMatrix g e * symPowMatrix g⁻¹ e = 1 := by
    rw [← symMul_of, Matrix.nonsing_inv_mul g hu, symOne_of]
  have qp : symPowMatrix g⁻¹ e * symPowMatrix g e = 1 := by
    rw [← symMul_of, Matrix.mul_nonsing_inv g hu, symOne_of]
  refine le_antisymm ?_ ((mli e e _ A _).2 ?_)
  · have h₁ : A ≤ (A.map (symPowMatrix g⁻¹ e)).comap (symPowMatrix g⁻¹ e) := (mli e e _ A _).1 le_rfl
    have mono : A.comap (symPowMatrix g e) ≤
        ((A.map (symPowMatrix g⁻¹ e)).comap (symPowMatrix g⁻¹ e)).comap (symPowMatrix g e) := by
      refine (mli e e _ _ _).1 ?_
      refine le_trans ?_ h₁
      exact (mli e e _ _ _).2 le_rfl
    rwa [comap_comap_of, qp, comap_one17] at mono
  · rw [comap_comap_of, pq, comap_one17]

end Comap17
end OwnAbc.S07R17Cone

namespace OwnAbc.S07R17Cone
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms OwnAbc.S07R16Meet OwnAbc.S07R16Gram OwnAbc.S07R16Upper
section SmallInst17
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
theorem stepForm_r17 {L : Type*} [CompleteRankLattice L] : StepForm L :=
  stepForm_of jointComp_r13 jointFinite_imported jointL2_imported jointQuad_imported rankMono_imported infSupDir_imported
theorem oneStepInt_r17 (L : Type*) [CompleteRankLattice L] : OneStepInt L :=
  oneStepInt_of momDist_imported momZero_imported stepForm_r17
theorem botZero_r17 (L : Type*) [CompleteRankLattice L] : BotZero L := botZero_of
theorem finTail_r17 (L : Type*) [CompleteRankLattice L] : FinTail L := finTail_of
theorem comapSym_r17 : ComapSym M := comapSym_of mapLeIff_imported
theorem oneStepIntL_r17 : OneStepInt (submonoidEnd_2 Λ M) := oneStepInt_r17 _
theorem oneStepIntL_imported : OneStepInt (submonoidEnd_2 Λ M) := oneStepInt_imported _
theorem botZeroL_r17 : BotZero (submonoidEnd_2 Λ M) := botZero_r17 _
theorem botZeroL_imported : BotZero (submonoidEnd_2 Λ M) := OwnAbc.S07R16Upper.botZero_imported _
theorem finTailL_r17 : FinTail (submonoidEnd_2 Λ M) := finTail_r17 _
theorem finTailL_imported : FinTail (submonoidEnd_2 Λ M) := OwnAbc.S07R16Upper.finTail_imported _
end SmallInst17
end OwnAbc.S07R17Cone


/-! # Round 17 (d): `JetCoord` = `coordIdentity` from the image/preimage Galois connection and one matrix identity -/
namespace OwnAbc.S07R17Cone
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms
open OwnAbc.S07R16Meet OwnAbc.S07R16Upper

section Coord17
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable (K) in
/-- The row identity: evaluating `Sym^e g` at the special point `p_g` is `det^{e−1}` times the constant coefficient
[`ComapEqTruncTheory.matrixEqDet_17`; a polynomial identity, no submodule system]. -/
def SymRow : Prop := ∀ (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ),
  monomialRow (onePointMatrix g) e * symPowMatrix g e = g.det ^ (e - 1) • (coordImpl K 1 0 * trunc K 1 e)

/-- **Ours** (Galois connection + `comap_comap_of`): images compose, a row after a matrix. -/
theorem mapMulU17 (mli : MapLeIff M) (mlu : MapLeIffU M) {q q' : ℕ} (s : Matrix Unit (Fin q') K)
    (t : Matrix (Fin q') (Fin q) K) (X : M.Sub (Fin q)) : (X.map t).map s = X.map (s * t) := by
  refine le_antisymm ((mlu _ _ _ _).2 ((mli _ _ _ _ _).2 ?_)) ((mlu _ _ _ _).2 ?_)
  · rw [comap_comap_of]; exact (mlu _ _ _ _).1 le_rfl
  · rw [← comap_comap_of]; exact (mli _ _ _ _ _).1 ((mlu _ _ _ _).1 le_rfl)

/-- **Ours**: images compose, square matrices. -/
theorem mapMul17 (mli : MapLeIff M) {q q' q'' : ℕ} (s : Matrix (Fin q'') (Fin q') K)
    (t : Matrix (Fin q') (Fin q) K) (X : M.Sub (Fin q)) : (X.map t).map s = X.map (s * t) := by
  refine le_antisymm ((mli _ _ _ _ _).2 ((mli _ _ _ _ _).2 ?_)) ((mli _ _ _ _ _).2 ?_)
  · rw [comap_comap_of]; exact (mli _ _ _ _ _).1 le_rfl
  · rw [← comap_comap_of]; exact (mli _ _ _ _ _).1 ((mli _ _ _ _ _).1 le_rfl)

/-- **Ours**: `X.map 1 = X`. -/
theorem mapOne17 (mli : MapLeIff M) {q : ℕ} (X : M.Sub (Fin q)) : X.map (1 : Matrix (Fin q) (Fin q) K) = X :=
  le_antisymm ((mli _ _ _ _ _).2 (by rw [comap_one17])) (by
    have h := (mli _ _ (1 : Matrix (Fin q) (Fin q) K) X _).1 le_rfl
    rwa [comap_one17] at h)

/-- **Ours** (definitions + Mathlib): preimages do not see a nonzero scalar. -/
theorem comapSmul17 {ι κ : Type} [Fintype ι] [Fintype κ] {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) (B : M.Sub κ) :
    B.comap (c • t) = B.comap t := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  change arithmeticAction M.W (c • t) x ∈ B.1 ↔ arithmeticAction M.W t x ∈ B.1
  rw [act_smul_of, map_smul]
  exact Submodule.smul_mem_iff _ hc

/-- **Ours**: images do not see a nonzero scalar (rows). -/
theorem mapSmulU17 (mlu : MapLeIffU M) {q : ℕ} {c : K} (hc : c ≠ 0) (t : Matrix Unit (Fin q) K) (X : M.Sub (Fin q)) :
    X.map (c • t) = X.map t :=
  le_antisymm ((mlu _ _ _ _).2 (by rw [comapSmul17 hc]; exact (mlu _ _ _ _).1 le_rfl))
    ((mlu _ _ _ _).2 (by rw [← comapSmul17 hc]; exact (mlu _ _ _ _).1 le_rfl))

/-- **Ours** [`comapSubmoduleEqA_2`]: `(B.comap S).map S = B` for `S = Sym^e g`, `g` invertible. -/
theorem mapComapSym17 (mli : MapLeIff M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ)
    (B : M.Sub (Fin e)) : (B.comap (symPowMatrix g e)).map (symPowMatrix g e) = B := by
  have pq : symPowMatrix g e * symPowMatrix g⁻¹ e = 1 := by
    rw [← symMul_of, Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.2 hg), symOne_of]
  rw [comapSym_of mli hg, mapMul17 mli, pq, mapOne17 mli]

/-- **Ours** [`SaturatedFamily.coordIdentity` ← `ComapEqTruncTheory.coordIdentity`]: the fibre at `p_g` is the image
of the first-order jets under the constant coefficient. Images commute with suprema (left adjoint), compose, ignore
the scalar `det^{e−1}`, and `Sym^e g` is invertible; the only computation is the row identity `SymRow`. -/
theorem jetCoord_of (mli : MapLeIff M) (mlu : MapLeIffU M) (sr : SymRow K) : JetCoord M := fun 𝔟 g hg => by
  have gc : GaloisConnection (fun X : M.Sub (Fin 1) => X.map (coordImpl K 1 0)) fun B => B.comap (coordImpl K 1 0) :=
    fun X B => mlu 1 _ X B
  change (⨆ e, ((𝔟.b e).comap (symPowMatrix g e)).map (trunc K 1 e)).map (coordImpl K 1 0) =
    ⨆ e, (𝔟.b e).map (monomialRow (onePointMatrix g) e)
  rw [gc.l_iSup]
  refine iSup_congr fun e => ?_
  have hd : g.det ^ (e - 1) ≠ 0 := pow_ne_zero _ hg
  rw [mapMulU17 mli mlu, ← mapSmulU17 mlu hd, ← sr, ← mapMulU17 mli mlu, mapComapSym17 mli hg]

end Coord17
end OwnAbc.S07R17Cone

namespace OwnAbc.S07R17Cone
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms OwnAbc.S07R16Meet OwnAbc.S07R16Upper
section CoordInst17
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}
theorem symRow_imported : SymRow K := fun g e => ComapEqTruncTheory.matrixEqDet_17 e
theorem jetCoord_r17 : JetCoord M := jetCoord_of mapLeIff_imported mapLeIffU_imported symRow_imported
end CoordInst17
end OwnAbc.S07R17Cone


/-! # Round 17 (c): the density chain — `FinApprox` from round 13's truncation and discretisation -/
namespace OwnAbc.S07R17Cone
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms RadialMetricAction RealValuedLattice L2Filtration
open OwnAbc.S07R16Meet

section Dens17
variable {L : Type*} [CompleteRankLattice L]

/-- **Ours** (structure fields + Mathlib): a discretised truncation (mesh `δ ≤ 1`) has its steps in `[−A−1, A+1]`:
the reparametrisation `floor ∘ clamp` takes values in `[−A−δ, A]`. -/
theorem discTruncLow17 (x : L2Filtration L) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (A : ℝ≥0) :
    (disc13 δ 0 hδ (trunc13 A x)).LowStepFtopData ((A : ℝ) + 1) := by
  have e : (disc13 δ 0 hδ (trunc13 A x)).step =
      fun a => ⨆ c ∈ {c | a ≤ (fun b => 0 + δ * ⌊(b - 0) / δ⌋) ((fun b => max (-(A : ℝ)) (min (A : ℝ) b)) c)},
        x.step c := funext fun a => comp_comp_step _ _ x a
  have hA : (0 : ℝ) ≤ A := A.2
  constructor
  · intro a ha
    rw [e]
    refine top_le_iff.1 (x.top ▸ iSup_le fun b => le_iSup₂_of_le (f := fun c (_ : c ∈ {c | a ≤ (fun b => 0 + δ *
      ⌊(b - 0) / δ⌋) ((fun b => max (-(A : ℝ)) (min (A : ℝ) b)) c)}) => x.step c) b ?_ le_rfl)
    have g := floor_gap hδ 0 (max (-(A : ℝ)) (min (A : ℝ) b))
    have l : -(A : ℝ) ≤ max (-(A : ℝ)) (min (A : ℝ) b) := le_max_left _ _
    show a ≤ 0 + δ * ⌊(max (-(A : ℝ)) (min (A : ℝ) b) - 0) / δ⌋
    linarith [g.2]
  · intro a ha
    rw [e]
    refine le_bot_iff.1 (iSup₂_le fun b hb => absurd ?_ (not_le.2 ha))
    have g := floor_gap hδ 0 (max (-(A : ℝ)) (min (A : ℝ) b))
    have u : max (-(A : ℝ)) (min (A : ℝ) b) ≤ A := max_le (by linarith) (min_le_left _ _)
    have hb' : a ≤ 0 + δ * ⌊(max (-(A : ℝ)) (min (A : ℝ) b) - 0) / δ⌋ := hb
    linarith [g.1]

/-- **Ours** [`L2Filtration.rangeStrictBound`]: finite-range filtrations with steps in a bounded window are dense —
round 13's density (truncate far out, discretise at a fine mesh ≤ 1), plus the window of the result. -/
theorem finApprox_of (dm : DistMaxL13 L) (sm : SqIntL L) (dd : DiscDist13 L) : OwnAbc.S07R16Density.FinApprox L :=
  fun x ε hε => by
    set δ := min (ε / (2 * (√(totalRank L) + 1))) 1 with hδdef
    have hR := Real.sqrt_nonneg (totalRank L)
    have hδ0 : 0 < ε / (2 * (√(totalRank L) + 1)) := div_pos hε (by positivity)
    have hδ : 0 < δ := lt_min hδ0 one_pos
    have h₁ : δ * √(totalRank L) < ε / 2 := by
      have hle : δ ≤ ε / (2 * (√(totalRank L) + 1)) := min_le_left _ _
      calc δ * √(totalRank L) ≤ ε / (2 * (√(totalRank L) + 1)) * √(totalRank L) :=
            mul_le_mul_of_nonneg_right hle hR
        _ < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith
    obtain ⟨n, hn⟩ := ((truncTendsto13_of dm sm x).eventually (gt_mem_nhds (half_pos hε))).exists
    refine ⟨disc13 δ 0 hδ (trunc13 n x), (n : ℝ≥0) + 1, discTrunc_fin_of x hδ n, ?_, ?_⟩
    · have := discTruncLow17 x hδ (min_le_right _ _) n
      simpa using this
    · calc dist x (disc13 δ 0 hδ (trunc13 n x))
          ≤ dist x (trunc13 n x) + dist (trunc13 n x) (disc13 δ 0 hδ (trunc13 n x)) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hn ((dd δ 0 hδ _).trans h₁.le)
        _ = ε := add_halves ε

end Dens17
end OwnAbc.S07R17Cone

namespace OwnAbc.S07R17Cone
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms OwnAbc.S07R16Meet
section DensInst17
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
theorem finApprox_r17 {L : Type} [CompleteRankLattice L] : OwnAbc.S07R16Density.FinApprox L :=
  have jc := jointComp_of (jointFinite_imported (L := L)) quadUnique_imported jointQuad_imported
    rankMono_imported infSupDir_imported
  have dc := distComp_of distJoint_imported jc jointDiag_imported
  finApprox_of (distMaxL13_of dc) sqIntL_imported (discDist13_of dc rankUniv_imported rankFinite_imported)
theorem finApproxL_r17 : OwnAbc.S07R16Density.FinApprox (submonoidEnd_2 Λ M) := finApprox_r17
theorem finStepApprox_r17 : OwnAbc.S07R16Density.FinStepApprox Λ M :=
  OwnAbc.S07R16Density.finStepApprox_of finApproxL_r17 OwnAbc.S07R16Density.distSupp_imported
    OwnAbc.S07R16Density.ptDist_imported OwnAbc.S07R16Density.pullFin_imported OwnAbc.S07R16Density.pullFib_imported
    OwnAbc.S07R16Density.pullDeg_imported OwnAbc.S07R16Density.famFin_imported OwnAbc.S07R16Density.genJoin_imported
    OwnAbc.S07R16Density.genMeet_imported OwnAbc.S07R16Density.famDrop_imported
    OwnAbc.S07R16Density.degNonneg_imported OwnAbc.S07R16Density.constDeg_imported
    OwnAbc.S07R16Density.constFib_imported OwnAbc.S07R16Density.topBotFib_imported
theorem evDense_r17 : OwnAbc.S07R16Density.EvDense Λ M :=
  OwnAbc.S07R16Density.evDense_of finStepApprox_r17 OwnAbc.S07R16Density.finStepLevel_r14
theorem densePairs_r17 : OwnAbc.S07R16Meet.DensePairs Λ M := OwnAbc.S07R16Meet.densePairs_of evDense_r17
end DensInst17
end OwnAbc.S07R17Cone


/-! # Round 17 (c): `AvgApprox` — density with a non-increasing integrated lower semicontinuous weight -/
namespace OwnAbc.S07R17Cone
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms RadialMetricAction RealValuedLattice L2Filtration
open OwnAbc.S07R16Meet

section Avg17

/-- **Ours** [`ValBotLintegralLiminfLeTheory.integralBound_11`] (Mathlib only): for measurable `F ≥ 0` and a mesh
`δ > 0` some offset `θ` makes the grid sum `δ·Σ_k F(θ + kδ)` (= the integral of `F` read at the grid point above)
at most `∫ F`: its average over `θ ∈ (−δ, 0]` is `∫ F` (tiling of ℝ by the translates of `(0, δ]`). -/
theorem gridAvg17 {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  have split : ∀ (θ : ℝ) (f : ℝ → ℝ≥0∞), ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a :=
    fun θ f => by
      rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
        iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]
  have grid : ∀ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = (∑' k : ℤ, F (θ + (k + 1) • δ)) * ENNReal.ofReal δ :=
    fun θ => by
      rw [split θ, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun k => ?_
      rw [setLIntegral_congr_fun (g := fun _ => F (θ + (k + 1) • δ)) measurableSet_Ioc fun a ha => ?_,
        setLIntegral_const, Real.volume_Ioc]
      · congr 2
        rw [add_smul]; ring
      · have : ⌈(a - θ) / δ⌉ = k + 1 := by
          simp only [mem_Ioc, zsmul_eq_mul] at ha
          rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
          push_cast at ha ⊢
          constructor <;> linarith [ha.1, ha.2]
        simp only [this, zsmul_eq_mul, mul_comm]
  have mk : ∀ k : ℤ, Measurable fun θ => F (θ + (k + 1) • δ) := fun k => hF.comp (measurable_add_const _)
  have mean : ∫⁻ θ in Ioc (-δ) 0, ∑' k : ℤ, F (θ + (k + 1) • δ) = ∫⁻ a, F a := by
    rw [lintegral_tsum fun k => (mk k).aemeasurable, split 0]
    refine tsum_congr fun k => ?_
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Ioc (0 + k • δ) (0 + (k + 1) • δ)).indicator F) ((k + 1) • δ)]
    refine lintegral_congr fun θ => ?_
    have : θ + (k + 1) • δ ∈ Ioc (0 + k • δ) (0 + (k + 1) • δ) ↔ θ ∈ Ioc (-δ) 0 := by
      simp only [mem_Ioc, add_smul, one_smul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [indicator, this]
  have vol : volume (Ioc (-δ) 0) = ENNReal.ofReal δ := by simp
  have pos : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  obtain ⟨θ, -, hθ⟩ := exists_le_setLAverage (μ := volume) (s := Ioc (-δ) 0) (vol ▸ pos) measure_Ioc_lt_top.ne
    (f := fun θ => ∑' k : ℤ, F (θ + (k + 1) • δ)) (Measurable.tsum mk).aemeasurable
  rw [setLAverage_eq, mean, vol, ENNReal.le_div_iff_mul_le (.inl pos) (.inl ENNReal.ofReal_ne_top)] at hθ
  exact ⟨θ, (grid θ).trans_le hθ⟩

variable {L : Type*} [CompleteRankLattice L]

/-- **Ours** (definitions + Mathlib): our discretisation reads the step at the grid point at or above `a`. -/
theorem discStep17 (x : L2Filtration L) {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) :
    (disc13 δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := by
  change ⨆ c ∈ {c | a ≤ θ + δ * ⌊(c - θ) / δ⌋}, x.step c = _
  have key : ∀ c, a ≤ θ + δ * ⌊(c - θ) / δ⌋ ↔ θ + δ * ⌈(a - θ) / δ⌉ ≤ c := fun c => by
    constructor
    · intro h
      have h1 : (a - θ) / δ ≤ ⌊(c - θ) / δ⌋ := by rw [div_le_iff₀ hδ]; linarith
      have h2 : ⌈(a - θ) / δ⌉ ≤ ⌊(c - θ) / δ⌋ := Int.ceil_le.2 h1
      have h3 : ((⌊(c - θ) / δ⌋ : ℤ) : ℝ) ≤ (c - θ) / δ := Int.floor_le _
      have h4 : (⌈(a - θ) / δ⌉ : ℝ) ≤ (c - θ) / δ := le_trans (by exact_mod_cast h2) h3
      rw [le_div_iff₀ hδ] at h4
      linarith
    · intro h
      have h1 : (⌈(a - θ) / δ⌉ : ℝ) ≤ (c - θ) / δ := by rw [le_div_iff₀ hδ]; linarith
      have h2 : ⌈(a - θ) / δ⌉ ≤ ⌊(c - θ) / δ⌋ := Int.le_floor.2 h1
      have h3 : (a - θ) / δ ≤ ⌈(a - θ) / δ⌉ := Int.le_ceil _
      have h4 : (a - θ) / δ ≤ ⌊(c - θ) / δ⌋ := le_trans h3 (by exact_mod_cast h2)
      rw [div_le_iff₀ hδ] at h4
      linarith
  refine le_antisymm (iSup₂_le fun c hc => x.anti ((key c).1 hc)) ?_
  exact le_iSup₂_of_le (f := fun c (_ : c ∈ {c | a ≤ θ + δ * ⌊(c - θ) / δ⌋}) => x.step c) _ ((key _).2 le_rfl) le_rfl

/-- **Ours** (definitions + Mathlib): inside the window, truncation does not change the step. -/
theorem truncStep17 (x : L2Filtration L) (A : ℝ≥0) {a : ℝ} (h₁ : -(A : ℝ) < a) (h₂ : a ≤ A) :
    (trunc13 A x).step a = x.step a := by
  change ⨆ c ∈ {c | a ≤ max (-(A : ℝ)) (min (A : ℝ) c)}, x.step c = _
  have key : ∀ c, a ≤ max (-(A : ℝ)) (min (A : ℝ) c) ↔ a ≤ c := fun c => by
    constructor
    · intro h
      rcases le_total (-(A : ℝ)) (min (A : ℝ) c) with hm | hm
      · rw [max_eq_right hm] at h; exact h.trans (min_le_right _ _)
      · rw [max_eq_left hm] at h; linarith
    · intro h; exact le_max_of_le_right (le_min h₂ h)
  refine le_antisymm (iSup₂_le fun c hc => x.anti ((key c).1 hc)) ?_
  exact le_iSup₂_of_le (f := fun c (_ : c ∈ {c | a ≤ max (-(A : ℝ)) (min (A : ℝ) c)}) => x.step c) a
    ((key a).2 le_rfl) le_rfl

/-- **Ours** [`lintegralMonoStepIdentityLe`]: truncation does not increase `∫ e(step)` when `e ⊤ = e ⊥ = 0`. -/
theorem truncInt17 {e : L → ℝ≥0∞} (h : ValBotLintegralLiminfLeTheory.BotTopRankBoundLiminfData e)
    (x : L2Filtration L) (A : ℝ≥0) : ∫⁻ a, e ((trunc13 A x).step a) ≤ ∫⁻ a, e (x.step a) := by
  refine lintegral_mono fun a => ?_
  have w := truncLow13_of x A
  rcases le_or_gt a (-(A : ℝ)) with hl | hl
  · rw [w.low a hl, h.top]; simp
  rcases le_or_gt a A with hu | hu
  · rw [truncStep17 x A hl hu]
  · rw [w.high a hu, h.bot]; simp

/-- **Ours** [`BotTopRankBoundLiminfData.measurableGtStep_3`]: `a ↦ e(x_a)` is measurable — `e` is lower
semicontinuous, and `a ↦ x_a` is continuous (rank metric) wherever the antitone `a ↦ rk x_a` is, i.e. off a
countable set. -/
theorem stepMeas17 {e : L → ℝ≥0∞} (h : ValBotLintegralLiminfLeTheory.BotTopRankBoundLiminfData e)
    (x : L2Filtration L) : Measurable fun a => e (x.step a) := by
  let _ := RealValuedLattice.metricSpaceInProof (L := L)
  borelize L
  have anti : Antitone fun a => val (x.step a) := fun a b e => RealValuedLattice.strict.monotone (x.anti e)
  have rd : ∀ {S T : L}, S ≤ T → rankDistance S T = val T - val S := fun {S T} hST => by
    unfold rankDistance; rw [sup_eq_right.2 hST, inf_eq_left.2 hST]
  refine h.rankBound_2.measurable.comp (measurable_of_countable_not_continuousAt
    (anti.countable_not_continuousAt.mono fun a ha (cont : ContinuousAt _ a) => ha ?_))
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 cont).congr fun b => ?_)
  change |val (x.step b) - val (x.step a)| = rankDistance _ _
  rcases le_total a b with e | e
  · rw [rd (x.anti e), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (anti e))]
  · have c : rankDistance (x.step b) (x.step a) = rankDistance (x.step a) (x.step b) := by
      unfold rankDistance; rw [sup_comm, inf_comm]
    rw [c, rd (x.anti e), abs_of_nonneg (sub_nonneg.2 (anti e))]

/-- **Ours** (round 13's `discTrunc_fin_of` at any offset): a discretised truncation has finite range. -/
theorem discTruncFin17 (x : L2Filtration L) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (A : ℝ≥0) :
    (range (disc13 δ θ hδ (trunc13 A x)).step).Finite := by
  have e : (disc13 δ θ hδ (trunc13 A x)).step =
      fun a => ⨆ c ∈ {c | a ≤ (fun b => θ + δ * ⌊(b - θ) / δ⌋) ((fun b => max (-(A : ℝ)) (min (A : ℝ) b)) c)},
        x.step c := funext fun a => comp_comp_step _ _ x a
  rw [e]
  refine finRange_of (((finite_Icc ⌊(-(A : ℝ) - θ) / δ⌋ ⌊((A : ℝ) - θ) / δ⌋).image
    fun k : ℤ => θ + δ * k).subset ?_) x
  rintro _ ⟨c, rfl⟩
  have hA : (0 : ℝ) ≤ A := A.2
  have l : -(A : ℝ) ≤ max (-(A : ℝ)) (min (A : ℝ) c) := le_max_left _ _
  have u : max (-(A : ℝ)) (min (A : ℝ) c) ≤ A := max_le (by linarith) (min_le_left _ _)
  refine ⟨⌊(max (-(A : ℝ)) (min (A : ℝ) c) - θ) / δ⌋, ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩, rfl⟩ <;> gcongr

/-- **Ours** [`ValBotLintegralLiminfLeTheory.BotTopRankBoundLiminfData.existsIsAlgebraicEval`, the leaf `AvgApprox`]:
truncate far out (does not increase `∫ e`), then discretise at a fine mesh with an offset chosen by averaging
(`gridAvg17`); the distance is round 13's. -/
theorem avgApprox_of {L : Type} [CompleteRankLattice L] (dm : DistMaxL13 L) (sm : SqIntL L) (dd : DiscDist13 L) :
    OwnAbc.S07R16Density.AvgApprox L := fun e h x η hη => by
  obtain ⟨n, hn⟩ := ((truncTendsto13_of dm sm x).eventually (gt_mem_nhds (half_pos hη))).exists
  have hm : 0 < √(totalRank L) + 1 := by positivity
  have hδ : 0 < η / 2 / (√(totalRank L) + 1) := by positivity
  obtain ⟨θ, hθ⟩ := gridAvg17 (stepMeas17 h (trunc13 n x)) hδ
  refine ⟨disc13 _ θ hδ (trunc13 n x), discTruncFin17 x hδ θ n, ?_, ?_⟩
  · have h₄ : η / 2 / (√(totalRank L) + 1) * √(totalRank L) ≤ η / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
    calc dist x (disc13 _ θ hδ (trunc13 n x))
        ≤ dist x (trunc13 n x) + dist (trunc13 n x) (disc13 _ θ hδ (trunc13 n x)) := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le hn ((dd _ θ hδ _).trans h₄)
      _ = η := add_halves η
  · simp only [discStep17]
    exact hθ.trans (truncInt17 h x n)

end Avg17
end OwnAbc.S07R17Cone

namespace OwnAbc.S07R17Cone
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms OwnAbc.S07R16Meet
section AvgInst17
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
theorem avgApprox_r17 {L : Type} [CompleteRankLattice L] : OwnAbc.S07R16Density.AvgApprox L :=
  have jc := jointComp_of (jointFinite_imported (L := L)) quadUnique_imported jointQuad_imported
    rankMono_imported infSupDir_imported
  have dc := distComp_of distJoint_imported jc jointDiag_imported
  avgApprox_of (distMaxL13_of dc) sqIntL_imported (discDist13_of dc rankUniv_imported rankFinite_imported)
theorem avgApproxL_r17 : OwnAbc.S07R16Density.AvgApprox (submonoidEnd_2 Λ M) := avgApprox_r17
end AvgInst17
end OwnAbc.S07R17Cone


/-! # Round 17: the round-17 leaves plugged into the merged consumers -/
namespace OwnAbc.S07R17Cone
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms
  RealValuedLattice
open OwnAbc.S07R16Meet OwnAbc.S07R16Gram

section Final17
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- `JetConstPi`, `JetUpper` with round 17's `ComapSym`. -/
theorem jetConstPi_r17 : JetConstPi M :=
  OwnAbc.S07R16Upper.jetConstPi_of OwnAbc.S07R16Upper.chart_r16.1 piRank_imported comapSym_r17 OwnAbc.S07R16Upper.piMapLe_imported
    mapLeIff_imported eqOfLeRank_imported
theorem jetUpper_r17 : JetUpper M :=
  OwnAbc.S07R16Upper.jetUpper_of OwnAbc.S07R16Upper.chart_r16.2.2.2.2.1 OwnAbc.S07R16Upper.chart_r16.2.2.2.2.2 jetConstPi_r17
    piOfLat_imported piPair_imported shiftPair_imported piRank_imported piTopBot_imported
    OwnAbc.S07R16Upper.chart_r16.1 OwnAbc.S07R16Upper.chart_r16.2.1 jetCoord_r17
    (fun _ _ s t A => mapMulU17 mapLeIff_imported OwnAbc.S07R16Upper.mapLeIffU_imported s t A)
    OwnAbc.S07R16Upper.coordNullity_imported
    OwnAbc.S07R16Upper.mapLeIffU_imported OwnAbc.S07R16Upper.chart_r16.2.2.1 OwnAbc.S07R16Upper.chart_r16.2.2.2.1
/-- `ConePairCof` with round 17's one-step integral, finite-range tail and `1_⊥ = 0`. -/
theorem conePairCof_r17 : ConePairCof Λ M :=
  OwnAbc.S07R16Upper.conePairCof_of (oneStepInt_r17 _) (oneStepInt_r17 _) (finTail_r17 _)
    OwnAbc.S07R16Upper.finDense_r16 (layerCake_imported _) (layerCake_imported _) (topPair_imported _)
    (topPair_imported _) (botZero_r17 _) (botZero_r17 _) OwnAbc.S07R16Upper.coneCS_r16 OwnAbc.S07R16Upper.coneCS_r16
    OwnAbc.S07R16Upper.coneEval_imported OwnAbc.S07R16Upper.coneMeetLim_imported
theorem csL_r17 : OwnAbc.S07R16Upper.ConeCS M.F := OwnAbc.S07R16Upper.coneCS_r16

/-! ### The consumers, round 17 -/
theorem addBound_8_r17 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') :=
  satSuperG_of qLim_r16 jetSuper_r17 jetBox_r17 (jetGeneric17_of csL_r17) c hg z z' hr
theorem matrixBound_3_r17 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) :=
  satUpperG_of (famUpper_of famQLim_r13 jetUpper_r17) (layerCake_imported _) constW_r16 constBounds_imported c hg z
theorem satSuper_r17 : SatSuper M := satSuper17_of csL_r17 jetSuper_r17 jetBox_r17
theorem finUpper_r17 : FinUpper Λ M := finUpper17_of jetUpper_r17
theorem phi_subLeDist_5_r17 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  (phi17_of jetUpper_r17 csL_r17 jetSuper_r17 jetBox_r17 conePairCof_r17 fibLim_r17 densePairs_r17).1 s z ξ η
theorem phi_subLeDist_7_r17 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  have h := phi17_of (Λ := Λ) jetUpper_r17 csL_r17 jetSuper_r17 jetBox_r17 conePairCof_r17 fibLim_r17 densePairs_r17
  subLeDist_7_of h.1 densePairs_r17 h.2 ξ η s z z'
theorem phi_subLeDist_14_r17 (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) :=
  subLeDist_14_of rescale_r16 (pairEq_of conePairCof_r17 fibLim_r17) satMixed_r17 c c' f s z z'

/-! ### The density consumers with round 17's `AvgApprox` -/
theorem rangeStrictBound3_r17 {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : submonoidEnd Λ M, (Set.range y.step).Finite ∧ (∀ a, (y.step a).ringHomEqSupport ≠ ∞) ∧ dist ξ y < ε ∧
      y.ringHomEqSupport ≤ ξ.ringHomEqSupport :=
  OwnAbc.S07R16Density.rangeStrictBound3_of avgApproxL_r17 OwnAbc.S07R16Density.ptDist_imported
    OwnAbc.S07R16Density.pullFin_imported OwnAbc.S07R16Density.pullFib_imported OwnAbc.S07R16Density.pullDeg_imported
    OwnAbc.S07R16Density.constDeg_imported OwnAbc.S07R16Density.constFib_imported
    OwnAbc.S07R16Density.topBotFib_imported h hε
theorem degDense_r17 : OwnAbc.S07R16Density.DegDense Λ M :=
  OwnAbc.S07R16Density.degDense_of avgApproxL_r17 OwnAbc.S07R16Density.distSupp_imported
    OwnAbc.S07R16Density.ptDist_imported OwnAbc.S07R16Density.pullFin_imported OwnAbc.S07R16Density.pullFib_imported
    OwnAbc.S07R16Density.pullDeg_imported OwnAbc.S07R16Density.famFin_imported OwnAbc.S07R16Density.genJoin_imported
    OwnAbc.S07R16Density.genMeet_imported OwnAbc.S07R16Density.famDrop_imported
    OwnAbc.S07R16Density.degNonneg_imported OwnAbc.S07R16Density.constDeg_imported
    OwnAbc.S07R16Density.constFib_imported OwnAbc.S07R16Density.topBotFib_imported
    OwnAbc.S07R16Density.constBounds_imported
theorem distLeAdd24_r17 {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧
      c.ringHomEqSupport / Λ.Q f ≤ ξ.ringHomEqSupport + ε :=
  OwnAbc.S07R16Density.distLeAdd24_of avgApproxL_r17 OwnAbc.S07R16Density.distSupp_imported
    OwnAbc.S07R16Density.ptDist_imported OwnAbc.S07R16Density.pullFin_imported OwnAbc.S07R16Density.pullFib_imported
    OwnAbc.S07R16Density.pullDeg_imported OwnAbc.S07R16Density.famFin_imported OwnAbc.S07R16Density.genJoin_imported
    OwnAbc.S07R16Density.genMeet_imported OwnAbc.S07R16Density.famDrop_imported
    OwnAbc.S07R16Density.degNonneg_imported OwnAbc.S07R16Density.constDeg_imported
    OwnAbc.S07R16Density.constFib_imported OwnAbc.S07R16Density.topBotFib_imported
    OwnAbc.S07R16Density.constBounds_imported h hε
theorem isAdmissibleEqRange_r17 (ξ η : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ dist η (c'.submonoidEnd_3 Λ f) ≤ ε :=
  OwnAbc.S07R16Density.isAdmissibleEqRange_of evDense_r17 ξ η hε f₀
end Final17
end OwnAbc.S07R17Cone

namespace OwnAbc.S07R24Port
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms
  RealValuedLattice
open OwnAbc.S07R16Meet OwnAbc.S07R16Gram

/-! ## (a) `EvalSplit`: rank–nullity for evaluation at a point, from the structure fields and Mathlib -/
section Eval17
variable {K : Type} [Field K]

/-- **Ours** (Mathlib only): the matrix action on `W`-valued vectors is multiplicative, for any module `W`. -/
theorem actMul17_of {R : Type} [CommRing R] (W : Type*) [AddCommGroup W] [Module R W] {ι κ μ : Type} [Fintype ι]
    [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := by
  funext m
  simp only [arithmeticAction, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    mul_smul]
  exact Finset.sum_comm


/-- **Ours** (definitions only): multiplication by a nonzero linear form is injective on `W`-valued forms, for any
`K`-module `W` [`ValCastSuccValSuccTheory.comapSubmoduleEqBot_3` ← `matrixEqOne_15`]. -/
theorem lmulInj17_of (W : Type*) [AddCommGroup W] [Module K W] {α β : K} (h : (α, β) ≠ 0) {e : ℕ} (y : Fin e → W)
    (hy : ∀ i : Fin (e + 1), ∑ j, linearMulMatrix α β e i j • y j = 0) : y = 0 := by
  have split : ∀ i : Fin (e + 1), ∑ j, linearMulMatrix α β e i j • y j =
      (∑ j : Fin e, if (i : ℕ) = j + 1 then α • y j else 0) + ∑ j : Fin e, if (i : ℕ) = j then β • y j else 0 :=
    fun i => by
      simp only [linearMulMatrix, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  rcases eq_or_ne β 0 with hβ | hβ
  · have hα : α ≠ 0 := fun hα => h (by rw [hα, hβ]; rfl)
    funext j
    have := hy j.succ
    rw [split, Finset.sum_eq_single j (fun j' _ hj' => if_neg fun h' => hj' (Fin.ext (by simp at h'; omega)))
      (by simp), if_pos (by simp)] at this
    simp only [hβ, zero_smul, ite_self, Finset.sum_const_zero, add_zero] at this
    exact (smul_eq_zero.1 this).resolve_left hα
  · suffices H : ∀ n : ℕ, ∀ j : Fin e, (j : ℕ) = n → y j = 0 from funext fun j => H _ j rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj
      have := hy j.castSucc
      rw [split, Finset.sum_eq_zero (fun j' _ => by
          split_ifs with h'
          · rw [ih j' (by simp at h'; omega) j' rfl, smul_zero]
          · rfl),
        zero_add, Finset.sum_eq_single j (fun j' _ hj' => if_neg fun h' => hj' (Fin.ext (by simp at h'; omega)))
          (by simp), if_pos (by simp)] at this
      exact (smul_eq_zero.1 this).resolve_left hβ

/-- **Ours** (definitional): the action, entrywise. -/
theorem actApply17_of {R : Type} [CommRing R] (W : Type*) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) (x : ι → W) (m : κ) : arithmeticAction W t x m = ∑ i, t m i • x i := rfl

/-- **Ours** (Mathlib only): the action is additive in the matrix. -/
theorem actAdd17_of {R : Type} [CommRing R] (W : Type*) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (s t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W (s + t) x = arithmeticAction W s x + arithmeticAction W t x := by
  funext m
  simp only [arithmeticAction, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, add_smul, Finset.sum_add_distrib,
    Pi.add_apply]

/-- **Ours** (Mathlib only). -/
theorem actOne17_of {R : Type} [CommRing R] (W : Type*) [AddCommGroup W] [Module R W] {ι : Type} [Fintype ι]
    [DecidableEq ι] (x : ι → W) : arithmeticAction W (1 : Matrix ι ι R) x = x := by
  funext k
  simp [arithmeticAction, Matrix.one_apply]

/-- **Ours** (Mathlib only): `ℓ_p` kills nothing but its image lies in the kernel of `ev_p`: `ev_p · ℓ_p = 0`. -/
theorem evLin17_of (p : K × K) (e : ℕ) : monomialRow p (e + 1) * linearMulMatrix p.2 (-p.1) e = 0 := by
  rw [evRow16_of]
  simp [mul_comm]

/-- **Ours** (Mathlib only): `ev_p ≠ 0` for `p ≠ 0`: a column `s` with `ev_p · s = 1`. -/
theorem evSec17_of {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    ∃ s : Matrix (Fin (e + 1)) Unit K, monomialRow p (e + 1) * s = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, monomialRow p (e + 1) () i ≠ 0 := by
    rcases eq_or_ne p.2 0 with h | h
    · refine ⟨Fin.last e, ?_⟩
      have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h)
      simp [monomialRow, h1]
    · exact ⟨0, by simp [monomialRow, h]⟩
  classical
  refine ⟨Matrix.of fun k _ => if k = i then (monomialRow p (e + 1) () i)⁻¹ else 0, ?_⟩
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Matrix.one_apply_eq]
  exact mul_inv_cancel₀ hi

/-- **Ours** (Mathlib only): scalar exactness, `ker ev_p = im ℓ_p` on `K^{e+1}` (dimension count: `ℓ_p` is
injective, `ev_p` is onto `K`, and `ev_p ∘ ℓ_p = 0`). -/
theorem scalarExact17_of {p : K × K} (hp : p ≠ 0) (e : ℕ) (v : Fin (e + 1) → K)
    (hv : arithmeticAction K (monomialRow p (e + 1)) v = 0) :
    ∃ w : Fin e → K, arithmeticAction K (linearMulMatrix p.2 (-p.1) e) w = v := by
  set L := arithmeticAction K (linearMulMatrix p.2 (-p.1) e)
  set E := arithmeticAction K (monomialRow p (e + 1))
  have hswap : ((p.2, -p.1) : K × K) ≠ 0 := fun h =>
    hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact lmulInj17_of K hswap y fun i => congrFun hy i
  have le : LinearMap.range L ≤ LinearMap.ker E := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    change arithmeticAction K (monomialRow p (e + 1)) (arithmeticAction K (linearMulMatrix p.2 (-p.1) e) w) = 0
    rw [← actMul17_of, evLin17_of]
    funext u; simp only [actApply17_of, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, Pi.zero_apply]
  have onto : LinearMap.range E = ⊤ := by
    obtain ⟨s, hs⟩ := evSec17_of hp e
    refine eq_top_iff.2 fun y _ => ⟨fun k => s k () * y (), funext fun u => ?_⟩
    have := congrFun (congrFun hs u) ()
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at this
    simp only [E, actApply17_of, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul,
      this, one_mul]
  have dimE := LinearMap.finrank_range_add_finrank_ker E
  rw [onto, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at dimE
  have dimL := LinearMap.finrank_range_of_inj inj
  rw [Module.finrank_fintype_fun_eq_card] at dimL
  have eq : LinearMap.range L = LinearMap.ker E :=
    Submodule.eq_of_le_of_finrank_eq le (by rw [dimL]; simp at dimE ⊢; omega)
  have : v ∈ LinearMap.range L := eq ▸ hv
  exact this

/-- **Ours** (Mathlib only): the evaluation sequence splits over `K`: matrices `r`, `s` with `ℓ_p·r + s·ev_p = 1`. -/
theorem splitMat17_of {p : K × K} (hp : p ≠ 0) (e : ℕ) : ∃ (r : Matrix (Fin e) (Fin (e + 1)) K)
    (s : Matrix (Fin (e + 1)) Unit K), linearMulMatrix p.2 (-p.1) e * r + s * monomialRow p (e + 1) = 1 := by
  obtain ⟨s, hs⟩ := evSec17_of hp e
  have col : ∀ j : Fin (e + 1), ∃ w : Fin e → K, arithmeticAction K (linearMulMatrix p.2 (-p.1) e) w =
      fun i => ((1 : Matrix (Fin (e + 1)) (Fin (e + 1)) K) - s * monomialRow p (e + 1)) i j := fun j =>
    scalarExact17_of hp e _ (by
      funext u
      have h0 : (monomialRow p (e + 1) * ((1 : Matrix (Fin (e + 1)) (Fin (e + 1)) K) - s * monomialRow p (e + 1))) u j = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hs, Matrix.one_mul, sub_self]; rfl
      simpa [actApply17_of, Matrix.mul_apply] using h0)
  choose w hw using col
  refine ⟨Matrix.of fun i j => w j i, s, ?_⟩
  have h : linearMulMatrix p.2 (-p.1) e * Matrix.of (fun i j => w j i) = 1 - s * monomialRow p (e + 1) := by
    ext i j
    have := congrFun (hw j) i
    simpa [actApply17_of, Matrix.mul_apply, mul_comm] using this
  rw [h, sub_add_cancel]

variable {M : FiniteMassSubmoduleSystem.{0} K}

/-! The lemmas down to `rankNull17` use only the lattice structure of `SubmoduleSystem.Sub` (the `CompleteRankLattice`
instance of `M.Sub ι`, whose fields are release theorems, is switched off locally, so `⊥`, `⊓`, `≤` are the plain
submodule ones and the closures stay inside the vocabulary). -/
section NoCRL
attribute [-instance] FiniteMassSubmoduleSystem.instCompleteRankLatticeSub

/-- **Ours** [`ValCastSuccValSuccTheory.comapSubmoduleEqBot_3`]: `ℓ_p` is injective in the system. -/
theorem lmulBot17_of {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    SubmoduleSystem.Sub.comap (linearMulMatrix p.2 (-p.1) e) (⊥ : M.Sub (Fin (e + 1))) = ⊥ := by
  have hswap : ((p.2, -p.1) : K × K) ≠ 0 := fun h =>
    hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))
  refine Subtype.ext (eq_bot_iff.2 fun y hy => ?_)
  have hy' : arithmeticAction M.W (linearMulMatrix p.2 (-p.1) e) y = 0 := hy
  exact (Submodule.mem_bot K).2 (lmulInj17_of M.W hswap y fun i => congrFun hy' i)

/-- **Ours** [`BinaryForms.submoduleSystemSub_2`]: **`ker ev_p = im ℓ_p` in the system** (the scalar splitting acts on
`W`-valued vectors). -/
theorem kerIm17_of {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    SubmoduleSystem.Sub.comap (monomialRow p (e + 1)) (⊥ : M.Sub Unit) =
      SubmoduleSystem.Sub.map (linearMulMatrix p.2 (-p.1) e) (⊤ : M.Sub (Fin e)) := by
  obtain ⟨r, s, hrs⟩ := splitMat17_of hp e
  refine Subtype.ext (le_antisymm (fun x hx => ?_) ?_)
  · have hx' : arithmeticAction M.W (monomialRow p (e + 1)) x = 0 := hx
    refine ⟨arithmeticAction M.W r x, trivial, ?_⟩
    change arithmeticAction M.W (linearMulMatrix p.2 (-p.1) e) (arithmeticAction M.W r x) = x
    calc arithmeticAction M.W (linearMulMatrix p.2 (-p.1) e) (arithmeticAction M.W r x)
        = arithmeticAction M.W (linearMulMatrix p.2 (-p.1) e * r + s * monomialRow p (e + 1)) x := by
          rw [actAdd17_of, actMul17_of, actMul17_of, hx', map_zero, add_zero]
      _ = x := by rw [hrs, actOne17_of]
  · rintro _ ⟨y, -, rfl⟩
    change arithmeticAction M.W (monomialRow p (e + 1)) (arithmeticAction M.W (linearMulMatrix p.2 (-p.1) e) y) ∈ (⊥ : Submodule K (Unit → M.W))
    rw [← actMul17_of, evLin17_of]
    exact (Submodule.mem_bot K).2 (funext fun u => by
      simp only [actApply17_of, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, Pi.zero_apply])

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **Ours** [`FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker`, before `toReal`]: rank–nullity for any
matrix, from the structure fields `rel_add`, `rel_inf`, `rel_map`. -/
theorem relSplit17_of (t : Matrix κ ι K) (A : M.Sub ι) :
    M.rel A ⊥ = M.rel (A.map t) ⊥ + M.rel (A ⊓ SubmoduleSystem.Sub.comap t (⊥ : M.Sub κ)) ⊥ := by
  rw [M.rel_add (ι := ι) bot_le (inf_le_left : A ⊓ SubmoduleSystem.Sub.comap t (⊥ : M.Sub κ) ≤ A), M.rel_inf, ← M.rel_map, sup_bot_eq]

/-- **Ours** (structure field `rel_map`): an injective matrix preserves `rel · ⊥`. -/
theorem relInj17_of {t : Matrix κ ι K} (ht : SubmoduleSystem.Sub.comap t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    M.rel (A.map t) ⊥ = M.rel A ⊥ := by
  rw [← sup_bot_eq (A.map t), M.rel_map, ht]

/-- **Ours** (Mathlib): `A ⊓ im t = t(A : t)`. -/
theorem infIm17_of (t : Matrix κ ι K) (A : M.Sub κ) :
    A ⊓ SubmoduleSystem.Sub.map t (⊤ : M.Sub ι) = (A.comap t).map t := by
  refine Subtype.ext ?_
  change A.1 ⊓ (⊤ : Submodule K (ι → M.W)).map (arithmeticAction M.W t) =
    (A.1.comap (arithmeticAction M.W t)).map (arithmeticAction M.W t)
  rw [Submodule.map_comap_eq, Submodule.map_top, inf_comm]

/-- **Ours** (structure field `rel_add`): `rel · ⊥` is monotone. -/
theorem relMono17_of {A B : M.Sub ι} (h : A ≤ B) : M.rel A ⊥ ≤ M.rel B ⊥ := by
  rw [M.rel_add (ι := ι) bot_le h]; exact le_add_self

/-- **Ours**: the evaluation splitting before `toReal`. -/
theorem relEval17_of {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    M.rel A ⊥ = M.rel (A.map (monomialRow p (e + 1))) ⊥ + M.rel (A.comap (linearMulMatrix p.2 (-p.1) e)) ⊥ := by
  rw [relSplit17_of (monomialRow p (e + 1)) A, kerIm17_of hp e, infIm17_of, relInj17_of (lmulBot17_of hp e)]

/-- **Ours** [`RelAddEdistTheory.relDistinct`, on `Fin n`]: finite mass, by induction along the evaluation splitting
(the values at one point have rank ≤ the mass; the rest has one degree less). -/
theorem relFin17_of : ∀ (n : ℕ) (A : M.Sub (Fin n)), M.rel A ⊥ ≠ ∞
  | 0, A => by
    have : A = ⊥ := Subtype.ext Submodule.eq_bot_of_subsingleton
    rw [this, M.rel_eq_zero_of_le le_rfl]; exact ENNReal.zero_ne_top
  | n + 1, A => by
    have hp : ((0 : K), (1 : K)) ≠ 0 := by simp
    rw [relEval17_of hp A]
    exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top M.fin (relMono17_of le_top), relFin17_of n _⟩

/-- **Ours** [`ValCastSuccValSuccTheory.comapSubmoduleEq`]: **`EvalSplit`**, rank–nullity for evaluation at a point. -/
theorem evalSplit17 : EvalSplit M := fun {p} hp {e} A => by
  unfold FiniteMassSubmoduleSystem.rank
  rw [relEval17_of hp A, ENNReal.toReal_add (ne_top_of_le_ne_top M.fin (relMono17_of le_top)) (relFin17_of e _)]

/-- **Ours** [`RelAddEdistTheory.relDistinct`]: finite mass on any finite index type (reindex to `Fin n`; reindexing is
injective). -/
theorem relFinAll17_of {ι : Type} [Fintype ι] (A : M.Sub ι) : M.rel A ⊥ ≠ ∞ := by
  classical
  let σ := (Fintype.equivFin ι).symm
  let P : Matrix (Fin (Fintype.card ι)) ι K := Matrix.of fun k i => if i = σ k then 1 else 0
  have act : ∀ x : ι → M.W, arithmeticAction M.W P x = fun k => x (σ k) := fun x => by
    funext k
    simp [actApply17_of, P, ite_smul]
  have hP : SubmoduleSystem.Sub.comap P (⊥ : M.Sub (Fin (Fintype.card ι))) = ⊥ := by
    refine Subtype.ext (eq_bot_iff.2 fun x hx => ?_)
    have hx' : arithmeticAction M.W P x = 0 := hx
    rw [act] at hx'
    refine (Submodule.mem_bot K).2 (funext fun i => ?_)
    have := congrFun hx' (σ.symm i)
    simpa using this
  rw [← relInj17_of hP A]
  exact relFin17_of _ _

/-- **Ours** [`FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker`]: rank–nullity for every matrix (round 13's
hypothesis `RankNull`), from the structure fields. -/
theorem rankNull17 : RankNull M := fun t A => by
  unfold FiniteMassSubmoduleSystem.rank
  rw [relSplit17_of t A, ENNReal.toReal_add (relFinAll17_of _) (relFinAll17_of _)]

end NoCRL

/-- **Ours** [`CompleteRankLattice.tendstoGtAtTop_7` for sequences]: on any complete rank lattice the value is continuous
along increasing sequences — from the class field `up` (the limit object dominates the supremum and is dominated in
value). -/
theorem supValGen17_of {L : Type*} [CompleteRankLattice L] (a : ℕ → L) (ha : Monotone a) :
    Tendsto (fun e => val (a e)) atTop (𝓝 (val (⨆ e, a e))) := by
  have mono : Monotone (val : L → ℝ) := (RealValuedLattice.strict (L := L)).monotone
  obtain ⟨b, hb, lim⟩ := RealValuedLattice.up a ha ⟨val (⊤ : L), Set.forall_mem_range.2 fun n => mono le_top⟩
  have eq : val (⨆ e, a e) = val b :=
    le_antisymm (mono (iSup_le hb)) (le_of_tendsto' lim fun n => mono (le_iSup a n))
  rwa [eq]

theorem supValU17 : SupValU M := fun a ha => supValGen17_of (L := M.Sub Unit) a ha


/-- **Ours** [`CompleteRankLattice.tendstoGtAtTop_7` at `Fin q`]: round 9's `SupVal`. -/
theorem supVal17 : SupVal M := fun _ a ha => supValGen17_of a ha

end Eval17

/-! ## (b), (c): the constant filtration and the family-level leaves of `FibLim` -/
section Const17
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** (definitions only): saturated families are determined by their graded pieces. -/
theorem sfext17_of {𝔞 𝔟 : SaturatedFamily M} (h : 𝔞.b = 𝔟.b) : 𝔞 = 𝔟 := by
  cases 𝔞; cases 𝔟; cases h; rfl

/-- **Ours** [`SaturatedFamily.infLeLeftInfLeRightLe`, `infLeRightInfEqLeftLe`, `infEqLeftInfEqRightEq`,
`infEqRightConstEq`]: the meet is the piecewise meet. -/
theorem meetLat17 : MeetLat M := fun 𝔞 𝔟 =>
  ⟨⟨fun e => inf_le_left, fun e => inf_le_right⟩, fun h => sfext17_of (funext fun e => inf_eq_left.2 (h e)),
    fun h => sfext17_of (funext fun e => inf_eq_right.2 (h e))⟩

/-- **Ours** [`SaturatedFamily.iSupMonoSubmoduleSystemLe`]. -/
theorem fibreMono17 : FibreMono M := fun h p => iSup_mono fun e => map16_mono _ (h e)

/-- **Ours** [`ComapEqTruncTheory.truncLe`]: every matrix maps `S^n` into `S^m` (`S` is a `K`-submodule). -/
theorem piMapLe17_of {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (piSubspace fun _ : Fin n => S).map t ≤ piSubspace fun _ : Fin m => S := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_piSub_of _ _).2 fun k => ?_
  have hx' := (mem_piSub_of _ x).1 hx
  have : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext u; simp [arithmeticAction, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx' i)

/-- **Ours** [`SaturatedFamily.constEqS`]: the fibre of a constant family is its value (every value space lies in `S`;
at degree `1` evaluation is the identity). -/
theorem constFibre17 : ConstFibre M := fun S p => by
  refine le_antisymm (iSup_le fun e => ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx' := (mem_piSub_of _ x).1 hx
    have : arithmeticAction M.W (monomialRow p e) x = ∑ i, monomialRow p e () i • fun _ : Unit => x i := by
      funext u; simp [arithmeticAction, Finset.sum_apply]
    change arithmeticAction M.W (monomialRow p e) x ∈ S.1
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx' i)
  · refine le_trans ?_ (le_iSup (fun e => ((SaturatedFamily.const S).b e).map (monomialRow p e)) 1)
    intro x hx
    refine ⟨fun _ => x (), (mem_piSub_of _ _).2 fun _ => ?_, ?_⟩
    · have : (fun _ : Unit => x ()) = x := funext fun u => rfl
      rwa [this]
    · funext u
      simp [arithmeticAction, monomialRow]

/-- **Ours** [`MonotoneOnToRealTheory.constBound`, `constBound_2`]. -/
theorem constBounds17 : ConstBounds M := fun 𝔟 =>
  ⟨fun e => (le_top : 𝔟.b e ≤ ⊤).trans_eq piTop16_of.symm, fun e => (piBot16_of e).trans_le bot_le⟩

variable (K) in
/-- The symmetric power of an invertible matrix is left-invertible [`ValInjValAddNatTheory.matrixNeZero_2`]. -/
def SymInv : Prop := ∀ {g : Matrix (Fin 2) (Fin 2) K}, g.det ≠ 0 → ∀ e : ℕ,
  ∃ N : Matrix (Fin e) (Fin e) K, N * symPowMatrix g e = 1

/-- **Ours** [`SaturatedFamily.constIdentity`]: **`JetConstPi`**, the `q`-jets of the constant family `S` are `S^q`.
`≥`: the `e = q` term (`S^q` is stable under `Sym^q g`, and `trunc K q q = 1`). `≤`: each term — the preimage of `S^e`
under the left-invertible `Sym^e g` is `S^e`, and truncation maps `S^e` into `S^q`. No rank count, no chart identity. -/
theorem jetConstPi17_of (si : SymInv K) : JetConstPi M := fun S {g} hg q => by
  refine le_antisymm (iSup_le fun e => ?_) ?_
  · change ((piSubspace fun _ : Fin e => S).comap (symPowMatrix g e)).map (trunc K q e) ≤ _
    refine le_trans (map16_mono _ ?_) (piMapLe17_of _ S)
    obtain ⟨N, hN⟩ := si hg e
    intro x hx
    have hx' : arithmeticAction M.W (symPowMatrix g e) x ∈ (piSubspace fun _ : Fin e => S).1 := hx
    have : x = arithmeticAction M.W N (arithmeticAction M.W (symPowMatrix g e) x) := by
      rw [← actMul17_of, hN, actOne17_of]
    rw [this]
    exact piMapLe17_of N S ⟨_, hx', rfl⟩
  · refine le_trans ?_ (le_iSup (fun e => (((SaturatedFamily.const S).b e).comap (symPowMatrix g e)).map (trunc K q e)) q)
    change _ ≤ ((piSubspace fun _ : Fin q => S).comap (symPowMatrix g q)).map (trunc K q q)
    rw [truncSelf16_of, map_one_of]
    exact (gc_of _).le_u (piMapLe17_of _ S)

/-- **Ours** [`SaturatedFiltration.stepConstEqY`, `stepConstIdentity`]: **`ConstFilt`**, stepwise from the constant
fibre and the constant jets. -/
theorem constFilt17_of (cf : ConstFibre M) (jcp : JetConstPi M) : ConstFilt M := fun y hy =>
  ⟨fun p => lext16_of (funext fun a => cf (y.step a) p), fun hg q => lext16_of (funext fun a => jcp (y.step a) hg q)⟩


/-- **Ours** [`SaturatedFiltration.tendstoGtMatrix_7` = `matrixLimUnderEqEq ▸ tendstoGtMatrix_5`]: round 15's
`fibreLim_of` and `limEq_of` (round 16's `fibLim_of` in `S07R16Upper`). -/
theorem fibLim17_of (lc : LayerCake (M.Sub Unit)) (tp : TopPair (M.Sub Unit))
    (osp : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (fm : FibreMono M) (cf : ConstFibre M) (fr : FibreRank M)
    (mrl : MeetRankLim M) : FibLim M := fun c c' => by
  rw [limEq_of lc tp osp cb ml br fm cf fr mrl c c']
  exact fibreLim_of lc tp osp cb ml br fm cf fr mrl c c'

end Const17

/-! ## (b'), own constant filtration: the release `stepConst_2` with its well-formedness proved by us -/
section OwnConst17
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`rangeStep_10.iocEqStep_2`] (the structure field `left` + Mathlib): a finite-range filtration is constant on
a left neighbourhood of every point (the infimum `step a = ⨅_{b<a} step b` of a finite chain is attained). -/
theorem leftConst17_of {L : Type*} [CompleteRankLattice L] (y : L2Filtration L) (hy : (Set.range y.step).Finite)
    (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, y.step s = y.step a := by
  obtain ⟨a₁, ha₁, hmin⟩ := Set.Finite.exists_minimalFor' y.step (Set.Iio a)
    (hy.subset (Set.image_subset_range _ _)) ⟨a - 1, by simp⟩
  have low : ∀ b ∈ Set.Iio a, y.step a₁ ≤ y.step b := fun b hb =>
    (le_total b a₁).elim (fun h => y.anti h) (fun h => hmin hb (y.anti h))
  have eq : y.step a₁ = y.step a :=
    le_antisymm (by rw [y.left a]; exact le_iInf₂ low) (y.anti (le_of_lt ha₁))
  refine ⟨a - a₁, sub_pos.2 ha₁, fun s hs => le_antisymm ?_ (y.anti hs.2)⟩
  have h1 : a₁ ≤ s := by have := hs.1; linarith
  exact (y.anti h1).trans eq.le

/-- **Ours** (definitions + Mathlib): `S^{e+1}` splits as `S` (last coordinate) plus `S^e` (the others):
`rk S^{e+1} = rk S^e + rk S` [`FiniteMassSubmoduleSystem.submoduleSystemEqSum`, `sumIdentity_7` for powers], from
rank–nullity (`rankNull17`) for the last-coordinate projection. -/
theorem piSucc17_of (S : M.Sub Unit) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (piSubspace fun _ : Fin (e + 1) => S) =
      FiniteMassSubmoduleSystem.rank (piSubspace fun _ : Fin e => S) + FiniteMassSubmoduleSystem.rank S := by
  classical
  set A := piSubspace fun _ : Fin (e + 1) => S
  set B := piSubspace fun _ : Fin e => S
  let t : Matrix Unit (Fin (e + 1)) K := fun _ i => if i = Fin.last e then 1 else 0
  let ι : Matrix (Fin (e + 1)) (Fin e) K := fun i j => if i = Fin.castSucc j then 1 else 0
  have actT : ∀ x : Fin (e + 1) → M.W, arithmeticAction M.W t x = fun _ => x (Fin.last e) := fun x => by
    funext u; rw [actApply17_of]; simp [t, ite_smul]
  have actIc : ∀ (y : Fin e → M.W) (j : Fin e), arithmeticAction M.W ι y (Fin.castSucc j) = y j := fun y j => by
    rw [actApply17_of]; simp [ι, ite_smul, Fin.castSucc_inj]
  have actIl : ∀ y : Fin e → M.W, arithmeticAction M.W ι y (Fin.last e) = 0 := fun y => by
    rw [actApply17_of]; simp [ι, ite_smul, (Fin.castSucc_lt_last _).ne']
  have zeroS : (fun _ : Unit => (0 : M.W)) ∈ S.1 := S.1.zero_mem
  have img : A.map t = S := by
    refine le_antisymm ?_ fun s hs => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [actT]
      exact (mem_piSub_of _ x).1 hx (Fin.last e)
    · refine ⟨fun i => if i = Fin.last e then s () else 0, (mem_piSub_of _ _).2 fun i => ?_, ?_⟩
      · by_cases hi : i = Fin.last e
        · simp only [hi, if_true]; exact hs
        · simp only [hi, if_false]; exact zeroS
      · rw [actT]; funext u; simp
  have ker : A ⊓ SubmoduleSystem.Sub.comap t ⊥ = B.map ι := by
    refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨hxA, hxt⟩ := hx
      have hxt' : arithmeticAction M.W t x = 0 := hxt
      rw [actT] at hxt'
      have hl : x (Fin.last e) = 0 := congrFun hxt' ()
      refine ⟨fun j => x (Fin.castSucc j), (mem_piSub_of _ _).2 fun j => (mem_piSub_of _ x).1 hxA _, ?_⟩
      funext i
      induction i using Fin.lastCases with
      | last => rw [actIl, hl]
      | cast j => rw [actIc]
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨(mem_piSub_of _ _).2 fun i => ?_, ?_⟩
      · induction i using Fin.lastCases with
        | last => rw [actIl]; exact zeroS
        | cast j => rw [actIc]; exact (mem_piSub_of _ y).1 hy j
      · change arithmeticAction M.W t (arithmeticAction M.W ι y) ∈ (⊥ : Submodule K (Unit → M.W))
        rw [actT, actIl]
        exact (Submodule.mem_bot K).2 rfl
  have inj : SubmoduleSystem.Sub.comap ι (⊥ : M.Sub (Fin (e + 1))) = ⊥ := by
    refine Subtype.ext (eq_bot_iff.2 fun y hy => ?_)
    have hy' : arithmeticAction M.W ι y = 0 := hy
    exact (Submodule.mem_bot K).2 (funext fun j => by rw [← actIc y j, hy']; rfl)
  have split := rankNull17 (M := M) t A
  rw [img, ker] at split
  have eqB : FiniteMassSubmoduleSystem.rank (B.map ι) = FiniteMassSubmoduleSystem.rank B := by
    unfold FiniteMassSubmoduleSystem.rank
    rw [relInj17_of inj]
  rw [split, eqB, add_comm]

/-- **Ours** [`SaturatedFamily.constEqZero`]: a constant family has finite degree (degree `0`): its graded pieces have
rank `e·rk S` (`piSucc17_of`), so every increment is `rk S`. -/
theorem constDeg17_of (S : M.Sub Unit) : (SaturatedFamily.const S).HasFiniteDegree := by
  have pow : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank ((SaturatedFamily.const S).b e) =
      e * FiniteMassSubmoduleSystem.rank S := fun e => by
    change FiniteMassSubmoduleSystem.rank (piSubspace fun _ : Fin e => S) = _
    induction e with
    | zero => rw [rank16_zero]; simp
    | succ e ih => rw [piSucc17_of, ih]; push_cast; ring
  have rk : (SaturatedFamily.const S).rank = FiniteMassSubmoduleSystem.rank S := by
    unfold SaturatedFamily.rank
    have : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank ((SaturatedFamily.const S).b (e + 1)) -
        FiniteMassSubmoduleSystem.rank ((SaturatedFamily.const S).b e) = FiniteMassSubmoduleSystem.rank S := fun e => by
      rw [pow, pow]; push_cast; ring
    simp only [this, ciSup_const]
  refine ⟨0, Set.forall_mem_range.2 fun e => ?_⟩
  rw [rk, pow]
  simp

/-- **Ours** [`subTopUniqueLe`]: powers are monotone. -/
theorem piMono17_of {n : ℕ} {S T : M.Sub Unit} (h : S ≤ T) :
    (piSubspace fun _ : Fin n => S) ≤ piSubspace fun _ : Fin n => T := fun x hx =>
  (mem_piSub_of _ x).2 fun j => h ((mem_piSub_of _ x).1 hx j)

/-- **Ours**: the constant filtration of a finite-range datum, with the same step function as the release
`SaturatedFiltration.stepConst_2` but our proofs of its fields (finite degree `constDeg17_of`, left constancy
`leftConst17_of`, attained extremes `support_of` of round 14). -/
noncomputable def constF17 (y : M.F) (hy : (Set.range y.step).Finite) : SaturatedFiltration M where
  step a := SaturatedFamily.const (y.step a)
  fin := (hy.image SaturatedFamily.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := constDeg17_of _
  anti _ _ h _ := piMono17_of (y.anti h)
  left a := (leftConst17_of y hy a).imp fun _ h => ⟨h.1, fun s hs => congrArg _ (h.2 s hs)⟩
  low := (OwnAbc.S07R16Density.support_of y hy).elim fun R h => ⟨-R, congrArg _ (h.2.low _ le_rfl)⟩
  high := (OwnAbc.S07R16Density.support_of y hy).elim fun R h => ⟨R + 1, congrArg _ (h.2.high _ (by linarith))⟩

variable (M) in
/-- `ConstLim` for our constant filtration. -/
def ConstLim17 : Prop := ∀ (c : SaturatedFiltration M) (y : M.F) (hy : (Set.range y.step).Finite),
  Tendsto (fun s : OnePoint K => conePairing y (c.fiber (homogeneousCoords s))) cofinite (𝓝 ((constF17 y hy).valEq c))

variable (M) in
/-- `ConstGram` for our constant filtration. -/
def ConstGram17 : Prop := ∀ (c : SaturatedFiltration M) (y : M.F) (hy : (Set.range y.step).Finite)
  {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ),
  (q : ℝ) * (constF17 y hy).valEq c ≤ conePairing (subInProof_42 fun _ : Fin q => y) (c.supportMemIdeal g hg q)

/-- **Ours** [`SaturatedFiltration.tendstoGtMatrix_21`]: as `constLim_of`, for `constF17` (its fibres are `y`
stepwise by `ConstFibre`). -/
theorem constLim17_of (lcU : LayerCake (M.Sub Unit)) (tpU : TopPair (M.Sub Unit))
    (ospU : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (fm : FibreMono M) (cf : ConstFibre M) (fr : FibreRank M)
    (mrl : MeetRankLim M) : ConstLim17 M := by
  intro c y hy
  have h := fibreLim_of lcU tpU ospU cb ml br fm cf fr mrl (constF17 y hy) c
  have e : ∀ p : K × K, (constF17 y hy).fiber p = y := fun p => lext16_of (funext fun a => cf (y.step a) p)
  simpa only [e] using h

/-- **Ours**: as `constGram_of`, for `constF17` (its jets are the constant jets stepwise by `JetConstPi`). -/
theorem constGram17_of (lc : ∀ q : ℕ, LayerCake (M.Sub (Fin q))) (tp : ∀ q : ℕ, TopPair (M.Sub (Fin q)))
    (osp : OneStepPair M) (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (jr : JetRank M) (jt : JetTop M)
    (jcp : JetConstPi M) : ConstGram17 M := by
  intro c y hy g hg q
  have mtv : MonoTopVal (fun 𝔟 : SaturatedFamily M => 𝔟.supportMemIdeal g q) (q : ℝ) :=
    ⟨(jr hg q).2, jt hg q, (jr hg q).1⟩
  have h := mtvGramLe_of mtv (lc q) (tp q) (osp q) cb ml br
    (c := constF17 y hy) (c' := c)
    (x := (constF17 y hy).supportMemIdeal g hg q) (y := c.supportMemIdeal g hg q)
    (fun _ => rfl) fun _ => rfl
  have e : (constF17 y hy).supportMemIdeal g hg q = subInProof_42 fun _ : Fin q => y :=
    lext16_of (funext fun a => jcp (y.step a) hg q)
  rwa [e] at h

/-- **Ours** [`SaturatedFiltration.matrixBound_7`-type, round 14's `jetGeneric_of`] with our constant filtration. -/
theorem jetGeneric17_of (dense : DenseFin (M.Sub Unit)) (cl : ConstLim17 M) (cg : ConstGram17 M) (cs : FibreCS M)
    (cjd : ConstJetDist M) (quad : Quad M) : JetGeneric M := by
  intro c g hg z r hr q
  set S := c.supportMemIdeal g hg q
  set C := (q : ℝ) * √(c.valEq c) + radius S * √q
  have hC : 0 ≤ C := add_nonneg (mul_nonneg q.cast_nonneg (Real.sqrt_nonneg _))
    (mul_nonneg (radius_nonneg_of _) (Real.sqrt_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hCδ : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  set δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 (dense z) δ hδ
  have hy' : (Set.range y.step).Finite := hy
  have h₁ : r - (constF17 y hy').valEq c ≤ √(c.valEq c) * δ :=
    le_of_tendsto' (hr.sub (cl c y hy')) fun s =>
      (cs c z y s).trans (mul_le_mul_of_nonneg_left hyd.le (Real.sqrt_nonneg _))
  have h₂ := cg c y hy' hg q
  have h₃ := pairLip_of quad q S (subInProof_42 fun _ : Fin q => y) (subInProof_42 fun _ : Fin q => z)
  have h₄ : radius S * dist (subInProof_42 fun _ : Fin q => y) (subInProof_42 fun _ : Fin q => z) ≤
      radius S * (√q * δ) := by
    rw [dist_comm] at hyd
    exact mul_le_mul_of_nonneg_left ((cjd y z q).trans (mul_le_mul_of_nonneg_left hyd.le (Real.sqrt_nonneg _)))
      (radius_nonneg_of _)
  have h₅ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  have h₅' := mul_sub (q : ℝ) r ((constF17 y hy').valEq c)
  rw [pairing_comm_of (subInProof_42 fun _ : Fin q => y)] at h₂
  have h₆ := (le_abs_self _).trans (h₃.trans h₄)
  have eC : C * δ = (q : ℝ) * (√(c.valEq c) * δ) + radius S * (√q * δ) := by simp only [C]; ring
  linarith

end OwnConst17
end OwnAbc.S07R24Port


/-! # Round 24 (a): our own jet filtration

The release jet filtration `SaturatedFiltration.supportMemIdeal c g hg q` (a ↦ `S_q(c(a))`) is built by
`IsL2Filtration.toL2Filtration` from `SaturatedFiltration.stepGt_21`, whose proof cites the release constant-jet chain
`SaturatedFamily.constIdentity` (← `ComapEqTruncTheory.constIdentity`, `ValInjValAddNatTheory.*`) and
`iSupMonoSubmoduleSystemLe_2`. `jetF` below has the same step function and our own field proofs:
* antitone: jets are monotone in the family (`jetMono13_of`, round 13, Mathlib only);
* left-constant: the structure field `c.left`;
* `⊤` attained: the jets of `const ⊤` are `⊤` (`jetTop16_of`: only the `e = q` term of the supremum);
* `⊥` attained: the jets of `const ⊥` have value `q·rk(const ⊥) = 0` (`JetRank` + `botRank16_of`), hence are `⊥`;
* the generic step-function constructor `IsL2Filtration.lowInt` is a hypothesis (`LowInt`).
It agrees with the release filtration by `rfl` (`jetF_eq`). The statements `QLim`, `JetGram`, `JetNorm`, `FiltLim`,
`FiltLayer`, `JetGeneric`, `ConstGram` are restated over it (suffix `J`), and every layer from them to the consumers
is re-elaborated on them (`*J_of`), so that no closure below the consumers names the release jet filtration.
-/
namespace OwnAbc.S07R24Defs
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms
  RealValuedLattice
open OwnAbc.S07R16Meet OwnAbc.S07R16Gram

section JetF
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- The generic constructor of an L² filtration from a step function [`IsL2Filtration.lowInt`]: an antitone,
left-locally-constant `f : ℝ → L` attaining `⊤` and `⊥` is an L² filtration. -/
def LowInt : Prop := ∀ {L : Type} [CompleteRankLattice L] {f : ℝ → L}, Antitone f →
  (∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) → (∃ a, f a = ⊤) → (∃ a, f a = ⊥) → IsL2Filtration f

variable (M) in
/-- The two inputs of our jet filtration: the generic constructor and the jet rank (round 8's `JetRank`, already a leaf
of every consumer). -/
structure JetFacts : Prop where
  lowInt : LowInt
  jetRank : JetRank M

/-- **Ours** [`SaturatedFamily.iSupMonoSubmoduleSystemLe_2` along `c.anti`]: the jet step function is antitone. -/
theorem jetAnti (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    Antitone fun a => (c.step a).supportMemIdeal g q := fun _ _ h => jetMono13_of g q (c.anti h)

/-- **Ours** (the structure field `left`): the jet step function is locally constant on the left. -/
theorem jetLeft (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, (c.step s).supportMemIdeal g q = (c.step a).supportMemIdeal g q :=
  (c.left a).imp fun _ h => ⟨h.1, fun s hs => by rw [h.2 s hs]⟩

/-- **Ours** [`SaturatedFamily.constIdentity` + `subEqTop` at `⊤`]: the jet step function attains `⊤`. -/
theorem jetLow (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    ∃ a, (c.step a).supportMemIdeal g q = ⊤ :=
  c.low.imp fun _ h => by rw [h]; exact jetTop16_of q

/-- **Ours** [`SaturatedFamily.constIdentity` + `subEqBot_6` at `⊥`]: the jet step function attains `⊥` — the jets of
`const ⊥` have value `q·rk(const ⊥) = q·0`. -/
theorem jetHigh (jr : JetRank M) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (q : ℕ) : ∃ a, (c.step a).supportMemIdeal g q = ⊥ := by
  have br : (SaturatedFamily.const (⊥ : M.Sub Unit)).rank = 0 := botRank16_of piBot16_of
  exact c.high.imp fun _ h => by rw [h]; exact botOfVal_of (by rw [(jr hg q).1, br, mul_zero])

/-- **Our jet filtration** `a ↦ S_q(c(a))` [`SaturatedFiltration.supportMemIdeal`], with our field proofs. -/
noncomputable def jetF (J : JetFacts M) (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (q : ℕ) : L2Filtration (M.Sub (Fin q)) :=
  (J.lowInt (jetAnti c g q) (jetLeft c g q) (jetLow c g q) (jetHigh J.jetRank c hg q)).toL2Filtration

/-- **Agreement** with the release jet filtration (same step function; the field proofs are irrelevant). -/
theorem jetF_eq (J : JetFacts M) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (q : ℕ) : jetF J c g hg q = c.supportMemIdeal g hg q := rfl

theorem jetF_step (J : JetFacts M) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (q : ℕ) (a : ℝ) : (jetF J c g hg q).step a = (c.step a).supportMemIdeal g q := rfl

/-- The jet difference quotient on our filtration [`SaturatedFiltration.botValBotGt`]. -/
noncomputable def botValJ (J : JetFacts M) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (z z' : M.F) (q : ℕ) : ℝ :=
  conePairing (subInProof_25 z' q) (jetF J c g hg q) - conePairing (subInProof_25 z q) (jetF J c g hg q)

theorem botValJ_eq (J : JetFacts M) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (z z' : M.F) (q : ℕ) : botValJ J c hg z z' q = c.botValBotGt hg z z' q := rfl

end JetF

/-! ## The statements on our jet filtration -/
section JetDefs
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- `QLim` [`SaturatedFiltration.tendstoGtAtTop_33`] on `jetF`. -/
def QLimJ (J : JetFacts M) : Prop :=
  ∀ (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F),
    Tendsto (fun q : ℕ => botValJ J c hg z z' q / q) atTop (𝓝 (c.isIntegralToSubring g z' - c.isIntegralToSubring g z))

/-- `JetGram` [`SaturatedFiltration.powEqMul_10`, `mulLeMatrix_7`] on `jetF`. -/
def JetGramJ (J : JetFacts M) : Prop :=
  ∀ {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c c' : SaturatedFiltration M) (q : ℕ),
    radius (jetF J c g hg q) ^ 2 = q * c.limUnderCofinite c ∧
      q * c.limUnderCofinite c' ≤ conePairing (jetF J c g hg q) (jetF J c' g hg q)

/-- `JetNorm` [`SaturatedFiltration.powEqMul_10`] on `jetF`. -/
def JetNormJ (J : JetFacts M) : Prop := ∀ {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : SaturatedFiltration M)
  (q : ℕ), radius (jetF J c g hg q) ^ 2 = q * c.limUnderCofinite c

/-- `FiltLim` [`SaturatedFiltration.tendstoGtMatrix_2`] on `jetF`. -/
def FiltLimJ (J : JetFacts M) : Prop := ∀ (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
  (z : M.F), Tendsto (fun q : ℕ => (conePairing (subInProof_25 z q) (jetF J c g hg q) -
    conePairing (subInProof_25 (0 : M.F) q) (jetF J c g hg q)) / q) atTop (𝓝 (c.isIntegralToSubring g z))

/-- `FiltLayer` [`SaturatedFiltration.integrableEqStep_2`] on `jetF`. -/
def FiltLayerJ (J : JetFacts M) : Prop := ∀ (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K}
  (hg : g.det ≠ 0) (z : M.F) (q : ℕ),
  Integrable (fun a => (c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0) ∧
  conePairing (subInProof_25 z q) (jetF J c g hg q) - conePairing (subInProof_25 (0 : M.F) q) (jetF J c g hg q) =
    ∫ a, ((c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0)

/-- `JetGeneric` [`SaturatedFiltration.mulLeMatrix_5`] on `jetF`. -/
def JetGenericJ (J : JetFacts M) : Prop := ∀ (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K}
  (hg : g.det ≠ 0) {z : M.F} {r : ℝ},
  Tendsto (fun s : OnePoint K => conePairing z (c.fiber (homogeneousCoords s))) cofinite (𝓝 r) →
    ∀ q : ℕ, (q : ℝ) * r ≤ conePairing (jetF J c g hg q) (subInProof_42 fun _ : Fin q => z)

/-- `ConstGram` (round 17's `ConstGram17`, on our constant filtration `constF17`) on `jetF`. -/
def ConstGramJ (J : JetFacts M) : Prop := ∀ (c : SaturatedFiltration M) (y : M.F) (hy : (Set.range y.step).Finite)
  {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ),
  (q : ℝ) * (OwnAbc.S07R24Port.constF17 y hy).valEq c ≤
    conePairing (subInProof_42 fun _ : Fin q => y) (jetF J c g hg q)

/-- `ConstFilt`'s jet half [`SaturatedFiltration.stepConstIdentity`] for `constF17` on `jetF`. -/
def ConstJetJ (J : JetFacts M) : Prop := ∀ (y : M.F) (hy : (Set.range y.step).Finite)
  {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ),
  jetF J (OwnAbc.S07R24Port.constF17 y hy) g hg q = subInProof_42 fun _ : Fin q => y

end JetDefs

/-! ## The layers, re-elaborated on `jetF` (proofs as in rounds 14–17) -/
section JetLayers
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`SaturatedFiltration.tendstoGtAtTop_33`], round 14's `qLim_of` on `jetF`. -/
theorem qLimJ_of (J : JetFacts M) (lim : FiltLimJ J) : QLimJ J := by
  intro c g hg z z'
  refine ((lim c hg z').sub (lim c hg z)).congr fun q => ?_
  simp only [botValJ]
  ring

/-- **Ours** [`SaturatedFiltration.integrableEqStep_2`], round 14's `filtLayer_of` on `jetF`. -/
theorem filtLayerJ_of (J : JetFacts M) (lc : ∀ q : ℕ, LayerCake (M.Sub (Fin q))) (cj : ConstJetTB M) (jt : JetTop M)
    (tp : ∀ q : ℕ, TopPair (M.Sub (Fin q))) : FiltLayerJ J := by
  intro c g hg z q
  have mean : (subInProof_25 z q).firstMoment - (subInProof_25 (0 : M.F) q).firstMoment = z.firstMoment * q := by
    have h := (cj hg z q).1
    rw [SaturatedFamily.matrixInProof_209, jt hg, pairing_comm_of (subInProof_25 z q),
      pairing_comm_of (subInProof_25 0 q), tp, tp] at h
    exact h
  have e : ∀ a, ((c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0) =
      (conePairing (L2Filtration.ofLatticeElement ((jetF J c g hg q).step a)) (subInProof_25 z q) -
          if a ≤ 0 then (subInProof_25 z q).firstMoment else 0) -
        (conePairing (L2Filtration.ofLatticeElement ((jetF J c g hg q).step a)) (subInProof_25 0 q) -
          if a ≤ 0 then (subInProof_25 (0 : M.F) q).firstMoment else 0) := by
    intro a
    rw [SaturatedFamily.matrixInProof_209, pairing_comm_of (subInProof_25 z q), pairing_comm_of (subInProof_25 0 q),
      ← mean]
    change _ = conePairing (L2Filtration.ofLatticeElement ((c.step a).supportMemIdeal g q)) _ - _ -
      (conePairing (L2Filtration.ofLatticeElement ((c.step a).supportMemIdeal g q)) _ - _)
    split_ifs <;> ring
  simp only [e]
  have l₁ := lc q (jetF J c g hg q) (subInProof_25 z q)
  have l₀ := lc q (jetF J c g hg q) (subInProof_25 0 q)
  refine ⟨l₁.1.sub l₀.1, ?_⟩
  rw [integral_sub l₁.1 l₀.1, ← l₁.2, ← l₀.2, pairing_comm_of (subInProof_25 z q), pairing_comm_of (subInProof_25 0 q)]

/-- **Ours** [`SaturatedFiltration.tendstoGtMatrix_2`], round 14's `filtLim_of` on `jetF`. -/
theorem filtLimJ_of (J : JetFacts M) (layer : FiltLayerJ J) (lim : FamQLim M) (quad : Quad M) (scale : Scale M)
    (pair : OneStepPair M) (jet : JetRank M) (rk : RankLeMass M) (cj : ConstJetTB M) (cb : ConstBounds M) :
    FiltLimJ J := by
  intro c g hg z
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have e : c.isIntegralToSubring g z =
      ∫ a, ((c.step a).isIntegralToSubring g z - if a ≤ 0 then z.firstMoment else 0) :=
    (integral_congr_ae (iteSub14_ae (fun a => (c.step a).isIntegralToSubring g z) z.firstMoment)).symm
  have div : ∀ q : ℕ, 0 < q → ∀ a, ((c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0) / q =
      (c.step a).matrixInProof_209 g z q / q - if a ≤ 0 then z.firstMoment else 0 := fun q hq a => by
    rw [sub_div, ite_div, zero_div, mul_div_cancel_right₀ _ (by positivity)]
  have top : ∀ a, a < lo → c.step a = SaturatedFamily.const ⊤ := fun a h => le_antisymm (cb _).1 (hlo ▸ c.anti h.le)
  have bot : ∀ a, hi < a → c.step a = SaturatedFamily.const ⊥ := fun a h => le_antisymm (hhi ▸ c.anti h.le) (cb _).2
  have zero0 : ∀ (𝔟 : SaturatedFamily M) (q : ℕ), 𝔟.matrixInProof_209 g 0 q = 0 := fun 𝔟 q => sub_self _
  have conv : Tendsto (fun q : ℕ => ∫ a, ((c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0) / q)
      atTop (𝓝 (c.isIntegralToSubring g z)) := by
    rw [e]
    refine tendsto_integral_filter_of_dominated_convergence
      ((Set.Icc (min lo 0) (max hi 1)).indicator fun _ => √M.mass * radius z + |z.firstMoment|)
      (.of_forall fun q => ((layer c hg z q).1.div_const _).aestronglyMeasurable) ?_
      ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (.of_forall fun a => ?_)
    · filter_upwards [eventually_gt_atTop 0] with q hq
      refine .of_forall fun a => ?_
      by_cases ha : a ∈ Set.Icc (min lo 0) (max hi 1)
      · have b := jetLip_of quad scale pair jet hg (c.step a) z 0 q
        rw [zero0, zero_div, sub_zero] at b
        rw [div q hq, Set.indicator_of_mem ha, Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add (b.trans ?_) (by split_ifs <;> simp))
        exact mul_le_mul (Real.sqrt_le_sqrt (rk _)) le_rfl dist_nonneg (Real.sqrt_nonneg _)
      · rw [Set.indicator_of_notMem ha, norm_le_zero_iff, div_eq_zero_iff]
        left
        rcases not_and_or.1 ha with h | h
        · rw [not_le, lt_min_iff] at h
          rw [top a h.1, (cj hg z q).1, if_pos h.2.le, sub_self]
        · rw [not_le, max_lt_iff] at h
          rw [bot a h.1, (cj hg z q).2, if_neg (by linarith [h.2]), sub_self]
    · refine ((lim (c.step a) hg z).sub_const _).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with q hq using (div q hq a).symm
  refine conv.congr fun q => ?_
  rw [integral_div, ← (layer c hg z q).2]

/-- **Ours** [`SaturatedFiltration.powEqMul_10`], round 15's `jetNorm_of` on `jetF`. -/
theorem jetNormJ_of (J : JetFacts M) (lc : ∀ q : ℕ, LayerCake (M.Sub (Fin q))) (lcU : LayerCake (M.Sub Unit))
    (tp : ∀ q : ℕ, TopPair (M.Sub (Fin q))) (tpU : TopPair (M.Sub Unit)) (osp : OneStepPair M)
    (ospU : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (fm : FibreMono M) (cf : ConstFibre M) (fr : FibreRank M)
    (mrl : MeetRankLim M) (jr : JetRank M) (jt : JetTop M) : JetNormJ J := by
  intro g hg c q
  have mtv : MonoTopVal (fun 𝔟 : SaturatedFamily M => 𝔟.supportMemIdeal g q) (q : ℝ) :=
    ⟨(jr hg q).2, jt hg q, (jr hg q).1⟩
  rw [limEq_of lcU tpU ospU cb ml br fm cf fr mrl]
  exact (mtvGramEq_of mtv (lc q) (tp q) (osp q) ml (x := jetF J c g hg q) fun _ => rfl).symm

/-- **Ours** [`SaturatedFiltration.mulLeMatrix_7` + `powEqMul_10`], round 15's `jetGram_of` on `jetF`. -/
theorem jetGramJ_of (J : JetFacts M) (lc : ∀ q : ℕ, LayerCake (M.Sub (Fin q))) (lcU : LayerCake (M.Sub Unit))
    (tp : ∀ q : ℕ, TopPair (M.Sub (Fin q))) (tpU : TopPair (M.Sub Unit)) (osp : OneStepPair M)
    (ospU : ∀ S T : M.Sub Unit, conePairing (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T) = val (S ⊓ T))
    (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (fm : FibreMono M) (cf : ConstFibre M) (fr : FibreRank M)
    (mrl : MeetRankLim M) (jr : JetRank M) (jt : JetTop M) : JetGramJ J := by
  intro g hg c c' q
  have mtv : MonoTopVal (fun 𝔟 : SaturatedFamily M => 𝔟.supportMemIdeal g q) (q : ℝ) :=
    ⟨(jr hg q).2, jt hg q, (jr hg q).1⟩
  refine ⟨jetNormJ_of J lc lcU tp tpU osp ospU cb ml br fm cf fr mrl jr jt hg c q, ?_⟩
  rw [limEq_of lcU tpU ospU cb ml br fm cf fr mrl]
  exact mtvGramLe_of mtv (lc q) (tp q) (osp q) cb ml br (x := jetF J c g hg q) (y := jetF J c' g hg q)
    (fun _ => rfl) fun _ => rfl

/-- **Ours** [`SaturatedFiltration.stepConstIdentity`] for `constF17`: its jets are the constant jets, stepwise by
`JetConstPi`. -/
theorem constJetJ_of (J : JetFacts M) (jcp : JetConstPi M) : ConstJetJ J := fun y hy {_} hg q =>
  lext16_of (funext fun a => jcp (y.step a) hg q)

/-- **Ours**: round 17's `constGram17_of` on `jetF`. -/
theorem constGramJ_of (J : JetFacts M) (lc : ∀ q : ℕ, LayerCake (M.Sub (Fin q))) (tp : ∀ q : ℕ, TopPair (M.Sub (Fin q)))
    (osp : OneStepPair M) (cb : ConstBounds M) (ml : MeetLat M) (br : BotRank M) (jr : JetRank M) (jt : JetTop M)
    (cjj : ConstJetJ J) : ConstGramJ J := by
  intro c y hy g hg q
  have mtv : MonoTopVal (fun 𝔟 : SaturatedFamily M => 𝔟.supportMemIdeal g q) (q : ℝ) :=
    ⟨(jr hg q).2, jt hg q, (jr hg q).1⟩
  have h := mtvGramLe_of mtv (lc q) (tp q) (osp q) cb ml br
    (c := OwnAbc.S07R24Port.constF17 y hy) (c' := c)
    (x := jetF J (OwnAbc.S07R24Port.constF17 y hy) g hg q) (y := jetF J c g hg q)
    (fun _ => rfl) fun _ => rfl
  rwa [cjj y hy hg q] at h

/-- **Ours** [`SaturatedFiltration.mulLeMatrix_5`], round 17's `jetGeneric17_of` on `jetF`. -/
theorem jetGenericJ_of (J : JetFacts M) (dense : DenseFin (M.Sub Unit)) (cl : OwnAbc.S07R24Port.ConstLim17 M)
    (cg : ConstGramJ J) (cs : FibreCS M) (cjd : ConstJetDist M) (quad : Quad M) : JetGenericJ J := by
  intro c g hg z r hr q
  set S := jetF J c g hg q
  set C := (q : ℝ) * √(c.valEq c) + radius S * √q
  have hC : 0 ≤ C := add_nonneg (mul_nonneg q.cast_nonneg (Real.sqrt_nonneg _))
    (mul_nonneg (radius_nonneg_of _) (Real.sqrt_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hCδ : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  set δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 (dense z) δ hδ
  have hy' : (Set.range y.step).Finite := hy
  have h₁ : r - (OwnAbc.S07R24Port.constF17 y hy').valEq c ≤ √(c.valEq c) * δ :=
    le_of_tendsto' (hr.sub (cl c y hy')) fun s =>
      (cs c z y s).trans (mul_le_mul_of_nonneg_left hyd.le (Real.sqrt_nonneg _))
  have h₂ := cg c y hy' hg q
  have h₃ := pairLip_of quad q S (subInProof_42 fun _ : Fin q => y) (subInProof_42 fun _ : Fin q => z)
  have h₄ : radius S * dist (subInProof_42 fun _ : Fin q => y) (subInProof_42 fun _ : Fin q => z) ≤
      radius S * (√q * δ) := by
    rw [dist_comm] at hyd
    exact mul_le_mul_of_nonneg_left ((cjd y z q).trans (mul_le_mul_of_nonneg_left hyd.le (Real.sqrt_nonneg _)))
      (radius_nonneg_of _)
  have h₅ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  have h₅' := mul_sub (q : ℝ) r ((OwnAbc.S07R24Port.constF17 y hy').valEq c)
  rw [pairing_comm_of (subInProof_42 fun _ : Fin q => y)] at h₂
  have h₆ := (le_abs_self _).trans (h₃.trans h₄)
  have eC : C * δ = (q : ℝ) * (√(c.valEq c) * δ) + radius S * (√q * δ) := by simp only [C]; ring
  linarith

/-- **Ours** [release private `SaturatedFiltration.distLeMul_61`], round 14's `jetDist_of` on `jetF`. -/
theorem jetDistJ_of (J : JetFacts M) (gram : JetGramJ J) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (c c' : SaturatedFiltration M) (q : ℕ) : dist (jetF J c g hg q) (jetF J c' g hg q) ≤ √q * c.matrixStep c' := by
  unfold SaturatedFiltration.matrixStep
  rw [← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_of, (gram hg c c' q).1, (gram hg c' c q).1]
  nlinarith [(gram hg c c' q).2]

/-- **Ours** [`SaturatedFiltration.subLeDist_7`], round 14's `satMixed_of` on `jetF`. -/
theorem satMixedJ_of (J : JetFacts M) (lim : QLimJ J) (quad : Quad M) (scale : Scale M) (gram : JetGramJ J)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c c' : SaturatedFiltration M) (z z' : M.F) :
    (c.isIntegralToSubring g z - c.isIntegralToSubring g z') - (c'.isIntegralToSubring g z - c'.isIntegralToSubring g z') ≤
      dist z z' * c.matrixStep c' := by
  have lu : Tendsto (fun q : ℕ => (botValJ J c hg z' z q - botValJ J c' hg z' z q) / q) atTop
      (𝓝 ((c.isIntegralToSubring g z - c.isIntegralToSubring g z') - (c'.isIntegralToSubring g z - c'.isIntegralToSubring g z'))) := by
    simpa only [sub_div] using (lim c hg z' z).sub (lim c' hg z' z)
  have lv : Tendsto (fun q : ℕ => (q : ℝ) * (dist z z' * c.matrixStep c') / q) atTop (𝓝 (dist z z' * c.matrixStep c')) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    rw [mul_div_cancel_left₀ _ (by positivity)]
  refine le_of_tendsto_of_tendsto' lu lv fun q => div_le_div_of_nonneg_right ?_ q.cast_nonneg
  have h := quad q (subInProof_25 z q) (subInProof_25 z' q) (jetF J c g hg q) (jetF J c' g hg q)
  have d := jetDistJ_of J gram hg c c' q
  have sq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt q.cast_nonneg
  rw [scale] at h
  have hz : 0 ≤ √(q : ℝ) * dist z z' := mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
  have := h.trans (mul_le_mul_of_nonneg_left d hz)
  have e : √(q : ℝ) * dist z z' * (√(q : ℝ) * c.matrixStep c') = q * (dist z z' * c.matrixStep c') := by
    linear_combination (dist z z' * c.matrixStep c') * sq
  simp only [botValJ]
  linarith

/-- **Ours** [`SaturatedFiltration.subLeDist`], round 14's `satLeftG_of` on `jetF`. -/
theorem satLeftGJ_of (J : JetFacts M) (lim : QLimJ J) (quad : Quad M) (scale : Scale M) (gram : JetNormJ J)
    (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    c.isIntegralToSubring g z - c.isIntegralToSubring g z' ≤ dist z z' * √(c.limUnderCofinite c) := by
  refine le_of_tendsto_of_tendsto' (lim c hg z' z) (qdiv14_of _) fun q => div_le_div_of_nonneg_right ?_ q.cast_nonneg
  have h := pairLip_of quad q (jetF J c g hg q) (subInProof_25 z q) (subInProof_25 z' q)
  have rad : radius (jetF J c g hg q) = √q * √(c.limUnderCofinite c) := by
    rw [← Real.sqrt_mul q.cast_nonneg, ← gram hg c q, Real.sqrt_sq (radius_nonneg_of _)]
  rw [rad, scale] at h
  have e : √(q : ℝ) * √(c.limUnderCofinite c) * (√q * dist z z') = q * (dist z z' * √(c.limUnderCofinite c)) := by
    linear_combination (dist z z' * √(c.limUnderCofinite c)) * Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) q)
  rw [e] at h
  simp only [botValJ]
  rw [pairing_comm_of (subInProof_25 z q), pairing_comm_of (subInProof_25 z' q)]
  exact (le_abs_self _).trans h

theorem satLeftJ_of (J : JetFacts M) (lim : QLimJ J) (quad : Quad M) (scale : Scale M) (gram : JetNormJ J)
    (det : ToZeroDet K) : SatLeft M := fun t c z z' => satLeftGJ_of J lim quad scale gram c (det t) z z'

theorem satMixedT_of (J : JetFacts M) (lim : QLimJ J) (quad : Quad M) (scale : Scale M) (gram : JetGramJ J)
    (det : ToZeroDet K) : SatMixed M := fun t c c' z z' => satMixedJ_of J lim quad scale gram (det t) c c' z z'

/-- **Ours** [`SaturatedFiltration.addBound_8`], round 14's `satSuperG_of` on `jetF`. -/
theorem satSuperGJ_of (J : JetFacts M) (lim : QLimJ J) (sup : JetSuper M) (box : JetBox M) (gen : JetGenericJ J)
    (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') := by
  refine le_sub_iff_add_le'.1 (le_of_tendsto_of_tendsto' (qdiv14_of r) (lim c hg z (z ⊞₂ z'))
    fun q => div_le_div_of_nonneg_right ?_ q.cast_nonneg)
  have h := sup q (jetF J c g hg q) (subInProof_25 z q) (subInProof_42 fun _ : Fin q => z')
  have h2 := gen c hg hr q
  simp only [botValJ]
  rw [box, pairing_comm_of (subInProof_25 z q ⊞₂ subInProof_42 fun _ : Fin q => z'), pairing_comm_of (subInProof_25 z q)]
  linarith

theorem satSuperJ_of (J : JetFacts M) (lim : QLimJ J) (sup : JetSuper M) (box : JetBox M) (gen : JetGenericJ J)
    (det : ToZeroDet K) : SatSuper M := fun t c z z' _ hr => satSuperGJ_of J lim sup box gen c (det t) z z' hr

end JetLayers
end OwnAbc.S07R24Defs


/-! # Round 24 (a): composites and consumers

`*_m24`: the two round-17 files merged — round 17 (Eval)'s leaves (`EvalSplit` outright, `RankNull`/`SupVal`, the
family-level `FibLim` leaves, our constant filtration `constF17`, `JetConstPi` modulo `SymInv`) together with round 17
(Cone)'s CAT(0) cone leaves, `JetUpper`, `ConePairCof`, cone Cauchy–Schwarz and density; the **release** jet filtration.
`*_j24`: the same leaves, with **our** jet filtration `jetF` (the only difference). -/
namespace OwnAbc.S07R24Defs
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms
  RealValuedLattice
open OwnAbc.S07R16Meet OwnAbc.S07R16Gram OwnAbc.S07R24Port

section Comp24
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- Release leaf for `SymInv` [`BinaryForms.matrixNeZero_2`]. -/
theorem symInv_imported : SymInv K := fun {g} hg e =>
  ⟨(symPowMatrix g e)⁻¹, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (matrixNeZero_2 hg e))⟩
/-- Release leaf for `LowInt` [`IsL2Filtration.lowInt`]. -/
theorem lowInt_imported : LowInt := fun anti left low high => IsL2Filtration.lowInt anti left low high

/-! ### The merged leaves -/
theorem jetConstPi_m24 : JetConstPi M := jetConstPi17_of symInv_imported
theorem famLeaves_m24 : FamQLim M ∧ Quad M ∧ Scale M ∧ OneStepPair M ∧ JetRank M :=
  famLeaves13_of jetFilt_imported (fun _ _ _ s t C => comap_comap_of s t C)
    symInter_of rankMapLe_imported stdTrunc13_of (stdMono13_of polyMulComp_imported satMulLe_imported)
    supVal17 (kerSplit13_of rankNull17 projFormula_imported) satDiv_of hilbSlope_imported
    (stdMulInto13_of polyMulComp_imported satMulLe_imported) mapLeIff_imported eqOfLeRank_imported
    truncNullity_imported projFormula_imported comapMono_imported truncPi13_of shiftPi13_of
    (mulRank13_of rankNull17) rankZero_imported (fun _ _ => sqIntL_imported)
    (fun _ => momDist_imported) (fun _ => momZero_imported) (fun _ => momDil_imported)
    (fun _ _ => infSupDir_imported) (fun _ _ => rankMono_imported) (fun _ => rankAnti_imported)
    (fun _ _ => jointFinite_imported) (fun _ _ => jointQuad_imported) (fun _ _ => quadUnique_imported)
    (fun _ => momFst_imported) (fun _ => momSnd_imported) (fun _ _ => jointL2_imported)
    (fun _ _ => distJoint_imported) (fun _ _ => jointDiag_imported) (fun _ _ => rankUniv_imported)
    (fun _ _ => rankFinite_imported) piRank_imported jetMono13_of
theorem famQLim_m24 : FamQLim M := famLeaves_m24.1
theorem quad_m24 : Quad M := famLeaves_m24.2.1
theorem scale_m24 : Scale M := famLeaves_m24.2.2.1
theorem oneStepPair_m24 : OneStepPair M := famLeaves_m24.2.2.2.1
theorem jetRank_m24 : JetRank M := famLeaves_m24.2.2.2.2
theorem compat_m24 : ∀ (s : OnePoint K) (z : M.F), GenCompat Λ M s z :=
  subLeGen_r13_of pullFin_imported pullFib_imported pullBnd_imported pullLen_imported lenSum_of pullRank_imported
    (pullSplit13_of selRank_imported piSum_imported) jetFilt_imported (fun _ _ _ s t C => comap_comap_of s t C)
    symInter_of rankMapLe_imported stdTrunc13_of (stdMono13_of polyMulComp_imported satMulLe_imported)
    supVal17 (kerSplit13_of rankNull17 projFormula_imported) satDiv_of hilbSlope_imported
    (stdMulInto13_of polyMulComp_imported satMulLe_imported) mapLeIff_imported eqOfLeRank_imported
    truncNullity_imported projFormula_imported comapMono_imported truncPi13_of shiftPi13_of
    (mulRank13_of rankNull17) rankZero_imported (fun _ _ => sqIntL_imported)
    (fun _ => momDist_imported) (fun _ => momZero_imported) (fun _ => momDil_imported)
    (fun _ _ => infSupDir_imported) (fun _ _ => rankMono_imported) (fun _ => rankAnti_imported)
    (fun _ _ => jointFinite_imported) (fun _ _ => jointQuad_imported) (fun _ _ => quadUnique_imported)
    (fun _ => momFst_imported) (fun _ => momSnd_imported) (fun _ _ => jointL2_imported)
    (fun _ _ => distJoint_imported) (fun _ _ => jointDiag_imported) (fun _ _ => rankUniv_imported)
    (fun _ _ => rankFinite_imported) piRank_imported jetMono13_of meetLe_of
    (genLattice13_of cofVal_imported gLBLim_imported cofMeet_imported finDegMeet_imported)
theorem interp0_m24 : Interp0 M := interp16_of evalSplit17 evalMul16_of
theorem fibreRank_m24 : FibreRank M := fibreRank16_of evalSplit17 supValU17
theorem meetRankLim_m24 : MeetRankLim M := meetRankLim_of interp0_m24 fibreRank_m24
theorem jetShiftW_m24 : JetShiftW M :=
  jetShiftW16_of (fun _ => shiftPairL_imported _) (fun _ => topPair_imported _) oneStepPair_m24 jetRank_m24
theorem jetInc_m24 : JetInc M := jetInc16_of jetIntForm_r11 jetIntegrable_r11 jetMono_r13
theorem botRank_m24 : BotRank M := botRank16_of piBot16_of
theorem fibLim_m24 : FibLim M :=
  fibLim17_of (layerCake_imported _) (topPair_imported _) ospU_imported constBounds17 meetLat17 botRank_m24
    fibreMono17 constFibre17 fibreRank_m24 meetRankLim_m24
theorem pairEq_m24 : PairEq Λ M := pairEq_of OwnAbc.S07R17Cone.conePairCof_r17 fibLim_m24
theorem cofLim_m24 : CofLim Λ M := cofLim_of OwnAbc.S07R17Cone.conePairCof_r17
theorem jetTop_m24 : JetTop M := fun _ q => jetTop16_of q
theorem constJetTB_m24 : ConstJetTB M :=
  constJetTB16_of piOfLat_imported piPair_imported (shiftPairL_imported _) (topPair_imported _) jetRank_m24
    botLatQ_imported
theorem constW_m24 : ConstW M := constW16_of famQLim_m24 constJetTB_m24
theorem fibreCS_m24 : FibreCS M :=
  fibreCS_of (layerCake_imported _) (topPair_imported _) ospU_imported meetLat17 fibreMono17
    constFibre17 fibreRank_m24 OwnAbc.S07R17Cone.csL_r17
theorem constLim_m24 : ConstLim17 M :=
  constLim17_of (layerCake_imported _) (topPair_imported _) ospU_imported constBounds17 meetLat17
    botRank_m24 fibreMono17 constFibre17 fibreRank_m24 meetRankLim_m24
theorem rescale_m24 : Rescale Λ M :=
  rescale_of compat_m24 genTop_imported constW_m24 constBounds17 toZeroDet_of
theorem satUpper_m24 : SatUpper M :=
  satUpper_of (famUpper_of famQLim_m24 OwnAbc.S07R17Cone.jetUpper_r17) (layerCake_imported _) constW_m24
    constBounds17 toZeroDet_of
theorem finUpper_m24 : FinUpper Λ M :=
  finUpper_of rescale_m24 satUpper_m24
    (fun c f s => (LeOfTendstoOfTendstoSqueezeZeroTheory.negOneSmulNegNeZeroEq c _).trans
      (SaturatedFiltration.matrixTendstoNhdsUniqueEq c f s).symm)
    fun a x y => RadialMetricAction.matrixIdentity_4 a x y
theorem monoZ_m24 : MonoZ Λ M :=
  monoZ_of compat_m24 pairDense_r14 meetFin_imported genMeet_r15 meetLe_of famQLim_m24 jetInc_m24 toZeroDet_of
theorem top_m24 (s : OnePoint K) (z : M.F) : phiLat s z (⊤ : submonoidEnd_2 Λ M) = z.firstMoment :=
  top_of compat_m24 constW_m24 toZeroDet_of constFin_imported (fun S p => constFibre17 S p) topBotFib_imported s z
theorem bot_m24 (s : OnePoint K) (z : M.F) : phiLat s z (⊥ : submonoidEnd_2 Λ M) = 0 :=
  bot_of compat_m24 constW_m24 toZeroDet_of constFin_imported (fun S p => constFibre17 S p) topBotFib_imported s z
theorem latEval_m24 : LatEval Λ M := latEval_of bot_m24
theorem latConst_m24 (s : OnePoint K) (c : ℝ) (x : submonoidEnd_2 Λ M) :
    phiLat s (L2Filtration.const c : M.F) x = c * val x :=
  latConst_of compat_m24 latDense_r14 famQLim_m24 jetShiftW_m24 toZeroDet_of genVal_r15 s c x

/-- The Φ' consumers as functions of the three level-0 statements that read the jet filtration. -/
theorem phiPair_of (smx : SatMixed M) (slf : SatLeft M) (ssp : SatSuper M) :
    RightLip Λ M ∧ FiniteMixedLip Λ M := by
  have fs : FinSuper Λ M :=
    finSuper_of rescale_m24 ssp cofLim_m24 (fun a z z' => RadialMetricAction.boxIdentity a z z')
      (fun a z => submonoidEnd.matrixLintegralCongrEq z a) fun a x y => RadialMetricAction.matrixIdentity_4 a x y
  have integ : ∀ (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F),
      Integrable (L2Filtration.stepInProof_9 (phiLat s z) ξ) := fun ξ s z =>
    integrable_of monoZ_m24 latZero_of (fun z => ⟨z ⊔ 0, fun a => (le_sup_left : z ≤ z ⊔ 0) a,
        fun a => (le_sup_right : 0 ≤ z ⊔ 0) a⟩)
      (lowerSandwich_of latDense_r14 stepConst_imported ofLatDist_imported latEval_m24 fs
        latZero_of RadialMetricAction.xIdentity)
      (upperSandwich_of latDense_r14 stepConst_imported ofLatDist_imported latEval_m24 finUpper_m24
        fibreOfLat_imported evLip_imported)
      intPair_imported (fun z => L2Filtration.measurableSndEq ..) top_m24 (fun _ _ _ => rfl) ξ s z
  have fm : FiniteMixedLip Λ M := finiteMixedLip_of rescale_m24 pairEq_m24 smx
  have tl : TruncLim Λ M :=
    truncLim_of intForm_imported monoZ_m24 bot_m24 (fun s z ξ => integ ξ s z)
      (latContZ_of latDense_r14 stepConst_imported ofLatDist_imported latEval_m24
        (finLeftLip_of rescale_m24 pairEq_m24 slf))
      truncTo_imported (fun z => z ⊓ 0) (fun z => z ⊔ 0)
      fun A z a => ⟨(L2Filtration.iccMembership_6 A z).1 a, (L2Filtration.iccMembership_6 A z).2 a⟩
  have tc : TruncCont Λ M :=
    truncCont_of intLip_imported monoZ_m24 latConst_m24 (fun c a => const_step_of c a)
      (fun A z => by rw [← trunc13_eq]; exact truncLow13_of z A) fun s z ξ => integ ξ s z
  exact ⟨fun s z ξ η =>
    subLeDist_5_of tc tl truncTo_imported zeroData_of OwnAbc.S07R17Cone.densePairs_r17 fm ξ η s z, fm⟩

/-! ### The release jet filtration (`_m24`) -/
theorem jetNorm_m24 : JetNorm M :=
  jetNorm_of (fun _ => layerCake_imported _) (layerCake_imported _) (fun _ => topPair_imported _)
    (topPair_imported _) oneStepPair_m24 ospU_imported constBounds17 meetLat17
    botRank_m24 fibreMono17 constFibre17 fibreRank_m24 meetRankLim_m24 jetRank_m24 jetTop_m24
theorem jetGram_m24 : JetGram M :=
  jetGram_of (fun _ => layerCake_imported _) (layerCake_imported _) (fun _ => topPair_imported _)
    (topPair_imported _) oneStepPair_m24 ospU_imported constBounds17 meetLat17
    botRank_m24 fibreMono17 constFibre17 fibreRank_m24 meetRankLim_m24 jetRank_m24 jetTop_m24
theorem constGram_m24 : ConstGram17 M :=
  constGram17_of (fun _ => layerCake_imported _) (fun _ => topPair_imported _) oneStepPair_m24 constBounds17 meetLat17
    botRank_m24 jetRank_m24 jetTop_m24 jetConstPi_m24
theorem filtLim_m24 : FiltLim M :=
  filtLim_of (filtLayer_of (fun _ => layerCake_imported _) constJetTB_m24 jetTop_m24 (fun _ => topPair_imported _))
    famQLim_m24 quad_m24 scale_m24 oneStepPair_m24 jetRank_m24 rankLeMass_imported constJetTB_m24
    constBounds17
theorem qLim_m24 : QLim M := qLim_of filtLim_m24
theorem jetGeneric_m24 : JetGeneric M :=
  jetGeneric17_of denseFin_r13 constLim_m24 constGram_m24 fibreCS_m24 constJetDist_imported quad_m24
theorem satMixed_m24 : SatMixed M := fun t c c' z z' =>
  satMixed_of qLim_m24 quad_m24 scale_m24 jetGram_m24 (toZeroDet_of t) c c' z z'
theorem satLeft_m24 : SatLeft M := satLeft_of qLim_m24 quad_m24 scale_m24 jetNorm_m24 toZeroDet_of
theorem satSuper_m24 : SatSuper M :=
  satSuper_of qLim_m24 OwnAbc.S07R17Cone.jetSuper_r17 OwnAbc.S07R17Cone.jetBox_r17 jetGeneric_m24 toZeroDet_of

/-! ### Our jet filtration (`_j24`) -/
theorem jetFacts_j24 : JetFacts M := ⟨lowInt_imported, jetRank_m24⟩
theorem constJetJ_j24 : ConstJetJ (jetFacts_j24 (M := M)) := constJetJ_of _ jetConstPi_m24
theorem jetNormJ_j24 : JetNormJ (jetFacts_j24 (M := M)) :=
  jetNormJ_of _ (fun _ => layerCake_imported _) (layerCake_imported _) (fun _ => topPair_imported _)
    (topPair_imported _) oneStepPair_m24 ospU_imported constBounds17 meetLat17
    botRank_m24 fibreMono17 constFibre17 fibreRank_m24 meetRankLim_m24 jetRank_m24 jetTop_m24
theorem jetGramJ_j24 : JetGramJ (jetFacts_j24 (M := M)) :=
  jetGramJ_of _ (fun _ => layerCake_imported _) (layerCake_imported _) (fun _ => topPair_imported _)
    (topPair_imported _) oneStepPair_m24 ospU_imported constBounds17 meetLat17
    botRank_m24 fibreMono17 constFibre17 fibreRank_m24 meetRankLim_m24 jetRank_m24 jetTop_m24
theorem constGramJ_j24 : ConstGramJ (jetFacts_j24 (M := M)) :=
  constGramJ_of _ (fun _ => layerCake_imported _) (fun _ => topPair_imported _) oneStepPair_m24 constBounds17
    meetLat17 botRank_m24 jetRank_m24 jetTop_m24 constJetJ_j24
theorem filtLimJ_j24 : FiltLimJ (jetFacts_j24 (M := M)) :=
  filtLimJ_of _ (filtLayerJ_of _ (fun _ => layerCake_imported _) constJetTB_m24 jetTop_m24
      (fun _ => topPair_imported _))
    famQLim_m24 quad_m24 scale_m24 oneStepPair_m24 jetRank_m24 rankLeMass_imported constJetTB_m24 constBounds17
theorem qLimJ_j24 : QLimJ (jetFacts_j24 (M := M)) := qLimJ_of _ filtLimJ_j24
theorem jetGenericJ_j24 : JetGenericJ (jetFacts_j24 (M := M)) :=
  jetGenericJ_of _ denseFin_r13 constLim_m24 constGramJ_j24 fibreCS_m24 constJetDist_imported quad_m24
theorem satMixed_j24 : SatMixed M :=
  satMixedT_of _ qLimJ_j24 quad_m24 scale_m24 jetGramJ_j24 toZeroDet_of
theorem satLeft_j24 : SatLeft M := satLeftJ_of _ qLimJ_j24 quad_m24 scale_m24 jetNormJ_j24 toZeroDet_of
theorem satSuper_j24 : SatSuper M :=
  satSuperJ_of _ qLimJ_j24 OwnAbc.S07R17Cone.jetSuper_r17 OwnAbc.S07R17Cone.jetBox_r17 jetGenericJ_j24 toZeroDet_of

/-! ### The consumers -/
/-- [`SaturatedFiltration.addBound_8`], merged, release jet filtration. -/
theorem addBound_8_m24 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') :=
  satSuperG_of qLim_m24 OwnAbc.S07R17Cone.jetSuper_r17 OwnAbc.S07R17Cone.jetBox_r17 jetGeneric_m24 c hg z z' hr
/-- [`SaturatedFiltration.addBound_8`], merged, our jet filtration. -/
theorem addBound_8_j24 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') :=
  satSuperGJ_of _ qLimJ_j24 OwnAbc.S07R17Cone.jetSuper_r17 OwnAbc.S07R17Cone.jetBox_r17 jetGenericJ_j24 c hg z z' hr
/-- [`SaturatedFiltration.subLeDist`], merged, release jet filtration. -/
theorem subLeDist_m24 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    c.isIntegralToSubring g z - c.isIntegralToSubring g z' ≤ dist z z' * √(c.limUnderCofinite c) :=
  satLeftG_of qLim_m24 quad_m24 scale_m24 jetNorm_m24 c hg z z'
/-- [`SaturatedFiltration.subLeDist`], merged, our jet filtration. -/
theorem subLeDist_j24 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    c.isIntegralToSubring g z - c.isIntegralToSubring g z' ≤ dist z z' * √(c.limUnderCofinite c) :=
  satLeftGJ_of _ qLimJ_j24 quad_m24 scale_m24 jetNormJ_j24 c hg z z'
/-- [`SaturatedFiltration.tendstoGtAtTop_33`] from our `QLimJ` (the statement names the release filtration through
`botValBotGt`; `botValJ` is the same function by `rfl`). -/
theorem tendstoGtAtTop_33_j24 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z z' : M.F) :
    Tendsto (fun q : ℕ => c.botValBotGt hg z z' q / q) atTop (𝓝 (c.isIntegralToSubring g z' - c.isIntegralToSubring g z)) :=
  qLimJ_j24 c hg z z'
theorem phi_subLeDist_5_m24 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  (phiPair_of satMixed_m24 satLeft_m24 satSuper_m24).1 s z ξ η
theorem phi_subLeDist_5_j24 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    phiCone s z ξ - phiCone s z η ≤ radius z * dist ξ η :=
  (phiPair_of satMixed_j24 satLeft_j24 satSuper_j24).1 s z ξ η
theorem phi_subLeDist_7_m24 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  have h := phiPair_of (Λ := Λ) satMixed_m24 satLeft_m24 satSuper_m24
  subLeDist_7_of h.1 OwnAbc.S07R17Cone.densePairs_r17 h.2 ξ η s z z'
theorem phi_subLeDist_7_j24 (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  have h := phiPair_of (Λ := Λ) satMixed_j24 satLeft_j24 satSuper_j24
  subLeDist_7_of h.1 OwnAbc.S07R17Cone.densePairs_r17 h.2 ξ η s z z'
theorem phi_subLeDist_14_m24 (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) :=
  subLeDist_14_of rescale_m24 pairEq_m24 satMixed_m24 c c' f s z z'
theorem phi_subLeDist_14_j24 (c c' : SaturatedFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z (c.submonoidEnd_3 Λ f) - phiCone s z' (c.submonoidEnd_3 Λ f)) -
      (phiCone s z (c'.submonoidEnd_3 Λ f) - phiCone s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) :=
  subLeDist_14_of rescale_m24 pairEq_m24 satMixed_j24 c c' f s z z'
end Comp24
end OwnAbc.S07R24Defs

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

/-! ## Audit (round 24, jet filtration) -/
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms OwnAbc.S07R16Meet OwnAbc.S07R16Gram OwnAbc.S07R24Defs
#r24d_rows OwnAbc.S07R17Cone.addBound_8_r17 addBound_8_m24 addBound_8_j24 OwnAbc.S07R17Cone.subLeDist_r17m subLeDist_m24 subLeDist_j24 OwnAbc.S07R17Cone.phi_subLeDist_5_r17 phi_subLeDist_5_m24 phi_subLeDist_5_j24 OwnAbc.S07R17Cone.phi_subLeDist_7_r17 phi_subLeDist_7_m24 phi_subLeDist_7_j24 OwnAbc.S07R17Cone.phi_subLeDist_14_r17 phi_subLeDist_14_m24 phi_subLeDist_14_j24 tendstoGtAtTop_33_j24 qLim_m24
#r24d_minus addBound_8_m24 | addBound_8_j24
#r24d_minus addBound_8_j24 | addBound_8_m24
#r24d_minus subLeDist_m24 | subLeDist_j24
#r24d_minus subLeDist_j24 | subLeDist_m24
#r24d_minus phi_subLeDist_14_m24 | phi_subLeDist_14_j24
#r24d_minus phi_subLeDist_5_m24 | phi_subLeDist_5_j24
#r24d_minus phi_subLeDist_5_j24 | phi_subLeDist_5_m24
#r24d_users addBound_8_j24 subLeDist_j24 phi_subLeDist_5_j24 phi_subLeDist_14_j24 | SaturatedFiltration.supportMemIdeal SaturatedFiltration.stepGt_21 SaturatedFiltration.botValBotGt SaturatedFiltration.stepConst_2
#r24d_direct jetF jetAnti jetLeft jetLow jetHigh jetF_eq jetF_step botValJ botValJ_eq qLimJ_of filtLayerJ_of filtLimJ_of jetNormJ_of jetGramJ_of constJetJ_of constGramJ_of jetGenericJ_of jetDistJ_of satMixedJ_of satLeftGJ_of satLeftJ_of satMixedT_of satSuperGJ_of satSuperJ_of phiPair_of
#print axioms jetF
#print axioms jetF_eq
#print axioms jetGenericJ_of
#print axioms addBound_8_j24
#print axioms subLeDist_j24
#print axioms phi_subLeDist_5_j24
#print axioms phi_subLeDist_7_j24
#print axioms phi_subLeDist_14_j24
#print axioms tendstoGtAtTop_33_j24
