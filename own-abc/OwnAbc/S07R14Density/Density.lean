import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Approx
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
import OwnAbc.Audit

/-!
# Step 7 round 14: the density lemmas of the perfected parabolic cone

Plain math: `research/step7-core/round14/density-memo.md`.

Targets (release, `MonotoneOnToRealTheory` / `submonoidEnd_2`): `existsIsAlgebraicEval`, `distLeAdd_34`,
`distLeAdd_24` (with `rangeStrictBound_3`), `genBound_4`; consumers `isAdmissibleEqRange` (round 7 Lip),
`DegDense` for `tendstoBound_9` / `eRealSubmonoidEnd` (round 7 HN), `LatDense` for `Φ' = Φ` (round 8).

Every `_of` theorem has its deeper pieces as named hypotheses (`Prop` definitions) and cites 0 release theorems
(`#r14_direct2`); `*_imported` plug the release leaves; `*_r14` are the composites.

Measurement commands copied from `S07R13Final/Final.lean` (`#r13_*` → `#r14_*`), plus `#r14_unionC`.
-/

set_option autoImplicit false
/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R14Density.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R14Density.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R14Density.walkable env n do continue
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
def OwnAbc.S07R14Density.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R14Density.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R14Density.repoThmsOf env (OwnAbc.S07R14Density.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R14Density.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R14Density.repoThmsOf env (OwnAbc.S07R14Density.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r14_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r14_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R14Density.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r14_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r14_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R14Density.repoThms env c
    let sb := OwnAbc.S07R14Density.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r14_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r14_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R14Density.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r14_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r14_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R14Density.repoThms env ca
  let sb := OwnAbc.S07R14Density.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r14_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r14_direct " ids:ident* : command => do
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
/-- `#r14_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r14_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R14Density.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R14Density.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R14Density.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r14_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r14_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R14Density.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R14Density.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"





open Lean Meta Elab Command in
/-- `#r14_table main leaf₁ leaf₂ …`: closure sizes (w/o projections) of `main` and each leaf, `main` minus the union
of the leaves, and each leaf outside the union of the other leaves. Each closure is computed once. -/
elab "#r14_table " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R14Density.repoThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R14Density.repoThms env cb)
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
/-- `#r14_deps c`: the repository theorems cited directly in the proof of `c` (private ones included), each with its
closure size (w/o projections) and its own part (outside the union of the other direct citations); then `c` minus the
union. Closures are computed once per citation. -/
elab "#r14_deps " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R14Density.repoThms env c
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
      sets := sets.push (OwnAbc.S07R14Density.repoThmsOf env (OwnAbc.S07R14Density.closureFrom env #[d] false))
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
/-- `#r14_beyond main leaf₁ …`: with V = the repository theorems reached by `main`'s statement vocabulary, the size of
closure(main) \ V, and for each leaf its size outside V and its own part outside V ∪ (the other leaves). -/
elab "#r14_beyond " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R14Density.repoThms env ca
  let V := OwnAbc.S07R14Density.vocabThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R14Density.repoThms env cb)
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
/-- `#r14_against a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size and its size outside U.
Each closure is computed once (cached in a local map). -/
elab "#r14_against " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap NameSet := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let s := OwnAbc.S07R14Density.repoThms env ca
    cache := cache.insert ca s
    for n in s do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let s := match cache.find? cb with
      | some s => s
      | none => OwnAbc.S07R14Density.repoThms env cb
    cache := cache.insert cb s
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- Children of a constant in the closure walk (type and value constants; constructors are added by the caller). -/
def OwnAbc.S07R14Density.childrenOf (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  return out

open Lean Meta Elab Command in
/-- `closureFrom` with a cache of the children of every constant visited (shared across the closures of one command). -/
def OwnAbc.S07R14Density.closureC (env : Environment) (cache : NameMap (Array Name)) (start : Array Name) (ctors : Bool) :
    NameSet × NameMap (Array Name) := Id.run do
  let mut cache := cache
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R14Density.walkable env n do continue
    let mut cs : Array Name := #[]
    match cache.find? n with
    | some v => cs := v
    | none =>
      cs := OwnAbc.S07R14Density.childrenOf env n
      cache := cache.insert n cs
    for d in cs do
      unless seen.contains d do stack := stack.push d
    if ctors then
      if let some (.inductInfo iv) := env.find? n then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return (seen, cache)

open Lean Meta Elab Command in
/-- `#r14_rows c₁ c₂ …`: for each, closure size (w/o projections), the statement-vocabulary size, and the number beyond the
vocabulary; children are cached across the whole list. -/
elab "#r14_rows " ids:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let (cl, c1) := OwnAbc.S07R14Density.closureC env cache #[c] false
    cache := c1
    let sa := OwnAbc.S07R14Density.repoThmsOf env cl
    let some ci := env.find? c | continue
    let (vl, c2) := OwnAbc.S07R14Density.closureC env cache ci.type.getUsedConstants true
    cache := c2
    let sb := OwnAbc.S07R14Density.repoThmsOf env vl
    let mut k : Nat := 0
    for n in sa do
      unless sb.contains n do k := k + 1
    lines := lines.push s!"{c}: closure {sa.size}; vocabulary {sb.size}; beyond vocabulary {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r14_out a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size, its size outside U, and its vocabulary
size outside U (cached). -/
elab "#r14_out " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let (cl, c1) := OwnAbc.S07R14Density.closureC env cache #[ca] false
    cache := c1
    for n in OwnAbc.S07R14Density.repoThmsOf env cl do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let (cl, c1) := OwnAbc.S07R14Density.closureC env cache #[cb] false
    cache := c1
    let s := OwnAbc.S07R14Density.repoThmsOf env cl
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"


/-! ## `#r14_list`: names outside a reference closure -/
open Lean Meta Elab Command in
elab "#r14_list " a:ident " | " bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let U := OwnAbc.S07R14Density.repoThms env ca
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let s := OwnAbc.S07R14Density.repoThms env cb
    let mut out : Array Name := #[]
    for n in s do
      unless U.contains n do out := out.push n
    logInfo m!"{cb}: outside {out.size}: {(out.qsort (·.toString < ·.toString)).toList}"
/-! ## Round 13 audit -/
open Lean Meta Elab Command in
/-- `#r14_direct2 c₁ …`: as `#r14_direct`, but only equation lemmas (`.eq_<n>`, `.eq_def`), projections, instances and
internal names are skipped (round 12's `#r12_direct` also skipped every name containing `_eq_`, which hides genuine
lemmas such as `rank_eq_rank_map_add_rank_inf_ker`). -/
elab "#r14_direct2 " ids:ident* : command => do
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

open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms OwnAbc.S07R14Density

/-! # Round 14: density lemmas of the perfected parabolic cone -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OwnAbc.S07R14Density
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

end OwnAbc.S07R14Density

namespace OwnAbc.S07R14Density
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

end OwnAbc.S07R14Density

namespace OwnAbc.S07R14Density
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
end OwnAbc.S07R14Density

namespace OwnAbc.S07R14Density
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
end OwnAbc.S07R14Density

namespace OwnAbc.S07R14Density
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
end OwnAbc.S07R14Density

/-! ## Round 14 audit -/
open Lean Meta Elab Command in
/-- `#r14_unionC c₁ c₂ …`: size of the union of the closures, children cached across the list. -/
elab "#r14_unionC " ids:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut U : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    let (cl, c1) := OwnAbc.S07R14Density.closureC env cache #[c] false
    cache := c1
    for n in OwnAbc.S07R14Density.repoThmsOf env cl do U := U.insert n
  logInfo m!"union of {names.size} closures (first {names[0]!}): {U.size} repository theorems"

open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 OwnAbc.S07R14Density

section Audit14
#r14_direct2 val_mono_of rank_self_of rank_comm_of rank_tri_of rank_nonneg_of rel_le_rank_of rel_nonneg_of rel_zero_of rel_anti_of rel_sup_of eq_of_le_val_of quad1_of quad_of rel_finsetSup_of stepLeft_of intOn_of compIs_of monoApprox_of denseMem_of support_of stepMeas_of stepInt_of qpos_of q_succ_of coords_ne_of coords_up_of up_down_of pullAt_of liftGen_of lift_of genIff_of gen_congr_of genBound4_of degAt deg_eq_of degApprox_of degLe_of genDeg_of degLsc_of genTop_of genBot_of degTop_of degBot_of genSupInf_of degSup_of existsIsAlgebraicEval_of VC.mono vcTop_of vcBot_of toRealBound_of appEqRel_of chain_of monoFam_of satFilt distLeAdd34_of degData_of stepFin_of rangeStrictBound3_of distLeAdd24_of isAdmissibleEqRange_of densePairs_of evDense_of latDense_of degDense_of finStepApprox_of finStepLevel_of
#r14_rows denseMem_of monoApprox_of compIs_of support_of stepInt_of genBound4_of lift_of degApprox_of degLe_of degLsc_of degSup_of existsIsAlgebraicEval_of toRealBound_of appEqRel_of chain_of monoFam_of satFilt distLeAdd34_of degData_of stepFin_of rangeStrictBound3_of distLeAdd24_of evDense_of isAdmissibleEqRange_of latDense_of degDense_of finStepApprox_of finStepLevel_of
#print axioms existsIsAlgebraicEval_of
#print axioms distLeAdd34_of
#print axioms distLeAdd24_of
#print axioms genBound4_of
#print axioms distLeAdd24_r14
#print axioms existsIsAlgebraicEval_r14
end Audit14

section Sizes14
#r14_rows MonotoneOnToRealTheory.existsIsAlgebraicEval existsIsAlgebraicEval_r14 MonotoneOnToRealTheory.distLeAdd_34 distLeAdd34_r14 MonotoneOnToRealTheory.distLeAdd_24 distLeAdd24_r14 MonotoneOnToRealTheory.rangeStrictBound_3 rangeStrictBound3_r14 submonoidEnd_2.genBound_4 genBound4_r14 MonotoneOnToRealTheory.distBound_134 evDense_r14 submonoidEnd.isAdmissibleEqRange isAdmissibleEqRange_r7 isAdmissibleEqRange_r14 submonoidEnd.distLeAdd_15 degDense_r14 latDense_r14
#r14_beyond distLeAdd24_r14 avgApprox_imported distSupp_imported ptDist_imported pullFin_imported pullFib_imported pullDeg_imported famFin_imported genMeet_imported genJoin_imported famDrop_imported degNonneg_imported constDeg_imported constFib_imported topBotFib_imported constBounds_imported
#r14_beyond existsIsAlgebraicEval_r14 finApprox_imported distSupp_imported ptDist_imported pullFin_imported pullFib_imported pullDeg_imported famFin_imported genMeet_imported genJoin_imported famDrop_imported degNonneg_imported constDeg_imported constFib_imported topBotFib_imported
#r14_beyond genBound4_r14 ptDist_imported pullFin_imported pullFib_imported
#r14_list MonotoneOnToRealTheory.distLeAdd_24 | distLeAdd24_r14 existsIsAlgebraicEval_r14 isAdmissibleEqRange_r14
end Sizes14

section Overlap14
-- the other agent's level-0 targets
#r14_out SaturatedFiltration.addBound_8 SaturatedFiltration.constSubmonoidEndEq SaturatedFiltration.subLeDist SaturatedFiltration.matrixBound_3 | distLeAdd24_r14 existsIsAlgebraicEval_r14 distLeAdd34_r14 genBound4_r14 isAdmissibleEqRange_r14 MonotoneOnToRealTheory.distLeAdd_24 MonotoneOnToRealTheory.existsIsAlgebraicEval
#r14_out distLeAdd24_r14 existsIsAlgebraicEval_r14 | SaturatedFiltration.addBound_8 SaturatedFiltration.constSubmonoidEndEq SaturatedFiltration.subLeDist SaturatedFiltration.matrixBound_3
end Overlap14

section Vocab14
/-- Round 8's McShane weight (copied) — only to measure against the 479 object vocabulary of rounds 8–13. -/
noncomputable def phiLat {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
    (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) : ℝ :=
  ⨅ i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree},
    i.2.1.submonoidEndSupportMonomial Λ i.1 s z + radius z * √(RealValuedLattice.rankDistance x (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2))
noncomputable def phiCone {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
    (s : OnePoint K) (z : M.F) (ξ : submonoidEnd Λ M) : ℝ :=
  L2Filtration.integratedDegree (phiLat s z) ξ
theorem voc_phiCone {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
    (s : OnePoint K) (z : M.F) (ξ : submonoidEnd Λ M) : phiCone s z ξ = phiCone s z ξ := rfl
#r14_rows voc_phiCone
#r14_out voc_phiCone | distLeAdd24_r14 existsIsAlgebraicEval_r14 distLeAdd34_r14 genBound4_r14 finApprox_imported avgApprox_imported MonotoneOnToRealTheory.distLeAdd_24 MonotoneOnToRealTheory.existsIsAlgebraicEval
#r14_list voc_phiCone | finApprox_imported avgApprox_imported distLeAdd24_r14
end Vocab14

section Consumers14
-- HN (round 7): `eRealSubmonoidEnd_imported` = union of these leaves; swap `distLeAdd_15` for `degDense_r14`
#r14_unionC OfLeAddMulInfiniteTheory.injectiveInProof_27 SaturatedFiltration.matrixENNRealLe submonoidEnd.distLeAdd_15 submonoidEnd.subLeDist_5 submoduleInProof_28.famIdentity_21 Data.isSaturatedBound submoduleInProof_28.pullIsSaturated submoduleInProof_28.pullBound_2 Data.leRflMonotoneLe submoduleInProof_28.pullLeS submoduleInProof_28.indexDistinct_2 L2Filtration.stepBoundInProof L2Filtration.xEqY_5 L2Filtration.mulIdentity_2 IsIntegerStepWithin.smul natAbsIdentity_4 OfLeAddMulInfiniteTheory.phaseEqMul OfLeAddMulInfiniteTheory.finCasesEq_2 Frobenius.addIdentity_84 Frobenius.supportMonomialEq_2 submonoidEnd.submonoidEndStepEq submonoidEnd.matrixMatrixIdentityEq OfLeAddMulInfiniteTheory.dataImageIdentity_2 SaturatedFiltration.matrixIdentity_123 RadialMetricAction.matrixIdentity_2 SaturatedFiltration.tendstoGtMatrix_7 AntiSumRangeSuccTheory.integrableGtStep_4 AntiSumRangeSuccTheory.constEqMatrix AntiSumRangeSuccTheory.integrableEqStep Data.sumIdentity_3 Data.tendstoGt_34 AntiSumRangeSuccTheory.isSaturatedHs SaturatedFamily.leInfInfLeLeftLe_2 ValCastSuccValSuccTheory.valueEqZero_77 AntiSumRangeSuccTheory.comapDistinctEqAdd SaturatedFamily.tendstoNhdsUniqueEq Data.onePointInfty IsIntegerStepWithin.matrixEqRange_2 SaturatedFiltration.powIdentity_8 Data.antisymmGeOfTendstoEq
#r14_unionC OfLeAddMulInfiniteTheory.injectiveInProof_27 SaturatedFiltration.matrixENNRealLe degDense_r14 submonoidEnd.subLeDist_5 submoduleInProof_28.famIdentity_21 Data.isSaturatedBound submoduleInProof_28.pullIsSaturated submoduleInProof_28.pullBound_2 Data.leRflMonotoneLe submoduleInProof_28.pullLeS submoduleInProof_28.indexDistinct_2 L2Filtration.stepBoundInProof L2Filtration.xEqY_5 L2Filtration.mulIdentity_2 IsIntegerStepWithin.smul natAbsIdentity_4 OfLeAddMulInfiniteTheory.phaseEqMul OfLeAddMulInfiniteTheory.finCasesEq_2 Frobenius.addIdentity_84 Frobenius.supportMonomialEq_2 submonoidEnd.submonoidEndStepEq submonoidEnd.matrixMatrixIdentityEq OfLeAddMulInfiniteTheory.dataImageIdentity_2 SaturatedFiltration.matrixIdentity_123 RadialMetricAction.matrixIdentity_2 SaturatedFiltration.tendstoGtMatrix_7 AntiSumRangeSuccTheory.integrableGtStep_4 AntiSumRangeSuccTheory.constEqMatrix AntiSumRangeSuccTheory.integrableEqStep Data.sumIdentity_3 Data.tendstoGt_34 AntiSumRangeSuccTheory.isSaturatedHs SaturatedFamily.leInfInfLeLeftLe_2 ValCastSuccValSuccTheory.valueEqZero_77 AntiSumRangeSuccTheory.comapDistinctEqAdd SaturatedFamily.tendstoNhdsUniqueEq Data.onePointInfty IsIntegerStepWithin.matrixEqRange_2 SaturatedFiltration.powIdentity_8 Data.antisymmGeOfTendstoEq
-- Lip (round 7): `subLeDist_7_imported_deepest` = union of these leaves; swap the three density leaves
#r14_unionC L2Filtration.subLeDist_25 L2Filtration.natAbsEqConst submonoidEnd_2.natAbsEqAdd_2 L2Filtration.constEqBot L2Filtration.lowIteEqLeft L2Filtration.tendstoGeAtTop OfLeAddMulLipschitzWithTheory.valueEqZero_29 MonotoneOnToRealTheory.existsIsAlgebraicEval MonotoneOnToRealTheory.distLeAdd_34 SaturatedFiltration.constSubmonoidEndEq SaturatedFiltration.matrixIdentity_123 SaturatedFiltration.tendstoGtAtTop_33 RadialMetricAction.matrixLeDist_3 distIdentity_40 SaturatedFiltration.powEqMul_10 SaturatedFiltration.mulLeMatrix_7 L2Filtration.stepIdentity_30 submonoidEnd_2.subBound_11 OfLeAddMulLipschitzWithTheory.submonoidEndEqZero submonoidEnd_2.genBound_4 OfLeAddMulLipschitzWithTheory.stepConstEqSubmonoidEnd L2Filtration.distIdentity_19 OfLeAddMulLipschitzWithTheory.submonoidEndIdentity SaturatedFiltration.subLeDist OfLeAddMulLipschitzWithTheory.piFiniteIccLe submonoidEnd_2.isConstructibleMemAsIdeal RadialMetricAction.xIdentity OfLeAddMulLipschitzWithTheory.matrixBound_46 L2Filtration.stepIdentityApplyIteEq submonoidEnd.distBound_21 L2Filtration.integrableGtStep_2 L2Filtration.measurableSndEq OfLeAddMulLipschitzWithTheory.submonoidEndIdentity_2 L2Filtration.iccMembership_6 submonoidEnd_2.genLeMul
#r14_unionC L2Filtration.subLeDist_25 L2Filtration.natAbsEqConst submonoidEnd_2.natAbsEqAdd_2 L2Filtration.constEqBot L2Filtration.lowIteEqLeft L2Filtration.tendstoGeAtTop OfLeAddMulLipschitzWithTheory.valueEqZero_29 finStepApprox_r14 finStepLevel_r14 SaturatedFiltration.constSubmonoidEndEq SaturatedFiltration.matrixIdentity_123 SaturatedFiltration.tendstoGtAtTop_33 RadialMetricAction.matrixLeDist_3 distIdentity_40 SaturatedFiltration.powEqMul_10 SaturatedFiltration.mulLeMatrix_7 L2Filtration.stepIdentity_30 submonoidEnd_2.subBound_11 OfLeAddMulLipschitzWithTheory.submonoidEndEqZero latDense_r14 OfLeAddMulLipschitzWithTheory.stepConstEqSubmonoidEnd L2Filtration.distIdentity_19 OfLeAddMulLipschitzWithTheory.submonoidEndIdentity SaturatedFiltration.subLeDist OfLeAddMulLipschitzWithTheory.piFiniteIccLe submonoidEnd_2.isConstructibleMemAsIdeal RadialMetricAction.xIdentity OfLeAddMulLipschitzWithTheory.matrixBound_46 L2Filtration.stepIdentityApplyIteEq submonoidEnd.distBound_21 L2Filtration.integrableGtStep_2 L2Filtration.measurableSndEq OfLeAddMulLipschitzWithTheory.submonoidEndIdentity_2 L2Filtration.iccMembership_6 submonoidEnd_2.genLeMul
end Consumers14
