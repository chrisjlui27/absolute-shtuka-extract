import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Approx
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
import OwnAbc.Audit

/-!
# Step 7 round 13: `subLeGen` with `JointComp` proved and our own `⊞`, truncation, discretisation

Plain math: `research/step7-core/round13/final-memo.md`.

Everything up to section `WholeR12Final` is round 12's `S07R12Leaves/Leaves.lean` copied verbatim (namespace and
measurement commands renamed `S07R13Final`, `#r13_*`; round 12's audit sections dropped), since imports are restricted
to release modules and `OwnAbc.Audit`. New in round 13 (after `WholeR12Final`):

* (a) `jointComp_of`: `JointComp` (= `L2Filtration.measureIdentity_10`) from `JointFinite`, `QuadUnique`, `JointQuad`,
  `RankMono`, `InfSupDir` (upper sets of `ℝ` are countable unions of rays; `real_ctblUnion`).
* (b) our `⊞` (`conv13`, with the class `ConvWD` and its proof `convWD_of` from `InfSupDir`, `SupInfDir`), our
  truncation/discretisation (`trunc13`, `disc13` as `comp` reparametrisations), `supInfDir_of` (from `RankAnti`), the
  CN chain restated for them (`cn13_of` …), the jet-limit layer without a truncation operator (`TruncSeq`), and the
  whole chain `subLeGen_r13_of`.
* (c) the round-12 tail replacements as hypothesis-only layers (`truncPi13_of` … `pullSplit13_of`) over our own
  membership API (`sub_ext_of`, `mem_comap_of`, …).
* composites `subLeGen_r13ab_deep` (after (a), (b)) and `subLeGen_r13_deep` (final).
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
def OwnAbc.S07R13Final.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R13Final.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R13Final.walkable env n do continue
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
def OwnAbc.S07R13Final.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R13Final.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R13Final.repoThmsOf env (OwnAbc.S07R13Final.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R13Final.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R13Final.repoThmsOf env (OwnAbc.S07R13Final.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r13_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r13_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R13Final.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r13_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r13_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R13Final.repoThms env c
    let sb := OwnAbc.S07R13Final.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r13_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r13_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R13Final.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r13_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r13_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R13Final.repoThms env ca
  let sb := OwnAbc.S07R13Final.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r13_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r13_direct " ids:ident* : command => do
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
/-- `#r13_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r13_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R13Final.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R13Final.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R13Final.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r13_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r13_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R13Final.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R13Final.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"





open Lean Meta Elab Command in
/-- `#r13_table main leaf₁ leaf₂ …`: closure sizes (w/o projections) of `main` and each leaf, `main` minus the union
of the leaves, and each leaf outside the union of the other leaves. Each closure is computed once. -/
elab "#r13_table " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R13Final.repoThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R13Final.repoThms env cb)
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
/-- `#r13_deps c`: the repository theorems cited directly in the proof of `c` (private ones included), each with its
closure size (w/o projections) and its own part (outside the union of the other direct citations); then `c` minus the
union. Closures are computed once per citation. -/
elab "#r13_deps " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R13Final.repoThms env c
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
      sets := sets.push (OwnAbc.S07R13Final.repoThmsOf env (OwnAbc.S07R13Final.closureFrom env #[d] false))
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
/-- `#r13_beyond main leaf₁ …`: with V = the repository theorems reached by `main`'s statement vocabulary, the size of
closure(main) \ V, and for each leaf its size outside V and its own part outside V ∪ (the other leaves). -/
elab "#r13_beyond " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R13Final.repoThms env ca
  let V := OwnAbc.S07R13Final.vocabThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R13Final.repoThms env cb)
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
/-- `#r13_against a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size and its size outside U.
Each closure is computed once (cached in a local map). -/
elab "#r13_against " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap NameSet := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let s := OwnAbc.S07R13Final.repoThms env ca
    cache := cache.insert ca s
    for n in s do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let s := match cache.find? cb with
      | some s => s
      | none => OwnAbc.S07R13Final.repoThms env cb
    cache := cache.insert cb s
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- Children of a constant in the closure walk (type and value constants; constructors are added by the caller). -/
def OwnAbc.S07R13Final.childrenOf (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  return out

open Lean Meta Elab Command in
/-- `closureFrom` with a cache of the children of every constant visited (shared across the closures of one command). -/
def OwnAbc.S07R13Final.closureC (env : Environment) (cache : NameMap (Array Name)) (start : Array Name) (ctors : Bool) :
    NameSet × NameMap (Array Name) := Id.run do
  let mut cache := cache
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R13Final.walkable env n do continue
    let mut cs : Array Name := #[]
    match cache.find? n with
    | some v => cs := v
    | none =>
      cs := OwnAbc.S07R13Final.childrenOf env n
      cache := cache.insert n cs
    for d in cs do
      unless seen.contains d do stack := stack.push d
    if ctors then
      if let some (.inductInfo iv) := env.find? n then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return (seen, cache)

open Lean Meta Elab Command in
/-- `#r13_rows c₁ c₂ …`: for each, closure size (w/o projections), the statement-vocabulary size, and the number beyond the
vocabulary; children are cached across the whole list. -/
elab "#r13_rows " ids:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let (cl, c1) := OwnAbc.S07R13Final.closureC env cache #[c] false
    cache := c1
    let sa := OwnAbc.S07R13Final.repoThmsOf env cl
    let some ci := env.find? c | continue
    let (vl, c2) := OwnAbc.S07R13Final.closureC env cache ci.type.getUsedConstants true
    cache := c2
    let sb := OwnAbc.S07R13Final.repoThmsOf env vl
    let mut k : Nat := 0
    for n in sa do
      unless sb.contains n do k := k + 1
    lines := lines.push s!"{c}: closure {sa.size}; vocabulary {sb.size}; beyond vocabulary {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r13_out a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size, its size outside U, and its vocabulary
size outside U (cached). -/
elab "#r13_out " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let (cl, c1) := OwnAbc.S07R13Final.closureC env cache #[ca] false
    cache := c1
    for n in OwnAbc.S07R13Final.repoThmsOf env cl do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let (cl, c1) := OwnAbc.S07R13Final.closureC env cache #[cb] false
    cache := c1
    let s := OwnAbc.S07R13Final.repoThmsOf env cl
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"


namespace OwnAbc.S07R13Final
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms RealValuedLattice
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
noncomputable def phiLat (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) : ℝ :=
  ⨅ i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree},
    i.2.1.submonoidEndSupportMonomial Λ i.1 s z + radius z * √(rankDistance x (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2))
noncomputable def phiCone (s : OnePoint K) (z : M.F) (ξ : submonoidEnd Λ M) : ℝ :=
  L2Filtration.integratedDegree (phiLat s z) ξ
end OwnAbc.S07R13Final

namespace OwnAbc.S07R13Final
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
end OwnAbc.S07R13Final
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms OwnAbc.S07R13Final


/-! ## `#r13_list`: names outside a reference closure -/
open Lean Meta Elab Command in
elab "#r13_list " a:ident " | " bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let U := OwnAbc.S07R13Final.repoThms env ca
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let s := OwnAbc.S07R13Final.repoThms env cb
    let mut out : Array Name := #[]
    for n in s do
      unless U.contains n do out := out.push n
    logInfo m!"{cb}: outside {out.size}: {(out.qsort (·.toString < ·.toString)).toList}"

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Round 12, section (a): the GL₂ block (`PullJetLe`, `ChartRkPieces`) without inverse-matrix lemmas -/
namespace OwnAbc.S07R13Final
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
end OwnAbc.S07R13Final

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R13Final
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
end OwnAbc.S07R13Final

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R13Final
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
end OwnAbc.S07R13Final

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R13Final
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
end OwnAbc.S07R13Final

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R13Final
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
end OwnAbc.S07R13Final

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R13Final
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
end OwnAbc.S07R13Final

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R13Final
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
end OwnAbc.S07R13Final

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace OwnAbc.S07R13Final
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
end OwnAbc.S07R13Final

set_option autoImplicit false
namespace OwnAbc.S07R13Final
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
end OwnAbc.S07R13Final

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace OwnAbc.S07R13Final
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

end OwnAbc.S07R13Final

/-! ## Round 13 audit -/
open Lean Meta Elab Command in
/-- `#r13_direct2 c₁ …`: as `#r13_direct`, but only equation lemmas (`.eq_<n>`, `.eq_def`), projections, instances and
internal names are skipped (round 12's `#r12_direct` also skipped every name containing `_eq_`, which hides genuine
lemmas such as `rank_eq_rank_map_add_rank_inf_ker`). -/
elab "#r13_direct2 " ids:ident* : command => do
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

open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms OwnAbc.S07R13Final

section Audit13
#r13_direct2 UIdx uPt upper_cover mem_upper_iff upper_sup upper_dir iSup_inf_iSup_of jointComp_of intOn_scale val_nonneg_of val_le_top_of val_sup_le_of val_inf_ge_of eq_of_le_val supInfDir_of conv13 preConv preConv_ge preConv_le reg_ge reg_le convWD_of tPoint13 tPoint13_sq_of tPoint13_pair_of tPoint13_superFin_of tPoint13_tendsto_of tPoint13_super_of cn13_of superFin13_of conv13_step_fin step_conv13 degBound13_of momConv13_of momConvSq13_of conv13_step_diag convComm13_of jointConv13_of trunc13 disc13 distMaxL13_of discDist13_of comp_comp_step finRange_of discTrunc_fin_of truncTendsto13_of denseFin13_of truncLow13_of truncSeq_of famQLim13_of subLeGen_deep13_of subLeGen_core13_of subLeGen_r13_of sub_ext_of mem_comap_of mem_map_of mem_bot_of mem_inf_of gc_of rank_bot_of mem_iInf_of mem_pi_of mem_comap_sel_of mem_piSub_of truncPi13_of shiftPi13_of mulRank13_of jetMono13_of truncMulPoly13_of mapISup13_of stdMono13_of leStd13_of stdTrunc13_of stdMulInto13_of shiftKer13_of truncKer13_of kerSplit13_of genLattice13_of frame13_of pullSplit13_of
#r13_direct2 truncPi_of shiftPi_of mulRank_of jetMono_of stdMono_of stdTrunc_of stdMulInto_of kerSplit_of genLattice_of pullSplit_of meetLe_of satDiv_of symInter_of lenSum_of comap_comap_of
#print axioms jointComp_of
#print axioms supInfDir_of
#print axioms convWD_of
#print axioms cn13_of
#print axioms denseFin13_of
#print axioms subLeGen_r13_of
#print axioms subLeGen_r13ab_deep
#print axioms subLeGen_r13_deep
end Audit13

section Sizes13
#r13_rows jointComp_imported jointComp_r13 supInfDir_imported supInfDir_r13 convWD_r13 subLeGen_r13_of BiSupAddNonemptyIoiTheory.subLeGen subLeGen_r12_deep subLeGen_r13ab_deep subLeGen_r13_deep
#r13_list voc_phiCone | subLeGen_r12_deep subLeGen_r13ab_deep subLeGen_r13_deep subLeGen_r13_of jointComp_r13 convWD_r13 supInfDir_r13
#r13_beyond subLeGen_r13_deep pullFin_imported pullFib_imported pullBnd_imported pullLen_imported pullRank_imported jetFilt_imported rankMapLe_imported supVal_imported hilbSlope_imported mapLeIff_imported eqOfLeRank_imported truncNullity_imported projFormula_imported comapMono_imported rankZero_imported sqIntL_imported momDist_imported momZero_imported momDil_imported infSupDir_imported rankMono_imported rankAnti_imported jointFinite_imported jointQuad_imported quadUnique_imported momFst_imported momSnd_imported jointL2_imported distJoint_imported jointDiag_imported rankUniv_imported rankFinite_imported piRank_imported rankNull_imported polyMulComp_imported satMulLe_imported selRank_imported piSum_imported cofVal_imported gLBLim_imported cofMeet_imported finDegMeet_imported
end Sizes13
