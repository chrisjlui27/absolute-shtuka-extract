import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Approx
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
import OwnAbc.Audit

/-!
# Step 7 round 10: the CN inequality on the L² filtration cones (the leaf `JetCN` of round 9)

Plain math: `research/step7-core/round10/cn-memo.md`.

Round 9 reduced the quadrilateral inequality on the jet cones to `JetCN` (the CN inequality at every `t` on
`L2Filtration (M.Sub (Fin q))`), imported from the release's CAT(0) instance `iccHaveI` (completeness + density +
midpoint bound + dyadic `t`-points). Here (section `CN`, generic in a `CompleteRankLattice L`, every `_of` theorem 0
release theorems beyond its statement's vocabulary):

* `cn_of`: CN at every `t` for the explicit point `tPoint x y t = (1 − t)x ⊞ t y`, from the moment identities
  (`MomDist`, `MomZero`, `MomDil`, `MomConv`, `MomConvSq`, `ConvComm`), superadditivity of `⟨w, ·⟩` under `⊞` at
  finite range (`SuperFin`) and density of finite-range filtrations (`DenseFin`). **No completeness and no dyadic
  construction**: the `t`-points of finite-range approximants converge to `tPoint x y t` (`tPoint_tendsto_of`), because
  `tPoint` pairs with `x, y` exactly as the convex combination (`tPoint_pair_of`).
* `superFin_of`: `SuperFin` from the layer-cake form of the pairing (`DegForm`, `StepForm`), the pointwise
  supermodularity of `S ↦ rk(u ∩ S)` (`infMod_of`, class fields only) integrated (`degSuper_of`), and the Choquet
  superadditivity of integrated supermodular degrees at finite range (`DegBound`).
* `subLeGen_r10_of`: round 9's `subLeGen_r9_of` with `JetCN` replaced by these leaves; `subLeGen_r10_deep`: release
  leaves plugged in.

Everything above section `CN` is round 9's `S07R9Jet/Jet.lean` copied verbatim (namespace and measurement commands
renamed `S07R10CN`, `#r10_*`), since imports are restricted to release modules and `OwnAbc.Audit`.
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
def OwnAbc.S07R10CN.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R10CN.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R10CN.walkable env n do continue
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
def OwnAbc.S07R10CN.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R10CN.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R10CN.repoThmsOf env (OwnAbc.S07R10CN.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R10CN.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R10CN.repoThmsOf env (OwnAbc.S07R10CN.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r10_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r10_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R10CN.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r10_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r10_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R10CN.repoThms env c
    let sb := OwnAbc.S07R10CN.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r10_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r10_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R10CN.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r10_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r10_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R10CN.repoThms env ca
  let sb := OwnAbc.S07R10CN.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r10_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r10_direct " ids:ident* : command => do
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
/-- `#r10_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r10_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R10CN.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R10CN.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R10CN.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r10_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r10_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R10CN.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R10CN.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"





open Lean Meta Elab Command in
/-- `#r10_table main leaf₁ leaf₂ …`: closure sizes (w/o projections) of `main` and each leaf, `main` minus the union
of the leaves, and each leaf outside the union of the other leaves. Each closure is computed once. -/
elab "#r10_table " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R10CN.repoThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R10CN.repoThms env cb)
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
/-- `#r10_deps c`: the repository theorems cited directly in the proof of `c` (private ones included), each with its
closure size (w/o projections) and its own part (outside the union of the other direct citations); then `c` minus the
union. Closures are computed once per citation. -/
elab "#r10_deps " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R10CN.repoThms env c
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
      sets := sets.push (OwnAbc.S07R10CN.repoThmsOf env (OwnAbc.S07R10CN.closureFrom env #[d] false))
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
/-- `#r10_beyond main leaf₁ …`: with V = the repository theorems reached by `main`'s statement vocabulary, the size of
closure(main) \ V, and for each leaf its size outside V and its own part outside V ∪ (the other leaves). -/
elab "#r10_beyond " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R10CN.repoThms env ca
  let V := OwnAbc.S07R10CN.vocabThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R10CN.repoThms env cb)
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
/-- `#r10_against a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size and its size outside U.
Each closure is computed once (cached in a local map). -/
elab "#r10_against " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap NameSet := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let s := OwnAbc.S07R10CN.repoThms env ca
    cache := cache.insert ca s
    for n in s do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let s := match cache.find? cb with
      | some s => s
      | none => OwnAbc.S07R10CN.repoThms env cb
    cache := cache.insert cb s
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- Children of a constant in the closure walk (type and value constants; constructors are added by the caller). -/
def OwnAbc.S07R10CN.childrenOf (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  return out

open Lean Meta Elab Command in
/-- `closureFrom` with a cache of the children of every constant visited (shared across the closures of one command). -/
def OwnAbc.S07R10CN.closureC (env : Environment) (cache : NameMap (Array Name)) (start : Array Name) (ctors : Bool) :
    NameSet × NameMap (Array Name) := Id.run do
  let mut cache := cache
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R10CN.walkable env n do continue
    let mut cs : Array Name := #[]
    match cache.find? n with
    | some v => cs := v
    | none =>
      cs := OwnAbc.S07R10CN.childrenOf env n
      cache := cache.insert n cs
    for d in cs do
      unless seen.contains d do stack := stack.push d
    if ctors then
      if let some (.inductInfo iv) := env.find? n then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return (seen, cache)

open Lean Meta Elab Command in
/-- `#r10_rows c₁ c₂ …`: for each, closure size (w/o projections), the statement-vocabulary size, and the number beyond the
vocabulary; children are cached across the whole list. -/
elab "#r10_rows " ids:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let (cl, c1) := OwnAbc.S07R10CN.closureC env cache #[c] false
    cache := c1
    let sa := OwnAbc.S07R10CN.repoThmsOf env cl
    let some ci := env.find? c | continue
    let (vl, c2) := OwnAbc.S07R10CN.closureC env cache ci.type.getUsedConstants true
    cache := c2
    let sb := OwnAbc.S07R10CN.repoThmsOf env vl
    let mut k : Nat := 0
    for n in sa do
      unless sb.contains n do k := k + 1
    lines := lines.push s!"{c}: closure {sa.size}; vocabulary {sb.size}; beyond vocabulary {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r10_out a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size, its size outside U, and its vocabulary
size outside U (cached). -/
elab "#r10_out " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let (cl, c1) := OwnAbc.S07R10CN.closureC env cache #[ca] false
    cache := c1
    for n in OwnAbc.S07R10CN.repoThmsOf env cl do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let (cl, c1) := OwnAbc.S07R10CN.closureC env cache #[cb] false
    cache := c1
    let s := OwnAbc.S07R10CN.repoThmsOf env cl
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"


namespace OwnAbc.S07R10CN
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms RealValuedLattice
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
noncomputable def phiLat (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) : ℝ :=
  ⨅ i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree},
    i.2.1.submonoidEndSupportMonomial Λ i.1 s z + radius z * √(rankDistance x (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2))
noncomputable def phiCone (s : OnePoint K) (z : M.F) (ξ : submonoidEnd Λ M) : ℝ :=
  L2Filtration.integratedDegree (phiLat s z) ξ
end OwnAbc.S07R10CN

namespace OwnAbc.S07R10CN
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
end OwnAbc.S07R10CN
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms OwnAbc.S07R10CN

/-! ## Audit (round-10 theorems; the copied round-9 chain was audited in `S07R9Jet/audit-output.txt` and is re-audited
through `subLeGen_r10_of`) -/
section Audit
#r10_proof truncTendsto_of truncDisc_fin_of denseFin_of dilate_fin_of mom_symm_of mom_eq_of mom_tendsto_of tPoint_sq_of tPoint_pair_of tPoint_superFin_of tPoint_tendsto_of tPoint_super_of cn_of infMod_of degSuper_of degBot_of superFin_of subLeGen_r10_of subLeGen_r9_of quad_of
#r10_direct truncTendsto_of truncDisc_fin_of denseFin_of dilate_fin_of mom_symm_of mom_eq_of mom_tendsto_of tPoint_sq_of tPoint_pair_of tPoint_superFin_of tPoint_tendsto_of tPoint_super_of cn_of infMod_of degSuper_of degBot_of superFin_of subLeGen_r10_of
#print axioms cn_of
#print axioms superFin_of
#print axioms denseFin_of
#print axioms subLeGen_r10_of
#print axioms subLeGen_r10_deep
end Audit

/-! ## Sizes (closures w/o projections) -/
section Sizes
#r10_rows cn_of superFin_of subLeGen_r10_of L2Filtration.measureIntegrableBound superFin_r10 cn_release cn_r10a cn_r10b cn_r10 L2Filtration.dense_finiteRange denseFin_r10 RadialMetricAction.matrixLeDist_3 quad_imported quad_r9 quad_r10 BiSupAddNonemptyIoiTheory.subLeGen subLeGen_r9_deep subLeGen_r10a subLeGen_r10_deep
-- outside the 479 object vocabulary
#r10_out voc_phiCone | L2Filtration.IntegralMapAemeasurableTheory.iccHaveI jetCN_imported cn_release jetCN_r10a cn_r10a jetCN_r10b jetCN_r10 cn_r10 quad_imported quad_r9 quad_r10 L2Filtration.measureIntegrableBound superFin_r10 subLeGen_deep subLeGen_r9_deep subLeGen_r10a subLeGen_r10_deep
#r10_out voc_phiCone | momDist_imported momZero_imported momDil_imported momConv_imported momConvSq_imported convComm_imported superFin_imported denseFin_imported denseFin_r10 distMaxL_imported sqIntL_imported discDist_imported degForm_imported stepForm_imported degBound_imported
-- the CN leaves: own part outside the vocabulary and the other CN leaves
#r10_beyond jetCN_r10 momDist_imported momZero_imported momDil_imported momConv_imported momConvSq_imported convComm_imported degForm_imported stepForm_imported degBound_imported distMaxL_imported sqIntL_imported discDist_imported
-- the leaves of `subLeGen_r10_deep`: own part outside the vocabulary and the other leaves
#r10_beyond subLeGen_r10_deep pullFin_imported pullFib_imported pullJetLe_imported pullLen_imported lenSum_imported pullRank_imported pullSplit_imported pairStep_imported jetStepInt_imported chartSat_imported chartRkPieces_imported stdTrunc_imported stdMono_imported supVal_imported kerSplit_imported satDiv_imported hilbSlope_imported stdMulInto_imported mapLeIff_imported eqOfLeRank_imported truncNullity_imported projFormula_imported comapMono_imported truncPi_imported shiftPi_imported mulRank_imported rankZero_imported distMaxL_imported sqIntL_imported momDist_imported momZero_imported momDil_imported momConv_imported momConvSq_imported convComm_imported degForm_imported stepForm_imported degBound_imported discDist_imported scale_imported oneStepPair_imported jetMono_imported meetLe_imported toZeroDet_imported genLattice_imported
-- what the release's CAT(0) instance costs beyond the round-10 leaves
#r10_minusU jetCN_imported voc_phiCone jetCN_r10
#r10_minusU jetCN_r10 voc_phiCone jetCN_imported
#r10_deps L2Filtration.IsUpperSetMeasurableSndTheory.stepEqFramePre_3 L2Filtration.IsUpperSetMeasurableSndTheory.stepIdentity_44 L2Filtration.IsUpperSetMeasurableSndTheory.univFilterBound L2Filtration.IsUpperSetMeasurableSndTheory.evalIffEqMeasure
-- the smallest sub-lemmas under `DegBound` and the apartment identities, outside the vocabulary
#r10_out voc_phiCone | L2Filtration.IsUpperSetMeasurableSndTheory.stepIdentity_44 L2Filtration.stepEqIio_2 L2Filtration.IsUpperSetMeasurableSndTheory.univFilterBound L2Filtration.IsUpperSetMeasurableSndTheory.sumBound_119 L2Filtration.IsUpperSetMeasurableSndTheory.framePreIdentity_10 ArithmeticProofFramework.supIdentity_5 L2Filtration.IsUpperSetMeasurableSndTheory.degIdentity_13 L2Filtration.IsUpperSetMeasurableSndTheory.strictMonoEqUniv L2Filtration.IsUpperSetMeasurableSndTheory.evalIffEqMeasure L2Filtration.IsUpperSetMeasurableSndTheory.addIdentity_60 L2Filtration.IsUpperSetMeasurableSndTheory.stepEqIio_4 L2Filtration.IsUpperSetMeasurableSndTheory.realEqSup L2Filtration.measureIdentity
end Sizes
