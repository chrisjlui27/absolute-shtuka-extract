import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Approx
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
import OwnAbc.Audit

/-!
# Step 7 round 8: the explicit parabolic weight Φ' (McShane's formula) and the compatibility `subLeGen`

Plain math: `research/step7-core/round8/phi-memo.md`.

* `phiLat s z x := ⨅ (f, 𝔟), w_f(𝔟) + |z|·√rd(x, gen_f 𝔟)` (McShane's inf-convolution over Frobenius-level
  generators), `phiCone s z ξ := integratedDegree (phiLat s z) ξ`. Neither mentions `genLeMul`.
* `phiLat_lip` (no hypothesis), `phiLat_gen` (given the compatibility `GenCompat`), `phiLat_genCond` (the
  specification of `genLeMul`), `genCond_unique_of` (uniqueness from density of generators), `latEq_of` (Φ' = Φ),
  `coneEq_of`.
* Round 7's layers re-stated for Φ' (copied from `S07R7Lip/Lip.lean`, `submonoidEnd(_2).isIntegralToSubring` replaced
  by `phiCone`/`phiLat`), and the round-7 statements for Φ': `phi_subLeDist_5`, `phi_subLeDist_7`, `phi_subLeDist_14`,
  `phi_isAdmissibleEqRange`, `phi_matrixIdentity_709`.
* Part 2: `subLeGen_of` = `lifts_of` (`pullAt_of`, `pullWeight_of`, `up_down_of`, `coords_up_of`, `coords_ne_of`) +
  round 7's `sameLevel_of` + `famLip_of` (= `SaturatedFamily.subLeMatrix`: q-limit of the CAT(0) quadrilateral
  inequality for one-step jet filtrations).
Measurement commands copied from `S07R7Lip/Lip.lean` (renamed `#r7_*` → `#r8_*`), plus cached `#r8_rows`, `#r8_out`.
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
def OwnAbc.S07R8Phi.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R8Phi.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R8Phi.walkable env n do continue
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
def OwnAbc.S07R8Phi.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R8Phi.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R8Phi.repoThmsOf env (OwnAbc.S07R8Phi.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R8Phi.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R8Phi.repoThmsOf env (OwnAbc.S07R8Phi.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r8_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r8_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R8Phi.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r8_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r8_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R8Phi.repoThms env c
    let sb := OwnAbc.S07R8Phi.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r8_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r8_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R8Phi.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r8_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r8_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R8Phi.repoThms env ca
  let sb := OwnAbc.S07R8Phi.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r8_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r8_direct " ids:ident* : command => do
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
/-- `#r8_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r8_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R8Phi.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R8Phi.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R8Phi.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r8_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r8_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R8Phi.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R8Phi.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"





open Lean Meta Elab Command in
/-- `#r8_table main leaf₁ leaf₂ …`: closure sizes (w/o projections) of `main` and each leaf, `main` minus the union
of the leaves, and each leaf outside the union of the other leaves. Each closure is computed once. -/
elab "#r8_table " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R8Phi.repoThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R8Phi.repoThms env cb)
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
/-- `#r8_deps c`: the repository theorems cited directly in the proof of `c` (private ones included), each with its
closure size (w/o projections) and its own part (outside the union of the other direct citations); then `c` minus the
union. Closures are computed once per citation. -/
elab "#r8_deps " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R8Phi.repoThms env c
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
      sets := sets.push (OwnAbc.S07R8Phi.repoThmsOf env (OwnAbc.S07R8Phi.closureFrom env #[d] false))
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
/-- `#r8_beyond main leaf₁ …`: with V = the repository theorems reached by `main`'s statement vocabulary, the size of
closure(main) \ V, and for each leaf its size outside V and its own part outside V ∪ (the other leaves). -/
elab "#r8_beyond " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R8Phi.repoThms env ca
  let V := OwnAbc.S07R8Phi.vocabThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R8Phi.repoThms env cb)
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
/-- `#r8_against a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size and its size outside U.
Each closure is computed once (cached in a local map). -/
elab "#r8_against " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap NameSet := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let s := OwnAbc.S07R8Phi.repoThms env ca
    cache := cache.insert ca s
    for n in s do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let s := match cache.find? cb with
      | some s => s
      | none => OwnAbc.S07R8Phi.repoThms env cb
    cache := cache.insert cb s
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- Children of a constant in the closure walk (type and value constants; constructors are added by the caller). -/
def OwnAbc.S07R8Phi.childrenOf (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  return out

open Lean Meta Elab Command in
/-- `closureFrom` with a cache of the children of every constant visited (shared across the closures of one command). -/
def OwnAbc.S07R8Phi.closureC (env : Environment) (cache : NameMap (Array Name)) (start : Array Name) (ctors : Bool) :
    NameSet × NameMap (Array Name) := Id.run do
  let mut cache := cache
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R8Phi.walkable env n do continue
    let mut cs : Array Name := #[]
    match cache.find? n with
    | some v => cs := v
    | none =>
      cs := OwnAbc.S07R8Phi.childrenOf env n
      cache := cache.insert n cs
    for d in cs do
      unless seen.contains d do stack := stack.push d
    if ctors then
      if let some (.inductInfo iv) := env.find? n then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return (seen, cache)

open Lean Meta Elab Command in
/-- `#r8_rows c₁ c₂ …`: for each, closure size (w/o projections), the statement-vocabulary size, and the number beyond the
vocabulary; children are cached across the whole list. -/
elab "#r8_rows " ids:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let (cl, c1) := OwnAbc.S07R8Phi.closureC env cache #[c] false
    cache := c1
    let sa := OwnAbc.S07R8Phi.repoThmsOf env cl
    let some ci := env.find? c | continue
    let (vl, c2) := OwnAbc.S07R8Phi.closureC env cache ci.type.getUsedConstants true
    cache := c2
    let sb := OwnAbc.S07R8Phi.repoThmsOf env vl
    let mut k : Nat := 0
    for n in sa do
      unless sb.contains n do k := k + 1
    lines := lines.push s!"{c}: closure {sa.size}; vocabulary {sb.size}; beyond vocabulary {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r8_out a₁ … | b₁ …`: with U = ∪ closure(aᵢ), for each `b` its closure size, its size outside U, and its vocabulary
size outside U (cached). -/
elab "#r8_out " as:ident* " | " bs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut U : NameSet := {}
  let mut anames : Array Name := #[]
  for a in as do
    let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    anames := anames.push ca
    let (cl, c1) := OwnAbc.S07R8Phi.closureC env cache #[ca] false
    cache := c1
    for n in OwnAbc.S07R8Phi.repoThmsOf env cl do U := U.insert n
  let mut lines : Array String := #[s!"against ∪{anames.toList} ({U.size}):"]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let (cl, c1) := OwnAbc.S07R8Phi.closureC env cache #[cb] false
    cache := c1
    let s := OwnAbc.S07R8Phi.repoThmsOf env cl
    let mut k : Nat := 0
    for n in s do
      unless U.contains n do k := k + 1
    lines := lines.push s!"  {cb}: {s.size}; outside: {k}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

namespace OwnAbc.S07R8Phi
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms
  RealValuedLattice

/-! ## Layer 0: metric pieces, Mathlib (and class fields) only -/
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

/-! ## Layer 1: the Lipschitz-extension theorem that defines the parabolic weight on the lattice -/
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
/-! ## Layer 1': the explicit parabolic weight Φ' (McShane's formula), and uniqueness -/
section Phi
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours.** The explicit parabolic weight on the lattice of perfected subsheaves, by McShane's formula:
`Φ'_s(z, x) = inf_{(f, 𝔟)} [ w_f(𝔟) + |z|·√rd(x, gen_f 𝔟) ]`, the infimum over Frobenius-level generators
(`w_f(𝔟) = 𝔟.submonoidEndSupportMonomial Λ f s z`). No compatibility is needed to *define* it; the real infimum is
`sInf` (0 if unbounded below). -/
noncomputable def phiLat (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) : ℝ :=
  ⨅ i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree},
    i.2.1.submonoidEndSupportMonomial Λ i.1 s z + radius z * √(rankDistance x (submonoidEnd_2.gen Λ i.1 i.2.1 i.2.2))

/-- **Ours.** The explicit parabolic weight on the cone: the integrated degree of `phiLat`. -/
noncomputable def phiCone (s : OnePoint K) (z : M.F) (ξ : submonoidEnd Λ M) : ℝ :=
  L2Filtration.integratedDegree (phiLat s z) ξ

theorem radius_nonneg_of {X : Type*} [MetricSpace X] [RadialMetricAction X] (x : X) : 0 ≤ radius x := by
  unfold radius; exact dist_nonneg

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

/-- The CAT(0) quadrilateral inequality (Reshetnyak) on the jet cones [`RadialMetricAction.matrixLeDist_3`]. -/
def Quad (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (q : ℕ) (x x' y y' : L2Filtration (M.Sub (Fin q))),
    conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y'

/-- The diagonal shifted embedding scales distances by `√q` [`distIdentity_40`]. -/
def Scale (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (z z' : M.F) (q : ℕ), dist (subInProof_25 z q) (subInProof_25 z' q) = √q * dist z z'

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

omit [Infinite K] in
/-- **Ours** [`LeOfTendstoOfTendstoSqueezeZeroTheory.addEqMul_6`] (Mathlib only). -/
theorem q_succ_of (Λ : Frobenius K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [Frobenius.Q, pow_succ']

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

theorem pairing_comm_of {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : conePairing x y = conePairing y x := by
  unfold conePairing; rw [dist_comm, add_comm]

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

/-! ## Imported versions: release leaves plugged in (Φ'-leaves by the transfer Φ' = Φ) -/
section Imported
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

-- leaves that do not mention the weight (as in round 7)
theorem lifts_imported : Lifts Λ M := fun h hfg => by
  obtain ⟨𝔠, hc, e, -, w⟩ := BiSupAddNonemptyIoiTheory.exists_liftImpl (Λ := Λ) h hfg
  exact ⟨𝔠, hc, e, w⟩
theorem satFamLip_imported : SatFamLip M := fun t 𝔞 𝔟 ha hb z =>
  SaturatedFamily.subLeMatrix (BiSupAddNonemptyIoiTheory.matrixNeZero_4 t) 𝔞 𝔟 ha hb z
theorem genLattice_imported : GenLattice Λ M := fun F 𝔞 𝔟 ha hb =>
  ⟨submonoidEnd_2.genIdentity_7 F 𝔞 ha, submonoidEnd_2.genIdentity_7 F 𝔟 hb, by
    rw [← submonoidEnd_2.genIdentity_2 F ha hb, submonoidEnd_2.genIdentity_7]⟩
theorem latDense_imported : LatDense Λ M := fun x _ hε => by
  obtain ⟨f, 𝔟, -, hb, -, h, -⟩ := submonoidEnd_2.genBound_4 x x hε
  exact ⟨f, 𝔟, hb, h⟩
theorem pairEq_imported : PairEq Λ M := fun c c' f => SaturatedFiltration.matrixIdentity_123 c c' f
theorem qLim_imported : QLim M := fun c _ hg z z' => c.tendstoGtAtTop_33 hg z z'
theorem quad_imported : Quad M := fun _ x x' y y' => RadialMetricAction.matrixLeDist_3 x x' y y'
theorem scale_imported : Scale M := fun z z' q => distIdentity_40 z z' q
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
theorem pullFin_imported : PullFin Λ M := fun 𝔟 h => (𝔟.pullIdentity_2 Λ).2.1.2 h
theorem pullFib_imported : PullFib Λ M := fun 𝔟 p hp => 𝔟.pullIdentity_3 Λ p hp
theorem pullWeight_imported : PullWeight Λ M := fun 𝔟 s z => 𝔟.pullEqMul Λ s z
theorem famQLim_imported : FamQLim M := fun 𝔟 _ hg z => 𝔟.tendstoGtMatrix_3 hg z
theorem oneStepPair_imported : OneStepPair M := fun _ S T => L2Filtration.matrixIdentity_29 S T
theorem jetRank_imported : JetRank M := fun hg q =>
  ⟨(constIdentityMulIdentityGt hg q).val_eq, (constIdentityMulIdentityGt hg q).mono⟩
theorem meetLe_imported : MeetLe M := fun 𝔞 𝔟 => ⟨𝔞.infLeLeftInfLeRightLe 𝔟, 𝔞.infLeRightInfEqLeftLe 𝔟⟩
theorem toZeroDet_imported : ToZeroDet K := fun t => BiSupAddNonemptyIoiTheory.matrixNeZero_4 t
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

/-! ## Part 2, one layer deeper: the q-limit of the family weight, and the pullback weight -/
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

section ImportedDeep
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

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
theorem latEq_deep : LatEq Λ M := latEq_of compat_deep latDense_imported
theorem phi_subLeDist_7_deep (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) :
    (phiCone s z ξ - phiCone s z' ξ) - (phiCone s z η - phiCone s z' η) ≤ dist z z' * dist ξ η :=
  subLeDist_7_of (rightLip_chain latEq_deep) densePairs_chain (finMixed_chain latEq_deep) ξ η s z z'

end ImportedDeep

end OwnAbc.S07R8Phi

/-! ## Audit -/
section Audit
open OwnAbc.S07R8Phi
#r8_proof mcshane_of rank_self_of rank_comm_of rank_tri_of rank_nonneg_of sqrt_tri_of rank_eq_of smul_zero_of radius_smul_of dist_sq_of qpos_of existsGen_of genCompat_of sameLevel_of radius_nonneg_of phiBdd_move phiLat_lip phiBdd_of phiLat_gen phiLat_genCond genCond_le_of genCond_unique_of latEq_of coneEq_of matrixStep_of subLeDist_14_of jetDist_of satMixed_of finiteMixedLip_of closure_le_of subLeDist_5_of subLeDist_7_of isAdmissibleEqRange_of densePairs_of evDense_of up_succ_of up_zero_of q_succ_of matrixIdentity_709_of seqCont_of_sqrt seqCont_ofLat latClosure_of latLeftLip_of latContZ_of pairing_comm_of lowerSandwich_of upperSandwich_of measurable_of integrableStep_of dominate_of truncLim_of integrable_of finLeftLip_of subLeMul_of latConstLip_of truncCont_of finUpper_of finSuper_of up_down_of coords_ne_of coords_up_of pullAt_of pullWeight_of lifts_of famLip_of satFamLip_of subLeGen_of arith_lim_of approx_lim_of pairLip_of jetLip_of famQLim_of pullWeight_of_jets subLeGen_deep_of
#r8_direct mcshane_of rank_self_of rank_comm_of rank_tri_of rank_nonneg_of sqrt_tri_of rank_eq_of smul_zero_of radius_smul_of dist_sq_of qpos_of existsGen_of genCompat_of sameLevel_of radius_nonneg_of phiBdd_move phiLat_lip phiBdd_of phiLat_gen phiLat_genCond genCond_le_of genCond_unique_of latEq_of coneEq_of matrixStep_of subLeDist_14_of jetDist_of satMixed_of finiteMixedLip_of closure_le_of subLeDist_5_of subLeDist_7_of isAdmissibleEqRange_of densePairs_of evDense_of up_succ_of up_zero_of q_succ_of matrixIdentity_709_of seqCont_of_sqrt seqCont_ofLat latClosure_of latLeftLip_of latContZ_of pairing_comm_of lowerSandwich_of upperSandwich_of measurable_of integrableStep_of dominate_of truncLim_of integrable_of finLeftLip_of subLeMul_of latConstLip_of truncCont_of finUpper_of finSuper_of up_down_of coords_ne_of coords_up_of pullAt_of pullWeight_of lifts_of famLip_of satFamLip_of subLeGen_of arith_lim_of approx_lim_of pairLip_of jetLip_of famQLim_of pullWeight_of_jets subLeGen_deep_of
#print axioms phiLat_lip
#print axioms latEq_of
#print axioms subLeGen_of
#print axioms famLip_of
#print axioms subLeGen_deep_of
#print axioms phi_subLeDist_7_deep
#print axioms phi_subLeDist_7
#print axioms phi_matrixIdentity_709
end Audit

/-! ## Sizes (closures w/o projections) -/
section Sizes
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry OwnAbc.S07R8Phi
-- vocabulary anchors
#r8_rows voc_lattice voc_gen voc_weight voc_cone voc_phi voc_phiCone voc_release voc_releaseCone
-- release statements about Φ vs ours about Φ'
#r8_rows submonoidEnd_2.subLeMatrix submonoidEnd_2.genIdentity_4 BiSupAddNonemptyIoiTheory.existsSubmonoidEndGenCondition phiLat_lip phiLat_gen phiLat_genCond latEq_of
#r8_rows OfLeAddMulLipschitzWithTheory.subLeDist_5 subLeDist_5_of phi_subLeDist_5_tr phi_subLeDist_5_rel phi_subLeDist_5
#r8_rows submonoidEnd.subLeDist_7 subLeDist_7_of phi_subLeDist_7_tr phi_subLeDist_7
#r8_rows OfLeAddMulLipschitzWithTheory.subLeDist_14 subLeDist_14_of phi_subLeDist_14
#r8_rows submonoidEnd.isAdmissibleEqRange isAdmissibleEqRange_of phi_isAdmissibleEqRange
#r8_rows LeOfTendstoOfTendstoSqueezeZeroTheory.matrixIdentity_709 matrixIdentity_709_of phi_matrixIdentity_709
-- part 2: the compatibility
#r8_rows BiSupAddNonemptyIoiTheory.subLeGen subLeGen_r7 subLeGen_own compat_own latEq_own latEq_imported phiLat_eq_imported SaturatedFamily.subLeMatrix famLip_of famLip_own BiSupAddNonemptyIoiTheory.exists_liftImpl lifts_of lifts_own
#r8_table subLeGen_own SaturatedFamily.pullIdentity_2 SaturatedFamily.pullIdentity_3 SaturatedFamily.pullEqMul SaturatedFamily.tendstoGtMatrix_3 RadialMetricAction.matrixLeDist_3 distIdentity_40 L2Filtration.matrixIdentity_29 constIdentityMulIdentityGt SaturatedFamily.infLeLeftInfLeRightLe SaturatedFamily.infLeRightInfEqLeftLe BiSupAddNonemptyIoiTheory.matrixNeZero_4 submonoidEnd_2.genIdentity_7 submonoidEnd_2.genIdentity_2
#r8_beyond subLeGen_own SaturatedFamily.pullIdentity_2 SaturatedFamily.pullIdentity_3 SaturatedFamily.pullEqMul SaturatedFamily.tendstoGtMatrix_3 RadialMetricAction.matrixLeDist_3 distIdentity_40 L2Filtration.matrixIdentity_29 constIdentityMulIdentityGt SaturatedFamily.infLeLeftInfLeRightLe SaturatedFamily.infLeRightInfEqLeftLe BiSupAddNonemptyIoiTheory.matrixNeZero_4 submonoidEnd_2.genIdentity_7 submonoidEnd_2.genIdentity_2
#r8_deps SaturatedFamily.tendstoGtMatrix_3 SaturatedFamily.pullEqMul constIdentityMulIdentityGt SaturatedFamily.pullIdentity_3
-- where the Φ'-statements' closures sit: outside the compatibility + density, and outside the lattice vocabulary
#r8_out compat_own latDense_imported | phi_subLeDist_5 phi_subLeDist_7 phi_subLeDist_14 phi_matrixIdentity_709 OfLeAddMulLipschitzWithTheory.subLeDist_5 submonoidEnd.subLeDist_7
#r8_out voc_phiCone | compat_own latEq_own SaturatedFamily.subLeMatrix BiSupAddNonemptyIoiTheory.exists_liftImpl SaturatedFamily.tendstoGtMatrix_3 SaturatedFamily.pullEqMul constIdentityMulIdentityGt submonoidEnd_2.genBound_4
-- part 2, deeper: the jet limit and the pullback weight ours
#r8_rows SaturatedFamily.tendstoGtMatrix_3 famQLim_of famQLim_deep SaturatedFamily.pullEqMul pullWeight_of_jets subLeGen_deep_of subLeGen_deep compat_deep famLip_deep latEq_deep phi_subLeDist_7_deep SaturatedFamily.matrixDist jetLip_of
#r8_beyond subLeGen_deep SaturatedFamily.pullIdentity_2 SaturatedFamily.pullIdentity_3 SaturatedFamily.pullEqMatrix SaturatedFamily.matrixIdentity_699 L2Filtration.lowIteEqLeft L2Filtration.tendstoGtDist_2 RadialMetricAction.matrixLeDist_3 distIdentity_40 L2Filtration.matrixIdentity_29 constIdentityMulIdentityGt SaturatedFamily.infLeLeftInfLeRightLe SaturatedFamily.infLeRightInfEqLeftLe BiSupAddNonemptyIoiTheory.matrixNeZero_4 submonoidEnd_2.genIdentity_7 submonoidEnd_2.genIdentity_2
#r8_deps SaturatedFamily.matrixIdentity_699 SaturatedFamily.pullEqMatrix SaturatedFamily.mulIdentity_17
#r8_out voc_phiCone | SaturatedFamily.matrixIdentity_699 SaturatedFamily.pullEqMatrix SaturatedFamily.mulIdentity_17 L2Filtration.tendstoGtDist_2 distIdentity_40 L2Filtration.matrixIdentity_29
end Sizes
