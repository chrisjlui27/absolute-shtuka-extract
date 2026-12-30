import P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit
import OwnAbc.Audit

/-!
# Step 7 round 4: the approximate tail signature `matrixBound_54`, one layer down

Plain math: `research/step7-core/round4/partner-memo.md` §2. Release: `ResidueGeometry.matrixBound_54`
(3,153 theorems w/o projections; 2,285 beyond its vocabulary).

Ours: `matrixBound_54_of` — an ε-signature Φ of X (dominating, balanced against the family) and an ε-signature Ψ of the
dual model with the cross inequality, from
* (Cut)   cell projection makes a signature balanced against the family (release `existsSubalgebraEndSubmoduleSystem`),
* (Sig)   the explicit cell-evaluated signature `topInProof_22` (release `icoEqTop`),
* (Eval)  its `sig` is the cell-evaluated Frobenius limit of the point filtrations (release `topEqSetoid`,
          `subgroupZModEqSetoid`),
* (Align) the alignment of the two cell evaluations by random-phase averaging (release `icoGe_2`),
and the small cone facts listed in `ConeFacts` (each a release lemma of ≤ a few lines; see the memo).
-/

set_option autoImplicit false
/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R4Partner.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R4Partner.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R4Partner.walkable env n do continue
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
def OwnAbc.S07R4Partner.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R4Partner.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R4Partner.repoThmsOf env (OwnAbc.S07R4Partner.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R4Partner.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R4Partner.repoThmsOf env (OwnAbc.S07R4Partner.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r4_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r4_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R4Partner.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r4_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r4_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R4Partner.repoThms env c
    let sb := OwnAbc.S07R4Partner.vocabThms env c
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
    for n in OwnAbc.S07R4Partner.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r4_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r4_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R4Partner.repoThms env ca
  let sb := OwnAbc.S07R4Partner.repoThms env cb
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
    let cl := OwnAbc.S07R4Partner.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R4Partner.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R4Partner.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r4_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r4_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R4Partner.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R4Partner.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"





open Lean Meta Elab Command in
/-- `#r4_table main leaf₁ leaf₂ …`: closure sizes (w/o projections) of `main` and each leaf, `main` minus the union
of the leaves, and each leaf outside the union of the other leaves. Each closure is computed once. -/
elab "#r4_table " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R4Partner.repoThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R4Partner.repoThms env cb)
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
/-- `#r4_blame c`: for each release theorem that `c` (or this file's own lemmas it uses) cites directly, the number
of repository theorems of its closure that lie beyond `c`'s statement vocabulary. -/
elab "#r4_blame " id:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let voc := OwnAbc.S07R4Partner.vocabThms env c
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
          unless env.isProjectionFn n || n.isInternal do thms := thms.push n
      continue
    | none =>
      if let some ci := env.find? n then
        for d in ci.type.getUsedConstants do
          unless seen.contains d do stack := stack.push d
        if let some v := ci.value? (allowOpaque := true) then
          for d in v.getUsedConstants do
            unless seen.contains d do stack := stack.push d
  let mut lines : Array String := #[]
  for t in thms do
    let s := OwnAbc.S07R4Partner.repoThms env t
    let mut k : Nat := 0
    for n in s do
      unless voc.contains n do k := k + 1
    let inV := voc.contains t
    lines := lines.push s!"{t}: closure {s.size}, beyond vocab {k}{if inV then " (itself in vocab)" else ""}"
  logInfo m!"{c}: direct release theorems {thms.size}\n{String.intercalate "\n" (lines.qsort (· < ·)).toList}"

noncomputable section

namespace OwnAbc.S07R4Partner
open Filter
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open PointHyperplaneModel PerfectRingInftyTheory PerfectRingInfiniteTheory PerfectRingPosTheory
open scoped NNReal

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
set_option linter.unusedSectionVars false

/-- (Cut) release `PerfectRingPosTheory.existsSubalgebraEndSubmoduleSystem`, for a mass-1 system `M`. -/
def CutExists (M : FiniteMassSubmoduleSystem.{0} K) (a : Action (eventuallyFixingGL p) M) : Prop :=
  ∀ {ι : Type} (𝒢 : ι → PointHyperplaneModel a) {X : PointHyperplaneModel a}, (∀ i, Compatible X (𝒢 i)) →
    (∀ i k, Compatible (𝒢 i) (𝒢 k)) → ∀ {δ : ℝ}, 0 < δ → ∀ (s : Finset ι) {ε : ℝ}, 0 < ε →
    ∃ η > 0, ∀ Φ : ZModTailDistSigData X η, ∃ (Φ' : ZModTailDistSigData X ε) (D : FiniteMassSubmoduleSystem.LaxHom M M),
      SubalgebraEndTopIntIdemData 𝒢 Φ Φ' D ∧ ∀ i ∈ s, polynomialMvPolynomial_2 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ

/-- (Sig) release `icoEqTop`: the explicit cell-evaluated signature, for every action on `M`. -/
def SigExists (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) {ε : ℝ}, 0 < ε →
    ∃ j₀ ϱ₀, ∀ j ≥ j₀, ∀ ϱ ≥ ϱ₀, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
      ∃ Φ : ZModTailDistSigData X ε, Φ.H = X.topInProof_22 j θ ϱ ∧ (∀ Z, Φ.ElimInrCondition_2 0 Z) ∧
        (∀ Y, Φ.elimInr ε Y) ∧ Φ.DerivationIntermediateFieldCondition 0

/-- (Eval) release `topEqSetoid` and `subgroupZModEqSetoid`. -/
def SigEval (M : FiniteMassSubmoduleSystem.{0} K) (a : Action (eventuallyFixingGL p) M) : Prop :=
  (∀ (X : PointHyperplaneModel a) (j : ℕ) (θ : ℝ) (ϱ : ℕ), X.topInProof_22 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
      (univInvFun_2 X.pointFiltration).subInProof_12 j (0 : K) (supportMonomial_3 p X.antipodal j θ ϱ)) ∧
  ∀ (X : PointHyperplaneModel a) (h : L2Filtration.IsOpposite (X.h 1) (X.f 1)) (j : ℕ) (θ : ℝ) (ϱ : ℕ),
    a.smul (subgroupZMod_5 p 0 1) (X.evalIdentity_3.topInProof_22 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.evalIdentity_3.V') =
      (univInvFun_2 X.pointFiltration).subInProof_12 j (0 : K) (supportMonomial_3 p h j θ ϱ)

/-- (Align) release `icoGe_2`: alignment of two cell evaluations of a Frobenius limit. -/
def Aligned (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' β β' : M.F} (H : ComapBoundStepData α α' β β')
    (hβ : L2Filtration.IsOpposite β' β), (∀ v ∈ T, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') (z v)) →
    ∀ {ε : ℝ}, 0 < ε → ∀ (j₀ ϱ₀ : ℕ), ∃ ϱ ≥ ϱ₀, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((submoduleInProof_34 p T z).subInProof_12 j' (0 : K) (supportMonomial_3 p H.hValueEqZero_2 j' 0 ϱ))
        ((supportMonomial_3 p H.hValueEqZero_2 j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration
          ((submoduleInProof_34 p T z).subInProof_12 j (0 : K) (supportMonomial_3 p hβ j θ' ϱ))) ≤ ε

/-- The small cone and compatibility facts the assembly reads (each a release lemma of a few lines; release names in
brackets). -/
structure SmallFacts (M : FiniteMassSubmoduleSystem.{0} K) : Prop where
  /-- [`SubalgebraEndTopIntIdemData.matrixNonpos`] the cut raises pairings with filtrations balanced against the family. -/
  cutMono : ∀ {a : Action (eventuallyFixingGL p) M} {ι : Type} {𝒢 : ι → PointHyperplaneModel a} {X : PointHyperplaneModel a}
    {η ε : ℝ} {Φ : ZModTailDistSigData X η} {Φ' : ZModTailDistSigData X ε} {D : FiniteMassSubmoduleSystem.LaxHom M M},
    SubalgebraEndTopIntIdemData 𝒢 Φ Φ' D → ∀ {x : M.F}, (∀ i, (𝒢 i).IsBalancedAt 0 x) → ∀ y, conePairing y x ≤ conePairing (D.mapFiltration y) x
  /-- [`SubalgebraEndTopIntIdemData.sig`] the cut commutes with forming `sig`. -/
  cutSig : ∀ {a : Action (eventuallyFixingGL p) M} {ι : Type} {𝒢 : ι → PointHyperplaneModel a} {X : PointHyperplaneModel a}
    {η ε : ℝ} {Φ : ZModTailDistSigData X η} {Φ' : ZModTailDistSigData X ε} {D : FiniteMassSubmoduleSystem.LaxHom M M},
    SubalgebraEndTopIntIdemData 𝒢 Φ Φ' D → (∀ i, Compatible X (𝒢 i)) → polynomialMvPolynomial_2 X.V X.V' Φ.H₀ ≤ 0 →
      Φ'.sig = D.mapFiltration Φ.sig
  /-- [`hxTopLe`] a cell projection raises pairings with filtrations split by the cell. -/
  cellMono : ∀ (c : TopIntSmulSubData M) {x : M.F}, L2Filtration.PairingsCancelOnSteps c.z c.z' x → ∀ y,
    conePairing y x ≤ conePairing (c.valueNonnegPolynomialLe.mapFiltration y) x
  /-- [`supportMonomial_5`] the cell of an opposite pair splits what the pair splits. -/
  cellSplits : ∀ {n n' : M.F} (h : L2Filtration.IsOpposite n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) {x : M.F},
    L2Filtration.PairingsCancelOnSteps n n' x →
      L2Filtration.PairingsCancelOnSteps (supportMonomial_3 p h j θ ϱ).z (supportMonomial_3 p h j θ ϱ).z' x
  /-- [`matrixLeDist`] Cauchy–Schwarz in the cone. -/
  cs : ∀ x y y' : M.F, conePairing x y - conePairing x y' ≤ radius x * dist y y'
  /-- [`topEqOrNe`] the pairs (f₀, h₀), (f₁, h₁) of a model commute. -/
  commute : ∀ {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a), ComapBoundStepData (X.f 0) (X.h 0) (X.f 1) (X.h 1)
  /-- [`eqOrNeElim`] f₁, h₁ are opposite. -/
  opp : ∀ {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) (i : ℕ), L2Filtration.IsOpposite (X.f i) (X.h i)
  /-- [`Compatible.setoidInProof_5`] point filtrations are split by (V, V′). -/
  pointsSplit : ∀ {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) (s : OnePoint (ZMod p)),
    L2Filtration.PairingsCancelOnSteps (X.f 0 ⊞₂ X.f 1) (X.h 0 ⊞₂ X.h 1) (X.pointFiltration s)
  /-- [`topStep`] -/
  balV : ∀ {a : Action (eventuallyFixingGL p) M} {G X : PointHyperplaneModel a}, Compatible G X → X.IsBalancedAt 0 G.V ∧ X.IsBalancedAt 0 G.V'
  /-- [`eqOrNeInl`] -/
  balI : ∀ {a : Action (eventuallyFixingGL p) M} {G X : PointHyperplaneModel a}, Compatible G X → ∀ i : ℕ,
    X.IsBalancedAt 0 (G.f i) ∧ X.IsBalancedAt 0 (G.h i)
  /-- [`valueNonpos_12`] exact domination ⇒ balance at (V, V′) of every compatible model. -/
  domV : ∀ {a : Action (eventuallyFixingGL p) M} {X G : PointHyperplaneModel a} {ε : ℝ} {Φ : ZModTailDistSigData X ε},
    (∀ Z, Φ.ElimInrCondition_2 0 Z) → Compatible X G → polynomialMvPolynomial_2 G.V G.V' Φ.H₀ ≤ 0
  /-- [`valueNonpos_4`] exact domination ⇒ balance at index 2. -/
  dom2 : ∀ {a : Action (eventuallyFixingGL p) M} {X G : PointHyperplaneModel a} {ε : ℝ} {Φ : ZModTailDistSigData X ε},
    (∀ Z, Φ.ElimInrCondition_2 0 Z) → Compatible X G → polynomialMvPolynomial_2 (G.f 2) (G.h 2) Φ.H₀ ≤ 0
  /-- [`addBound_209`] balance at index 1 from index 0 and (V, V′). -/
  idx1 : ∀ {a : Action (eventuallyFixingGL p) M} (G : PointHyperplaneModel a) (y : M.F),
    polynomialMvPolynomial_2 (G.f 1) (G.h 1) y ≤ polynomialMvPolynomial_2 (G.f 0) (G.h 0) y + polynomialMvPolynomial_2 G.V G.V' y
  /-- [`addBound_205`] radius of `fromBlocksIdentity`. -/
  radB : ∀ {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {ε : ℝ} (Φ : ZModTailDistSigData X ε),
    radius Φ.fromBlocksIdentity ≤ radius X.onePointInfty_3 + ε + (p + 1) / 2 * radius (X.f 0)
  /-- [`subgroupZMod_45`] the swapped `fromBlocksIdentity` of a dominating dual signature is balanced. -/
  movedBal : ∀ {a : Action (eventuallyFixingGL p) M} {X G : PointHyperplaneModel a} {ε : ℝ}
    {Ψ : ZModTailDistSigData X.evalIdentity_3 ε}, (∀ Z, Ψ.ElimInrCondition_2 0 Z) → Compatible X G →
      G.IsBalancedAt 0 (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity)

/-- **Ours.** `matrixBound_54` from (Cut), (Sig), (Eval), (Align) and the small facts. -/
theorem matrixBound_54_of {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
    (cutH : CutExists M a) (sigH : SigExists (p := p) M) (evalH : SigEval M a) (alignH : Aligned (p := p) M)
    (F : SmallFacts (p := p) M)
    {ι : Type} [Fintype ι] (𝒢 : ι → PointHyperplaneModel a)
    (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ZModTailDistSigData (𝒢 i₀) ε) (Ψ : ZModTailDistSigData (𝒢 i₀).evalIdentity_3 ε), Φ.DerivationIntermediateFieldCondition ε ∧ (∀ i, Φ.AtTopCondition_3 (𝒢 i) ε) ∧
      conePairing Ψ.sig Ψ.fromBlocksIdentity - ε ≤ conePairing Φ.sig (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity) := by
  set X := 𝒢 i₀
  have hc : ∀ i, Compatible X (𝒢 i) := h i₀
  obtain ⟨η, hη, finrankBound_7⟩ := cutH 𝒢 hc h hε Finset.univ hε
  obtain ⟨j₁, hFibre, fibre⟩ := sigH X hη
  obtain ⟨j₂, hS4, hE82⟩ := sigH X.evalIdentity_3 hε
  set B := radius X.evalIdentity_3.onePointInfty_3 + ε + (p + 1) / 2 * radius (X.evalIdentity_3.f 0)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (valueNonneg _) hε)
    (mul_nonneg (by positivity) (valueNonneg _))
  have hz : ∀ v ∈ onePoint_7 p K, L2Filtration.PairingsCancelOnSteps (X.f 0 ⊞₂ X.f 1) (X.h 0 ⊞₂ X.h 1)
      (onePoint_6 p X.pointFiltration v) := fun v hv => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hv
    have e : onePoint_6 p X.pointFiltration (onePointEmbedding (K := K) p s) = X.pointFiltration s :=
      congrArg X.pointFiltration (Function.leftInverse_invFun (onePointEmbedding p).injective s)
    rw [e]
    exact F.pointsSplit X s
  obtain ⟨ϱ, hLamBound_3, j, hj, j', hj', θ', hIcoMembership, isOpenMemTarget⟩ := alignH (onePoint_7 p K) (onePoint_6 p X.pointFiltration) (F.commute X)
    (F.opp X 1).symm hz (div_pos hε hB) (max j₁ j₂) (max hFibre hS4)
  obtain ⟨Φ₀, H₀, pos, -, ifa⟩ := fibre j' (le_of_max_le_left hj') ϱ (le_of_max_le_left hLamBound_3) 0 ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hΨ, pos', -, -⟩ := hE82 j (le_of_max_le_right hj) ϱ (le_of_max_le_right hLamBound_3) θ' hIcoMembership
  have e₁ : (submoduleInProof_34 p (onePoint_7 p K) (onePoint_6 p X.pointFiltration)) = univInvFun_2 X.pointFiltration := rfl
  rw [e₁, ← evalH.1, ← evalH.2, ← H₀, ← hΨ] at isOpenMemTarget
  change dist Φ₀.sig ((supportMonomial_3 p (F.commute X).hValueEqZero_2 j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration
    (a.smul (subgroupZMod_5 p 0 1) Ψ.sig)) ≤ ε / B at isOpenMemTarget
  obtain ⟨Φ, D, cut, small⟩ := finrankBound_7 Φ₀
  have dlm : ∀ {x x' : M.F}, (∀ i, (𝒢 i).IsBalancedAt 0 x ∧ (𝒢 i).IsBalancedAt 0 x') →
      polynomialMvPolynomial_2 x x' Φ.H₀ ≤ polynomialMvPolynomial_2 x x' Φ₀.H₀ := fun {x x'} hx => by
    change -(conePairing Φ.H₀ x + conePairing Φ.H₀ x') ≤ -(conePairing Φ₀.H₀ x + conePairing Φ₀.H₀ x')
    rw [cut.H₀]
    linarith [F.cutMono cut (fun i => (hx i).1) Φ₀.H₀, F.cutMono cut (fun i => (hx i).2) Φ₀.H₀]
  have dom : Φ.DerivationIntermediateFieldCondition ε := fun N φ hφ n n' hn hk =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hε.le (valueNonneg n)) _).trans
      (cut.intermediateFieldAlgebraicNumbers 0 ifa N φ hφ n n' hn hk)
  refine ⟨Φ, Ψ, dom, fun i n hn => ?_, ?_⟩
  · have V := (dlm fun k => F.balV (h i k)).trans (F.domV pos (hc i))
    have two := (dlm fun k => F.balI (h i k) 2).trans (F.dom2 pos (hc i))
    have zero := small i (Finset.mem_univ i)
    interval_cases n
    · exact zero
    · linarith [F.idx1 (𝒢 i) Φ.H₀]
    · exact two.trans hε.le
  · set u := a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity
    have bal : ∀ i, (𝒢 i).IsBalancedAt 0 u := fun i => F.movedBal pos' (hc i)
    have subCard := F.cellMono _ (F.cellSplits (F.commute X).hValueEqZero_2 j' 0 ϱ (bal i₀)) (a.smul (subgroupZMod_5 p 0 1) Ψ.sig)
    have evalBoundInProof := F.cs u ((supportMonomial_3 p (F.commute X).hValueEqZero_2 j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration (a.smul (subgroupZMod_5 p 0 1) Ψ.sig)) Φ₀.sig
    have hu : radius u = radius Ψ.fromBlocksIdentity := coneIdentity_4 _ _ _
    have err : radius u * dist ((supportMonomial_3 p (F.commute X).hValueEqZero_2 j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration (a.smul (subgroupZMod_5 p 0 1) Ψ.sig)) Φ₀.sig ≤ ε := by
      rw [dist_comm, hu]
      exact (mul_le_mul (F.radB Ψ) isOpenMemTarget dist_nonneg hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
    rw [matrixIdentity u, matrixIdentity u] at evalBoundInProof
    have inv : conePairing (a.smul (subgroupZMod_5 p 0 1) Ψ.sig) u = conePairing Ψ.sig Ψ.fromBlocksIdentity :=
      matrixIdentity_20 _ _ _ _
    rw [F.cutSig cut hc (F.domV pos X.topConstSmul), ← inv]
    linarith [F.cutMono cut bal Φ₀.sig]



/-! ## Layer B: the explicit signature (`icoEqTop`) -/

/-- Mathlib only: a continuous `E` with `E 0 = 0` is `≤ ε` near `0⁺` (same statement as release `toSubmoduleBound_3`). -/
theorem eventually_le_of_continuous {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in nhdsWithin 0 (Set.Ioi 0), E η ≤ ε :=
  ((hE.tendsto' 0 0 h0).eventually (eventually_le_nhds hε)).filter_mono nhdsWithin_le_nhds

/-- What the explicit signature reads about the cell condition `AtTopMeasureCondition X j c η`
(release names in brackets). -/
structure SigFacts (M : FiniteMassSubmoduleSystem.{0} K) : Prop where
  /-- [`supportMonomialTop`] the cell of (f₀, h₀) at depth j approximates (p^j f₀, p^j h₀). -/
  top : ∀ {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) (j : ℕ) {θ : ℝ}, θ ∈ Set.Ico (0 : ℝ) 1 → ∀ ϱ : ℕ,
    AtTopMeasureCondition X j (supportMonomial_3 p X.antipodal j θ ϱ) (dist (X.f 0) ((X.f 0).truncate ϱ) + 2 / p ^ j)
  /-- [`L2Filtration.tendstoGtDist_2`] tails of an L² filtration go to 0. -/
  tail : ∀ x : M.F, Tendsto (fun n : ℕ => dist x (x.truncate n)) atTop (nhds 0)
  /-- [`AtTopMeasureCondition.appHzAIdentityEq`] equivariance. -/
  equiv : ∀ {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ},
    AtTopMeasureCondition X j c η → ∀ (g : eventuallyFixingGL p) {v : FpSpace p}, v ≠ 0 →
      a.smul (valuationEqOne_7 p succSuccInjective g) (arithmeticAllDegreesForm_2 X j c v) = arithmeticAllDegreesForm_2 X j c (g.1 v)
  /-- [`mulZeroEq`] scalar invariance. -/
  smulInv : ∀ {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) (j : ℕ) (c : TopIntSmulSubData M) {r : ZMod p},
    r ≠ 0 → ∀ v : FpSpace p, arithmeticAllDegreesForm_2 X j c (r • v) = arithmeticAllDegreesForm_2 X j c v
  /-- [`matrixIdentitySumIdentityEq`] radius = radius of the star. -/
  rad : ∀ {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) (j : ℕ) (c : TopIntSmulSubData M),
    radius (arithmeticAllDegreesForm_2 X j c (e p 0)) = radius X.onePointInfty_3
  /-- [`distIdentity_79`] same tail profile as the star. -/
  tailEq : ∀ {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) (j : ℕ) (c : TopIntSmulSubData M) (A : ℝ≥0),
    dist (arithmeticAllDegreesForm_2 X j c (e p 0)) ((arithmeticAllDegreesForm_2 X j c (e p 0)).truncate A) =
      dist X.onePointInfty_3 (X.onePointInfty_3.truncate A)
  /-- [`valueEqZero_307`] centred. -/
  mean : ∀ {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) (j : ℕ) (c : TopIntSmulSubData M),
    (arithmeticAllDegreesForm_2 X j c (e p 0)).firstMoment = 0
  /-- [`AtTopMeasureCondition.comapBoundZeroLeOneLe`] near-balance at i ≤ 2. -/
  bal : ∀ {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ},
    AtTopMeasureCondition X j c η → ∀ i ≤ 2,
      polynomialMvPolynomial_2 (X.f i) (X.h i) (arithmeticAllDegreesForm_2 X j c (e p 0)) ≤ 2 * η * radius X.onePointInfty_3
  /-- [`AtTopMeasureCondition.powLeMul_7`] the pairing with f₀ + f₁. -/
  pair : ∀ {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ},
    AtTopMeasureCondition X j c η →
      |conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (X.f 0) + conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (X.f 1) -
        (p + 1) * radius (X.f 0) ^ 2| ≤ 2 * η * radius X.onePointInfty_3
  /-- [`AtTopMeasureCondition.finsuppEqAdd`] **extremality**: the plane count over P²(F_p). -/
  extremal : ∀ {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ},
    AtTopMeasureCondition X j c η →
      (p ^ 2 + p + 1) * (X.aevalIdentity_4 - p * radius (X.f 0) ^ 2) ≤
        matrixInProof_54 (fun s => arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
          ((p + 1) * (2 * η * radius X.onePointInfty_3) + p * (2 * η * radius (X.f 0) + η ^ 2) +
            2 * ((2 * p + 1) * η) * ((p + 1) * radius X.onePointInfty_3 + p * radius (X.f 0)) + ((2 * p + 1) * η) ^ 2)
  /-- [`AtTopMeasureCondition.aIdentity`] exact domination in balanced directions. -/
  dom : ∀ {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ},
    AtTopMeasureCondition X j c η → ∀ {Z : M.F}, X.IsBalancedAt 0 Z →
      ∑ s, conePairing (X.F (pointVector s)) Z ≤ conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) Z
  /-- [`AtTopMeasureCondition.existsArithmeticAbelianHeights`] the `elimInr` bound. -/
  elim : ∀ {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ},
    AtTopMeasureCondition X j c η → ∀ {Y : PointHyperplaneModel a}, X.IsBalancedAt 0 (Y.f 0) →
      Y.aevalIdentity_4 ≤ X.aevalIdentity_4 + 2 * (p + 1) * conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
        2 * ((p + 1) * radius (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * radius X.onePointInfty_3
  /-- [`appCone_5`] exact domination in every rank-preserving image. -/
  domImage : ∀ {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) (j : ℕ) (θ : ℝ) (ϱ : ℕ)
    {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) {n n' : N.F},
    L2Filtration.IsOpposite n n' → (∀ x, L2Filtration.PairingsCancelOnSteps n n' (FiniteMassSubmoduleSystem.mapFiltration φ hφ x)) →
      ∑ s, conePairing (FiniteMassSubmoduleSystem.mapFiltration φ hφ (X.F (pointVector s))) n ≤
        conePairing (FiniteMassSubmoduleSystem.mapFiltration φ hφ (arithmeticAllDegreesForm_2 X j (supportMonomial_3 p X.antipodal j θ ϱ) (e p 0))) n

/-- **Ours.** `icoEqTop` (hence `SigExists`) from the cell-condition facts. -/
theorem icoEqTop_of {M : FiniteMassSubmoduleSystem.{0} K} (S : SigFacts (p := p) M) {a : Action (eventuallyFixingGL p) M}
    (X : PointHyperplaneModel a) {ε : ℝ} (hε : 0 < ε) : ∃ j₀ ϱ₀, ∀ j ≥ j₀, ∀ ϱ ≥ ϱ₀, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : ZModTailDistSigData X ε, Φ.H = X.topInProof_22 j θ ϱ ∧ (∀ Z, Φ.ElimInrCondition_2 0 Z) ∧ (∀ Y, Φ.elimInr ε Y) ∧
      Φ.DerivationIntermediateFieldCondition 0 := by
  have hS : 0 ≤ radius X.onePointInfty_3 := dist_nonneg
  obtain ⟨η, hM4, hM3, hη⟩ := ((eventually_le_of_continuous (E := fun η => 4 * (p + 1) * η * radius X.onePointInfty_3)
    (by fun_prop) (by simp) hε).and ((eventually_le_of_continuous (E := fun η =>
      (p + 1) * (2 * η * radius X.onePointInfty_3) + p * (2 * η * radius (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * radius X.onePointInfty_3 + p * radius (X.f 0)) + ((2 * p + 1) * η) ^ 2)
    (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have h2 : 2 * η * radius X.onePointInfty_3 ≤ ε := by nlinarith [mul_nonneg hη.le hS, Nat.cast_nonneg (α := ℝ) p]
  have cellLim : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (nhds 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (cellLim.eventually (eventually_le_nhds (half_pos hη)))
  obtain ⟨ϱ₀, hϱ₀⟩ := eventually_atTop.1 ((S.tail (X.f 0)).eventually (eventually_le_nhds (half_pos hη)))
  refine ⟨j₀, ϱ₀, fun j hj ϱ hϱ θ hθ => ?_⟩
  have vb := S.top X j hθ ϱ
  have le : dist (X.f 0) ((X.f 0).truncate ϱ) + 2 / p ^ j ≤ η := by linarith [hj₀ j hj, hϱ₀ ϱ hϱ]
  have h : AtTopMeasureCondition X j (supportMonomial_3 p X.antipodal j θ ϱ) η :=
    ⟨vb.inv, vb.comapBound, vb.isOpenMemTarget.trans le, vb.valuationIff_2.trans le⟩
  refine ⟨{ H := arithmeticAllDegreesForm_2 X j (supportMonomial_3 p X.antipodal j θ ϱ)
            hToLinearMapIdentity := fun g _ => S.equiv h g
            smulTopEq := fun _ v hr => S.smulInv X j _ hr v
            tail := fun A => by rw [S.tailEq]; linarith
            norm := by rw [S.rad, sub_self, abs_zero]; exact hε.le
            mean := by rw [S.mean, abs_zero]; exact hε.le
            comapBoundZeroLeOneLe := fun i hi => (S.bal h i hi).trans h2
            hMatrixBound_5 := (S.pair h).trans h2
            finsuppEqAdd := (S.extremal h).trans (add_le_add le_rfl hM3) }, rfl, fun Z hZ => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using S.dom h hZ
  · refine (S.elim h hY).trans (add_le_add le_rfl (hM4.trans ?_))
    exact le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right dist_nonneg))
  · simpa using S.domImage X j θ ϱ φ (hφ Unit) hn hk


/-! ## Layer C: the alignment (`icoGe_2`) -/

/-- What the alignment reads (release names in brackets), for a mass-1 system `M`. -/
structure AlignFacts (M : FiniteMassSubmoduleSystem.{0} K) : Prop where
  /-- [`zIdentityLeMul` = `supportMonomialDistinct`] **random-phase averaging**: refining a common coarse cell of the box
  sum, the J phase-shifted cells of (α, α′) give, on average over the J phases, ε-close cell evaluations to the
  phase-i/J cells of (β′, β). -/
  avg : ∀ {α α' β β' : M.F} (H : ComapBoundStepData α α' β β') (hβ : L2Filtration.IsOpposite β' β) (ξ : MonotoneCharZeroCondition p M),
    (∀ t, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.ringHomBound t)) → ∀ (s : OnePoint K) {ε : ℝ}, 0 < ε →
    ∃ ϱ₀ J : ℕ, 0 < J ∧ ∀ ϱ ≥ ϱ₀, ∀ j, ∃ (e : TopIntSmulSubData M) (c : Fin J → TopIntSmulSubData M),
      (∀ S, L2Filtration.PairingsCancelAt (α ⊞₂ β) (α' ⊞₂ β') S → L2Filtration.PairingsCancelAt e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = BinaryForms.roundedTruncation R (κ • (α ⊞₂ β))) ∧
      (∀ i, SupportMonomialComapBoundStepStep e (c i) fun m => supportMonomial_3 p H.hValueEqZero_2 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.subInProof_12 j s (c i)) (ξ.subInProof_12 j s (supportMonomial_3 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε
  /-- [`distGe_4`] **uniform cell approximation of the Frobenius limit**: evaluation in the depth-j′ phase-0 cell is
  ε-close to the cell projection of the depth-j evaluation in any refinement of the phase-shifted cells. -/
  conv : ∀ (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' : M.F} (h : L2Filtration.IsOpposite α α') (ϱ : ℕ) {ε : ℝ}, 0 < ε →
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : TopIntSmulSubData M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, L2Filtration.PairingsCancelOnSteps e.z e.z' (z v)) → L2Filtration.PairingsCancelOnSteps e.z e.z' α →
      L2Filtration.PairingsCancelOnSteps e.z e.z' α' →
      SupportMonomialComapBoundStepStep e c (fun m => supportMonomial_3 p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((submoduleInProof_34 p T z).subInProof_12 j' (0 : K) (supportMonomial_3 p h j' 0 ϱ))
          ((supportMonomial_3 p h j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration ((submoduleInProof_34 p T z).subInProof_12 j (0 : K) c)) ≤ ε
  /-- [`ComapBoundStepData` + `matrixNonposMatrixIdentity` + `matrixIdentityHnEq`] the box sum of two commuting
  opposite pairs is an opposite pair that splits α, α′ and everything split by both pairs. -/
  box : ∀ {α α' β β' : M.F}, ComapBoundStepData α α' β β' →
    L2Filtration.IsOpposite (α ⊞₂ β) (α' ⊞₂ β') ∧
    L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') α ∧ L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') α'
  /-- [`onePointLab` + `submoduleIdentity_2`] the fibres of a Frobenius limit are split by every opposite pair that
  splits all its inputs. -/
  fibSplit : ∀ (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {n n' : M.F}, L2Filtration.IsOpposite n n' →
    (∀ v ∈ T, L2Filtration.PairingsCancelOnSteps n n' (z v)) → ∀ t,
      L2Filtration.PairingsCancelOnSteps n n' ((submoduleInProof_34 p T z).ringHomBound t)
  /-- [`lipschitzWithInProof_3`] cell projections are 1-Lipschitz. -/
  lip : ∀ c : TopIntSmulSubData M, LipschitzWith 1 c.valueNonnegPolynomialLe.mapFiltration

/-- **Ours.** `icoGe_2` (hence `Aligned`) from averaging, convergence and splitting facts. -/
theorem icoGe_2_of {M : FiniteMassSubmoduleSystem.{0} K} (A : AlignFacts (p := p) M) : Aligned (p := p) M := by
  intro T z α α' β β' H hβ hz ε hε j₀ ϱ₀
  obtain ⟨hopp, hα, hα'⟩ := A.box H
  have fib (t) : L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') ((submoduleInProof_34 p T z).ringHomBound t) :=
    A.fibSplit T z hopp hz t
  obtain ⟨ϱ₁, J, hJ, avgH⟩ := A.avg H hβ (submoduleInProof_34 p T z) fib (0 : K) (half_pos hε)
  obtain ⟨j₁, refine⟩ := A.conv T z H.hValueEqZero_2 (max ϱ₀ ϱ₁) (half_pos hε)
  obtain ⟨e, c, cut, -, hc, sum⟩ := avgH (max ϱ₀ ϱ₁) (le_max_right _ _) (max j₀ j₁)
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (g := fun _ => ε / 2) Finset.univ_nonempty (sum.trans_eq (by simp))
  have toE : ∀ {x : M.F}, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') x → L2Filtration.PairingsCancelOnSteps e.z e.z' x :=
    fun hx t => cut _ (hx t)
  obtain ⟨j₂, vb⟩ := refine (max j₀ j₁) (le_max_right _ _) e (c i) _
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v hv => toE (hz v hv)) (toE hα) (toE hα') (hc i)
  have pos : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  refine ⟨max ϱ₀ ϱ₁, le_max_left _ _, max j₀ j₁, le_max_left _ _, max j₀ j₂, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one pos).2 (Nat.cast_lt.2 i.2)⟩, ?_⟩
  have cutL := (A.lip (supportMonomial_3 p H.hValueEqZero_2 (max j₀ j₂) 0 (max ϱ₀ ϱ₁))).dist_le_mul_of_le hi
  rw [NNReal.coe_one, one_mul] at cutL
  exact (dist_triangle _ _ _).trans ((add_le_add (vb _ (le_max_right _ _)) cutL).trans_eq (add_halves ε))


/-! ## Layer D: the extremality field (`AtTopMeasureCondition.finsuppEqAdd`) from the plane count -/

/-- What the extremality field reads (release names in brackets). -/
structure PlaneFacts (M : FiniteMassSubmoduleSystem.{0} K) : Prop where
  /-- [`ResidueGeometry.finsuppEqAdd`] **the plane count over P²(F_p)**: line limits minus p·points ≤ iterated limit. -/
  count : ∀ (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K),
    let z₀ : M.F := ((BinaryForms.Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z
    let w : M.F := ((BinaryForms.Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z'
    ∑ j, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)) ^ 2 +
        ∑ a, ∑ b, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_13 z a b)) ^ 2 -
        p * (radius z₀ ^ 2 + ∑ j, ∑ a, radius (z j a) ^ 2) ≤
      radius (frobeniusLimit p (onePoint_7 p K) (onePoint_6 p fun j =>
        (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)).subInProof_12 f OnePoint.infty c) s ⊞₂ (p : ℝ≥0) • w) ^ 2
  /-- [`AtTopMeasureCondition.subLeMatrix_8`] every line through the special point has star radius up to η. -/
  star : ∀ {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ},
    AtTopMeasureCondition X j c η → ∀ i, radius X.onePointInfty_3 - η ≤
      matrixInProof_54 (elimZMod_2 X (((BinaryForms.Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i)
  /-- [`matrixIdentity_188`] radius of a Frobenius limit = radius of any fibre. -/
  rad : ∀ z : OnePoint (ZMod p) → M.F, radius (univInvFun_2 z) = matrixInProof_54 z
  /-- [`AtTopMeasureCondition.logHeightLeBound`] the iterated limit vs. the signature's lines. -/
  upper : ∀ {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ},
    AtTopMeasureCondition X j c η →
      radius (frobeniusLimitFp (fun i => (univInvFun_2 (elimZMod_2 X (((BinaryForms.Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i)).subInProof_12 j OnePoint.infty c)
          OnePoint.infty ⊞₂ (p : ℝ≥0) • ((BinaryForms.Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z') ≤
        matrixInProof_54 (fun s => arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η
  /-- [`AtTopMeasureCondition.matrixBound_34`] a crude upper bound for the same quantity. -/
  crude : ∀ {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ},
    AtTopMeasureCondition X j c η →
      matrixInProof_54 (fun s => arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
        (p + 1) * radius X.onePointInfty_3 + p * radius (X.f 0)
  /-- [`matrixIdentity_677`] every other line of the plane has star radius (GL moves it to the standard line). -/
  lines : ∀ {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) (r r' : ZMod p),
    matrixInProof_54 (elimOnePoint_2 X r r') = radius X.onePointInfty_3
  /-- [`powIdentityInftyEq`] every point of the plane has radius |f₀|. -/
  pts : ∀ {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) (i : OnePoint (ZMod p)) (r : ZMod p),
    radius (zModOnePoint_6 X i r) = radius (X.f 0)
  /-- [`onePointEqAdd`] |P¹(F_p)| = p + 1. -/
  card : ∀ t : ℝ, ∑ _s : OnePoint (ZMod p), t = (p + 1) * t

/-- **Ours.** The extremality field of the explicit signature from the plane count. -/
theorem extremal_of {M : FiniteMassSubmoduleSystem.{0} K} (P : PlaneFacts (p := p) M) {a : Action (eventuallyFixingGL p) M}
    {X : PointHyperplaneModel a} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ} (h : AtTopMeasureCondition X j c η) :
    (p ^ 2 + p + 1) * (X.aevalIdentity_4 - p * radius (X.f 0) ^ 2) ≤
      matrixInProof_54 (fun s => arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
        ((p + 1) * (2 * η * radius X.onePointInfty_3) + p * (2 * η * radius (X.f 0) + η ^ 2) +
          2 * ((2 * p + 1) * η) * ((p + 1) * radius X.onePointInfty_3 + p * radius (X.f 0)) + ((2 * p + 1) * η) ^ 2) := by
  set δ := ((BinaryForms.Frobenius.ofPerfectRing K p).Q j)⁻¹
  have count : ∑ i, radius (univInvFun_2 (elimZMod_2 X (δ • c.z) i)) ^ 2 + ∑ r, ∑ r', radius (univInvFun_2 (elimOnePoint_2 X r r')) ^ 2 -
      p * (radius (δ • c.z) ^ 2 + ∑ i, ∑ r, radius (zModOnePoint_6 X i r) ^ 2) ≤
      radius (frobeniusLimitFp (fun i => (univInvFun_2 (elimZMod_2 X (δ • c.z) i)).subInProof_12 j OnePoint.infty c) OnePoint.infty ⊞₂
        (p : ℝ≥0) • δ • c.z') ^ 2 := P.count j c (zModOnePoint_6 X) OnePoint.infty
  have hη : 0 ≤ η := dist_nonneg.trans h.isOpenMemTarget
  have hS : 0 ≤ radius X.onePointInfty_3 := dist_nonneg
  have hf : 0 ≤ radius (X.f 0) := dist_nonneg
  have hp : (0 : ℝ) ≤ p := by positivity
  have star (i) : radius X.onePointInfty_3 ^ 2 - 2 * η * radius X.onePointInfty_3 ≤ radius (univInvFun_2 (elimZMod_2 X (δ • c.z) i)) ^ 2 := by
    have h₁ := P.star h i
    rw [← P.rad] at h₁
    have h₀ : 0 ≤ radius (univInvFun_2 (elimZMod_2 X (δ • c.z) i)) := dist_nonneg
    nlinarith [sq_nonneg (radius X.onePointInfty_3 - radius (univInvFun_2 (elimZMod_2 X (δ • c.z) i)))]
  have stars := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => star i
  have label : radius (δ • c.z) ^ 2 ≤ (radius (X.f 0) + η) ^ 2 := by
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    unfold radius
    linarith [dist_triangle (δ • c.z) (X.f 0) 0, h.isOpenMemTarget]
  have upper := pow_le_pow_left₀ (show (0:ℝ) ≤ radius _ from dist_nonneg) (P.upper h) 2
  have bound := mul_le_mul_of_nonneg_left (P.crude h) (show 0 ≤ 2 * ((2 * p + 1) * η) by positivity)
  simp only [P.rad (elimOnePoint_2 X _ _), P.lines, P.pts, P.card] at count stars
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at count
  show ((p : ℝ) ^ 2 + p + 1) * (radius X.onePointInfty_3 ^ 2 - p * radius (X.f 0) ^ 2) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left label hp]

/-! ## The release leaves plug in (imported versions; these cite release theorems) -/

theorem smallFacts_release (M : FiniteMassSubmoduleSystem.{0} K) : SmallFacts (p := p) M where
  cutMono cut _ hx y := cut.matrixNonpos hx y
  cutSig cut hc hV := cut.sig hc hV
  cellMono c _ hx y := hxTopLe c hx y
  cellSplits h j θ ϱ _ hx := supportMonomial_5 h j θ ϱ hx
  cs x y y' := matrixLeDist x y y'
  commute X := topEqOrNe X
  opp X i := eqOrNeElim X i
  pointsSplit X s := (X.topConstSmul.setoidInProof_5 s).1
  balV h := topStep h
  balI h i := eqOrNeInl h i
  domV hΦ hc := valueNonpos_12 hΦ hc
  dom2 hΦ hc := valueNonpos_4 hΦ hc
  idx1 G y := addBound_209 G y
  radB Φ := addBound_205 Φ
  movedBal hΨ hc := subgroupZMod_45 hΨ hc

theorem matrixBound_54_imported {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (hM : M.mass = 1)
    {ι : Type} [Fintype ι] (𝒢 : ι → PointHyperplaneModel a)
    (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ZModTailDistSigData (𝒢 i₀) ε) (Ψ : ZModTailDistSigData (𝒢 i₀).evalIdentity_3 ε), Φ.DerivationIntermediateFieldCondition ε ∧ (∀ i, Φ.AtTopCondition_3 (𝒢 i) ε) ∧
      conePairing Ψ.sig Ψ.fromBlocksIdentity - ε ≤ conePairing Φ.sig (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity) :=
  matrixBound_54_of (fun _ _ hc h _ hδ s _ hε => existsSubalgebraEndSubmoduleSystem hM hc h hδ s hε)
    (fun X _ hε => icoEqTop hM X hε) ⟨fun X j θ ϱ => topEqSetoid hM X j θ ϱ, fun X h j θ ϱ => subgroupZModEqSetoid hM X h j θ ϱ⟩
    (fun T z _ _ _ _ H hβ hz _ hε j₀ ϱ₀ => icoGe_2 hM T z H hβ hz hε j₀ ϱ₀) (smallFacts_release M) 𝒢 h i₀ hε

theorem sigFacts_release {M : FiniteMassSubmoduleSystem.{0} K} (hM : M.mass = 1) : SigFacts (p := p) M where
  top X j _ hθ ϱ := supportMonomialTop hM X j hθ ϱ
  tail x := L2Filtration.tendstoGtDist_2 x
  equiv h g _ hv := h.appHzAIdentityEq g hv
  smulInv X j c _ hr v := mulZeroEq X j c hr v
  rad X j c := matrixIdentitySumIdentityEq X j c
  tailEq X j c A := distIdentity_79 X j c A
  mean X j c := valueEqZero_307 X j c
  bal h i hi := h.comapBoundZeroLeOneLe i hi
  pair h := h.powLeMul_7
  extremal h := h.finsuppEqAdd
  dom h _ hZ := h.aIdentity hZ
  elim h _ hY := h.existsArithmeticAbelianHeights hY
  domImage X j θ ϱ _ φ hφ _ _ hn hk := appCone_5 X j θ ϱ φ hφ hn hk

theorem icoEqTop_imported {M : FiniteMassSubmoduleSystem.{0} K} (hM : M.mass = 1) {a : Action (eventuallyFixingGL p) M}
    (X : PointHyperplaneModel a) {ε : ℝ} (hε : 0 < ε) : ∃ j₀ ϱ₀, ∀ j ≥ j₀, ∀ ϱ ≥ ϱ₀, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : ZModTailDistSigData X ε, Φ.H = X.topInProof_22 j θ ϱ ∧ (∀ Z, Φ.ElimInrCondition_2 0 Z) ∧ (∀ Y, Φ.elimInr ε Y) ∧
      Φ.DerivationIntermediateFieldCondition 0 :=
  icoEqTop_of (sigFacts_release hM) X hε

theorem alignFacts_release {M : FiniteMassSubmoduleSystem.{0} K} (hM : M.mass = 1) : AlignFacts (p := p) M where
  avg H hβ ξ hξ s _ hε := zIdentityLeMul hM H hβ ξ hξ s hε
  conv T z _ _ h ϱ _ hε := distGe_4 hM T z h ϱ hε
  box H := by
    obtain ⟨h₁, h₂⟩ := matrixNonposMatrixIdentity H.stepInProof_3 H.hValueEqZero_2 H.comapBound.1 H.comapBound.2
    obtain ⟨hD, hNe⟩ := matrixIdentityHnEq H.stepInProof_3 H.hValueEqZero_2 (H.stepInProof_3.iffStepAddComm.1 h₁)
      (H.stepInProof_3.iffStepAddComm.1 h₂)
    have hD : L2Filtration.IsOpposite _ _ := hD
    have two {x} (k₁ : L2Filtration.PairingsCancelOnSteps _ _ x) (k₂ : L2Filtration.PairingsCancelOnSteps _ _ x) :=
      hD.iffStepAddComm.2 (hNe x (H.stepInProof_3.iffStepAddComm.1 k₂) (H.hValueEqZero_2.iffStepAddComm.1 k₁))
    exact ⟨hD, two H.hValueEqZero_2.constSmul h₁, two H.hValueEqZero_2.constSmulConst h₂⟩
  fibSplit T z _ _ hn hz t := submoduleIdentity_2 p T z t ▸ onePointLab p T z t hn hz
  lip c := lipschitzWithInProof_3 c.valueNonnegPolynomialLe

theorem icoGe_2_imported {M : FiniteMassSubmoduleSystem.{0} K} (hM : M.mass = 1) : Aligned (p := p) M :=
  icoGe_2_of (alignFacts_release hM)

/-- Layers A + B + C with the release leaves plugged in. -/
theorem matrixBound_54_imported_ABC {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (hM : M.mass = 1)
    {ι : Type} [Fintype ι] (𝒢 : ι → PointHyperplaneModel a)
    (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ZModTailDistSigData (𝒢 i₀) ε) (Ψ : ZModTailDistSigData (𝒢 i₀).evalIdentity_3 ε), Φ.DerivationIntermediateFieldCondition ε ∧ (∀ i, Φ.AtTopCondition_3 (𝒢 i) ε) ∧
      conePairing Ψ.sig Ψ.fromBlocksIdentity - ε ≤ conePairing Φ.sig (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity) :=
  matrixBound_54_of (fun _ _ hc h _ hδ s _ hε => existsSubalgebraEndSubmoduleSystem hM hc h hδ s hε)
    (fun X _ hε => icoEqTop_of (sigFacts_release hM) X hε)
    ⟨fun X j θ ϱ => topEqSetoid hM X j θ ϱ, fun X h j θ ϱ => subgroupZModEqSetoid hM X h j θ ϱ⟩
    (icoGe_2_of (alignFacts_release hM)) (smallFacts_release M) 𝒢 h i₀ hε

theorem planeFacts_release {M : FiniteMassSubmoduleSystem.{0} K} : PlaneFacts (p := p) M where
  count f c z s := ResidueGeometry.finsuppEqAdd f c z s
  star h i := h.subLeMatrix_8 i
  rad z := matrixIdentity_188 z
  upper h := h.logHeightLeBound
  crude h := h.matrixBound_34
  lines X r r' := matrixIdentity_677 X r r'
  pts X i r := powIdentityInftyEq X i r
  card t := onePointEqAdd t

theorem extremal_imported {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
    {X : PointHyperplaneModel a} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ} (h : AtTopMeasureCondition X j c η) :
    (p ^ 2 + p + 1) * (X.aevalIdentity_4 - p * radius (X.f 0) ^ 2) ≤
      matrixInProof_54 (fun s => arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
        ((p + 1) * (2 * η * radius X.onePointInfty_3) + p * (2 * η * radius (X.f 0) + η ^ 2) +
          2 * ((2 * p + 1) * η) * ((p + 1) * radius X.onePointInfty_3 + p * radius (X.f 0)) + ((2 * p + 1) * η) ^ 2) :=
  extremal_of planeFacts_release h

/-- `SigFacts` with the extremality field replaced by our layer D. -/
theorem sigFacts_viaPlane {M : FiniteMassSubmoduleSystem.{0} K} (hM : M.mass = 1) : SigFacts (p := p) M :=
  { sigFacts_release hM with extremal := fun h => extremal_of planeFacts_release h }

/-- Layers A + B + C + D with the release leaves plugged in. -/
theorem matrixBound_54_imported_ABCD {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (hM : M.mass = 1)
    {ι : Type} [Fintype ι] (𝒢 : ι → PointHyperplaneModel a)
    (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ZModTailDistSigData (𝒢 i₀) ε) (Ψ : ZModTailDistSigData (𝒢 i₀).evalIdentity_3 ε), Φ.DerivationIntermediateFieldCondition ε ∧ (∀ i, Φ.AtTopCondition_3 (𝒢 i) ε) ∧
      conePairing Ψ.sig Ψ.fromBlocksIdentity - ε ≤ conePairing Φ.sig (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity) :=
  matrixBound_54_of (fun _ _ hc h _ hδ s _ hε => existsSubalgebraEndSubmoduleSystem hM hc h hδ s hε)
    (fun X _ hε => icoEqTop_of (sigFacts_viaPlane hM) X hε)
    ⟨fun X j θ ϱ => topEqSetoid hM X j θ ϱ, fun X h j θ ϱ => subgroupZModEqSetoid hM X h j θ ϱ⟩
    (icoGe_2_of (alignFacts_release hM)) (smallFacts_release M) 𝒢 h i₀ hε

end OwnAbc.S07R4Partner

section Audit
open OwnAbc.S07R4Partner
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry PerfectRingInftyTheory PerfectRingPosTheory
#r4_proof matrixBound_54_of icoEqTop_of icoGe_2_of extremal_of
#r4_direct matrixBound_54_of icoEqTop_of icoGe_2_of extremal_of
#r4_size matrixBound_54_imported_ABCD matrixBound_54_imported_ABC icoEqTop_imported icoGe_2_imported extremal_imported AtTopMeasureCondition.finsuppEqAdd
#r4_table extremal_imported ResidueGeometry.finsuppEqAdd AtTopMeasureCondition.subLeMatrix_8 matrixIdentity_188 AtTopMeasureCondition.logHeightLeBound AtTopMeasureCondition.matrixBound_34 matrixIdentity_677 powIdentityInftyEq onePointEqAdd
#r4_table matrixBound_54_imported_ABCD existsSubalgebraEndSubmoduleSystem topEqSetoid subgroupZModEqSetoid smallFacts_release ResidueGeometry.finsuppEqAdd AtTopMeasureCondition.subLeMatrix_8 AtTopMeasureCondition.logHeightLeBound AtTopMeasureCondition.matrixBound_34 matrixIdentity_677 supportMonomialTop AtTopMeasureCondition.existsArithmeticAbelianHeights appCone_5 AtTopMeasureCondition.comapBoundZeroLeOneLe AtTopMeasureCondition.powLeMul_7 AtTopMeasureCondition.appHzAIdentityEq zIdentityLeMul distGe_4 onePointLab
#print axioms matrixBound_54_of
#print axioms icoEqTop_of
#print axioms icoGe_2_of
#print axioms extremal_of
end Audit
