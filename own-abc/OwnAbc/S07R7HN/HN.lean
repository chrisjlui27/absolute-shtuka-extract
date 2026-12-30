import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Approx
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import OwnAbc.Audit

/-!
# Step 7 round 7: finite-level Harder–Narasimhan (Grothendieck splitting) under the Frobenius-limit core

Plain math: `research/step7-core/round7/hn-memo.md`. Release: `Data.eRealSubmonoidEnd` (1,423 theorems w/o
projections) and its three leaves `OfLeAddMulInfiniteTheory.tendstoBound_9` (1,177), `powBoundInProof_308` (1,207),
`matrixBound_183` (1,188, via `Data.finrankPos` 870).

Ours (each 0 release theorems beyond its statement's vocabulary, no release theorem cited):
* layer 0 (Mathlib only): `pairing_self_of`, `tendsto_pairing_of`, `qpos_of`, `q0_of`, `down0_of`, `qsucc_of`, `count_of`;
* layer 1 (the degree condition from three finite-level facts): `eRealSubmonoidEnd_of` (round 6, restated);
* layer 2: `tendstoBound_9_of` (approximation), `continuousGtSum_of`, `matrixBound_183_of` (finite-level HN
  inequality, from level 0 by Frobenius moving), `powBoundInProof_308_of` (section count / equality);
* layer 3 (level 0, one datum): `finrankPos_of`, `intEqLe_of` (layer cake), `onePointInftyEq_of`;
* layer 4 (one saturated family): `leOfTendstoTendstoGtLe_of` (Riemann–Roch asymptotic against the fibre count),
  `matrixEqRange_5_of` (the pairing of a one-step filtration with an integer-step filtration, by induction);
  Frobenius compatibility of the HN filtration: `dataImageIdentity_3_of` (induction on the level),
  `dataImageIdentity_of` (as cone elements), `powIdentity_303_of` (one step: stepwise ≤ and equal degree ⇒ equal).
Imported versions (`*_imported`) plug in release leaves; `eRealSubmonoidEnd_imported` is all layers composed (1,407 vs
release 1,423). Output: `audit-output.txt`.
Audit commands copied from `S07R6Frob/Frob.lean` (renamed `#r6_*` → `#r7_*`), plus `#r7_against`.
-/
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

namespace OwnAbc.S07R7HN
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 BinaryForms

/-! ## Layer 0: Mathlib only -/
section Zero
variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

/-- [`RadialMetricAction.matrixEqPow`] -/
theorem pairing_self_of (x : X) : conePairing x x = radius x ^ 2 := by simp [conePairing]

/-- [`tendstoGtLim`, `continuousGtMatrix`] the pairing is jointly continuous. -/
theorem tendsto_pairing_of {α : Type*} {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => conePairing (x i) (y i)) l (𝓝 (conePairing a b)) := by
  unfold conePairing radius
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

/-- [`Frobenius.starPos`] -/
theorem qpos_of {K : Type} [Field K] (Λ : Frobenius K) (f : ℕ) : 0 < Λ.Q f := by
  unfold Frobenius.Q; exact_mod_cast pow_pos Λ.q_pos f

/-- [`OfLeAddMulInfiniteTheory.oneIdentity_54`] -/
theorem q0_of {K : Type} [Field K] (Λ : Frobenius K) : Λ.Q 0 = 1 := by simp [Frobenius.Q]

/-- [`Frobenius.sIdentity_9`] -/
theorem down0_of {K : Type} [Field K] (Λ : Frobenius K) (s : OnePoint K) : Λ.down 0 s = s := by
  cases s <;> rfl

/-- [`OfLeAddMulInfiniteTheory.addEqMul_6`] -/
theorem qsucc_of {K : Type} [Field K] (Λ : Frobenius K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [Frobenius.Q, pow_succ']

/-- [the induction in `AntiSumRangeSuccTheory.rangeIsSaturated`] a sequence growing by at most `b e` per step,
starting at most `0`, is at most the partial sums of `b`. -/
theorem count_of (a b : ℕ → ℝ) (h0 : a 0 ≤ 0) (step : ∀ e, a (e + 1) ≤ a e + b e) :
    ∀ e, a e ≤ ∑ j ∈ Finset.range e, b j := by
  intro e
  induction e with
  | zero => simpa using h0
  | succ e ih => rw [Finset.sum_range_succ]; linarith [step e]
end Zero

/-! ## Layer 1: the degree condition from three finite-level facts (round 6's `eRealSubmonoidEnd_of`) -/
section One
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`Data.eRealSubmonoidEnd`]: (i) approximation [`tendstoBound_9`], (ii) the finite-level inequality
[`matrixBound_183`], (iii) the section count [`powBoundInProof_308`]. -/
theorem eRealSubmonoidEnd_of {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {g : submonoidEnd Λ M}
    (fin : g.MatrixSubmonoidEndCondition)
    (approx : ∀ ξ : submonoidEnd Λ M, ξ.MatrixSubmonoidEndCondition →
      ∃ (f : ℕ → ℕ) (c : ℕ → SaturatedFiltration M) (low : ℕ → ℝ),
        Tendsto (fun n => (c n).submonoidEnd_3 Λ (f n)) atTop (𝓝 ξ) ∧
        Tendsto low atTop (𝓝 (submonoidEnd.TotalDegreeTopCondition N z ξ)) ∧
        ∀ n, low n ≤ OfLeAddMulInfiniteTheory.submonoidEnd_5 Λ N z (f n) (c n))
    (fl : ∀ (f : ℕ) (c : SaturatedFiltration M),
      OfLeAddMulInfiniteTheory.submonoidEnd_5 Λ N z f c ≤ conePairing (c.submonoidEnd_3 Λ f) g)
    (sec : radius g ^ 2 ≤ submonoidEnd.TotalDegreeTopCondition N z g) :
    submonoidEnd.DegMatrixCondition N z g := by
  have le : ∀ ξ : submonoidEnd Λ M, ξ.MatrixSubmonoidEndCondition →
      submonoidEnd.TotalDegreeTopCondition N z ξ ≤ conePairing ξ g := fun ξ hξ => by
    obtain ⟨f, c, low, lim, hlow, hle⟩ := approx ξ hξ
    exact le_of_tendsto_of_tendsto' hlow (tendsto_pairing_of lim tendsto_const_nhds)
      fun n => (hle n).trans (fl _ _)
  exact ⟨fin, le, ((le g fin).trans_eq (pairing_self_of g)).antisymm sec⟩
end One

/-! ## Layer 2: the three finite-level facts -/
section Two
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- The point term is `|z|`-Lipschitz in `ξ` [`submonoidEnd.subLeDist_5`] (the other agent's piece). -/
def RightLip (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (s : OnePoint K) (z : M.F) (ξ η : submonoidEnd Λ M),
    submonoidEnd.isIntegralToSubring s z ξ - submonoidEnd.isIntegralToSubring s z η ≤ radius z * dist ξ η

/-- Density of finite-level elements with control of the degree [`submonoidEnd.distLeAdd_15`
← `MonotoneOnToRealTheory.distLeAdd_24`]. -/
def DegDense (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ ξ : submonoidEnd Λ M, ξ.MatrixSubmonoidEndCondition → ∀ (ε : ℝ), 0 < ε → ∀ f₀ : ℕ,
    ∃ f ≥ f₀, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧
      c.ringHomEqSupport / Λ.Q f ≤ ξ.ringHomEqSupport + ε

/-- **Ours** [`OfLeAddMulInfiniteTheory.continuousGtSum`]: the total point term is continuous. -/
theorem continuousGtSum_of (rlip : RightLip Λ M) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) :
    Continuous fun ξ : submonoidEnd Λ M => ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (radius (z v))
    fun ξ η => sub_le_iff_le_add'.1 (rlip v (z v) ξ η)).continuous

/-- **Ours** [`OfLeAddMulInfiniteTheory.tendstoBound_9`]: every finite-degree `ξ` is a limit of finite-level
elements `c_n` (level `f_n`) whose level functionals `T_{f_n}(c_n)` are bounded below by a sequence tending to `T(ξ)`. -/
theorem tendstoBound_9_of (dens : DegDense Λ M) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (cont : Continuous fun ξ : submonoidEnd Λ M => ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (z v) ξ)
    {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) :
    ∃ (f : ℕ → ℕ) (c : ℕ → SaturatedFiltration M) (low : ℕ → ℝ),
      Tendsto (fun n => (c n).submonoidEnd_3 Λ (f n)) atTop (𝓝 ξ) ∧
      Tendsto low atTop (𝓝 (submonoidEnd.TotalDegreeTopCondition N z ξ)) ∧
      ∀ n, low n ≤ OfLeAddMulInfiniteTheory.submonoidEnd_5 Λ N z (f n) (c n) := by
  choose f _ c hd hdeg using fun n : ℕ => dens ξ h _ (Nat.one_div_pos_of_nat (n := n)) 0
  have lim : Tendsto (fun n => (c n).submonoidEnd_3 Λ (f n)) atTop (𝓝 ξ) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_comm ξ _ ▸ hd n) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨f, c, _, lim, ?_, fun n => sub_le_sub_left (hdeg n) _⟩
  simpa only [add_zero, Function.comp_apply, submonoidEnd.TotalDegreeTopCondition] using ((cont.tendsto ξ).comp lim).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ξ.ringHomEqSupport)

/-- **Ours** [`OfLeAddMulInfiniteTheory.matrixBound_183`]: the level-`f` inequality `T_f(c) ≤ ⟨c_f, Sat_0⟩` from the
level-0 inequality [`Data.finrankPos`] for the Frobenius-moved datum `D'` [`dataImage`], whose level functional is
`T_f = T_{D'}/p^f` [`dataImageIdentity_2`] and whose saturated filtration at level `f` is `p^f·Sat_0`
[`dataImageIdentity`]; pairings of level-`f` elements are limits of fibre pairings [`matrixIdentity_123`]. -/
theorem matrixBound_183_of {k : ℕ} (D : Data M k) {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (f : ℕ)
    (c : SaturatedFiltration M)
    (move : ∃ D' : Data M k, OfLeAddMulInfiniteTheory.submonoidEnd_5 Λ N z f c = D'.TotalDegreeTopCondition c / Λ.Q f ∧
      D'.saturatedFiltration.submonoidEnd_3 Λ f = Λ.Q f • D.saturatedFiltration.submonoidEnd_3 Λ 0)
    (pair : ∀ c c' : SaturatedFiltration M, conePairing (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) = c.limUnderCofinite c')
    (homog : ∀ (a : ℝ≥0) (x y : submonoidEnd Λ M), conePairing x (a • y) = a * conePairing x y)
    (hn : ∀ D' : Data M k, D'.TotalDegreeTopCondition c ≤ c.limUnderCofinite D'.saturatedFiltration) :
    OfLeAddMulInfiniteTheory.submonoidEnd_5 Λ N z f c ≤
      conePairing (c.submonoidEnd_3 Λ f) (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  obtain ⟨D', e1, e2⟩ := move
  rw [e1, div_le_iff₀' (NNReal.coe_pos.2 (qpos_of Λ f)), ← homog, ← e2, pair]
  exact hn D'

/-- **Ours** [`OfLeAddMulInfiniteTheory.powBoundInProof_308`]: `|Sat_0|² ≤ T(Sat_0)`, from the equality case at level 0
[`Data.onePointInftyEq`] and `deg(c_0) ≤ deg c` [`matrixENNRealLe`]. -/
theorem powBoundInProof_308_of {k : ℕ} (D : Data M k) {N : Finset (OnePoint K)} {z : OnePoint K → M.F}
    (move : ∃ D' : Data M k, D'.saturatedFiltration.submonoidEnd_3 Λ 0 = D.saturatedFiltration.submonoidEnd_3 Λ 0 ∧
      OfLeAddMulInfiniteTheory.submonoidEnd_5 Λ N z 0 D'.saturatedFiltration = D'.TotalDegreeTopCondition D'.saturatedFiltration)
    (pair : ∀ c c' : SaturatedFiltration M, conePairing (c.submonoidEnd_3 Λ 0) (c'.submonoidEnd_3 Λ 0) = c.limUnderCofinite c')
    (eqc : ∀ D' : Data M k, D'.TotalDegreeTopCondition D'.saturatedFiltration =
      D'.saturatedFiltration.limUnderCofinite D'.saturatedFiltration)
    (deg : ∀ c : SaturatedFiltration M, (c.submonoidEnd_3 Λ 0).ringHomEqSupport ≤ c.ringHomEqSupport / Λ.Q 0) :
    radius (D.saturatedFiltration.submonoidEnd_3 Λ 0) ^ 2 ≤
      submonoidEnd.TotalDegreeTopCondition N z (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  obtain ⟨D', e, m⟩ := move
  rw [← e, ← pairing_self_of, pair, ← eqc, ← m]
  exact sub_le_sub_left (deg _) _
end Two

/-! ## Layer 3: level 0, one datum -/
section Three
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`Data.finrankPos`]: the pointwise inequality at every point, then the limit along the points. -/
theorem finrankPos_of {k : ℕ} (D : Data M k) (c : SaturatedFiltration M)
    (pt : ∀ s : OnePoint K, D.TotalDegreeTopCondition c ≤
      conePairing (c.fiber (homogeneousCoords s)) (D.saturatedFiltration.fiber (homogeneousCoords s)))
    (lim : Tendsto (fun s : OnePoint K => conePairing (c.fiber (homogeneousCoords s))
      (D.saturatedFiltration.fiber (homogeneousCoords s))) cofinite (𝓝 (c.limUnderCofinite D.saturatedFiltration))) :
    D.TotalDegreeTopCondition c ≤ c.limUnderCofinite D.saturatedFiltration :=
  ge_of_tendsto' lim pt

/-- **Ours** [private `Data.intEqLe`]: at one point `p`, layer cake on both sides; the constant terms agree because
`deg E = Σ local degrees` [`Data.sumIdentity_3`], and pointwise in the step the family inequality holds. -/
theorem intEqLe_of {k : ℕ} (D : Data M k) (c : SaturatedFiltration M) (p : K × K)
    (cake : Integrable (fun a => D.matrixInProof_240 (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) ∧
      D.TotalDegreeTopCondition c = ∫ a, (D.matrixInProof_240 (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0))
    (cake' : Integrable (fun a => conePairing (L2Filtration.ofLatticeElement ((c.fiber p).step a)) (D.saturatedFiltration.fiber p) -
        if a < 0 then (D.saturatedFiltration.fiber p).firstMoment else 0) ∧
      conePairing (c.fiber p) (D.saturatedFiltration.fiber p) = ∫ a, (conePairing (L2Filtration.ofLatticeElement ((c.fiber p).step a))
        (D.saturatedFiltration.fiber p) - if a < 0 then (D.saturatedFiltration.fiber p).firstMoment else 0))
    (fm : (D.saturatedFiltration.fiber p).firstMoment = ∑ v, (D.z v).firstMoment)
    (fam : ∀ a, D.matrixInProof_240 (c.step a) ≤
      conePairing (L2Filtration.ofLatticeElement ((c.fiber p).step a)) (D.saturatedFiltration.fiber p)) :
    D.TotalDegreeTopCondition c ≤ conePairing (c.fiber p) (D.saturatedFiltration.fiber p) := by
  obtain ⟨int, eq⟩ := cake
  obtain ⟨int', eq'⟩ := cake'
  rw [fm] at int' eq'
  rw [eq, eq']
  exact integral_mono int int' fun a => sub_le_sub_right (fam a) _

/-- **Ours** [`Data.onePointInftyEq`]: the equality case; the steps of `Sat` are the hulls, and for the hulls the family
inequality is an equality [`Data.antisymmGeOfTendstoEq`]. -/
theorem onePointInftyEq_of {k : ℕ} (D : Data M k) (p : K × K)
    (sq : D.saturatedFiltration.limUnderCofinite D.saturatedFiltration = radius (D.saturatedFiltration.fiber p) ^ 2)
    (cake : D.TotalDegreeTopCondition D.saturatedFiltration =
      ∫ a, (D.matrixInProof_240 (D.saturatedFiltration.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0))
    (cake' : conePairing (D.saturatedFiltration.fiber p) (D.saturatedFiltration.fiber p) =
      ∫ a, (conePairing (L2Filtration.ofLatticeElement ((D.saturatedFiltration.fiber p).step a)) (D.saturatedFiltration.fiber p) -
        if a < 0 then (D.saturatedFiltration.fiber p).firstMoment else 0))
    (fm : (D.saturatedFiltration.fiber p).firstMoment = ∑ v, (D.z v).firstMoment)
    (fam : ∀ a, D.matrixInProof_240 (D.saturatedFiltration.step a) =
      conePairing (L2Filtration.ofLatticeElement ((D.saturatedFiltration.fiber p).step a)) (D.saturatedFiltration.fiber p)) :
    D.TotalDegreeTopCondition D.saturatedFiltration = D.saturatedFiltration.limUnderCofinite D.saturatedFiltration := by
  rw [sq, ← pairing_self_of, cake', fm, cake]
  exact integral_congr_ae (.of_forall fun a => congrArg (· - _) (fam a))
end Three

/-! ## Layer 4: one saturated family -/
section Four
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`Data.leOfTendstoTendstoGtLe`]: the parabolic degree of a finite-degree saturated family `𝔟` is at most
its pairing with the HN filtration at `p`: `pdeg 𝔟 = lim_e (h⁰(𝔟 ∩ E(e−1)) − (e − ΣR)·rk 𝔟)` [`Data.tendstoGt_34`],
and `h⁰(𝔟 ∩ E(e−1)) ≤ Σ_{j<e} rk(𝔟_p ∩ Sat_p(ΣR − j))` [`AntiSumRangeSuccTheory.rangeIsSaturated`], which for
`e ≥ 2ΣR` is `⟨𝔟_p, Sat_p⟩ + (e − ΣR)·rk 𝔟_p` [`matrixEqRange_5`]. -/
theorem leOfTendstoTendstoGtLe_of {k : ℕ} (D : Data M k) (𝔟 : SaturatedFamily M) (p : K × K)
    (rr : Tendsto (fun e : ℕ => FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e) - (e - D.sumR) * 𝔟.rank)
      atTop (𝓝 (D.matrixInProof_240 𝔟)))
    (count : ∀ e, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e) ≤
      ∑ j ∈ Finset.range e, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber p ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - j)))
    (rk : FiniteMassSubmoduleSystem.rank (𝔟.fiber p) = 𝔟.rank)
    (layer : ∀ n : ℕ, 2 * D.sumR ≤ n → conePairing (L2Filtration.ofLatticeElement (𝔟.fiber p)) (D.saturatedFiltration.fiber p) +
      (n - D.sumR) * FiniteMassSubmoduleSystem.rank (𝔟.fiber p) =
        ∑ i ∈ Finset.range n, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber p ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - i))) :
    D.matrixInProof_240 𝔟 ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber p)) (D.saturatedFiltration.fiber p) := by
  refine le_of_tendsto rr ((eventually_ge_atTop (2 * D.sumR)).mono fun e he => ?_)
  have h1 := layer e he
  have h2 := count e
  rw [rk] at h1
  linarith

omit [Infinite K] in
/-- **Ours** [`AntiSumRangeSuccTheory.matrixEqRange_5`]: for an integer-step filtration `x` with steps in `[−R, R]`
and `n ≥ 2R`, `⟨S, x⟩ + (n − R)·rk S = Σ_{i<n} rk(S ∩ x(R − i))`, by induction from `n = 2R`
[`IsIntegerStepWithin.matrixEqRange_2`]. -/
theorem matrixEqRange_5_of {x : M.F} {R : ℕ} (htop : x.step (-R) = ⊤) (S : M.Sub Unit)
    (base : conePairing (L2Filtration.ofLatticeElement S) x + R * FiniteMassSubmoduleSystem.rank S =
      ∑ i ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ x.step (R - i)))
    {n : ℕ} (hn : 2 * R ≤ n) :
    conePairing (L2Filtration.ofLatticeElement S) x + (n - R) * FiniteMassSubmoduleSystem.rank S =
      ∑ i ∈ Finset.range n, FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ x.step (R - i)) := by
  induction n, hn using Nat.le_induction with
  | base => rw [← base]; push_cast; ring
  | succ n hn ih =>
    have hn' : (2 * R : ℝ) ≤ n := by exact_mod_cast hn
    have top : x.step (R - n) = ⊤ := top_unique (htop.ge.trans (x.anti (by linarith)))
    rw [Finset.sum_range_succ, ← ih, top, inf_top_eq]
    push_cast
    ring

/-- **Ours** [`OfLeAddMulInfiniteTheory.dataImageIdentity_3`]: the HN fibres of the `f`-fold Frobenius-moved data
`E f`, read at `down_f s`, are `p^f` times those of `D` at `s`, by induction from one Frobenius step
[`submodulePowIdentityGe`: Sat(F*E) at p = p·Sat(E) at F(p)] and the base `f = 0` [`natAbsIdentity_4`]. -/
theorem dataImageIdentity_3_of {k : ℕ} (D : Data M k) (Λ : Frobenius K) (E : ℕ → Data M k)
    (base : ∀ s : OnePoint K, (E 0).saturatedFiltration.fiber (homogeneousCoords (Λ.down 0 s)) =
      Λ.Q 0 • D.saturatedFiltration.fiber (homogeneousCoords s))
    (step : ∀ (f : ℕ) (s : OnePoint K), (E (f + 1)).saturatedFiltration.fiber (homogeneousCoords (Λ.down (f + 1) s)) =
      (Λ.q : ℝ≥0) • (E f).saturatedFiltration.fiber (homogeneousCoords (Λ.down f s)))
    (f : ℕ) (s : OnePoint K) :
    (E f).saturatedFiltration.fiber (homogeneousCoords (Λ.down f s)) = Λ.Q f • D.saturatedFiltration.fiber (homogeneousCoords s) := by
  induction f with
  | zero => exact base s
  | succ f ih => rw [step, ih, qsucc_of, mul_smul]

/-- **Ours** [`OfLeAddMulInfiniteTheory.dataImageIdentity`]: the same, as elements of the perfected cone: an element is
determined by its fibres [`submonoidEnd.submonoidEndStepEq`], the fibre of `c` at level `f` is `c` read at `down_f s`
(definitional), and fibres commute with scaling [`submonoidEnd.matrixMatrixIdentityEq`]. -/
theorem dataImageIdentity_of {k : ℕ} (D : Data M k) (Λ : Frobenius K) (E : ℕ → Data M k)
    (ext : ∀ ξ η : submonoidEnd Λ M, (∀ s, ξ.ringHomBound s = η.ringHomBound s) → ξ = η)
    (smul : ∀ (a : ℝ≥0) (ξ : submonoidEnd Λ M) (s : OnePoint K), (a • ξ).ringHomBound s = a • ξ.ringHomBound s)
    (fib : ∀ (f : ℕ) (s : OnePoint K), (E f).saturatedFiltration.fiber (homogeneousCoords (Λ.down f s)) =
      Λ.Q f • D.saturatedFiltration.fiber (homogeneousCoords s)) (f : ℕ) :
    (E f).saturatedFiltration.submonoidEnd_3 Λ f = Λ.Q f • D.saturatedFiltration.submonoidEnd_3 Λ 0 :=
  ext _ _ fun s => by
    rw [smul]
    change (E f).saturatedFiltration.fiber (homogeneousCoords (Λ.down f s)) =
      Λ.Q f • D.saturatedFiltration.fiber (homogeneousCoords (Λ.down 0 s))
    rw [fib, down0_of]

/-- **Ours** [`submoduleInProof_28.powIdentity_303`, one Frobenius step of the HN filtration]: if each step of
Sat(F*D)_p is contained in the corresponding step of p·Sat(D)_{F(p)}, the two are equal, because both have first moment
`p·Σ_v fm z_v` (deg F*E = p·deg E, [`Data.sumIdentity_3`] on both sides) and a stepwise inequality between filtrations
with the same first moment is an equality [`L2Filtration.xEqY_5`]. -/
theorem powIdentity_303_of {k : ℕ} (D D' : Data M k) (q : ℕ) (p p' : K × K)
    (xEqY : ∀ x y : M.F, (∀ a, x.step a ≤ y.step a) → y.firstMoment ≤ x.firstMoment → x = y)
    (smulFm : ∀ (t : ℝ≥0) (x : M.F), (t • x).firstMoment = t * x.firstMoment)
    (fm : (D.saturatedFiltration.fiber p').firstMoment = ∑ v, (D.z v).firstMoment)
    (fm' : (D'.saturatedFiltration.fiber p).firstMoment = ∑ v, (D'.z v).firstMoment)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v)
    (stepLe : ∀ a, (D'.saturatedFiltration.fiber p).step a ≤ ((q : ℝ≥0) • D.saturatedFiltration.fiber p').step a) :
    D'.saturatedFiltration.fiber p = (q : ℝ≥0) • D.saturatedFiltration.fiber p' :=
  xEqY _ _ stepLe (by rw [smulFm, fm, fm', Finset.mul_sum]; simp only [hz, smulFm, le_refl])
end Four

/-! ## Imported versions: the release leaves plugged in -/
section Imported
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

omit [Infinite K] in
/-- Release proof of the private `Data.integrableEqStep_4` (layer cake for `T_D(c)`), copied: it cites release leaves. -/
theorem cake_imported {k : ℕ} (D : Data M k) (c : SaturatedFiltration M) :
    Integrable (fun a => D.matrixInProof_240 (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) ∧
      D.TotalDegreeTopCondition c = ∫ a, (D.matrixInProof_240 (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) := by
  have con := fun v => AntiSumRangeSuccTheory.integrableGtStep_4 c (·.matrixLimUnder (D.g v) (D.z v) (D.R v))
    (by rw [AntiSumRangeSuccTheory.constEqMatrix (D.det v) (D.int v), L2Filtration.botEqZero, matrixEqZero_2])
    ((AntiSumRangeSuccTheory.constEqMatrix (D.det v) (D.int v) ⊤).trans (L2Filtration.topIdentity_3 _))
  have dg := AntiSumRangeSuccTheory.integrableGtStep_4 c SaturatedFamily.degree (SaturatedFamily.constEqZero _).2 (SaturatedFamily.constEqZero _).2
  simp only [ite_self, sub_zero] at dg
  have split : (fun a => D.matrixInProof_240 (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) = fun a =>
      ∑ v, ((c.step a).matrixLimUnder (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).firstMoment else 0) - (c.step a).degree := by
    funext a
    rw [Data.matrixInProof_240, Finset.sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have sum := integrable_finsetSum Finset.univ fun v _ => con v
  rw [split, integral_sub sum dg, integral_finsetSum _ fun v _ => con v]
  exact ⟨sum.sub dg, rfl⟩

/-- Release proof of the private `Data.stepEqAdd_2`: the steps of `Sat_p` are the fibres of the hulls. -/
theorem stepHull_imported {k : ℕ} (D : Data M k) (p : K × K) (j : ℕ) :
    (D.saturatedFiltration.fiber p).step (D.sumR - j) = (D.saturatedHull (j + 1)).fiber p := by
  rw [Data.stepIdentity_4, AntiSumRangeSuccTheory.comapDistinctEqAdd]

/-- Layer 4 with release leaves; the count by `count_of` from one evaluation step [`isSaturatedHs`]. -/
theorem famIneq_imported {k : ℕ} (D : Data M k) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {p : K × K} (hp : p ≠ 0) :
    D.matrixInProof_240 𝔟 ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber p)) (D.saturatedFiltration.fiber p) :=
  leOfTendstoTendstoGtLe_of D 𝔟 p (D.tendstoGt_34 h)
    (count_of (fun e => FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e))
      (fun j => FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber p ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - j)))
      (ValCastSuccValSuccTheory.valueEqZero_77 _).le
      fun e => (AntiSumRangeSuccTheory.isSaturatedHs D 𝔟 e).trans (add_le_add le_rfl
        ((SaturatedFamily.leInfInfLeLeftLe_2 _ _ hp).trans_eq (by rw [stepHull_imported]))))
    (𝔟.tendstoNhdsUniqueEq hp)
    (fun _ hn => matrixEqRange_5_of (D.onePointInfty hp).2.1 _ ((D.onePointInfty hp).matrixEqRange_2 _) hn)

/-- Layer 3 with release leaves: `Data.finrankPos`. -/
theorem finrankPos_imported {k : ℕ} (D : Data M k) (c : SaturatedFiltration M) :
    D.TotalDegreeTopCondition c ≤ c.limUnderCofinite D.saturatedFiltration :=
  finrankPos_of D c (fun s => intEqLe_of D c _ (cake_imported D c)
      (AntiSumRangeSuccTheory.integrableEqStep _ _) (D.sumIdentity_3 (BinaryForms.valueNeZero_4 s))
      (fun a => famIneq_imported D (c.deg a) (BinaryForms.valueNeZero_4 s)))
    (c.tendstoGtMatrix_7 D.saturatedFiltration)

/-- Layer 3 with release leaves: `Data.onePointInftyEq`. -/
theorem onePointInftyEq_imported {k : ℕ} (D : Data M k) :
    D.TotalDegreeTopCondition D.saturatedFiltration = D.saturatedFiltration.limUnderCofinite D.saturatedFiltration := by
  have hp := BinaryForms.valueNeZero_4 (K := K) OnePoint.infty
  exact onePointInftyEq_of D _ (D.saturatedFiltration.powIdentity_8 hp) (cake_imported D _).2
    (AntiSumRangeSuccTheory.integrableEqStep _ _).2 (D.sumIdentity_3 hp) (fun a => D.antisymmGeOfTendstoEq (D.sectionCoeffCountAt a) hp)

/-- Release proof of the stepwise inclusion inside `submoduleInProof_28.powIdentity_303`, copied: Sat(F*D)_p ≤ p·Sat(D)_{F(p)}
step by step, from H⁰(F*E(e)) = pull of H⁰(E) [`famIdentity_21`] and minimality of the hull [`isSaturatedBound`]. -/
theorem stepLe_imported {k q : ℕ} (hq : submoduleInProof_28.ExpandCondition K q) (D D' : Data M k)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q) (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v)
    (p : K × K) (a : ℝ) :
    (D'.saturatedFiltration.fiber p).step a ≤ ((q : ℝ≥0) • D.saturatedFiltration.fiber (p.1 ^ q, p.2 ^ q)).step a := by
  rw [L2Filtration.stepBoundInProof (by exact_mod_cast hq.1.ne'), Data.stepIdentity_4, Data.stepIdentity_4, NNReal.coe_natCast]
  have idx := submoduleInProof_28.indexDistinct_2 hq.1 D D' (by simp only [Data.sumR, hR, Finset.mul_sum]) a
  let 𝔟 : SaturatedFamily M := ⟨GradedFamily.pull q (D.saturatedHullFamily (D.sectionCoeffCountAt (a / q))),
    submoduleInProof_28.pullIsSaturated hq (D.isSaturated_3 _) (D.isSaturated_3 _).mul⟩
  have le : D'.saturatedHull (D'.sectionCoeffCountAt a) ≤ 𝔟 := by
    refine D'.isSaturatedBound ((submoduleInProof_28.famIdentity_21 hq D D' hg hz hR _).trans_le
      (submoduleInProof_28.pullBound_2 fun r hr => D.leRflMonotoneLe ?_))
    exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => by have := (submoduleInProof_28.addIff_16 hr _ _).1 h; omega)
  exact (SaturatedFamily.iSupMonoSubmoduleSystemLe le p).trans (iSup_le fun e => submoduleInProof_28.pullLeS hq.1 p e fun n =>
    le_iSup (fun n => ((D.saturatedHull (D.sectionCoeffCountAt (a / q))).b n).map (monomialRow (p.1 ^ q, p.2 ^ q) n)) n)

/-- `powIdentity_303` with ours plugged in. -/
theorem powIdentity_303_imported {k q : ℕ} (hq : submoduleInProof_28.ExpandCondition K q) (D D' : Data M k)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q) (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v)
    {p : K × K} (hp : p ≠ 0) :
    D'.saturatedFiltration.fiber p = (q : ℝ≥0) • D.saturatedFiltration.fiber (p.1 ^ q, p.2 ^ q) := by
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := fun h0 => hp (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  exact powIdentity_303_of D D' q p _ (fun _ _ h hm => L2Filtration.xEqY_5 h hm) (fun t x => L2Filtration.mulIdentity_2 t x)
    (D.sumIdentity_3 hp') (D'.sumIdentity_3 hp) hz (stepLe_imported hq D D' hg hz hR p)

/-- Release proofs of `powIdentity_140` and `submodulePowIdentityGe`, copied, with ours plugged in. -/
theorem submodulePowIdentityGe_imported {k : ℕ} (Λ : Frobenius K) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.saturatedFiltration.fiber p = (Λ.q : ℝ≥0) • D.saturatedFiltration.fiber (Λ.φ p.1, Λ.φ p.2) := by
  rw [Λ.apply_eq_pow, Λ.apply_eq_pow]
  let E : Data M k := ⟨D'.g, D'.det, D'.pairwise_point_ne, D'.z, fun v => Λ.q * D.R v, fun v => hz v ▸ (D.int v).smul Λ.q⟩
  have := natAbsIdentity_4 E D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp [E])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
  rw [← powIdentity_303_imported (submoduleInProof_28.expandCondition_2 Λ) D E (fun v a => (hg v a).trans (Λ.apply_eq_pow _))
    hz (fun _ => rfl) hp]
  simpa using this

variable {k : ℕ} (D : Data M k) (Λ : Frobenius K) {nd : Fin k → OnePoint K}
  (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0) {N : Finset (OnePoint K)} {z : OnePoint K → M.F}
  (hN : OfLeAddMulInfiniteTheory.OnePointInjInjectiveData N nd) (hz : ∀ v, D.z v = z (nd v))
include hg hN hz

omit hz in
/-- Layer 4 with release leaves: `dataImageIdentity` (Frobenius compatibility of the HN filtration). -/
theorem dataImageIdentity_imported (f : ℕ) :
    (OfLeAddMulInfiniteTheory.dataImage D Λ hN.inj f).saturatedFiltration.submonoidEnd_3 Λ f = Λ.Q f • D.saturatedFiltration.submonoidEnd_3 Λ 0 :=
  dataImageIdentity_of D Λ _ (fun ξ η h => submonoidEnd.submonoidEndStepEq ξ η h)
    (fun a ξ s => submonoidEnd.matrixMatrixIdentityEq ξ s a)
    (dataImageIdentity_3_of D Λ _
      (fun s => by
        have := natAbsIdentity_4 (OfLeAddMulInfiniteTheory.dataImage D Λ hN.inj 0) D (Function.Embedding.refl _) 0
          (fun v => by simpa [OfLeAddMulInfiniteTheory.dataImage, OfLeAddMulInfiniteTheory.dataInProof] using
            OfLeAddMulInfiniteTheory.phaseEqMul D (hg v))
          (fun v => by simp [OfLeAddMulInfiniteTheory.dataImage, OfLeAddMulInfiniteTheory.dataInProof, q0_of])
          (fun w hw => absurd ⟨w, rfl⟩ hw) (homogeneousCoords s) 1 one_ne_zero
        simpa [q0_of] using this.symm)
      (fun f s => by
        rw [submodulePowIdentityGe_imported Λ (OfLeAddMulInfiniteTheory.dataImage D Λ hN.inj f) (OfLeAddMulInfiniteTheory.dataImage D Λ hN.inj (f + 1))
          (fun v a => (congrArg (toZeroMatrix · 0 a) (Λ.addIdentity_84 f (nd v)).symm).trans (OfLeAddMulInfiniteTheory.finCasesEq_2 Λ _ a))
          (fun v => (congrArg (· • D.z v) (qsucc_of Λ f)).trans (mul_smul _ _ _)) _ (BinaryForms.valueNeZero_4 _),
          ← Λ.supportMonomialEq_2, Λ.addIdentity_84])) f

/-- Layer 2 with release leaves: `matrixBound_183`. -/
theorem matrixBound_183_imported (f : ℕ) (c : SaturatedFiltration M) :
    OfLeAddMulInfiniteTheory.submonoidEnd_5 Λ N z f c ≤ conePairing (c.submonoidEnd_3 Λ f) (D.saturatedFiltration.submonoidEnd_3 Λ 0) :=
  matrixBound_183_of D f c ⟨OfLeAddMulInfiniteTheory.dataImage D Λ hN.inj f, OfLeAddMulInfiniteTheory.dataImageIdentity_2 D Λ hN hz f c,
      dataImageIdentity_imported D Λ hg hN f⟩
    (fun c c' => SaturatedFiltration.matrixIdentity_123 c c' f) (fun a x y => RadialMetricAction.matrixIdentity_2 a x y)
    (fun D' => finrankPos_imported D' c)

/-- Layer 2 with release leaves: `powBoundInProof_308`. -/
theorem powBoundInProof_308_imported :
    radius (D.saturatedFiltration.submonoidEnd_3 Λ 0) ^ 2 ≤ submonoidEnd.TotalDegreeTopCondition N z (D.saturatedFiltration.submonoidEnd_3 Λ 0) :=
  powBoundInProof_308_of D ⟨OfLeAddMulInfiniteTheory.dataImage D Λ hN.inj 0,
      by rw [dataImageIdentity_imported D Λ hg hN, q0_of, one_smul],
      by rw [OfLeAddMulInfiniteTheory.dataImageIdentity_2 D Λ hN hz, q0_of, NNReal.coe_one, div_one]⟩
    (fun c c' => SaturatedFiltration.matrixIdentity_123 c c' 0) (fun D' => onePointInftyEq_imported D')
    (fun c => (c.matrixENNRealLe 0).2)

omit hg hN hz in
/-- Layer 2 with release leaves: `tendstoBound_9` (its continuity from the Lipschitz bound `subLeDist_5`). -/
theorem tendstoBound_9_imported (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ : submonoidEnd Λ M}
    (h : ξ.MatrixSubmonoidEndCondition) :
    ∃ (f : ℕ → ℕ) (c : ℕ → SaturatedFiltration M) (low : ℕ → ℝ),
      Tendsto (fun n => (c n).submonoidEnd_3 Λ (f n)) atTop (𝓝 ξ) ∧
      Tendsto low atTop (𝓝 (submonoidEnd.TotalDegreeTopCondition N z ξ)) ∧
      ∀ n, low n ≤ OfLeAddMulInfiniteTheory.submonoidEnd_5 Λ N z (f n) (c n) :=
  tendstoBound_9_of (fun ξ h _ hε f₀ => submonoidEnd.distLeAdd_15 ξ h hε f₀) N z
    (continuousGtSum_of (fun s z ξ η => submonoidEnd.subLeDist_5 ξ η s z) N z) h

omit hg hN hz in
/-- All layers with release leaves: `Data.eRealSubmonoidEnd`. -/
theorem eRealSubmonoidEnd_imported (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (nd : Fin k → OnePoint K)
    (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : submonoidEnd.DegMatrixCondition N z (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  have enum : OfLeAddMulInfiniteTheory.OnePointInjInjectiveData N nd := ⟨OfLeAddMulInfiniteTheory.injectiveInProof_27 D hg, hN⟩
  exact eRealSubmonoidEnd_of (D.saturatedFiltration.matrixENNRealLe 0).1
    (fun _ hξ => tendstoBound_9_imported Λ N z hξ)
    (fun f c => matrixBound_183_imported D Λ hg enum hz f c)
    (powBoundInProof_308_imported D Λ hg enum hz)

omit hg hN hz in
/-- Layer 1 only (round 6), release leaves `tendstoBound_9`, `matrixBound_183`, `powBoundInProof_308`: for comparison. -/
theorem eRealSubmonoidEnd_imported_r6 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (nd : Fin k → OnePoint K)
    (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : submonoidEnd.DegMatrixCondition N z (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  have enum : OfLeAddMulInfiniteTheory.OnePointInjInjectiveData N nd := ⟨OfLeAddMulInfiniteTheory.injectiveInProof_27 D hg, hN⟩
  exact eRealSubmonoidEnd_of (D.saturatedFiltration.matrixENNRealLe 0).1
    (fun _ hξ => OfLeAddMulInfiniteTheory.tendstoBound_9 N z hξ)
    (fun f c => OfLeAddMulInfiniteTheory.matrixBound_183 D Λ hg enum hz f c)
    (OfLeAddMulInfiniteTheory.powBoundInProof_308 D Λ hg enum hz)
end Imported
end OwnAbc.S07R7HN

/-! ## Audit -/
section Audit
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 BinaryForms OwnAbc.S07R7HN
#r7_proof pairing_self_of tendsto_pairing_of qpos_of q0_of down0_of qsucc_of count_of eRealSubmonoidEnd_of continuousGtSum_of tendstoBound_9_of matrixBound_183_of powBoundInProof_308_of finrankPos_of intEqLe_of onePointInftyEq_of leOfTendstoTendstoGtLe_of matrixEqRange_5_of dataImageIdentity_3_of dataImageIdentity_of powIdentity_303_of
#r7_direct pairing_self_of tendsto_pairing_of qpos_of q0_of down0_of qsucc_of count_of eRealSubmonoidEnd_of continuousGtSum_of tendstoBound_9_of matrixBound_183_of powBoundInProof_308_of finrankPos_of intEqLe_of onePointInftyEq_of leOfTendstoTendstoGtLe_of matrixEqRange_5_of dataImageIdentity_3_of dataImageIdentity_of powIdentity_303_of
#print axioms eRealSubmonoidEnd_of
#print axioms tendstoBound_9_of
#print axioms matrixBound_183_of
#print axioms powBoundInProof_308_of
#print axioms finrankPos_of
#print axioms intEqLe_of
#print axioms onePointInftyEq_of
#print axioms leOfTendstoTendstoGtLe_of
#print axioms matrixEqRange_5_of
#print axioms count_of
#print axioms dataImageIdentity_3_of
#print axioms dataImageIdentity_of
#print axioms powIdentity_303_of
#print axioms eRealSubmonoidEnd_imported
#r7_size eRealSubmonoidEnd_imported eRealSubmonoidEnd_imported_r6 Data.eRealSubmonoidEnd tendstoBound_9_imported matrixBound_183_imported powBoundInProof_308_imported finrankPos_imported onePointInftyEq_imported famIneq_imported cake_imported dataImageIdentity_imported submodulePowIdentityGe_imported powIdentity_303_imported stepLe_imported
end Audit

/-! ## Leaves -/
section Leaves
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 BinaryForms OwnAbc.S07R7HN
-- all layers ours, release leaves plugged in
#r7_table eRealSubmonoidEnd_imported OfLeAddMulInfiniteTheory.injectiveInProof_27 SaturatedFiltration.matrixENNRealLe submonoidEnd.distLeAdd_15 submonoidEnd.subLeDist_5 submoduleInProof_28.famIdentity_21 Data.isSaturatedBound submoduleInProof_28.pullIsSaturated submoduleInProof_28.pullBound_2 Data.leRflMonotoneLe submoduleInProof_28.pullLeS submoduleInProof_28.indexDistinct_2 L2Filtration.stepBoundInProof L2Filtration.xEqY_5 L2Filtration.mulIdentity_2 IsIntegerStepWithin.smul natAbsIdentity_4 OfLeAddMulInfiniteTheory.phaseEqMul OfLeAddMulInfiniteTheory.finCasesEq_2 Frobenius.addIdentity_84 Frobenius.supportMonomialEq_2 submonoidEnd.submonoidEndStepEq submonoidEnd.matrixMatrixIdentityEq OfLeAddMulInfiniteTheory.dataImageIdentity_2 SaturatedFiltration.matrixIdentity_123 RadialMetricAction.matrixIdentity_2 SaturatedFiltration.tendstoGtMatrix_7 AntiSumRangeSuccTheory.integrableGtStep_4 AntiSumRangeSuccTheory.constEqMatrix AntiSumRangeSuccTheory.integrableEqStep Data.sumIdentity_3 Data.tendstoGt_34 AntiSumRangeSuccTheory.isSaturatedHs SaturatedFamily.leInfInfLeLeftLe_2 ValCastSuccValSuccTheory.valueEqZero_77 AntiSumRangeSuccTheory.comapDistinctEqAdd SaturatedFamily.tendstoNhdsUniqueEq Data.onePointInfty IsIntegerStepWithin.matrixEqRange_2 SaturatedFiltration.powIdentity_8 Data.antisymmGeOfTendstoEq
#r7_beyond eRealSubmonoidEnd_imported submonoidEnd.distLeAdd_15 submonoidEnd.subLeDist_5 submoduleInProof_28.famIdentity_21 Data.isSaturatedBound L2Filtration.xEqY_5 L2Filtration.mulIdentity_2 natAbsIdentity_4 OfLeAddMulInfiniteTheory.dataImageIdentity_2 SaturatedFiltration.matrixIdentity_123 SaturatedFiltration.tendstoGtMatrix_7 AntiSumRangeSuccTheory.integrableGtStep_4 Data.tendstoGt_34 AntiSumRangeSuccTheory.isSaturatedHs IsIntegerStepWithin.matrixEqRange_2 SaturatedFiltration.powIdentity_8 Data.antisymmGeOfTendstoEq
-- outside the cell half (round 6's measure), outside the Lipschitz calculus (other agent), outside both
#r7_against OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3 | eRealSubmonoidEnd_imported eRealSubmonoidEnd_imported_r6 tendstoBound_9_imported matrixBound_183_imported powBoundInProof_308_imported finrankPos_imported onePointInftyEq_imported famIneq_imported cake_imported submonoidEnd.distLeAdd_15 OfLeAddMulInfiniteTheory.dataImageIdentity OfLeAddMulInfiniteTheory.dataImageIdentity_2 SaturatedFiltration.matrixIdentity_123 Data.tendstoGt_34 AntiSumRangeSuccTheory.rangeIsSaturated IsIntegerStepWithin.matrixEqRange_2 Data.antisymmGeOfTendstoEq
#r7_against submonoidEnd.subLeDist_5 OfLeAddMulLipschitzWithTheory.subLeDist_14 submonoidEnd.isAdmissibleEqRange | eRealSubmonoidEnd_imported tendstoBound_9_imported matrixBound_183_imported powBoundInProof_308_imported
#r7_against OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3 submonoidEnd.subLeDist_5 OfLeAddMulLipschitzWithTheory.subLeDist_14 submonoidEnd.isAdmissibleEqRange | eRealSubmonoidEnd_imported eRealSubmonoidEnd_imported_r6 tendstoBound_9_imported matrixBound_183_imported powBoundInProof_308_imported submonoidEnd.distLeAdd_15 OfLeAddMulInfiniteTheory.dataImageIdentity OfLeAddMulInfiniteTheory.dataImageIdentity_2 SaturatedFiltration.matrixIdentity_123 cake_imported dataImageIdentity_imported Data.tendstoGt_34 AntiSumRangeSuccTheory.isSaturatedHs IsIntegerStepWithin.matrixEqRange_2
-- Frobenius compatibility of the HN filtration, one level down
#r7_deps submodulePowIdentityGe submoduleInProof_28.powIdentity_140 submoduleInProof_28.powIdentity_303 submoduleInProof_28.famIdentity_21 natAbsIdentity_4
#r7_against OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3 submonoidEnd.subLeDist_5 OfLeAddMulLipschitzWithTheory.subLeDist_14 submonoidEnd.isAdmissibleEqRange | dataImageIdentity_imported submodulePowIdentityGe_imported stepLe_imported L2Filtration.xEqY_5 L2Filtration.mulIdentity_2 submodulePowIdentityGe submoduleInProof_28.powIdentity_303 submoduleInProof_28.famIdentity_21 natAbsIdentity_4 AntiSumRangeSuccTheory.isSaturatedHs famIneq_imported
end Leaves
