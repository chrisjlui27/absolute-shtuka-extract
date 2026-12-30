import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Approx
import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
import OwnAbc.Audit

/-!
# Step 7 round 6: the Frobenius-limit half of the shared core

Plain math: `research/step7-core/round6/frobenius-limit-memo.md`. Release: `ResidueGeometry.tendstoGtValuationBound`
(1,483 theorems w/o projections), `submoduleIdentity_2` (1,537), `submoduleInProof_52` (1,498).

Ours (each 0 release theorems beyond its statement's vocabulary):
* layer 0 (Mathlib only): `dist_sq_of`, `pairing_comm_of`, `pairing_self_of`, `tendsto_pairing_of`;
* layer 1 (the degree condition, any Frobenius): `stab_of` (stability, `filterLeDist`), `cauchy_of`,
  `tendsto_point_of`, `closed_of` (closedness, `matrixLeOfTendstoOfTendsto`);
* layer 2: `tendstoGtValuationBound_of`, `submoduleIdentity_2_of`, `submoduleInProof_52_of`, `lipschitz_of`,
  `continuous_of`, `fibre_lipschitz_of`;
* layer 3: `mixedLip_of` (the parabolic weight's mixed Lipschitz bound, by density), `qpos_of`, `updown_of`
  (Mathlib only), `starPosSpec_of` (Frobenius descent of the degree condition), `labGt_2_of` (the finite level).
Audit commands copied from `S07R5Plane/Measure2.lean` (renamed `#r5_*` → `#r6_*`).
-/

set_option autoImplicit false
/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R6Frob.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R6Frob.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R6Frob.walkable env n do continue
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
def OwnAbc.S07R6Frob.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R6Frob.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R6Frob.repoThmsOf env (OwnAbc.S07R6Frob.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R6Frob.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R6Frob.repoThmsOf env (OwnAbc.S07R6Frob.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r6_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r6_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R6Frob.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r6_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r6_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R6Frob.repoThms env c
    let sb := OwnAbc.S07R6Frob.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r6_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r6_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R6Frob.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r6_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r6_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R6Frob.repoThms env ca
  let sb := OwnAbc.S07R6Frob.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r6_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r6_direct " ids:ident* : command => do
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
/-- `#r6_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r6_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R6Frob.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R6Frob.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R6Frob.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r6_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r6_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R6Frob.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R6Frob.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"





open Lean Meta Elab Command in
/-- `#r6_table main leaf₁ leaf₂ …`: closure sizes (w/o projections) of `main` and each leaf, `main` minus the union
of the leaves, and each leaf outside the union of the other leaves. Each closure is computed once. -/
elab "#r6_table " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R6Frob.repoThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R6Frob.repoThms env cb)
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
/-- `#r6_deps c`: the repository theorems cited directly in the proof of `c` (private ones included), each with its
closure size (w/o projections) and its own part (outside the union of the other direct citations); then `c` minus the
union. Closures are computed once per citation. -/
elab "#r6_deps " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R6Frob.repoThms env c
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
      sets := sets.push (OwnAbc.S07R6Frob.repoThmsOf env (OwnAbc.S07R6Frob.closureFrom env #[d] false))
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
/-- `#r6_beyond main leaf₁ …`: with V = the repository theorems reached by `main`'s statement vocabulary, the size of
closure(main) \ V, and for each leaf its size outside V and its own part outside V ∪ (the other leaves). -/
elab "#r6_beyond " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R6Frob.repoThms env ca
  let V := OwnAbc.S07R6Frob.vocabThms env ca
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    sets := sets.push (OwnAbc.S07R6Frob.repoThms env cb)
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

namespace OwnAbc.S07R6Frob
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms

/-! ## Layer 0: the cone algebra (Mathlib only, by unfolding `radius`, `conePairing`) -/
section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

theorem dist_sq_of (x y : X) : dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * conePairing x y := by
  unfold conePairing; ring

theorem pairing_comm_of (x y : X) : conePairing x y = conePairing y x := by
  unfold conePairing; rw [dist_comm, add_comm]

theorem pairing_self_of (x : X) : conePairing x x = radius x ^ 2 := by simp [conePairing]

/-- [`tendstoGtLim`] the pairing is jointly continuous. -/
theorem tendsto_pairing_of {α : Type*} {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => conePairing (x i) (y i)) l (𝓝 (conePairing a b)) := by
  unfold conePairing radius
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2
end Cone

/-! ## Layer 1: the degree condition, abstractly (any Frobenius `Λ`)

`DegMatrixCondition N z h` says: `h` is a finite-degree filtration of the perfected subsheaves with
`T_z(ξ) ≤ ⟨ξ, h⟩` for every finite-degree `ξ` and `T_z(h) = |h|²`, where `T_z(ξ) = Σ_{v∈N} Φ_v(z_v, ξ) − deg ξ`
(`TotalDegreeTopCondition`). The facts below are the only properties of `Φ` and `deg` used. -/
section Degree
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- The point term `Φ_s(z, ξ)` [`submonoidEnd.isIntegralToSubring`] is bi-Lipschitz in the mixed sense
[`submonoidEnd.subLeDist_7`]. -/
def MixedLip (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (s : OnePoint K) (z z' : M.F) (ξ η : submonoidEnd Λ M),
    (submonoidEnd.isIntegralToSubring s z ξ - submonoidEnd.isIntegralToSubring s z' ξ) -
      (submonoidEnd.isIntegralToSubring s z η - submonoidEnd.isIntegralToSubring s z' η) ≤ dist z z' * dist ξ η

/-- The point term is `|z|`-Lipschitz in `ξ` [`submonoidEnd.subLeDist_5`]. -/
def RightLip (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (s : OnePoint K) (z : M.F) (ξ η : submonoidEnd Λ M),
    submonoidEnd.isIntegralToSubring s z ξ - submonoidEnd.isIntegralToSubring s z η ≤ radius z * dist ξ η

/-- The point term vanishes at the cone point [`submonoidEnd.valueEqZero_801`]. -/
def AtZero (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (s : OnePoint K) (z : M.F), submonoidEnd.isIntegralToSubring s z (0 : submonoidEnd Λ M) = 0

/-- The degree is lower semicontinuous [`submonoidEnd.matrixLeLiminf`] (Fatou). -/
def DegLSC (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (ξ : submonoidEnd Λ M) (x : ℕ → submonoidEnd Λ M), Tendsto x atTop (𝓝 ξ) →
    ξ.matrixInProof_16 ≤ liminf (fun n => (x n).matrixInProof_16) atTop

/-- **Ours** [`submonoidEnd.DegMatrixCondition.filterLeDist`]. Stability: the solution of the degree condition is
1-Lipschitz in the data, `d(h, h') ≤ Σ_v d(z_v, z'_v)` (the monotone-operator argument). -/
theorem stab_of (lip : MixedLip Λ M) {N : Finset (OnePoint K)} {z z' : OnePoint K → M.F} {h h' : submonoidEnd Λ M}
    (H : submonoidEnd.DegMatrixCondition N z h) (H' : submonoidEnd.DegMatrixCondition N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have mix : (submonoidEnd.TotalDegreeTopCondition N z h - submonoidEnd.TotalDegreeTopCondition N z' h) -
      (submonoidEnd.TotalDegreeTopCondition N z h' - submonoidEnd.TotalDegreeTopCondition N z' h') ≤
        (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    have := Finset.sum_le_sum fun v (_ : v ∈ N) => lip v (z v) (z' v) h h'
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
    simp only [submonoidEnd.TotalDegreeTopCondition]
    linarith
  have sq : dist h h' * dist h h' ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    have d2 := dist_sq_of h h'
    have c := pairing_comm_of h h'
    nlinarith [H.eq, H'.eq, H.le h' H'.fin, H'.le h H.fin]
  rcases (dist_nonneg (x := h) (y := h')).eq_or_lt with e | pos
  · exact e ▸ Finset.sum_nonneg fun _ _ => dist_nonneg
  · exact le_of_mul_le_mul_right sq pos

/-- **Ours** [`LeOfTendstoOfTendstoSqueezeZeroTheory.cauchySeqInProof`]. Solutions for convergent data form a Cauchy
sequence. -/
theorem cauchy_of (lip : MixedLip Λ M) {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F}
    {h : ℕ → submonoidEnd Λ M} (H : ∀ n, submonoidEnd.DegMatrixCondition N (z n) (h n))
    (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) : CauchySeq h := by
  have sum : Tendsto (fun m : ℕ × ℕ => ∑ v ∈ N, dist (z m.1 v) (z m.2 v)) atTop (𝓝 (∑ v ∈ N, dist (y v) (y v))) :=
    tendsto_finsetSum N fun v hv =>
      ((hz v hv).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst)).dist
        ((hz v hv).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))
  simp only [dist_self, Finset.sum_const_zero] at sum
  exact cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => stab_of lip (H m.1) (H m.2)) sum)

/-- **Ours** [`LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtMatrix_2`]. The point term is jointly continuous. -/
theorem tendsto_point_of (lip : MixedLip Λ M) (rlip : RightLip Λ M) (zero : AtZero Λ M)
    {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → submonoidEnd Λ M}
    {η : submonoidEnd Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => submonoidEnd.isIntegralToSubring s (z i) (ξ i)) l (𝓝 (submonoidEnd.isIntegralToSubring s y η)) := by
  have left : ∀ (z z' : M.F) (ξ : submonoidEnd Λ M),
      submonoidEnd.isIntegralToSubring s z ξ - submonoidEnd.isIntegralToSubring s z' ξ ≤ dist z z' * radius ξ := by
    intro z z' ξ
    have := lip s z z' ξ 0
    rw [zero s z, zero s z'] at this
    simpa only [sub_zero, radius] using this
  have both : ∀ (z z' : M.F) (ξ ξ' : submonoidEnd Λ M),
      submonoidEnd.isIntegralToSubring s z ξ - submonoidEnd.isIntegralToSubring s z' ξ' ≤
        dist z z' * radius ξ + radius z' * dist ξ ξ' := fun z z' ξ ξ' => by
    linarith [left z z' ξ, rlip s z' ξ ξ']
  have up : Tendsto (fun i => submonoidEnd.isIntegralToSubring s y η + (dist (z i) y * radius (ξ i) + radius y * dist (ξ i) η)) l
      (𝓝 (submonoidEnd.isIntegralToSubring s y η + (dist y y * radius η + radius y * dist η η))) := by
    unfold radius
    exact (((hz.dist tendsto_const_nhds).mul (hξ.dist tendsto_const_nhds)).add
      ((hξ.dist tendsto_const_nhds).const_mul _)).const_add _
  have low : Tendsto (fun i => submonoidEnd.isIntegralToSubring s y η - (dist y (z i) * radius η + radius (z i) * dist η (ξ i))) l
      (𝓝 (submonoidEnd.isIntegralToSubring s y η - (dist y y * radius η + radius y * dist η η))) := by
    unfold radius
    exact (((tendsto_const_nhds.dist hz).mul_const _).add
      ((hz.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hξ))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [both y (z i) η (ξ i)]) fun i => by linarith [both (z i) y (ξ i) η]

/-- **Ours** [`LeOfTendstoOfTendstoSqueezeZeroTheory.matrixLeOfTendstoOfTendsto`]. The degree condition is closed:
if `h_n` solves it for data `z_n → y` and `h_n → g`, then `g` solves it for `y`. -/
theorem closed_of (lip : MixedLip Λ M) (rlip : RightLip Λ M) (zero : AtZero Λ M) (lsc : DegLSC Λ M)
    {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → submonoidEnd Λ M}
    (H : ∀ n, submonoidEnd.DegMatrixCondition N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : submonoidEnd Λ M} (hg : Tendsto h atTop (𝓝 g)) : submonoidEnd.DegMatrixCondition N y g := by
  have le : ∀ ξ : submonoidEnd Λ M, ξ.MatrixSubmonoidEndCondition →
      submonoidEnd.TotalDegreeTopCondition N y ξ ≤ conePairing ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto' ((tendsto_finsetSum N fun v hv =>
      tendsto_point_of lip rlip zero v (hz v hv) tendsto_const_nhds).sub_const ξ.ringHomEqSupport)
      (tendsto_pairing_of tendsto_const_nhds hg) fun n => (H n).le ξ hξ
  have dg : Tendsto (fun n => (h n).ringHomEqSupport) atTop
      (𝓝 (∑ v ∈ N, submonoidEnd.isIntegralToSubring v (y v) g - conePairing g g)) := by
    refine ((tendsto_finsetSum N fun v hv => tendsto_point_of lip rlip zero v (hz v hv) hg).sub
      (tendsto_pairing_of hg hg)).congr fun n => ?_
    have := (H n).eq
    simp only [submonoidEnd.TotalDegreeTopCondition] at this
    rw [pairing_self_of]
    linarith
  have Dg : Tendsto (fun n => (h n).matrixInProof_16) atTop
      (𝓝 (ENNReal.ofReal (∑ v ∈ N, submonoidEnd.isIntegralToSubring v (y v) g - conePairing g g))) :=
    (ENNReal.tendsto_ofReal dg).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have bound := (lsc g h hg).trans_eq Dg.liminf_eq
  have fin : g.MatrixSubmonoidEndCondition := ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound
  have cur : g.ringHomEqSupport ≤ ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (y v) g - conePairing g g :=
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' dg fun n => ENNReal.toReal_nonneg) bound
  refine ⟨fin, le, le_antisymm ((le g fin).trans_eq (pairing_self_of g)) ?_⟩
  simp only [submonoidEnd.TotalDegreeTopCondition]
  rw [← pairing_self_of]
  linarith

end Degree

/-! ## Layer 2: the three core statements (`Λ = Frobenius.ofPerfectRing K p`) -/
section Core
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M)

/-- The finite-level fact [`LeOfTendstoOfTendstoSqueezeZeroTheory.labGt_2`]: the `f`-th rescaled saturated
filtration of the Frobenius-pulled-back data solves the degree condition for the rounded data `lab f z`. -/
def FiniteLevel : Prop :=
  ∀ f : ℕ, submonoidEnd.DegMatrixCondition N (fun v => LeOfTendstoOfTendstoSqueezeZeroTheory.lab (Frobenius.ofPerfectRing K p) f (z v))
    (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • (frobeniusData (Frobenius.ofPerfectRing K p) N z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f)

/-- The rounding converges [`LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLab`]. -/
def Rounding : Prop :=
  ∀ v, Tendsto (LeOfTendstoOfTendstoSqueezeZeroTheory.lab (Frobenius.ofPerfectRing K p) · (z v)) atTop (𝓝 (z v))

/-- **Ours** [`tendstoGtValuationBound`]: Frobenius-limit existence, from the finite-level fact, the rounding, the
mixed Lipschitz bound of the point term and completeness of the cone. -/
theorem tendstoGtValuationBound_of (fl : FiniteLevel p N z) (rd : Rounding p z)
    (lip : MixedLip (Frobenius.ofPerfectRing K p) M) (cpl : CompleteSpace (submonoidEnd (Frobenius.ofPerfectRing K p) M)) :
    Tendsto (fun f => ((Frobenius.ofPerfectRing K p).Q f)⁻¹ •
      (frobeniusData (Frobenius.ofPerfectRing K p) N z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f) atTop
      (𝓝 (submoduleInProof_34 p N z)) :=
  haveI : Nonempty (MonotoneCharZeroCondition p M) := ⟨0⟩
  (cauchy_of lip fl fun v _ => rd v).tendsto_limUnder

/-- **Ours** [`submoduleIdentity_2`]: the fibre at `s` of the Frobenius limit is `frobeniusLimit`. Unlike the
release, no separate fibre-wise convergence (`tendstoAtTop_5`) is used: the fibres converge because the evaluation
is 1-Lipschitz. -/
theorem submoduleIdentity_2_of (s : OnePoint K)
    (lim : Tendsto (fun f => ((Frobenius.ofPerfectRing K p).Q f)⁻¹ •
      (frobeniusData (Frobenius.ofPerfectRing K p) N z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f) atTop
      (𝓝 (submoduleInProof_34 p N z)))
    (fib : ∀ f, (((Frobenius.ofPerfectRing K p).Q f)⁻¹ •
      (frobeniusData (Frobenius.ofPerfectRing K p) N z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f).ringHomBound s =
        frobeniusFiber (Frobenius.ofPerfectRing K p) N z s f)
    (ev : ∀ ξ η : MonotoneCharZeroCondition p M, dist (ξ.ringHomBound s) (η.ringHomBound s) ≤ dist ξ η) :
    (submoduleInProof_34 p N z).ringHomBound s = frobeniusLimit p N z s := by
  have cont : Continuous fun ξ : MonotoneCharZeroCondition p M => ξ.ringHomBound s :=
    (LipschitzWith.mk_one ev).continuous
  have t : Tendsto (frobeniusFiber (Frobenius.ofPerfectRing K p) N z s) atTop
      (𝓝 ((submoduleInProof_34 p N z).ringHomBound s)) :=
    ((cont.tendsto _).comp lim).congr fib
  exact t.limUnder_eq.symm

/-- **Ours** [`submoduleInProof_52`]: the Frobenius limit solves the degree condition. -/
theorem submoduleInProof_52_of (fl : FiniteLevel p N z) (rd : Rounding p z)
    (lip : MixedLip (Frobenius.ofPerfectRing K p) M) (rlip : RightLip (Frobenius.ofPerfectRing K p) M)
    (zero : AtZero (Frobenius.ofPerfectRing K p) M) (lsc : DegLSC (Frobenius.ofPerfectRing K p) M)
    (lim : Tendsto (fun f => ((Frobenius.ofPerfectRing K p).Q f)⁻¹ •
      (frobeniusData (Frobenius.ofPerfectRing K p) N z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f) atTop
      (𝓝 (submoduleInProof_34 p N z))) :
    submonoidEnd.DegMatrixCondition N z (submoduleInProof_34 p N z) :=
  closed_of lip rlip zero lsc fl (fun v _ => rd v) lim

/-- **Ours** [`CoeffConditionEvalEvalCondition.continuousOnePoint_3`]: the Frobenius limit is 1-Lipschitz in the
data (hence continuous). -/
theorem lipschitz_of (lip : MixedLip (Frobenius.ofPerfectRing K p) M)
    (deg : ∀ z : OnePoint K → OneCoordFiltration M, submonoidEnd.DegMatrixCondition N z (submoduleInProof_34 p N z))
    (z z' : OnePoint K → OneCoordFiltration M) :
    dist (submoduleInProof_34 p N z) (submoduleInProof_34 p N z') ≤ ∑ v ∈ N, dist (z v) (z' v) :=
  stab_of lip (deg z) (deg z')

theorem continuous_of (lip : MixedLip (Frobenius.ofPerfectRing K p) M)
    (deg : ∀ z : OnePoint K → OneCoordFiltration M, submonoidEnd.DegMatrixCondition N z (submoduleInProof_34 p N z)) :
    Continuous fun z : OnePoint K → M.F => submoduleInProof_34 p N z := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim : Continuous fun z' : OnePoint K → M.F => ∑ v ∈ N, dist (z' v) (z v) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun z' => lipschitz_of p N lip deg z' z) ?_
  simpa using lim.tendsto z

/-- **Ours** [`distBound_8`, fibre-wise]: each fibre of the Frobenius limit is 1-Lipschitz in the data. The release
proves this through the separate fibre theory `PerfectRingInfiniteTheory_2.distBound_157`; here it is the global
bound read through the 1-Lipschitz evaluation. -/
theorem fibre_lipschitz_of (s : OnePoint K) (lip : MixedLip (Frobenius.ofPerfectRing K p) M)
    (deg : ∀ z : OnePoint K → OneCoordFiltration M, submonoidEnd.DegMatrixCondition N z (submoduleInProof_34 p N z))
    (fibre : ∀ z : OnePoint K → OneCoordFiltration M, (submoduleInProof_34 p N z).ringHomBound s = frobeniusLimit p N z s)
    (ev : ∀ ξ η : MonotoneCharZeroCondition p M, dist (ξ.ringHomBound s) (η.ringHomBound s) ≤ dist ξ η)
    (z z' : OnePoint K → OneCoordFiltration M) :
    dist (frobeniusLimit p N z s) (frobeniusLimit p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [← fibre z, ← fibre z']
  exact (ev _ _).trans (lipschitz_of p N lip deg z z')

end Core

/-! ## Layer 3: one level down (any Frobenius `Λ`) -/
section Deep
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- Density of the finite-level elements, in pairs [`submonoidEnd.isAdmissibleEqRange`]. -/
def DensePairs (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (ξ η : submonoidEnd Λ M) (ε : ℝ), 0 < ε → ∃ f : ℕ, ∃ c c' : SaturatedFiltration M,
    dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ dist η (c'.submonoidEnd_3 Λ f) ≤ ε

/-- The mixed Lipschitz bound for finite-level elements (rescaled saturated filtrations)
[`OfLeAddMulLipschitzWithTheory.subLeDist_14`, from `SaturatedFiltration.subLeDist_7`]. -/
def FiniteMixedLip (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (f : ℕ) (c c' : SaturatedFiltration M) (s : OnePoint K) (z z' : M.F),
    (submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) - submonoidEnd.isIntegralToSubring s z' (c.submonoidEnd_3 Λ f)) -
      (submonoidEnd.isIntegralToSubring s z (c'.submonoidEnd_3 Λ f) - submonoidEnd.isIntegralToSubring s z' (c'.submonoidEnd_3 Λ f)) ≤
        dist z z' * dist (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f)

/-- **Ours** [`submonoidEnd.subLeDist_7`]: the mixed Lipschitz bound of the parabolic weight, from the finite-level
bound by density (a closed inequality between continuous functions holding on a dense set). -/
theorem mixedLip_of (rlip : RightLip Λ M) (dense : DensePairs Λ M) (fin : FiniteMixedLip Λ M) : MixedLip Λ M := by
  intro s z z' ξ η
  have cz : ∀ x : M.F, Continuous (fun ξ : submonoidEnd Λ M => submonoidEnd.isIntegralToSubring s x ξ) := fun x =>
    (LipschitzWith.of_le_add_mul' (radius x) fun ξ η => sub_le_iff_le_add'.1 (rlip s x ξ η)).continuous
  have hF : Continuous fun q : submonoidEnd Λ M × submonoidEnd Λ M =>
      (submonoidEnd.isIntegralToSubring s z q.1 - submonoidEnd.isIntegralToSubring s z' q.1) -
        (submonoidEnd.isIntegralToSubring s z q.2 - submonoidEnd.isIntegralToSubring s z' q.2) :=
    (((cz z).comp continuous_fst).sub ((cz z').comp continuous_fst)).sub
      (((cz z).comp continuous_snd).sub ((cz z').comp continuous_snd))
  have hG : Continuous fun q : submonoidEnd Λ M × submonoidEnd Λ M => dist z z' * dist q.1 q.2 :=
    continuous_const.mul (continuous_fst.dist continuous_snd)
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, c, c', h₁, h₂⟩ := dense ξ η (ε / 2) (half_pos hε)
  refine ⟨(c.submonoidEnd_3 Λ f, c'.submonoidEnd_3 Λ f), fin f c c' s z z', ?_⟩
  rw [Prod.dist_eq]
  exact (max_le h₁ h₂).trans_lt (half_lt_self hε)

/-- Frobenius scaling of the cone [`LeOfTendstoOfTendstoSqueezeZeroTheory.matrixIdentity_709`]: the `f`-fold pullback
`V^f` preserves pairings, multiplies degrees by `p^f`, and moves the parabolic weight from `up_f s` to `s`. -/
def FrobScaling (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (f : ℕ) (ξ η : submonoidEnd Λ M) (s : OnePoint K) (x : M.F),
    conePairing (submonoidEnd.valuationBound_3^[f] ξ) (submonoidEnd.valuationBound_3^[f] η) = conePairing ξ η ∧
      (submonoidEnd.valuationBound_3^[f] ξ).matrixInProof_16 = Λ.Q f * ξ.matrixInProof_16 ∧
      submonoidEnd.isIntegralToSubring s (Λ.Q f • x) (submonoidEnd.valuationBound_3^[f] ξ) =
        Λ.Q f * submonoidEnd.isIntegralToSubring (Λ.up f s) x ξ

/-- Homogeneity under positive scalars [`submonoidEnd.mulIdentity_37`, `submonoidEnd.matrixIdentity_64`,
`RadialMetricAction.matrixIdentity_4`]. -/
def Homog (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Prop :=
  ∀ (a : ℝ≥0) (ξ η : submonoidEnd Λ M) (s : OnePoint K) (x : M.F),
    submonoidEnd.isIntegralToSubring s x (a • ξ) = a * submonoidEnd.isIntegralToSubring s x ξ ∧
      (a • ξ).matrixInProof_16 = a * ξ.matrixInProof_16 ∧ conePairing (a • ξ) η = a * conePairing ξ η

/-- **Ours** [`Frobenius.sIdentity_5`]: `up_f ∘ down_f = id` (Mathlib only). -/
theorem updown_of (Λ : Frobenius K) (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.down f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f a)

/-- **Ours** [`Frobenius.starPos`] (Mathlib only). -/
theorem qpos_of (Λ : Frobenius K) (f : ℕ) : 0 < Λ.Q f := by
  unfold Frobenius.Q; exact_mod_cast pow_pos Λ.q_pos f

open Classical in
/-- **Ours** [`LeOfTendstoOfTendstoSqueezeZeroTheory.starPosSpec`]: the degree condition descends along the Frobenius:
if `p^f·V^f g` solves it for the moved data at the moved points, then `g` solves it. -/
theorem starPosSpec_of (sc : FrobScaling Λ M) (hom : Homog Λ M)
    {N : Finset (OnePoint K)} {y : OnePoint K → M.F} (f : ℕ) {g : submonoidEnd Λ M}
    (H : submonoidEnd.DegMatrixCondition (N.image (Λ.down f)) (fun v => Λ.Q f • y (Λ.up f v))
      (Λ.Q f • submonoidEnd.valuationBound_3^[f] g)) :
    submonoidEnd.DegMatrixCondition N y g := by
  have updown := updown_of Λ
  have Q : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (qpos_of Λ f)
  have Qne : ((Λ.Q f : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (qpos_of Λ f).ne'
  have inj : Set.InjOn (Λ.down f) N := by
    intro a _ b _ e
    rw [← updown f a, e, updown f b]
  -- `T` at the moved points, at `V^f ξ`, is `p^f · T`
  have image : ∀ ξ : submonoidEnd Λ M, submonoidEnd.TotalDegreeTopCondition (N.image (Λ.down f))
      (fun v => Λ.Q f • y (Λ.up f v)) (submonoidEnd.valuationBound_3^[f] ξ) =
        Λ.Q f * submonoidEnd.TotalDegreeTopCondition N y ξ := fun ξ => by
    have con := fun s x => (sc f ξ ξ s x).2.2
    simp only [submonoidEnd.TotalDegreeTopCondition, submonoidEnd.ringHomEqSupport, Finset.sum_image inj,
      con, (sc f ξ ξ OnePoint.infty 0).2.1, updown, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub, Finset.mul_sum]
  have scaleT : ∀ (a : ℝ≥0) (ξ : submonoidEnd Λ M), submonoidEnd.TotalDegreeTopCondition (N.image (Λ.down f))
      (fun v => Λ.Q f • y (Λ.up f v)) (a • ξ) = a * submonoidEnd.TotalDegreeTopCondition (N.image (Λ.down f))
      (fun v => Λ.Q f • y (Λ.up f v)) ξ := fun a ξ => by
    have con := fun v x => (hom a ξ ξ v x).1
    simp only [submonoidEnd.TotalDegreeTopCondition, submonoidEnd.ringHomEqSupport, con,
      (hom a ξ ξ OnePoint.infty 0).2.1, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub, Finset.mul_sum]
  have fin : ∀ ξ : submonoidEnd Λ M, (submonoidEnd.valuationBound_3^[f] ξ).MatrixSubmonoidEndCondition ↔
      ξ.MatrixSubmonoidEndCondition := fun ξ => by
    unfold submonoidEnd.MatrixSubmonoidEndCondition
    rw [(sc f ξ ξ OnePoint.infty 0).2.1]
    exact ⟨fun h e => h (by rw [e, ENNReal.mul_top Qne]), fun h => ENNReal.mul_ne_top ENNReal.coe_ne_top h⟩
  have pair : ∀ ξ : submonoidEnd Λ M, conePairing (submonoidEnd.valuationBound_3^[f] ξ)
      (Λ.Q f • submonoidEnd.valuationBound_3^[f] g) = Λ.Q f * conePairing ξ g := fun ξ => by
    rw [pairing_comm_of, (hom _ _ _ OnePoint.infty 0).2.2, pairing_comm_of, (sc f ξ g OnePoint.infty 0).1]
  refine ⟨(fin g).1 ?_, fun ξ hξ => ?_, ?_⟩
  · have h := H.fin
    unfold submonoidEnd.MatrixSubmonoidEndCondition at h ⊢
    intro e
    apply h
    rw [(hom (Λ.Q f) (submonoidEnd.valuationBound_3^[f] g) g OnePoint.infty 0).2.1, e, ENNReal.mul_top Qne]
  · have := H.le _ ((fin ξ).2 hξ)
    rw [image, pair] at this
    exact le_of_mul_le_mul_left this Q
  · have := H.eq
    rw [scaleT, image, ← pairing_self_of, (hom _ _ _ OnePoint.infty 0).2.2, pairing_comm_of,
      (hom _ _ _ OnePoint.infty 0).2.2, (sc f g g OnePoint.infty 0).1, pairing_self_of] at this
    exact mul_left_cancel₀ Q.ne' (mul_left_cancel₀ Q.ne' this)

open Classical in
/-- **Ours** [`ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.labGt_2`]: the finite-level degree condition,
from the Frobenius descent (`starPosSpec`), the identification of `p^f·V^f h_f` with the level-0 saturated filtration
of the moved datum, and finite-level HN for that datum (`Data.eRealSubmonoidEnd`). -/
theorem labGt_2_of (Λ : Frobenius K) (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M)
    (descent : ∀ (f : ℕ) (y : OnePoint K → M.F) (g : submonoidEnd Λ M),
      submonoidEnd.DegMatrixCondition (N.image (Λ.down f)) (fun v => Λ.Q f • y (Λ.up f v))
        (Λ.Q f • submonoidEnd.valuationBound_3^[f] g) → submonoidEnd.DegMatrixCondition N y g)
    (ident : ∀ f : ℕ, Λ.Q f • submonoidEnd.valuationBound_3^[f]
        ((Λ.Q f)⁻¹ • (frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ f) =
      (frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ 0)
    (hn0 : ∀ f : ℕ, submonoidEnd.DegMatrixCondition (N.image (Λ.down f))
      (fun v => Λ.Q f • LeOfTendstoOfTendstoSqueezeZeroTheory.lab Λ f (z (Λ.up f v)))
      ((frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ 0)) (f : ℕ) :
    submonoidEnd.DegMatrixCondition N (fun v => LeOfTendstoOfTendstoSqueezeZeroTheory.lab Λ f (z v))
      ((Λ.Q f)⁻¹ • (frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ f) :=
  by
    have h := hn0 f
    rw [← ident f] at h
    exact descent f _ _ h

end Deep

/-! ## Layer 4: finite-level HN on the perfection (any Frobenius `Λ`) -/
section Deep2
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Ours** [`Data.eRealSubmonoidEnd`]: a finite-degree `g` solves the degree condition as soon as (i) every
finite-level element `c_f` (a rescaled saturated filtration) satisfies the level-`f` inequality
`T_f(c) ≤ ⟨c_f, g⟩` [`OfLeAddMulInfiniteTheory.matrixBound_183` ← `Data.finrankPos`], (ii) every finite-degree `ξ` is a
limit of finite-level elements whose level-`f` functionals bound `T(ξ)` from below in the limit
[`OfLeAddMulInfiniteTheory.tendstoBound_9`], and (iii) `|g|² ≤ T(g)` [`powBoundInProof_308`, the section count]. -/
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

end Deep2

/-! ## Imported versions: the release leaves plugged in -/
section Imported
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M)

theorem mixedLip_imported : MixedLip (Frobenius.ofPerfectRing K p) M := fun s z z' ξ η => submonoidEnd.subLeDist_7 ξ η s z z'
theorem rightLip_imported : RightLip (Frobenius.ofPerfectRing K p) M := fun s z ξ η => submonoidEnd.subLeDist_5 ξ η s z
theorem atZero_imported : AtZero (Frobenius.ofPerfectRing K p) M := fun s z => submonoidEnd.valueEqZero_801 s z
theorem degLSC_imported : DegLSC (Frobenius.ofPerfectRing K p) M := fun ξ x h => submonoidEnd.matrixLeLiminf ξ x h
theorem finiteLevel_imported : FiniteLevel p N z := fun f =>
  ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.labGt_2 _ N z f
theorem rounding_imported : Rounding p z := fun _ =>
  ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLab _ (Fact.out : p.Prime).one_lt _

theorem tendstoGtValuationBound_imported : Tendsto (fun f => ((Frobenius.ofPerfectRing K p).Q f)⁻¹ •
      (frobeniusData (Frobenius.ofPerfectRing K p) N z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f) atTop
      (𝓝 (submoduleInProof_34 p N z)) :=
  tendstoGtValuationBound_of p N z (finiteLevel_imported p N z) (rounding_imported p z) (mixedLip_imported p)
    L2Filtration.completeSpace

theorem submoduleIdentity_2_imported (s : OnePoint K) :
    (submoduleInProof_34 p N z).ringHomBound s = frobeniusLimit p N z s :=
  submoduleIdentity_2_of p N z s (tendstoGtValuationBound_imported p N z)
    (fun f => ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.submonoidEndEq _ N z f s)
    (fun ξ η => submonoidEnd.distBound_21 ξ η s)

theorem submoduleInProof_52_imported : submonoidEnd.DegMatrixCondition N z (submoduleInProof_34 p N z) :=
  submoduleInProof_52_of p N z (finiteLevel_imported p N z) (rounding_imported p z) (mixedLip_imported p)
    (rightLip_imported p) (atZero_imported p) (degLSC_imported p) (tendstoGtValuationBound_imported p N z)

theorem continuous_imported : Continuous fun z : OnePoint K → M.F => submoduleInProof_34 p N z :=
  continuous_of p N (mixedLip_imported p) (submoduleInProof_52_imported p N)

theorem fibre_lipschitz_imported (s : OnePoint K) (z z' : OnePoint K → OneCoordFiltration M) :
    dist (frobeniusLimit p N z s) (frobeniusLimit p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) :=
  fibre_lipschitz_of p N s (mixedLip_imported p) (submoduleInProof_52_imported p N)
    (submoduleIdentity_2_imported p N · s) (fun ξ η => submonoidEnd.distBound_21 ξ η s) z z'

end Imported

/-! ## Imported versions, layer 3 -/
section ImportedDeep
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem densePairs_imported (Λ : Frobenius K) : DensePairs Λ M := fun ξ η ε hε => by
  obtain ⟨f, -, c, c', h₁, h₂⟩ := submonoidEnd.isAdmissibleEqRange ξ η hε 0
  exact ⟨f, c, c', h₁, h₂⟩
theorem finiteMixedLip_imported (Λ : Frobenius K) : FiniteMixedLip Λ M := fun f c c' s z z' =>
  OfLeAddMulLipschitzWithTheory.subLeDist_14 c c' f s z z'
theorem rightLip_imported_gen (Λ : Frobenius K) : RightLip Λ M := fun s z ξ η => submonoidEnd.subLeDist_5 ξ η s z
theorem mixedLip_imported_deep (Λ : Frobenius K) : MixedLip Λ M :=
  mixedLip_of (rightLip_imported_gen Λ) (densePairs_imported Λ) (finiteMixedLip_imported Λ)
theorem frobScaling_imported (Λ : Frobenius K) : FrobScaling Λ M := fun f ξ η s x =>
  BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.matrixIdentity_709 f ξ η s x
theorem homog_imported (Λ : Frobenius K) : Homog Λ M := fun a ξ η s x =>
  ⟨submonoidEnd.mulIdentity_37 (ξ := ξ) (s := s) (z := x) (a := a), submonoidEnd.matrixIdentity_64 (ξ := ξ) (a := a),
    RadialMetricAction.matrixIdentity_4 a ξ η⟩

theorem ident_imported (Λ : Frobenius K) (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (f : ℕ) :
    Λ.Q f • submonoidEnd.valuationBound_3^[f] (ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.eNNRealIdentity Λ N z f) =
      (frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ 0 :=
  submonoidEnd.submonoidEndStepEq _ _ fun s => by
    rw [submonoidEnd.matrixMatrixIdentityEq, BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.valuationBoundIdentity_25,
      ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.submonoidEndEq, ResidueGeometry.frobeniusFiber, ← mul_smul,
      mul_inv_cancel₀ (Λ.starPos f).ne', one_smul, Λ.sIdentity_7, SaturatedFiltration.matrixTendstoNhdsUniqueEq, Λ.sIdentity_9]

open Classical in
theorem hn0_imported (Λ : Frobenius K) (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (f : ℕ) :
    submonoidEnd.DegMatrixCondition (N.image (Λ.down f))
      (fun v => Λ.Q f • LeOfTendstoOfTendstoSqueezeZeroTheory.lab Λ f (z (Λ.up f v)))
      ((frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ 0) := by
  refine Data.eRealSubmonoidEnd _ Λ _ _ (fun v => ((N.image (Λ.down f)).equivFin.symm v).1) (fun v => ⟨fun hv => ?_, ?_⟩)
    (fun v => (matrixIff_5 _ _).2 rfl) fun v => (ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.labEqZIdentity ..).symm
  · exact ⟨(N.image (Λ.down f)).equivFin ⟨v, hv⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _

open Classical in
theorem labGt_2_imported_deep (Λ : Frobenius K) (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (f : ℕ) :
    submonoidEnd.DegMatrixCondition N (fun v => LeOfTendstoOfTendstoSqueezeZeroTheory.lab Λ f (z v))
      ((Λ.Q f)⁻¹ • (frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ f) :=
  labGt_2_of Λ N z (fun f _ _ H => starPosSpec_of (frobScaling_imported Λ) (homog_imported Λ) f H)
    (ident_imported Λ N z) (hn0_imported Λ N z) f

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M)

theorem tendstoGtValuationBound_imported_deep : Tendsto (fun f => ((Frobenius.ofPerfectRing K p).Q f)⁻¹ •
      (frobeniusData (Frobenius.ofPerfectRing K p) N z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f) atTop
      (𝓝 (submoduleInProof_34 p N z)) :=
  tendstoGtValuationBound_of p N z (labGt_2_imported_deep _ N z) (rounding_imported p z)
    (mixedLip_imported_deep _) L2Filtration.completeSpace

theorem submoduleInProof_52_imported_deep : submonoidEnd.DegMatrixCondition N z (submoduleInProof_34 p N z) :=
  submoduleInProof_52_of p N z (labGt_2_imported_deep _ N z) (rounding_imported p z) (mixedLip_imported_deep _)
    (rightLip_imported p) (atZero_imported p) (degLSC_imported p) (tendstoGtValuationBound_imported_deep p N z)

theorem submoduleIdentity_2_imported_deep (s : OnePoint K) :
    (submoduleInProof_34 p N z).ringHomBound s = frobeniusLimit p N z s :=
  submoduleIdentity_2_of p N z s (tendstoGtValuationBound_imported_deep p N z)
    (fun f => ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.submonoidEndEq _ N z f s)
    (fun ξ η => submonoidEnd.distBound_21 ξ η s)

end ImportedDeep

/-! ## Imported versions, layer 4 -/
section ImportedDeep2
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem eRealSubmonoidEnd_imported_deep {k : ℕ} (D : Data M k) (Λ : Frobenius K) (N : Finset (OnePoint K))
    (z : OnePoint K → M.F) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) :
    submonoidEnd.DegMatrixCondition N z (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  have enum : OfLeAddMulInfiniteTheory.OnePointInjInjectiveData N nd := ⟨OfLeAddMulInfiniteTheory.injectiveInProof_27 D hg, hN⟩
  exact eRealSubmonoidEnd_of (D.saturatedFiltration.matrixENNRealLe 0).1
    (fun ξ hξ => OfLeAddMulInfiniteTheory.tendstoBound_9 N z hξ)
    (fun f c => OfLeAddMulInfiniteTheory.matrixBound_183 D Λ hg enum hz f c)
    (OfLeAddMulInfiniteTheory.powBoundInProof_308 D Λ hg enum hz)

open Classical in
theorem hn0_imported_deep (Λ : Frobenius K) (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (f : ℕ) :
    submonoidEnd.DegMatrixCondition (N.image (Λ.down f))
      (fun v => Λ.Q f • LeOfTendstoOfTendstoSqueezeZeroTheory.lab Λ f (z (Λ.up f v)))
      ((frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ 0) := by
  refine eRealSubmonoidEnd_imported_deep _ Λ _ _ (fun v => ((N.image (Λ.down f)).equivFin.symm v).1) (fun v => ⟨fun hv => ?_, ?_⟩)
    (fun v => (matrixIff_5 _ _).2 rfl) fun v => (ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.labEqZIdentity ..).symm
  · exact ⟨(N.image (Λ.down f)).equivFin ⟨v, hv⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _

theorem labGt_2_imported_deeper (Λ : Frobenius K) (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (f : ℕ) :
    submonoidEnd.DegMatrixCondition N (fun v => LeOfTendstoOfTendstoSqueezeZeroTheory.lab Λ f (z v))
      ((Λ.Q f)⁻¹ • (frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ f) :=
  labGt_2_of Λ N z (fun f _ _ H => starPosSpec_of (frobScaling_imported Λ) (homog_imported Λ) f H)
    (ident_imported Λ N z) (hn0_imported_deep Λ N z) f

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M)

theorem tendstoGtValuationBound_imported_deeper : Tendsto (fun f => ((Frobenius.ofPerfectRing K p).Q f)⁻¹ •
      (frobeniusData (Frobenius.ofPerfectRing K p) N z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f) atTop
      (𝓝 (submoduleInProof_34 p N z)) :=
  tendstoGtValuationBound_of p N z (labGt_2_imported_deeper _ N z) (rounding_imported p z)
    (mixedLip_imported_deep _) L2Filtration.completeSpace

theorem submoduleInProof_52_imported_deeper : submonoidEnd.DegMatrixCondition N z (submoduleInProof_34 p N z) :=
  submoduleInProof_52_of p N z (labGt_2_imported_deeper _ N z) (rounding_imported p z) (mixedLip_imported_deep _)
    (rightLip_imported p) (atZero_imported p) (degLSC_imported p) (tendstoGtValuationBound_imported_deeper p N z)

theorem submoduleIdentity_2_imported_deeper (s : OnePoint K) :
    (submoduleInProof_34 p N z).ringHomBound s = frobeniusLimit p N z s :=
  submoduleIdentity_2_of p N z s (tendstoGtValuationBound_imported_deeper p N z)
    (fun f => ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.submonoidEndEq _ N z f s)
    (fun ξ η => submonoidEnd.distBound_21 ξ η s)

end ImportedDeep2
end OwnAbc.S07R6Frob

/-! ## Audit -/
section Audit
open OwnAbc.S07R6Frob
#r6_proof dist_sq_of pairing_comm_of pairing_self_of tendsto_pairing_of stab_of cauchy_of tendsto_point_of closed_of tendstoGtValuationBound_of submoduleIdentity_2_of submoduleInProof_52_of lipschitz_of continuous_of fibre_lipschitz_of mixedLip_of qpos_of updown_of starPosSpec_of labGt_2_of eRealSubmonoidEnd_of
#r6_direct dist_sq_of pairing_comm_of pairing_self_of tendsto_pairing_of stab_of cauchy_of tendsto_point_of closed_of tendstoGtValuationBound_of submoduleIdentity_2_of submoduleInProof_52_of lipschitz_of continuous_of fibre_lipschitz_of mixedLip_of qpos_of updown_of starPosSpec_of labGt_2_of eRealSubmonoidEnd_of
#print axioms tendstoGtValuationBound_of
#print axioms submoduleIdentity_2_of
#print axioms submoduleInProof_52_of
#print axioms fibre_lipschitz_of
#print axioms mixedLip_of
#print axioms starPosSpec_of
#print axioms labGt_2_of
#print axioms eRealSubmonoidEnd_of
#r6_size tendstoGtValuationBound_imported submoduleIdentity_2_imported submoduleInProof_52_imported continuous_imported fibre_lipschitz_imported
#r6_size tendstoGtValuationBound_imported_deep submoduleIdentity_2_imported_deep submoduleInProof_52_imported_deep labGt_2_imported_deep mixedLip_imported_deep
#r6_size tendstoGtValuationBound_imported_deeper submoduleIdentity_2_imported_deeper submoduleInProof_52_imported_deeper labGt_2_imported_deeper eRealSubmonoidEnd_imported_deep
end Audit

/-! ## Leaves -/
section Leaves
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry BinaryForms OwnAbc.S07R6Frob
-- layer 2, release leaves plugged in
#r6_table tendstoGtValuationBound_imported ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.labGt_2 ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLab submonoidEnd.subLeDist_7 L2Filtration.completeSpace
#r6_table submoduleIdentity_2_imported ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.labGt_2 ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLab submonoidEnd.subLeDist_7 L2Filtration.completeSpace ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.submonoidEndEq submonoidEnd.distBound_21
#r6_table submoduleInProof_52_imported ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.labGt_2 ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLab submonoidEnd.subLeDist_7 L2Filtration.completeSpace submonoidEnd.subLeDist_5 submonoidEnd.valueEqZero_801 submonoidEnd.matrixLeLiminf
#r6_union tendstoGtValuationBound_imported submoduleIdentity_2_imported submoduleInProof_52_imported
#r6_union tendstoGtValuationBound_imported submoduleIdentity_2_imported submoduleInProof_52_imported OnePointHzTheory.existsSubmonoidEndSub
-- layer 3, release leaves plugged in
#r6_table tendstoGtValuationBound_imported_deep Data.eRealSubmonoidEnd BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.matrixIdentity_709 submonoidEnd.mulIdentity_37 submonoidEnd.matrixIdentity_64 RadialMetricAction.matrixIdentity_4 BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.valuationBoundIdentity_25 ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.submonoidEndEq submonoidEnd.submonoidEndStepEq submonoidEnd.matrixMatrixIdentityEq ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.labEqZIdentity ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLab submonoidEnd.isAdmissibleEqRange OfLeAddMulLipschitzWithTheory.subLeDist_14 submonoidEnd.subLeDist_5 L2Filtration.completeSpace
#r6_union tendstoGtValuationBound_imported_deep submoduleIdentity_2_imported_deep submoduleInProof_52_imported_deep
#r6_union tendstoGtValuationBound_imported_deep submoduleIdentity_2_imported_deep submoduleInProof_52_imported_deep OnePointHzTheory.existsSubmonoidEndSub
-- beyond the statement's vocabulary (the definitions of the parabolic weight and of the Frobenius data already
-- carry most of the closure)
#r6_beyond tendstoGtValuationBound ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.labGt_2 ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLab submonoidEnd.subLeDist_7 L2Filtration.completeSpace
#r6_beyond tendstoGtValuationBound_imported_deep Data.eRealSubmonoidEnd BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.matrixIdentity_709 submonoidEnd.mulIdentity_37 submonoidEnd.matrixIdentity_64 RadialMetricAction.matrixIdentity_4 BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.valuationBoundIdentity_25 ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.submonoidEndEq submonoidEnd.submonoidEndStepEq submonoidEnd.matrixMatrixIdentityEq ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.labEqZIdentity ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLab submonoidEnd.isAdmissibleEqRange OfLeAddMulLipschitzWithTheory.subLeDist_14 submonoidEnd.subLeDist_5 L2Filtration.completeSpace
#r6_beyond submoduleInProof_52 submonoidEnd.matrixLeLiminf submonoidEnd.subLeDist_5 submonoidEnd.valueEqZero_801 tendstoGtValuationBound
#r6_beyond submoduleIdentity_2 tendstoGtValuationBound tendstoAtTop_5
-- vocabulary floor: the parabolic weight, the degree, the Frobenius data
#r6_size submonoidEnd_2.genLeMul BiSupAddNonemptyIoiTheory.existsSubmonoidEndGenCondition
-- the deeper leaves, one level down
#r6_deps Data.eRealSubmonoidEnd OfLeAddMulLipschitzWithTheory.subLeDist_14 submonoidEnd.isAdmissibleEqRange BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.matrixIdentity_709 MonotoneOnToRealTheory.lowerSemicontinuousMatrix submonoidEnd.subLeDist_5
-- overlap with the other half (cell evaluation, saturated families on P¹)
#r6_table tendstoGtValuationBound_imported_deep OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3
#r6_minusU OnePointHzTheory.existsSubmonoidEndSub tendstoGtValuationBound_imported_deep submoduleIdentity_2_imported_deep submoduleInProof_52_imported_deep
-- layer 4, release leaves plugged in; against the other half (cell evaluation, saturated families on P¹)
#r6_table tendstoGtValuationBound_imported_deeper OfLeAddMulInfiniteTheory.matrixBound_183 OfLeAddMulInfiniteTheory.tendstoBound_9 OfLeAddMulInfiniteTheory.powBoundInProof_308 SaturatedFiltration.matrixENNRealLe BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.matrixIdentity_709 submonoidEnd.mulIdentity_37 submonoidEnd.matrixIdentity_64 RadialMetricAction.matrixIdentity_4 BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.valuationBoundIdentity_25 ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.submonoidEndEq submonoidEnd.submonoidEndStepEq submonoidEnd.matrixMatrixIdentityEq ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.labEqZIdentity ResidueGeometry.LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLab submonoidEnd.isAdmissibleEqRange OfLeAddMulLipschitzWithTheory.subLeDist_14 submonoidEnd.subLeDist_5 L2Filtration.completeSpace
#r6_beyond tendstoGtValuationBound_imported_deeper OfLeAddMulInfiniteTheory.matrixBound_183 OfLeAddMulInfiniteTheory.tendstoBound_9 OfLeAddMulInfiniteTheory.powBoundInProof_308 BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.matrixIdentity_709 submonoidEnd.mulIdentity_37 submonoidEnd.isAdmissibleEqRange OfLeAddMulLipschitzWithTheory.subLeDist_14 submonoidEnd.subLeDist_5
#r6_union tendstoGtValuationBound_imported_deeper submoduleIdentity_2_imported_deeper submoduleInProof_52_imported_deeper
#r6_union tendstoGtValuationBound_imported_deeper submoduleIdentity_2_imported_deeper submoduleInProof_52_imported_deeper OnePointHzTheory.existsSubmonoidEndSub
#r6_minusU OfLeAddMulInfiniteTheory.matrixBound_183 OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3
#r6_minusU OfLeAddMulInfiniteTheory.tendstoBound_9 OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3
#r6_minusU OfLeAddMulInfiniteTheory.powBoundInProof_308 OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3
#r6_minusU BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.matrixIdentity_709 OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3
#r6_minusU submonoidEnd.subLeDist_5 OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3
#r6_minusU OfLeAddMulLipschitzWithTheory.subLeDist_14 OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3
#r6_minusU submonoidEnd.isAdmissibleEqRange OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3
#r6_minusU submonoidEnd.matrixLeLiminf OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3
#r6_minusU tendstoGtValuationBound_imported_deeper OnePointHzTheory.existsSubmonoidEndSub Data.onePointInfty Data.rangeIdentity_12 Data.sumIdentity_3
#r6_deps OfLeAddMulInfiniteTheory.matrixBound_183 OfLeAddMulInfiniteTheory.tendstoBound_9 OfLeAddMulLipschitzWithTheory.subLeDist_5
end Leaves
