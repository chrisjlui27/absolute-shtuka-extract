import P.ResidueGeometry.ResidueBoundAssembly.Arithmetic
import P.AbcPolynomialMethod.TowerConstants.ArithmeticCondition
import OwnAbc.Audit

/-!
# Step 7 round 2, lifts: the dense base case measured against the tower core (nothing here is ours)

The three dense-geometry inputs rebuilt exactly as in round 1's `S07Lifts/LeafAudit.lean` (= the release's
`arithmeticInProof_60`), then measured outside the closure of the tower existence `strictMonoEqUniv`.
-/

set_option autoImplicit false

noncomputable section
namespace OwnAbc.S07R2Lifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open Arithmetic.E.WidthExponentTheory
open Arithmetic.E.DenseGeometryEstimates

theorem dense_zero : SubringArithmeticCondition := by
  have nameInProof_2 : PrimeNeZeroCondition_6 := spanIdentityNotMemErase
  have uXYInProof : SubmoduleIndepCondition_2 := dependsOnInProof_7
  have rpowNonneg_2 : SubringBMembershipCondition := orderPowBound
  have meanInProof_5 : PrimeNeZeroCondition_9 := boxBox (hunifAckMembership nameInProof_2 hcInjective hGStep) topIdentity_10
  have stepsInProof : SubringArithmeticCondition_5 := arithmeticLeRfl neZeroSupportMonomial hbaseOrder rpowNonneg_2 meanInProof_5
  have hRootInProof_6 : SubringArithmeticCondition_6 := arithmeticLeRfl_2 hbaseOrder rpowNonneg_2 namesSubmoduleSize stepsInProof
  have nameInProof : SubringArithmeticCondition_4 := arithmeticLeRfl_3 hbaseOrder rpowNonneg_2 uXYInProof (locHat uXYInProof)
  exact @powZeroOneMul hbaseOrder rpowNonneg_2 hRootInProof_6 (insertNameValuePos nameInProof_2) zModLoc nameInProof
    zModLoc_3 zModLoc_2 submoduleZMod_54

theorem dense_succ : SubringArithmeticCondition_3 := by
  have uXYInProof : SubmoduleIndepCondition_2 := dependsOnInProof_7
  have rpowNonneg_2 : SubringBMembershipCondition := orderPowBound
  have preInProof_5 : PrimeNeZeroCondition_8 := preHx hxShiftZMod
  have nameInProof : SubringArithmeticCondition_4 := arithmeticLeRfl_3 hbaseOrder rpowNonneg_2 uXYInProof (locHat uXYInProof)
  have schemeCondition_5 : PrimeNeZeroCondition_10 :=
    succPre toNNRealToNNRealCoe preInProof_5 (casesZero_2 hxShiftZMod preInProof_5) hEInd
  exact @lamBound_25 hbaseOrder rpowNonneg_2 (accAdm hbaseOrder rpowNonneg_2 uXYInProof submoduleLam) nameInProof
    hyZMod hyZMod_2 hGStep_2 schemeCondition_5 zModAbel (valuationIdentitySize uXYInProof) zModLoc zModLoc_2 locLoc_2

theorem dense_small : SubringArithmeticCondition_2 := admRound hbaseOrder orderPowBound tEqSupport

end OwnAbc.S07R2Lifts
/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R2Lifts.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R2Lifts.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R2Lifts.walkable env n do continue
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
def OwnAbc.S07R2Lifts.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R2Lifts.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R2Lifts.repoThmsOf env (OwnAbc.S07R2Lifts.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R2Lifts.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R2Lifts.repoThmsOf env (OwnAbc.S07R2Lifts.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r2_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r2_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R2Lifts.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r2_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r2_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R2Lifts.repoThms env c
    let sb := OwnAbc.S07R2Lifts.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r2_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r2_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R2Lifts.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r2_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r2_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R2Lifts.repoThms env ca
  let sb := OwnAbc.S07R2Lifts.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r2_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r2_direct " ids:ident* : command => do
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
/-- `#r2_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r2_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R2Lifts.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R2Lifts.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R2Lifts.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r2_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r2_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R2Lifts.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R2Lifts.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"


section Check
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry Arithmetic.E.WidthExponentTheory
open Arithmetic.E.DenseGeometryEstimates
#r2_size OwnAbc.S07R2Lifts.dense_zero OwnAbc.S07R2Lifts.dense_succ OwnAbc.S07R2Lifts.dense_small
#r2_minusU OwnAbc.S07R2Lifts.dense_zero strictMonoEqUniv
#r2_minusU OwnAbc.S07R2Lifts.dense_succ strictMonoEqUniv
#r2_minusU OwnAbc.S07R2Lifts.dense_small strictMonoEqUniv
#r2_minusU OwnAbc.S07R2Lifts.dense_succ strictMonoEqUniv OwnAbc.S07R2Lifts.dense_zero
#r2_union strictMonoEqUniv OwnAbc.S07R2Lifts.dense_zero OwnAbc.S07R2Lifts.dense_succ OwnAbc.S07R2Lifts.dense_small numSucc
  submoduleHj combEqAdd_2 sizesResPrimes logBoundUnfold evalIdentity_9 haveILeRfl
#r2_size arithmeticInProof_60
#r2_minusU arithmeticInProof_60 strictMonoEqUniv
-- the inputs of `succ` outside the tower core
#r2_minusU hyZMod strictMonoEqUniv
#r2_minusU hyZMod_2 strictMonoEqUniv
#r2_minusU hGStep_2 strictMonoEqUniv
#r2_minusU zModAbel strictMonoEqUniv
#r2_minusU tEqSupport strictMonoEqUniv
#r2_minusU submoduleZMod_54 strictMonoEqUniv
end Check
