import P.ResidueGeometry.ResidueBoundAssembly.Arithmetic
import OwnAbc.Audit

/-!
# Step 7 round 2, lifts: the half-point bound (`halfDist`, release `distInProof_4`), fully ours

**Plain math.** In a complete CAT(0) space `X` with a radial action (`a • x`, `dist (a•x) (a•y) = a·dist x y`,
`dist (a•x) (b•x) = |a − b|·|x|`, `0 • x = 0`), write `|x| = dist x 0`.

1. (`half_is_mid`) `½•y` is *the* midpoint of `0` and `y`: `dist (½y) 0 = dist (½y) y = |y|/2` (radial axioms), and
   the CAT(0) axiom gives a point `m` with `d(z,m)² ≤ (d(z,0)² + d(z,y)²)/2 − |y|²/4` for all `z`; at `z = ½y` the
   right side is `0`, so `m = ½y`.
2. (`half_sq_le`) hence, at `z = x`: `4 d(½y, x)² ≤ 2|x|² + 2 d(y,x)² − |y|²` (the release proves the equality via the
   cone identity `conePairing (a•x) y = a·conePairing x y`; the inequality is all that is used).
3. (`halfDist_generic`) if `d(y,x) ≤ e`, `c > 0`, `c/2 + e ≤ |x|`, then `d(½y, x) ≤ |x| − |y|/2 + e²/c`:
   with `E = e²/c`, `4(|x| − |y|/2 + E)² − (2|x|² − |y|² + 2e²) = 2(|x| − |y|)² + (4(2|x| − |y|)E − 2e²) + 4E² ≥ 0`
   because `2|x| − |y| ≥ c/2` (triangle inequality `|y| ≤ |x| + e`), and the base `|x| − |y|/2 + E ≥ c/4 > 0`.

Uses only the class fields of `RadialMetricAction` and `IsCompleteCAT0` (projections) and Mathlib.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace OwnAbc.S07R2Lifts
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open scoped NNReal

section Generic
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem dist_smul_zero (a : ℝ≥0) (y : X) : dist (a • y) 0 = a * dist y 0 := by
  have h := RadialMetricAction.dist_smul_smul_eq_abs_sub a 0 y
  rw [RadialMetricAction.zero_smul' y] at h
  rw [h, NNReal.coe_zero, sub_zero, abs_of_nonneg a.coe_nonneg]

theorem dist_half_self (y : X) : dist ((1 / 2 : ℝ≥0) • y) y = dist y 0 / 2 := by
  have h := RadialMetricAction.dist_smul_smul_eq_abs_sub (1 / 2 : ℝ≥0) 1 y
  rw [one_smul] at h
  rw [h]
  norm_num
  ring

/-- Step 1–2: `4 d(½y, x)² ≤ 2|x|² + 2 d(y,x)² − |y|²`. -/
theorem half_sq_le (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 2 * dist x 0 ^ 2 + 2 * dist y x ^ 2 - dist y 0 ^ 2 := by
  obtain ⟨m, hm⟩ := IsCompleteCAT0.exists_mid_dist_sq_le (0 : X) y
  have h0 : dist ((1 / 2 : ℝ≥0) • y) 0 = dist y 0 / 2 := by
    rw [dist_smul_zero]; push_cast; ring
  have h1 := dist_half_self y
  have hmid := hm ((1 / 2 : ℝ≥0) • y)
  rw [h0, h1, dist_comm (0 : X) y] at hmid
  have hz : dist ((1 / 2 : ℝ≥0) • y) m ^ 2 ≤ 0 := by nlinarith
  have hme : m = (1 / 2 : ℝ≥0) • y :=
    (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hz (sq_nonneg _)))).symm
  have hx := hm x
  rw [hme, dist_comm (0 : X) y, dist_comm x y] at hx
  rw [dist_comm]
  linarith

/-- Step 3. -/
theorem halfDist_generic (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ dist x 0) :
    dist y 0 / 2 - e ^ 2 / c ≤ dist x 0 - dist ((1 / 2 : ℝ≥0) • y) x := by
  have h4 := half_sq_le x y
  have hr : dist y 0 ≤ dist x 0 + dist y x := by
    have := dist_triangle y x 0; linarith
  have hd0 : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have hq0 : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * dist x 0 - dist y 0 := by linarith
  have hdd : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hd0 hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (dist x 0 - dist y 0 / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * dist x 0 - dist y 0) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA hq0]
    nlinarith [sq_nonneg (dist x 0 - dist y 0), sq_nonneg (e ^ 2 / c)]
  have hbase : 0 ≤ dist x 0 - dist y 0 / 2 + e ^ 2 / c := by linarith
  have : dist ((1 / 2 : ℝ≥0) • y) x ≤ dist x 0 - dist y 0 / 2 + e ^ 2 / c := by
    nlinarith [sq_nonneg (dist ((1 / 2 : ℝ≥0) • y) x - (dist x 0 - dist y 0 / 2 + e ^ 2 / c))]
  linarith

end Generic

open Arithmetic.E.WidthExponentTheory in
/-- **`halfDist` is ours** (release `distInProof_4`, statement `PrimeNeZeroCondition_55`). -/
theorem halfDist_ours : PrimeNeZeroCondition_55 := fun x y e c hd hc hx =>
  halfDist_generic x y e c hd hc hx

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

/-! ## Check -/
#r2_direct OwnAbc.S07R2Lifts.halfDist_ours
#r2_proof OwnAbc.S07R2Lifts.halfDist_ours
#r2_count Arithmetic.E.WidthExponentTheory.distInProof_4
#print axioms OwnAbc.S07R2Lifts.halfDist_ours
