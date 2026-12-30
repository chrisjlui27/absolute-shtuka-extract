import OwnAbc.Audit
import Step6Map.SubmodOwn

open Lean Meta Elab Command

/-- Repository non-projection theorems reachable from a set of starting constants. -/
partial def Step6Map.repoThmsFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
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
  let mut out : NameSet := {}
  for n in seen do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternal || env.isProjectionFn n do out := out.insert n
  return out

/-- `#audit_beyond c`: repository theorems (not structure-field projections) in the closure of `c` that the
statement's own vocabulary (its type, with the constructors of every structure it mentions) does not already reach. -/
elab "#audit_beyond " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let some ci := env.find? c | throwError "unknown"
    let all := Step6Map.repoThmsFrom env #[c] false
    let voc := Step6Map.repoThmsFrom env ci.type.getUsedConstants true
    let mut extra : Array Name := #[]
    for n in all do
      unless voc.contains n do extra := extra.push n
    logInfo m!"{c}: {all.size} repository theorems (projections excluded), {voc.size} reached by the statement's vocabulary, {extra.size} beyond it: {(extra.qsort (·.toString < ·.toString)).toList}"

#audit_beyond Step6Map.Own.realize_bot Step6Map.Own.realize_map_of_leftInverse Step6Map.Own.globalDefect_eq_zero_of_leftInverse Step6Map.Own.localDefect_mul_le Step6Map.Own.globalDefect_mul_le Step6Map.Own.schmidt_law_own Step6Map.schmidt_law ArithmeticProofFramework.MatrixDegreeCalculus.globalImageDefect_eq_zero_of_leftInverse ArithmeticProofFramework.MatrixDegreeCalculus.globalImageDefect_comp_add_restrictedKernel

#audit_beyond Step6Map.Own.submodularity_own ArithmeticProofFramework.MatrixDegreeCalculus.degBoundInProof
#print axioms Step6Map.Own.submodularity_own
