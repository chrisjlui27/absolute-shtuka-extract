import OwnAbc.Audit
import Step6Map.Existence
import Step6Map.SchmidtOwn

open Lean Meta Elab Command in
/-- `#audit_noproj c`: repository theorems in the closure of `c`, with projections of Prop-valued structure fields
(the geometry's axioms, read as hypotheses) counted separately. -/
elab "#audit_noproj " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.Audit.closure env c
    let mut thms : Array Name := #[]
    let mut projs : Array Name := #[]
    for n in cl do
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx.toNat]!
      unless OwnAbc.Audit.isRepoModule mod do continue
      if let some (.thmInfo _) := env.find? n then
        if n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" then continue
        if env.isProjectionFn n then projs := projs.push n else thms := thms.push n
    logInfo m!"{c}: {thms.size} repository theorems (non-projection), {projs.size} axiom-field projections.\nTHEOREMS: {(thms.qsort (·.toString < ·.toString)).toList}\nPROJECTIONS: {(projs.qsort (·.toString < ·.toString)).toList}"

#audit_noproj Step6Map.Own.realize_bot Step6Map.Own.globalDefect_eq_zero_of_leftInverse Step6Map.Own.globalDefect_mul_le Step6Map.Own.schmidt_law_own

#audit_ours Step6Map.Own.realize_bot
#audit_ours Step6Map.Own.globalDefect_eq_zero_of_leftInverse
#audit_ours Step6Map.Own.globalDefect_mul_le
#audit_ours Step6Map.Own.schmidt_law_own
