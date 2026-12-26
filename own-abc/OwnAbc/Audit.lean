import Lean

/-!
# Closure audit

`#audit_ours c` walks the proof-term closure of `c` and lists every **theorem** it reaches that was declared in a
non-Mathlib module of this repository (the release extract `P`/`Q`, earlier threads' `AbsoluteShtuka`,
`Compression`, `DualNumber3`). A step counts as **ours** only if this list is empty: it may use the release's
definitions (the vocabulary of the statement), but no release theorem. Definitions, structures, inductives,
constructors, recursors and instances are reported separately as counts.
-/

open Lean Meta Elab Command

namespace OwnAbc.Audit

def isRepoModule (m : Name) : Bool :=
  let r := m.getRoot
  r == `P || r == `Q || r == `AbsoluteShtuka || r == `Compression || r == `DualNumber3

/-- The closure of `c` (all constants reachable through types and values). -/
partial def closure (env : Environment) (c : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[c]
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
  return seen

elab "#audit_ours " id:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let cl := closure env c
  let mut thms : Array Name := #[]
  let mut defs : Nat := 0
  let mut total : Nat := 0
  for n in cl do
    total := total + 1
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless isRepoModule mod do continue
    match env.find? n with
    | some (.thmInfo _) =>
      -- auto-generated equation lemmas of release definitions are part of the definition
      if n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" then
        defs := defs + 1
      else
        thms := thms.push n
    | _ => defs := defs + 1
  logInfo m!"{c}: closure {total} constants; repository non-theorem constants {defs}; repository theorems {thms.size}: {thms.qsort (·.toString < ·.toString) |>.toList}"


elab "#audit_vocab " id:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let cl := closure env c
  let mut out : Array String := #[]
  for n in cl do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless isRepoModule mod do continue
    let kind := match env.find? n with
      | some (.defnInfo _) => "def" | some (.thmInfo _) => "thm" | some (.inductInfo _) => "inductive"
      | some (.ctorInfo _) => "ctor" | some (.recInfo _) => "rec" | some (.opaqueInfo _) => "opaque"
      | some (.axiomInfo _) => "AXIOM" | _ => "other"
    out := out.push s!"{kind} {n}"
  logInfo m!"{c}: repository constants used ({out.size}):\n{"\n".intercalate (out.qsort (· < ·)).toList}"

end OwnAbc.Audit
