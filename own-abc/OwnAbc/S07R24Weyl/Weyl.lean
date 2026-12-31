import OwnAbc.Audit
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower

/-!
# Step 7 round 24: the Weyl-conjugation block and the Riemann–Roch defect

Plain math and verdict: `research/step7-core/round24/weyl-memo.md`. Tools copied from round 23 (`#r24*`).

* (W) `Weyl`: the grading calculus (`GradFacts`) and, on top of it, the Weyl-conjugation block under
  `SubalgebraEndUZeroStabData.stepLePow` — `weylU` (`morGtIdentity_17`), `weylV` (`morGtIdentity_13`),
  `torus` (`mulEqTor`), via `joinS`, `nSwap0/nSwapInf`, `nU`, `conjLower` and the rigidity `rigid`
  (`U⁻ ∩ Stab(W_<) = 1`). The `SL₂(F)` matrix identity `n(t)n(1)⁻¹ = diag(t⁻¹, t)` (`sl2Torus`, release
  `ResidueGeometry.mulEqTor`) is proved from Mathlib alone.
* (D) `Defect`: the window pigeonhole `pigeonhole` (release `algebraicClosureLePow`) from Mathlib alone, and
  `defectBound_of` (release `ComplIsComplStepRevData.scalarColumnImageStrictBound`) with `DefectFacts`.
* (N) `Slab`: `sumMemNotInPrime_of` with `SlabFacts`, through `memNotInPrime`, `outsideWindow`, `piSlab`.
* (G') `Regrade`: `algebraMapMemCardIdentity_of` and `mulIdentityISupCongrEq_of` with `RegradeFacts`,
  through `cutZero`, `jumpRank`, `sandwich`.
* `Plug`: every field listed; drop-ins `morGtIdentity17'`, `morGtIdentity13'`, `mulEqTorS'`, `mulEqTorSL'`,
  `scalarColumnImageStrictBound'`, `sumMemNotInPrime'`, `algebraMapMemCardIdentity'`,
  `mulIdentityISupCongrEq'`. Every `*_of` cites 0 release theorems under the strict check
  (`audit-output.txt`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
open Lean Meta Elab Command

namespace OwnAbc.S07R24Weyl.Tools

/-- Release or local constant (Mathlib/core are pruned: they never mention release constants). -/
def walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

/-- Round-3 counting convention: repository theorems, projections / internal / equation lemmas excluded. -/
def isRepoThm (env : Environment) (n : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? n | return false
  unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do return false
  match env.find? n with
  | some (.thmInfo _) =>
    return !(n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
      env.isProjectionFn n)
  | _ => return false

/-- Bundles walked projection-aware: bundle constant ↦ its field proofs (constructor arguments). -/
def bundleFields (env : Environment) (b : Name) : Array Name := Id.run do
  let some ci := env.find? b | return #[]
  let some v := ci.value? (allowOpaque := true) | return #[]
  let args := v.getAppArgs
  let some (.ctorInfo cv) := (v.getAppFn.constName?).bind env.find? | return #[]
  let mut out : Array Name := #[]
  for a in args[cv.numParams:] do
    out := out.push (a.getAppFn.constName?.getD `_nonconst)
  return out

/-- Constants of `e`, except that `S.fᵢ b` (projection function or primitive projection) for a bundle `b` contributes
the field proof `fᵢ` instead of `b`. Memoized on visited subterms. -/
partial def awareConsts (env : Environment) (bundles : NameMap (Array Name)) (e : Expr) :
    StateM (Std.HashSet Expr × NameSet) Unit := do
  if (← get).1.contains e then return
  modify fun (v, s) => (v.insert e, s)
  match e with
  | .const n _ => modify fun (v, s) => (v, s.insert n)
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if let .const f _ := fn then
      if let some info := env.getProjectionFnInfo? f then
        if h : info.numParams < args.size then
          if let .const b _ := args[info.numParams] then
            if let some fs := bundles.find? b then
              if h2 : info.i < fs.size then
                modify fun (v, s) => (v, (s.insert f).insert fs[info.i])
                for j in [0:args.size] do
                  if j != info.numParams then awareConsts env bundles args[j]!
                return
    awareConsts env bundles fn
    for a in args do awareConsts env bundles a
  | .proj _ i b =>
    if let .const bn _ := b then
      if let some fs := bundles.find? bn then
        if h : i < fs.size then
          modify fun (v, s) => (v, s.insert fs[i])
          return
    awareConsts env bundles b
  | .lam _ t b _ => awareConsts env bundles t; awareConsts env bundles b
  | .forallE _ t b _ => awareConsts env bundles t; awareConsts env bundles b
  | .letE _ t v b _ => awareConsts env bundles t; awareConsts env bundles v; awareConsts env bundles b
  | .mdata _ b => awareConsts env bundles b
  | _ => pure ()

def childrenOf (env : Environment) (bundles : NameMap (Array Name)) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then
    let vs := v.getUsedConstants
    if !bundles.isEmpty && vs.any (bundles.contains ·) then
      let ((), (_, s)) := (awareConsts env bundles v).run ({}, {})
      out := out ++ s.toArray
    else out := out ++ vs
  return out

/-- Closure with substitution (`a` walked as `a'`), blocking, and projection-aware bundles; children cached. -/
def closure (env : Environment) (cache : NameMap (Array Name)) (bundles : NameMap (Array Name))
    (subst : NameMap Name) (block : NameSet) (roots : Array Name) : NameSet × NameMap (Array Name) := Id.run do
  let mut cache := cache
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n0 := stack.back!
    stack := stack.pop
    let n := (subst.find? n0).getD n0
    if seen.contains n || block.contains n then continue
    seen := seen.insert n
    unless walkable env n do continue
    let cs ← match cache.find? n with
      | some v => pure v
      | none => pure (childrenOf env bundles n)
    cache := cache.insert n cs
    for d in cs do
      unless seen.contains d do stack := stack.push d
  return (seen, cache)

/-- Statement vocabulary (plain closure of the type's constants, constructors included). -/
def vocab (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  let mut seen : NameSet := {}
  let mut stack : Array Name := ci.type.getUsedConstants
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless walkable env n do continue
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
      if let .inductInfo iv := ci then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return seen

def thmsOf (env : Environment) (s : NameSet) : NameSet := Id.run do
  let mut out : NameSet := {}
  for n in s do
    if isRepoThm env n then out := out.insert n
  return out

/-- Resolve a name, also a private name given by its suffix. -/
def resolve (id : Syntax) : CommandElabM Name := do
  let env ← getEnv
  try liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  catch _ =>
    let s := id.getId.toString
    let mut found : Option Name := none
    for (n, _) in env.constants.toList do
      if found.isNone && n.toString.endsWith ("." ++ s) && (n.toString.splitOn "_private").length > 1 then
        found := some n
    match found with
    | some n => pure n
    | none => throwError "unknown {s}"


def inOther (sets : Array NameSet) (i : Nat) (n : Name) : Bool := Id.run do
  for j in [0:sets.size] do
    if j != i && sets[j]!.contains n then return true
  return false

end OwnAbc.S07R24Weyl.Tools

open OwnAbc.S07R24Weyl.Tools in
syntax r24Pair := ident " => " ident

open OwnAbc.S07R24Weyl.Tools in
/-- `#b18[!] targets with a => a', … block b … bundle B … watch x … [add r …]`: (`add`: extra roots, the parts
of a blocked bundle that the target reads) for each target, the closure (substituted, blocked,
projection-aware through the `bundle`s), its size beyond the target's statement vocabulary, the readers of each bundle
with the fields they read, and (with `!`) how many of the beyond-vocabulary theorems each direct constituent of the
target's proof reaches (private helpers expanded one level). Substitutions are type-checked (`isDefEq`). -/
elab "#r24" att:("!")? ppSpace ts:ident* " with " ps:r24Pair,* " block " bs:ident* " bundle " bus:ident*
    " watch " ws:ident* xs:(" roots " ident*)? : command => do
  let env ← getEnv
  let mut sm : NameMap Name := {}
  for p in ps.getElems do
    let a ← resolve p.raw[0]
    let a' ← resolve p.raw[2]
    let some ca := env.find? a | throwError "?"
    let some ca' := env.find? a' | throwError "?"
    unless ← liftTermElabM (Meta.isDefEq ca.type ca'.type) do
      throwError "substitution {a} => {a'}: types differ"
    sm := sm.insert a a'
  let mut bl : NameSet := {}
  for b in bs do bl := bl.insert (← resolve b)
  let mut bun : NameMap (Array Name) := {}
  for b in bus do
    let bn ← resolve b
    bun := bun.insert bn (bundleFields env bn)
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for t in ts do
    let cn ← resolve t
    let mut rts : Array Name := #[cn]
    if let some xs := xs then
      for x in xs.raw[1].getArgs do rts := rts.push (← resolve x)
    let (cl, c1) := closure env cache bun sm bl rts
    cache := c1
    let all := thmsOf env cl
    let V := vocab env cn
    let mut ex : NameSet := {}
    for n in all do
      unless V.contains n do ex := ex.insert n
    lines := lines.push s!"{cn}: closure {all.size}; beyond vocabulary {ex.size}"
    -- bundle readers
    for (b, fs) in bun do
      let mut rd : Array String := #[]
      for m in cl do
        if let some ci := env.find? m then
          if let some v := ci.value? (allowOpaque := true) then
            if v.getUsedConstants.contains b then
              let ((), (_, s)) := (awareConsts env bun v).run ({}, {})
              let read := fs.filter (s.contains ·)
              rd := rd.push s!"{m} reads {read.toList}{if s.contains b then " +WHOLE" else ""}"
      lines := lines.push s!"  readers of {b}: {rd.toList}"
      lines := lines.push s!"  {b} in closure: {cl.contains b}; fields in closure: {(fs.filter (cl.contains ·)).toList}"
    for w in ws do
      let wn ← resolve w
      let mut rd : Array Name := #[]
      for m in cl do
        if (childrenOf env bun m).contains wn then rd := rd.push m
      lines := lines.push s!"  {wn} in closure: {cl.contains wn}; named by: {rd.toList}"
    if att.isSome then
      let some ci := env.find? cn | continue
      let direct := ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let mut roots : Array Name := #[]
      for x in direct do
        let x' := (sm.find? x).getD x
        if (x'.toString.splitOn "_private").length > 1 then
          for y in childrenOf env bun x' do roots := roots.push y
        roots := roots.push x
      let mut rows : Array (Nat × Name) := #[]
      let mut done : NameSet := {}
      for x in roots do
        if done.contains x || x == cn then continue
        done := done.insert x
        let (clx, c2) := closure env cache bun sm bl #[x]
        cache := c2
        let mut k := 0
        for m in thmsOf env clx do
          if ex.contains m then k := k + 1
        if k ≥ 15 then rows := rows.push (k, (sm.find? x).getD x)
      let sorted := rows.qsort (fun a b => a.1 > b.1)
      lines := lines.push s!"  constituents (beyond-vocabulary theorems reached, ≥ 15): {(sorted.toList.take 16).map fun r => s!"{r.2} {r.1}"}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open OwnAbc.S07R24Weyl.Tools in
/-- `#r24_p c …`: plain closure / beyond vocabulary, with the first beyond-vocabulary names. -/
elab "#r24_p " ts:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut lines : Array String := #[]
  for t in ts do
    let cn ← resolve t
    let (cl, c1) := closure env cache {} {} {} #[cn]
    cache := c1
    let all := thmsOf env cl
    let V := vocab env cn
    let ex := (all.toArray.filter (!V.contains ·)).qsort (·.toString < ·.toString)
    lines := lines.push s!"{cn}: closure {all.size}; vocabulary {(thmsOf env V).size}; beyond {ex.size}: {ex.toList.take 30}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

/-- `#r24_direct2 c …`: release theorems cited directly by the local closure of `c` (strict check of round 17:
equation lemmas, projections, instances and internal names skipped). Ours = the empty list. -/
elab "#r24_direct2 " ids:ident* : command => do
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
            let isEqn := last == "eq_def" || (last.startsWith "eq_" && (last.drop 3).all Char.isDigit)
            unless env.isProjectionFn n || n.isInternal || isEqn || Lean.Meta.isInstanceCore env n do
              thms := thms.push n
        continue
      | none =>
        if let some ci := env.find? n then
          for d in ci.type.getUsedConstants do
            unless seen.contains d do stack := stack.push d
          if let some v := ci.value? (allowOpaque := true) then
            for d in v.getUsedConstants do
              unless seen.contains d do stack := stack.push d
    logInfo m!"{c}: release theorems cited directly (strict) {thms.size}: {(thms.qsort (·.toString < ·.toString)).toList}"


open OwnAbc.S07R24Weyl.Tools in
/-- `#r24_deps c | core₁ …`: the repository theorems cited directly by `c` (private helpers of `c` expanded one level),
each with its closure, its part outside the core C, and its own part (outside C and the other citations); then
`c` outside C ∪ (all citations). -/
elab "#r24_deps " c:ident " | " cs:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut C : NameSet := {}
  for x in cs do
    let (cl, c1) := closure env cache {} {} {} #[← resolve x]
    cache := c1
    for n in thmsOf env cl do C := C.insert n
  let cn ← resolve c
  let (clc, c0) := closure env cache {} {} {} #[cn]
  cache := c0
  let sc := thmsOf env clc
  let some ci := env.find? cn | throwError "?"
  let some v := ci.value? (allowOpaque := true) | throwError "no value"
  let mut deps : Array Name := #[]
  let mut todo : Array Name := v.getUsedConstants
  let mut seenP : NameSet := {}
  while !todo.isEmpty do
    let d := todo.back!
    todo := todo.pop
    if seenP.contains d || d == cn then continue
    seenP := seenP.insert d
    let some idx := env.getModuleIdxFor? d | continue
    unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do continue
    if (d.toString.splitOn "_private").length > 1 || d.isInternal then
      for e in childrenOf env {} d do todo := todo.push e
      continue
    if let some (.thmInfo _) := env.find? d then
      unless env.isProjectionFn d do deps := deps.push d
  let mut sets : Array NameSet := #[]
  let mut full : Array Nat := #[]
  for d in deps do
    let (cl, c1) := closure env cache {} {} {} #[d]
    cache := c1
    let s := thmsOf env cl
    full := full.push s.size
    let mut o : NameSet := {}
    for n in s do
      unless C.contains n do o := o.insert n
    sets := sets.push o
  let mut uni : NameSet := {}
  for s in sets do
    for n in s do uni := uni.insert n
  let mut k : Nat := 0
  for n in sc do
    unless C.contains n || uni.contains n do k := k + 1
  let mut sc' : Nat := 0
  for n in sc do
    unless C.contains n do sc' := sc' + 1
  let mut rows : Array (Nat × String) := #[]
  for i in [0:deps.size] do
    let mut own : Nat := 0
    for n in sets[i]! do
      unless (inOther sets i n) do own := own + 1
    rows := rows.push (sets[i]!.size, s!"  {deps[i]!}: {full[i]!}; outside core {sets[i]!.size}; own {own}")
  let sorted := rows.qsort (fun a b => a.1 > b.1)
  logInfo m!"{cn}: {sc.size}; outside core {sc'}; outside core ∪ citations {k}\n{String.intercalate "\n" (sorted.toList.map (·.2))}"

open OwnAbc.S07R24Weyl.Tools in
/-- `#r24_block core₁ … | t₁ …`: with C = ∪ closure(coreᵢ): each target's closure and its part outside C; the
union and pairwise intersections outside C; the part shared by ≥ 2 targets; each target's own part (outside C and the
other targets). -/
elab "#r24_block " cs:ident* " | " ts:ident* : command => do
  let env ← getEnv
  let mut cache : NameMap (Array Name) := {}
  let mut C : NameSet := {}
  let mut cn : Array Name := #[]
  for c in cs do
    let c' ← resolve c
    cn := cn.push c'
    let (cl, c1) := closure env cache {} {} {} #[c']
    cache := c1
    for n in thmsOf env cl do C := C.insert n
  let mut names : Array Name := #[]
  let mut sets : Array NameSet := #[]
  let mut lines : Array String := #[s!"core ∪{cn.toList}: {C.size}"]
  for t in ts do
    let t' ← resolve t
    let (cl, c1) := closure env cache {} {} {} #[t']
    cache := c1
    let s := thmsOf env cl
    let mut o : NameSet := {}
    for n in s do
      unless C.contains n do o := o.insert n
    names := names.push t'
    sets := sets.push o
    lines := lines.push s!"  {t'}: closure {s.size}; outside core {o.size}"
  let mut uni : NameSet := {}
  for s in sets do
    for n in s do uni := uni.insert n
  let mut shared : NameSet := {}
  let mut all : NameSet := {}
  for n in uni do
    let k := (sets.filter (·.contains n)).size
    if k ≥ 2 then shared := shared.insert n
    if k == sets.size then all := all.insert n
  lines := lines.push s!"  union outside core {uni.size}; shared by ≥ 2: {shared.size}; in all: {all.size}"
  for i in [0:names.size] do
    for j in [i+1:names.size] do
      let mut k : Nat := 0
      for n in sets[i]! do
        if sets[j]!.contains n then k := k + 1
      lines := lines.push s!"  ∩ {names[i]!} / {names[j]!}: {k}"
  for i in [0:names.size] do
    let mut own : Nat := 0
    for n in sets[i]! do
      unless (inOther sets i n) do own := own + 1
    lines := lines.push s!"  own {names[i]!}: {own}"
  logInfo m!"{String.intercalate "\n" lines.toList}"

open OwnAbc.S07R24Weyl.Tools in
end
/-! ## (W) the Weyl-conjugation block under `stepLePow` -/
namespace OwnAbc.S07R24Weyl.Weyl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry SubmoduleSystem Matrix

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- The grading calculus the Weyl block reads: an endomorphism is determined by its blocks `π_a f π_b`; diagonal
operators act on blocks by scalars; the image of a graded sum, the range criterion, and three facts on images. -/
structure GradFacts : Prop where
  /-- `f π_i = g π_i` for all `i` ⇒ `f = g` (and on the left) -/
  ext : type_of% @SubalgebraEndIdemSupportIdentityData_2.fEqG
  ext2 : type_of% @SubalgebraEndIdemSupportIdentityData_2.fEqG_2
  /-- `π_a diag(φ) = φ(a) π_a`, `diag(φ) π_b = φ(b) π_b`, `diag(φψ) = diag(φ) diag(ψ)` -/
  diagL : type_of% @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_78
  diagR : type_of% @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_39
  diagMul : type_of% @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_91
  /-- `f(⊕_{l∈s} V_l) = ⨆_{l∈s} im(f π_l)` -/
  imgSum : type_of% @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_284
  /-- `im f ⊂ ⊕_{a∈s} V_a ↔ π_a f = 0` for `a ∉ s` -/
  rangeIn : type_of% @SubalgebraEndIdemSupportIdentityData_2.mulIff_40
  /-- a unit with `u S ⊂ S` has `u S = S` -/
  fix : type_of% @Stab.sIdentity_19
  imgAdd : type_of% @SubmoduleSystem.Sub.addBound_11.{0}
  imgMul : type_of% @SubmoduleSystem.Sub.mulIdentity_15.{0}
  imgMono : type_of% @SubmoduleSystem.Sub.monotoneLLe.{0}

variable (F : GradFacts) (G : SubalgebraEndIdemSupportIdentityData_2 M)

section Grad
variable {f g : M.toSubmoduleSystem.subalgebraEnd}
include F

theorem ext3 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  F.ext2 G fun a => F.ext G (h a)

theorem entryL (φ : ℤ → K) (f : M.toSubmoduleSystem.subalgebraEnd) (a b : ℤ) :
    G.π a * (G.instMulIdentityCard φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, F.diagL, smul_mul_assoc, smul_mul_assoc]

theorem entryR (φ : ℤ → K) (f : M.toSubmoduleSystem.subalgebraEnd) (a b : ℤ) :
    G.π a * (f * G.instMulIdentityCard φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [mul_assoc, mul_assoc, F.diagR, mul_smul_comm, mul_smul_comm, mul_assoc]

/-- (release `mulIff_15`) `f(⊕_{b∈s}) ⊂ ⊕_{a∈t}` iff the blocks `π_a f π_b` (`a ∉ t`, `b ∈ s`) vanish. -/
theorem flagIff {s t : Set ℤ} :
    (G.oneLeValuation s).subInProof_3 f ≤ G.oneLeValuation t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  simp only [F.imgSum G, iSup_le_iff, F.rangeIn G, mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

/-- (release `mulIdentity_271`) if `f` maps `V_b` into `V_{σ b}` (σ injective) then `f π_b = π_{σ b} f`. -/
theorem perm {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ) (b : ℤ) :
    f * G.π b = G.π (σ b) * f := by
  refine ext3 F G fun a c => ?_
  simp only [mul_assoc]
  by_cases hb : b = c
  · subst hb
    rw [G.idem, ← mul_assoc (G.π a) (G.π (σ b))]
    by_cases ha : a = σ b
    · subst ha; rw [G.idem]
    · rw [G.supportIdentity a _ ha, zero_mul, ← mul_assoc, h a b ha]
  · rw [G.supportIdentity b c hb, mul_zero, mul_zero, ← mul_assoc (G.π a) (G.π (σ b))]
    by_cases ha : a = σ b
    · subst ha; rw [G.idem, ← mul_assoc, h _ c (hσ.ne hb)]
    · rw [G.supportIdentity a _ ha, zero_mul]

theorem stabDiag (φ : ℤ → K) (s : Set ℤ) : Stab (G.instMulIdentityCard φ) (G.oneLeValuation s) :=
  (flagIff F G).2 fun a ha b hb => by
    rw [F.diagL, smul_mul_assoc, G.supportIdentity a b (by rintro rfl; exact ha hb), smul_zero]

theorem smulFix {n : M.toSubmoduleSystem.subalgebraEndˣ} {w : MatrixInProof_2 M} (h : ∀ i, Stab n.1 (w i)) :
    n • w = w :=
  funext fun i => F.fix (h i)

theorem torMul (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  refine Units.ext ?_
  show G.instMulIdentityCard _ = G.instMulIdentityCard _ * G.instMulIdentityCard _
  rw [← F.diagMul]
  congr 1
  funext i
  simp only [Units.val_mul, Pi.mul_apply, mul_zpow]

theorem torAdd (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  refine Units.ext ?_
  show G.instMulIdentityCard _ = G.instMulIdentityCard _ * G.instMulIdentityCard _
  rw [← F.diagMul]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.mul_apply, zpow_add₀ t.ne_zero]

theorem torFix0 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ :=
  smulFix F fun i => stabDiag F G _ (Set.Ici i)

theorem torFixInf (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.matrixInProof_587 = G.matrixInProof_587 :=
  smulFix F fun i => stabDiag F G _ (Set.Iio (-i))

/-- (release `mulIdentity_803`) an element swapping the two flags `W_≥` and `W_<−·` permutes the grading by
`b ↦ −b−1`. -/
theorem swap {n : M.toSubmoduleSystem.subalgebraEndˣ} (h₀ : n • G.w₀ = G.matrixInProof_587)
    (h₁ : n • G.matrixInProof_587 = G.w₀) (b : ℤ) : n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine perm F G (σ := fun b => -b - 1) (fun a b hab => ?_) (fun a b e => by simpa using e) b
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine (flagIff F G (s := Set.Iio (-(-b - 1))) (t := Set.Ici (-b - 1))).1 (congrFun h₁ (-b - 1)).le a
      (not_le.2 hlt) b ?_
    simp
  · refine (flagIff F G (s := Set.Ici b) (t := Set.Iio (-b))).1 (congrFun h₀ b).le a ?_ b Set.self_mem_Ici
    simp only [Set.mem_Iio]
    omega

/-- (release `torIdentity_7`) the flag swap conjugates the torus `t^{c(i)}` into `t^{c(−i−1)}`. -/
theorem swapTor {n : M.toSubmoduleSystem.subalgebraEndˣ} (h₀ : n • G.w₀ = G.matrixInProof_587)
    (h₁ : n • G.matrixInProof_587 = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (F.ext G fun b => ?_)
  show n.1 * G.instMulIdentityCard _ * G.π b = G.instMulIdentityCard _ * n.1 * G.π b
  rw [mul_assoc, F.diagR, mul_smul_comm, swap F G h₀ h₁, mul_assoc, swap F G h₀ h₁, ← mul_assoc, F.diagR,
    smul_mul_assoc]
  simp

/-- lower-unitriangular (w.r.t. the grading): `π_a g π_b = π_a π_b` for `a ≤ b`. -/
theorem lowerIff : G.submonoidInProof_5 g ↔ ∀ i, (G.oneLeFinrank i).subInProof_3 (g - 1) ≤ G.oneLeFinrank (i + 1) := by
  simp only [SubalgebraEndIdemSupportIdentityData_2.submonoidInProof_5]
  refine ⟨fun h i => (flagIff F G (s := Set.Ici i) (t := Set.Ici (i + 1))).2 fun a ha b hb => ?_,
    fun h a b hab => ?_⟩
  · simp only [Set.mem_Ici, not_le] at ha hb
    rw [mul_sub, sub_mul, mul_one, h a b (by omega), sub_self]
  · have := (flagIff F G (s := Set.Ici b) (t := Set.Ici (b + 1))).1 (h b) a (by simp; omega) b (Set.mem_Ici.2 le_rfl)
    rwa [mul_sub, sub_mul, mul_one, sub_eq_zero] at this

theorem lowerStab (h : G.submonoidInProof_5 g) (i : ℤ) : Stab g (G.oneLeFinrank i) :=
  (flagIff F G (s := Set.Ici i) (t := Set.Ici i)).2 fun a ha b hb => by
    simp only [Set.mem_Ici, not_le] at ha hb
    rw [h a b (by omega), G.supportIdentity a b (by omega)]

/-- (release `submonoidInProof_5.mul`) lower-unitriangular operators are closed under products. -/
theorem lowerMul (hf : G.submonoidInProof_5 f) (hg : G.submonoidInProof_5 g) : G.submonoidInProof_5 (f * g) := by
  refine (lowerIff F G).2 fun i => ?_
  rw [show f * g - 1 = (f - 1) * g + (g - 1) by rw [sub_mul, one_mul]; abel]
  refine (F.imgAdd _ _ _).trans (sup_le ?_ ((lowerIff F G).1 hg i))
  rw [F.imgMul]
  exact (F.imgMono _ (lowerStab F G hg i)).trans ((lowerIff F G).1 hf i)

/-- (release `submonoidInProof_5.cEqOne`, **rigidity**) a lower-unitriangular operator that fixes the opposite
flag `W_<` is the identity: `U⁻ ∩ Stab(W_<) = 1`. -/
theorem rigid (h : G.submonoidInProof_5 g) (h' : ∀ i, Stab g (G.valuationStrictBound_2 i)) : g = 1 := by
  refine ext3 F G fun a b => ?_
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [(flagIff F G (s := Set.Iio a) (t := Set.Iio a)).1 (h' a) a (by simp) b hab,
      G.supportIdentity a b hab.ne']

end Grad

/-! ### `SubalgebraEndUZeroStabData`: B-data `u`, B⁻-data `v` -/
section S
variable (S : SubalgebraEndUZeroStabData M)

theorem uAdd (α β : K) : S.mvPolynomialEqDet (α + β) = S.mvPolynomialEqDet α * S.mvPolynomialEqDet β :=
  Units.ext (S.addEqMul_3 α β)

theorem vAdd (α β : K) : S.morGt (α + β) = S.morGt α * S.morGt β := Units.ext (S.hAddEqMul_2 α β)

theorem uZero : S.mvPolynomialEqDet 0 = 1 := by
  have h := uAdd S 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem vZero : S.morGt 0 = 1 := by
  have h := vAdd S 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem uNeg (α : K) : S.mvPolynomialEqDet (-α) = (S.mvPolynomialEqDet α)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← uAdd, neg_add_cancel, uZero])

theorem uSmul (α β : K) (w : MatrixInProof_2 M) :
    S.mvPolynomialEqDet α • S.mvPolynomialEqDet β • w = S.mvPolynomialEqDet (α + β) • w := by
  rw [uAdd, mul_smul]

theorem vSmul (α β : K) (w : MatrixInProof_2 M) : S.morGt α • S.morGt β • w = S.morGt (α + β) • w := by
  rw [vAdd, mul_smul]

theorem vNeg (α : K) : S.morGt (-α) = (S.morGt α)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← vAdd, neg_add_cancel, vZero])

/-- `v` is lower-unitriangular (release `submonoidInProof_25`). -/
theorem vLower (β : K) : S.submonoidInProof_5 (S.v β) := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hlt
  · have h := S.hAddEqPow_2 β a 0
    simp only [Nat.cast_zero, add_zero, pow_zero, one_smul, S.valueEqZero_93, one_mul] at h
    rw [h, S.idem]
  · rw [S.hMulEqZero β a b hlt, S.supportIdentity a b hlt.ne]

include F

/-- (release `mulEqTor_3`) `λ(t)⁻¹ u(α) λ(t) = u(αt)` for `λ(t) = diag(t^i)`. -/
theorem uTorus (α : K) (t : Kˣ) : S.mvPolynomialEqDet (α * t) =
    (S.toSubalgebraEndIdemSupportIdentityData_2.tor id t)⁻¹ * S.mvPolynomialEqDet α *
      S.toSubalgebraEndIdemSupportIdentityData_2.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  refine Units.ext (ext3 F S.toSubalgebraEndIdemSupportIdentityData_2 fun i j => ?_)
  show S.π i * (S.instMulIdentityCard _ * S.u (α * t)) * S.π j = S.π i * (S.u α * S.instMulIdentityCard _) * S.π j
  rw [entryL F, entryR F]
  rcases lt_or_ge j i with h | h
  · rw [S.updateMembership _ _ _ h, S.updateMembership _ _ _ h, smul_zero, smul_zero]
  · obtain ⟨l, rfl⟩ : ∃ l : ℕ, j = i + l := ⟨(j - i).toNat, by omega⟩
    rw [S.hAddEqPow, S.hAddEqPow, smul_smul, smul_smul, mul_pow]
    congr 1
    simp only [id, zpow_add₀ t.ne_zero, zpow_natCast]
    ring

/-- (release `morGtEqTor`) `λ(t)⁻¹ v(β) λ(t) = v(β/t)`. -/
theorem vTorus (β : K) (t : Kˣ) : S.morGt (β * (t : K)⁻¹) =
    (S.toSubalgebraEndIdemSupportIdentityData_2.tor id t)⁻¹ * S.morGt β *
      S.toSubalgebraEndIdemSupportIdentityData_2.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  refine Units.ext (ext3 F S.toSubalgebraEndIdemSupportIdentityData_2 fun i j => ?_)
  show S.π i * (S.instMulIdentityCard _ * S.v (β * (t : K)⁻¹)) * S.π j =
    S.π i * (S.v β * S.instMulIdentityCard _) * S.π j
  rw [entryL F, entryR F]
  rcases lt_or_ge i j with h | h
  · rw [S.hMulEqZero _ _ _ h, S.hMulEqZero _ _ _ h, smul_zero, smul_zero]
  · obtain ⟨l, rfl⟩ : ∃ l : ℕ, i = j + l := ⟨(i - j).toNat, by omega⟩
    rw [S.hAddEqPow_2, S.hAddEqPow_2, smul_smul, smul_smul, mul_pow]
    congr 1
    simp only [id, zpow_add₀ t.ne_zero, zpow_natCast, inv_pow]
    field_simp

/-- `u` fixes the flag `W_<−·`, `v` fixes `W_≥` (release `matrixIdentity_542`, `morGtIdentity_3`). -/
theorem uFixInf (α : K) : S.mvPolynomialEqDet α • S.matrixInProof_587 = S.matrixInProof_587 :=
  smulFix F fun i => (flagIff F _ (s := Set.Iio (-i)) (t := Set.Iio (-i))).2 fun a ha b hb =>
    S.updateMembership α a b (lt_of_lt_of_le (Set.mem_Iio.1 hb) (not_lt.1 ha))

theorem vFix0 (β : K) : S.morGt β • S.w₀ = S.w₀ :=
  smulFix F fun i => (flagIff F _ (s := Set.Ici i) (t := Set.Ici i)).2 fun a ha b hb =>
    S.hMulEqZero β a b (lt_of_lt_of_le (not_le.1 ha) (Set.mem_Ici.1 hb))

/-- (release `morGtIdentity_9`) `join` at every scale: `u(s) W_≥ = v(1/s) W_<−·` for `s ≠ 0`. -/
theorem joinS {s : K} (hs : s ≠ 0) : S.mvPolynomialEqDet s • S.w₀ = S.morGt s⁻¹ • S.matrixInProof_587 := by
  have join : S.mvPolynomialEqDet 1 • S.w₀ = S.morGt 1 • S.matrixInProof_587 := funext S.join
  have hu := uTorus F S 1 (Units.mk0 s hs)
  have hv := vTorus F S 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu hv
  rw [hu, hv, mul_smul, mul_smul, mul_smul, mul_smul, torFix0 F, torFixInf F, join]

theorem joinS' {s : K} (hs : s ≠ 0) : S.morGt s • S.matrixInProof_587 = S.mvPolynomialEqDet s⁻¹ • S.w₀ := by
  rw [joinS F S (inv_ne_zero hs), inv_inv]

/-- `n(t) = u(t) v(−1/t) u(t)` swaps the two flags (release `morGtEqMatrix`, `morGtIdentity_18`). -/
theorem nSwap0 {t : K} (ht : t ≠ 0) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t • S.w₀ = S.matrixInProof_587 := by
  rw [addLeMax_2, mul_smul, mul_smul, joinS F S ht, vSmul S, neg_add_cancel, vZero, one_smul, uFixInf F]

theorem nSwapInf {t : K} (ht : t ≠ 0) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t • S.matrixInProof_587 = S.w₀ := by
  rw [addLeMax_2, mul_smul, mul_smul, uFixInf F, joinS' F S (neg_ne_zero.2 (inv_ne_zero ht)), uSmul S,
    inv_neg, inv_inv, add_neg_cancel, uZero, one_smul]

/-- (release `morGtIdentity_10`) `n(t) u(a) W_≥ = v(−a/t²) W_<−·`. -/
theorem nU {t : K} (ht : t ≠ 0) (a : K) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t • S.mvPolynomialEqDet a • S.w₀ =
      S.morGt (-a / t ^ 2) • S.matrixInProof_587 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [uZero, one_smul, nSwap0 F S ht, neg_zero, zero_div, vZero, one_smul]
  rw [addLeMax_2, mul_smul, mul_smul, uSmul S]
  rcases eq_or_ne (t + a) 0 with h₀ | h₀
  · rw [h₀, uZero, one_smul, vFix0 F, joinS F S ht, show a = -t by linear_combination h₀]
    congr 2
    field_simp
  · have e : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
    rw [joinS F S h₀, vSmul S, e, joinS' F S (by simp [*]), uSmul S, joinS' F S (by simp [*])]
    congr 2
    field_simp
    ring

/-- (release `submonoidInProof_26`) the flag swap conjugates `u(a)` into a lower-unitriangular operator. -/
theorem conjLower {n : M.toSubmoduleSystem.subalgebraEndˣ} (h₀ : n • S.w₀ = S.matrixInProof_587)
    (h₁ : n • S.matrixInProof_587 = S.w₀) (a : K) :
    S.submonoidInProof_5 (n * S.mvPolynomialEqDet a * n⁻¹).1 := by
  have conj : ∀ i, S.π i = n.1 * S.π (-i - 1) * (n⁻¹).1 := fun i => by
    rw [swap F _ h₀ h₁, Units.mul_inv_cancel_right]
    simp
  have diag : ∀ i, S.π i * S.u a * S.π i = S.π i := fun i => by
    have h := S.hAddEqPow a i 0
    simp only [Nat.cast_zero, add_zero, pow_zero, one_smul, S.U_zero, one_mul] at h
    exact h
  intro i j hij
  have key : S.π (-i - 1) * S.u a * S.π (-j - 1) = S.π (-i - 1) * S.π (-j - 1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [diag, S.idem]
    · rw [S.updateMembership a _ _ (by omega), S.supportIdentity _ _ (by omega)]
  calc S.π i * (n * S.mvPolynomialEqDet a * n⁻¹).1 * S.π j
      = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
        rw [conj i, conj j]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
        rfl
    _ = S.π i * S.π j := by
        rw [key, conj i, conj j]
        simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- **`SubalgebraEndUZeroStabData.morGtIdentity_17`** (Weyl conjugation `n(t) u(a) n(t)⁻¹ = v(−a/t²)`). -/
theorem weylU {t : K} (ht : t ≠ 0) (a : K) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t * S.mvPolynomialEqDet a =
      S.morGt (-a / t ^ 2) * addLeMax_2 S.mvPolynomialEqDet S.morGt t := by
  set n := addLeMax_2 S.mvPolynomialEqDet S.morGt t
  have h₀ : n • S.w₀ = S.matrixInProof_587 := nSwap0 F S ht
  have fix : ((S.morGt (-a / t ^ 2))⁻¹ * (n * S.mvPolynomialEqDet a * n⁻¹)) • S.matrixInProof_587 =
      S.matrixInProof_587 := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h₀.symm, nU F S ht, inv_smul_smul]
  have one : (S.morGt (-a / t ^ 2))⁻¹ * (n * S.mvPolynomialEqDet a * n⁻¹) = 1 := by
    refine Units.ext (rigid F _ (lowerMul F _ ?_ (conjLower F S h₀ (nSwapInf F S ht) a)) fun i => ?_)
    · rw [← vNeg]; exact vLower S _
    · have h : (S.valuationStrictBound_2 (-(-i))).subInProof_3 _ = S.valuationStrictBound_2 (-(-i)) :=
        congrFun fix (-i)
      rw [neg_neg] at h
      exact h.le
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one, one]

/-- **`SubalgebraEndUZeroStabData.morGtIdentity_13`** (`n(t) v(b) n(t)⁻¹ = u(−t²b)`), from `weylU` at `−t`. -/
theorem weylV {t : K} (ht : t ≠ 0) (b : K) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t * S.morGt b =
      S.mvPolynomialEqDet (-(t ^ 2 * b)) * addLeMax_2 S.mvPolynomialEqDet S.morGt t := by
  have inv : addLeMax_2 S.mvPolynomialEqDet S.morGt (-t) = (addLeMax_2 S.mvPolynomialEqDet S.morGt t)⁻¹ := by
    simp only [addLeMax_2, inv_neg, neg_neg, uNeg, vNeg]
    group
  have h := weylU F S (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [inv, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel_right]

/-- **`SubalgebraEndUZeroStabData.mulEqTor`** (`h(t) = n(t) n(1)⁻¹ = diag(t^{−2i−1})`). -/
theorem torus (t : Kˣ) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t * (addLeMax_2 S.mvPolynomialEqDet S.morGt 1)⁻¹ =
      S.toSubalgebraEndIdemSupportIdentityData_2.tor (fun i => -2 * i - 1) t := by
  have conj : addLeMax_2 S.mvPolynomialEqDet S.morGt t =
      (S.toSubalgebraEndIdemSupportIdentityData_2.tor id t)⁻¹ * addLeMax_2 S.mvPolynomialEqDet S.morGt 1 *
        S.toSubalgebraEndIdemSupportIdentityData_2.tor id t := by
    have hu := uTorus F S 1 t
    have hv := vTorus F S (-1) t
    rw [one_mul] at hu
    rw [neg_one_mul] at hv
    rw [addLeMax_2, addLeMax_2, hu, hv, inv_one]
    group
  rw [conj, mul_assoc _ (addLeMax_2 _ _ _), swapTor F _ (nSwap0 F S one_ne_zero) (nSwapInf F S one_ne_zero),
    ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← torAdd F]
  congr 1
  funext i
  simp only [id, Pi.add_apply]
  ring

end S

/-! ### the 2×2 matrix identity `n(t) n(1)⁻¹ = diag(t⁻¹, t)` in `SL₂(F)` — Mathlib only -/
theorem sl2Torus {F' : Type} [Field F'] (t : F'ˣ) :
    addLeMax_2 (specialLinearGroup_3 (A := F')) specialLinearGroup t *
      (addLeMax_2 (specialLinearGroup_3 (A := F')) specialLinearGroup 1)⁻¹ = specialLinearGroup_2 t := by
  rw [mul_inv_eq_iff_eq_mul]
  have ht : (t : F') ≠ 0 := t.ne_zero
  have e3 : ∀ α : F', ((specialLinearGroup_3 α : SpecialLinearGroup (Fin 2) F') : Matrix (Fin 2) (Fin 2) F') =
    !![1, 0; α, 1] := fun _ => rfl
  have e1 : ∀ β : F', ((specialLinearGroup β : SpecialLinearGroup (Fin 2) F') : Matrix (Fin 2) (Fin 2) F') =
    !![1, β; 0, 1] := fun _ => rfl
  have e2 : ((specialLinearGroup_2 t : SpecialLinearGroup (Fin 2) F') : Matrix (Fin 2) (Fin 2) F') =
    !![(t : F')⁻¹, 0; 0, t] := by
    show !![((t⁻¹ : F'ˣ) : F'), 0; 0, (t : F')] = _
    rw [Units.val_inv_eq_inv_val]
  ext i j
  simp only [addLeMax_2, Matrix.SpecialLinearGroup.coe_mul]
  rw [e3, e1, e2, e3, e1]
  simp only [Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp

/-! ### `stepLePow` on top of the Weyl block: only Steinberg's presentation remains -/

/-- Steinberg's rank-one presentation of `SL₂` over a field (classical; Steinberg, *Lectures on Chevalley groups*
§6): additive `u, v` with the two Weyl relations and a multiplicative torus define `SL₂(F) → Γ`. -/
structure SteinbergFacts : Prop where
  steinberg : type_of% @existsSpecialLinearGroup

/-- **`SubalgebraEndUZeroStabData.idealBound_2`** (release proof; Weyl block, additivity, torus and the `SL₂`
matrix identity ours). -/
theorem idealBound2_of (F : GradFacts) (E : SteinbergFacts) (S : SubalgebraEndUZeroStabData M) :
    ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleSystem.subalgebraEndˣ,
      (∀ α, ρ (specialLinearGroup_3 α) = S.mvPolynomialEqDet α) ∧ (∀ β, ρ (specialLinearGroup β) = S.morGt β) ∧
      ∀ t : Kˣ, ρ (specialLinearGroup_2 t) = S.toSubalgebraEndIdemSupportIdentityData_2.tor (fun i => -2 * i - 1) t := by
  obtain ⟨ρ, hu, hv⟩ := E.steinberg S.mvPolynomialEqDet S.morGt (uAdd S) (vAdd S) (fun _ => weylU F S)
    (fun _ => weylV F S) fun s hs t ht => by
      have h := torMul F S.toSubalgebraEndIdemSupportIdentityData_2 (fun i => -2 * i - 1) (Units.mk0 s hs)
        (Units.mk0 t ht)
      simpa only [← torus F S, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, hv, fun t => ?_⟩
  rw [← torus F S, ← sl2Torus]
  simp only [addLeMax_2, map_mul, map_inv, hu, hv]

/-- **`SubalgebraEndUZeroStabData.stepLePow`** (release proof): the `B`- and `B⁻`-data extend to `SL₂(K)`. -/
theorem stepLePow_of (F : GradFacts) (E : SteinbergFacts) (S : SubalgebraEndUZeroStabData M) :
    ∃ S' : SpecialLinearGroupSubalgebraEndOne M, S'.toSubalgebraEndUZeroStabData = S := by
  obtain ⟨ρ, hu, hv, ht⟩ := idealBound2_of F E S
  exact ⟨⟨S, ρ, fun α => congrArg _ (hu α), fun β => congrArg _ (hv β), fun t => congrArg _ (ht t)⟩, rfl⟩

end OwnAbc.S07R24Weyl.Weyl
/-! ## (D) the Riemann–Roch defect `scalarColumnImageStrictBound` -/
namespace OwnAbc.S07R24Weyl.Defect
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
  ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction
open scoped BigOperators

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **Pigeonhole on a `W × W` window** (release `algebraicClosureLePow`), from Mathlib alone: if the double sum
`Σ_{t<T} Σ_{s≤t} c s (t+1−s)` of nonnegative numbers is `≤ S`, then some entry of any `W × W` window of the
`(s, u)`-grid satisfies `W² · c (s₀+a) (u+1) ≤ S`. -/
theorem pigeonhole {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra hcon
  push Not at hcon
  have ne : (Finset.range W).Nonempty := Finset.nonempty_range_iff.2 hW.ne'
  have h₁ : ∑ _a ∈ Finset.range W, ∑ _u ∈ Finset.range W, S <
      ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) :=
    Finset.sum_lt_sum_of_nonempty ne fun a ha => Finset.sum_lt_sum_of_nonempty ne fun u hu =>
      hcon a (Finset.mem_range.1 ha) u (Finset.mem_range.1 hu)
  have h₂ : ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, c (s₀ + a) (u + 1) ≤ S := by
    refine le_trans ?_ hS
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    calc ∑ a ∈ Finset.Ico 0 W, ∑ u ∈ Finset.Ico 0 W, c (s₀ + a) (u + 1)
        = ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ u ∈ Finset.range W, c s (u + 1) := by
          rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ ≤ ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ t ∈ Finset.Ico s T, c s (t + 1 - s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs := Finset.mem_Ico.1 hs
          rw [Finset.sum_Ico_eq_sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (by omega : W ≤ T - s)) fun u _ _ => hc _ _).trans_eq
            (Finset.sum_congr rfl fun u _ => ?_)
          rw [show s + u + 1 - s = u + 1 by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun s _ _ => Finset.sum_nonneg fun t _ => hc _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  nlinarith [sq_nonneg (W : ℝ)]

/-- The section calculus under the Riemann–Roch defect: the 3-point sections of degree `e` sit inside the
`mvPowerSeries_2` lattice; its rank telescopes into the `Val` ranks; and the global identity
`Σ_e logDet(e+1) = (‖x₁‖² − ‖fibre‖²)/2`. -/
structure DefectFacts : Prop where
  /-- sections of the 3-point modification = binary forms with the three local conditions -/
  sections : type_of% @ComplIsComplStepRevData.aevalIdentityLeRangeBound
  /-- `Σ_e logDet(e+1) = (radius x₁² − radius(fibre)²)/2` (Riemann–Roch for the modification) -/
  rr : type_of% @ComplIsComplStepRevData.rangeEqPow_3
  /-- rank of the degree-`e+t` lattice ≤ `Σ_{s<t}` the `Val` ranks (evaluation exact sequence) -/
  valRange : type_of% @addLeRange
  /-- the lattice is `⊥` once the two opposite conditions clash -/
  latticeBot : type_of% @botIdentity_22
  valLe : type_of% @valBound
  rankMono : type_of% @FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe.{0}
  rankNonneg : type_of% @FiniteMassSubmoduleSystem.valueNonneg_5.{0}
  rankBot : type_of% @FiniteMassSubmoduleSystem.rank_bot.{0}

variable (F : DefectFacts) (T : ComplIsComplStepRevData M)
include F

/-- (release `scalarColumnImageNonneg`) the per-`(s, d)` defect `rank P − rank Val` is `≥ 0`. -/
theorem defectNonneg (s d : ℕ) : 0 ≤ T.scalarColumnImage s d :=
  sub_nonneg.2 (F.rankMono (F.valLe _ _))

omit F

/-- (release `subEqBot_21`) the two opposite local conditions clash in degree `e ≤ 2R`. -/
theorem clash {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := (T.compl (T.R - i)).inf_eq_bot
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  refine le_bot_iff.1 ((inf_le_inf_left _ (T.x'.anti ?_)).trans h.le)
  have : e - 1 - i + i + 1 ≤ 2 * T.R := by omega
  have : ((e - 1 - i : ℕ) : ℝ) + i + 1 ≤ 2 * T.R := by exact_mod_cast this
  linarith

theorem monoA : Monotone T.A := fun i j h => T.x₀.anti (by gcongr)
theorem monoA' : Monotone T.A' := fun i j h => T.x'.anti (by gcongr)

include F

/-- (release `logDetNonneg`) every section defect `logDet e` is `≥ 0` for `e ≤ 2R`. -/
theorem logDetNonneg {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.logDet e := by
  have h := F.rankMono (F.sections T e)
  rw [F.latticeBot (fun i hi => clash T he hi), F.rankBot] at h
  exact sub_nonneg.2 (h.trans (Finset.sum_nonneg fun _ _ => F.rankNonneg _))

/-- (release `rangeLeLogDet`) the `t`-th diagonal of defects is bounded by `logDet (2R + t)`. -/
theorem diagLeLogDet (t : ℕ) : ∑ s ∈ Finset.range t, T.scalarColumnImage s (t - s) ≤ T.logDet (2 * T.R + t) := by
  have h := (F.rankMono (F.sections T (2 * T.R + t))).trans
    (F.valRange (monoA T) (monoA' T) (fun i hi => clash T le_rfl hi) t T.R)
  simp only [ComplIsComplStepRevData.scalarColumnImage, Finset.sum_sub_distrib,
    ComplIsComplStepRevData.logDet, Finset.sum_range_add]
  refine sub_le_sub (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => F.rankNonneg _) (le_of_eq ?_)) h
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ComplIsComplStepRevData.P]
  congr 2
  push_cast
  ring

variable [Infinite K]

/-- **`ComplIsComplStepRevData.scalarColumnImageStrictBound`** (release proof; pigeonhole ours): on some window
`(s₀ + a, u + 1)` of size `W`, `W²·(rank P − rank Val) ≤ (‖x₁‖² − ‖fibre at q‖²)/2`. -/
theorem defectBound_of {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.scalarColumnImage (s₀ + a) (u + 1) ≤
      (radius T.x₁ ^ 2 - radius (T.valuationLePow_3.saturatedFiltration.fiber q) ^ 2) / 2 := by
  refine pigeonhole (defectNonneg F T) hW hT ?_
  rw [← F.rr T hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun e he => logDetNonneg F T (Finset.mem_range.1 he)) ?_
  exact Finset.sum_le_sum fun t _ => diagLeLogDet F T (t + 1)

end OwnAbc.S07R24Weyl.Defect
/-! ## (N) the slab comparison `sumMemNotInPrime` -/
namespace OwnAbc.S07R24Weyl.Slab
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
  ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open FiniteMassSubmoduleSystem
open scoped BigOperators

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- The grading facts the slab comparison reads: how `f` moves a graded piece, the two flag decompositions, and
`π_i diag(c) = c i • π_i`. -/
structure SlabFacts : Prop where
  /-- `f(W_{≥i}) ⊂ S` as soon as `im(f π_l) ⊂ S` for every `l ≥ i`, and the `W_<` analogue -/
  up : type_of% @iSupMem
  down : type_of% @iSupMem_2
  /-- `im(π_l) ≤ W_{≥i}` for `l ≥ i`, `≤ W_{<i}` for `l < i` -/
  pieceUp : type_of% @leISupLe_2
  pieceDown : type_of% @leISupLe_3
  zeroLe : type_of% @subalgebraEndLeS
  diag : type_of% @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_78
  compl : type_of% @SubalgebraEndIdemSupportIdentityData_2.isComplLinearMap
  mono : type_of% @hALe
  memSup : type_of% @SubmoduleSystem.Sub.addIff_3.{0}
  memSub : type_of% @iffIffSub_3

variable (F : SlabFacts) (G : SubalgebraEndIdemSupportIdentityData_2 M)
include F

/-- (release `leRflMem`) `π_i w ∈ W_{≥i}`. -/
theorem piMem (i : ℤ) (w : M.W) : (G.π i).1 w ∈ analyticAtIdentity (G.oneLeFinrank i) :=
  F.pieceUp G le_rfl ⟨fun _ => w, trivial, rfl⟩

/-- (release `supportIdentityMem`) if `w ∈ W_{≥i+1}` then `π_i w = 0` (so it lies in every `S`). -/
theorem piAbove {i : ℤ} {w : M.W} (hw : w ∈ analyticAtIdentity (G.oneLeFinrank (i + 1))) (S : M.Sub Unit) :
    (G.π i).1 w ∈ analyticAtIdentity S :=
  F.up G (fun l hl => by rw [G.supportIdentity i l (by omega)]; exact F.zeroLe S) hw

/-- (release `eqOrNeSubMulMem`) a slab space `S` with `W_{<i} ≤ S ≤ W_{<i+1}` is `π_i`-stable. -/
theorem piSlab {i : ℤ} {S : M.Sub Unit} (h₁ : G.valuationStrictBound_2 i ≤ S)
    (h₂ : S ≤ G.valuationStrictBound_2 (i + 1)) {w : M.W} (hw : w ∈ analyticAtIdentity S) :
    (G.π i).1 w ∈ analyticAtIdentity S := by
  have h : (1 - G.π i).1 w ∈ analyticAtIdentity S := F.down G (fun l hl => by
    rcases eq_or_ne i l with rfl | hne
    · rw [sub_mul, one_mul, G.idem, sub_self]; exact F.zeroLe S
    · rw [sub_mul, one_mul, G.supportIdentity i l hne, sub_zero]
      exact (F.pieceDown G (by omega)).trans h₁) (F.mono h₂ hw)
  have := sub_mem hw h
  simpa using this

/-- `(Σ_{i∈s} π_i) π_l = π_l` or `0` (release `sumIdentity_139`). -/
theorem sumPi (s : Finset ℤ) (l : ℤ) : (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  rw [Finset.sum_mul, ← Finset.sum_ite_eq' s l fun _ => G.π l]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, G.idem]
  · exact G.supportIdentity i l h

/-- (release `icoMembership_4`) the complement of the window `[−T, T)` of slabs lands in `W_{≥T} ⊔ W_{<−T}`. -/
theorem outsideWindow (T : ℤ) (w : M.W) : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈
    analyticAtIdentity (G.oneLeFinrank T ⊔ G.valuationStrictBound_2 (-T)) := by
  have hmem : (fun _ => w) ∈ (G.oneLeFinrank T ⊔ G.valuationStrictBound_2 T).1 := by
    rw [(F.compl G T).sup_eq_top]; trivial
  obtain ⟨u, hu, v, hv, h⟩ := F.memSup.1 hmem
  rw [← show u () + v () = w from congrFun h (), map_add]
  refine add_mem (F.up G (fun l hl => ?_) (F.memSub.1 hu)) (F.down G (fun l hl => ?_) (F.memSub.1 hv))
  · rw [sub_mul, one_mul, sumPi F G, ite_eq_right (by simp; omega), sub_zero]
    exact (F.pieceUp G hl).trans le_sup_left
  · rw [sub_mul, one_mul, sumPi F G]
    split_ifs with h
    · rw [sub_self]; exact F.zeroLe _
    · rw [sub_zero]
      exact (F.pieceDown G (by simp at h; omega)).trans le_sup_right

/-- (release `wMemNotInPrime`) `w` lies in the mismatch space `notInPrime` as soon as `π_i w` lies in the `i`-th
slab space for every `i` in the window. -/
theorem memNotInPrime {I : ℤ → M.Sub Unit} {T : ℤ} {w : M.W}
    (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ analyticAtIdentity (I i)) :
    w ∈ analyticAtIdentity (notInPrime G I T) := by
  have h₁ : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ analyticAtIdentity (notInPrime G I T) :=
    F.mono le_sup_left (outsideWindow F G T w)
  have h₂ : ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ analyticAtIdentity (notInPrime G I T) :=
    sum_mem fun i hi => F.mono
      ((Finset.le_sup (f := fun i => G.oneLeFinrank i ⊓ I i) hi).trans le_sup_right) ⟨piMem F G i w, h i hi⟩
  have := add_mem h₁ h₂
  simpa using this

/-- **`SubAddChooseEqTheory.sumMemNotInPrime`** (release proof): on each slab `H` of the window, if every term
`f j` is in the upper part, or in the slab space, or carries the slab's coefficient `c H`, then
`diag(c)(Σ f j) − Σ b j • f j` lies in `notInPrime`. -/
theorem sumMemNotInPrime_of {I : ℤ → M.Sub Unit} {T : ℤ} (h₁ : ∀ i, G.valuationStrictBound_2 i ≤ I i)
    (h₂ : ∀ i, I i ≤ G.valuationStrictBound_2 (i + 1)) {J : Type} [Fintype J] {f : J → M.W} {b : J → K}
    {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ analyticAtIdentity (G.oneLeFinrank (i + 1)) ∨
      f j ∈ analyticAtIdentity (I i) ∨ b j = c i) :
    (G.instMulIdentityCard c).1 (∑ j, f j) - ∑ j, b j • f j ∈ analyticAtIdentity (notInPrime G I T) := by
  refine memNotInPrime F G fun i hi => ?_
  have e : (G.π i).1 ((G.instMulIdentityCard c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    LinearMap.congr_fun (congrArg Subtype.val (F.diag G c i)) _
  rw [map_sub, e, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (piAbove F G hj _)
  · exact Submodule.smul_mem _ _ (piSlab F G (h₁ i) (h₂ i) hj)
  · rw [hj, sub_self, zero_smul]; exact zero_mem _

end OwnAbc.S07R24Weyl.Slab
/-! ## (G') the regrading `algebraMapMemCardIdentity` and the flag image `mulIdentityISupCongrEq` -/
namespace OwnAbc.S07R24Weyl.Regrade
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
  ArithmeticProofFramework.ResidueGeometry.IdemStabTheory
open FiniteMassSubmoduleSystem
open scoped BigOperators

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- The cut calculus: the flag cut `e_s = diag(1_s)` is idempotent, `im f ≤ im e` iff `e f = f`, and
`π_a diag(φ) = φ(a) π_a`. -/
structure CutFacts : Prop where
  cutIdem : type_of% @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_67
  subIffMul : type_of% @ResidueGeometry.mulIff
  diag : type_of% @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_78
  pieceDown : type_of% @SubalgebraEndIdemSupportIdentityData_2.leISupOfLeLe_2
  /-- `W_{<i} = im(diag(1_{(−∞,i)}))` -/
  cutFlagLt : type_of% @SubalgebraEndIdemSupportIdentityData_2.iioIdentity

/-- Inputs of the regrading: existence of a grading from a complemented monotone family, plus the rank calculus. -/
structure BuildFacts : Prop where
  cut : CutFacts
  /-- an antitone family with monotone complements, exhausting and vanishing, with square-summable jumps, is the
  flag family of a grading -/
  build : type_of% @SubalgebraEndIdemSupportIdentityData_2.existsImCIdem
  /-- `rank(im e) = rank(im e₁) + rank(im e₂)` for orthogonal idempotents -/
  rankSplit : type_of% @FiniteMassSubmoduleSystem.addIdentity_145.{0}
  cutDiff : type_of% @SubalgebraEndIdemSupportIdentityData_2.iciIdentity_2
  cutFlag : type_of% @SubalgebraEndIdemSupportIdentityData_2.iciIdentity
  cutPi : type_of% @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_88
  rankIm : type_of% @ResidueGeometry.stabEq
  compl : type_of% @SubalgebraEndIdemSupportIdentityData_2.isComplLinearMap
  complRank : type_of% @FiniteMassSubmoduleSystem.addIdentity_64.{0}
  flagAnti : type_of% @SubalgebraEndIdemSupportIdentityData_2.antitoneInProof_7
  coflagMono : type_of% @SubalgebraEndIdemSupportIdentityData_2.monotoneInProof_21
  flagTop : type_of% @SubalgebraEndIdemSupportIdentityData_2.topIdentity_18
  flagBot : type_of% @SubalgebraEndIdemSupportIdentityData_2.botIdentity_15
  limMono : type_of% @CompleteRankLattice.tendstoGtAtTop_7.{0,0}
  limAnti : type_of% @CompleteRankLattice.tendstoGtAtTop_6.{0,0}
  rankMono : type_of% @FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe.{0}
  rankEq : type_of% @FiniteMassSubmoduleSystem.aEqB_4.{0}
  rankBot : type_of% @CompleteRankLattice.aEqBot.{0}
  valBot : type_of% @CompleteRankLattice.val_bot.{0}

/-- Inputs of the flag-image lemma: the flag image formula and the block-sum calculus. -/
structure PairFacts : Prop where
  cut : CutFacts
  /-- flag image: `f(W_{≥i}) = ⨆_{l ≥ i} im(f π_l)` -/
  flagImg : type_of% @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_142
  /-- `f g = Σ_{c ∈ s} f π_c g` when the other blocks vanish -/
  blockSum : type_of% @IdemStabTheory.mulEqSupport
  imMul : type_of% @ResidueGeometry.mulBoundInProof_24

variable (F : CutFacts) (G : SubalgebraEndIdemSupportIdentityData_2 M)
  {f g : M.toSubmoduleSystem.subalgebraEnd}
include F

/-- (release `mulEqZero_46`) `π_a f = 0` when `im f` sits in the part cut out by `s ∌ a`. -/
theorem cutZero {s : Set ℤ} (h : integrableGtNorm f ≤ integrableGtNorm (G.degreeOfEqMinpoly s)) {a : ℤ}
    (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (F.subIffMul (F.cutIdem G s)).1 h, ← mul_assoc,
    SubalgebraEndIdemSupportIdentityData_2.degreeOfEqMinpoly, F.diag G, Set.indicator_of_notMem ha, zero_smul,
    zero_mul]

/-- (release `mulEqZero_42`) `π_a f = 0` when `im f ⊂ W_{<c}` and `c ≤ a`. -/
theorem cutZeroLt {c a : ℤ} (h : integrableGtNorm f ≤ G.valuationStrictBound_2 c) (ha : c ≤ a) :
    G.π a * f = 0 :=
  cutZero F G (h.trans (F.cutFlagLt G c).le) (by simpa using ha)

omit F

/-- (release `addIdentity_554`) `rank W_{≥i} − rank W_{≥i+1} = rank(im π_i)`. -/
theorem jumpRank (B : BuildFacts) (i : ℤ) :
    rank (G.oneLeFinrank i) - rank (G.oneLeFinrank (i + 1)) = rank (integrableGtNorm (G.π i)) := by
  have h := B.rankSplit (G.idem i) (B.cut.cutIdem G (Set.Ici (i + 1))) (cutZero B.cut G le_rfl (by simp))
    (by rw [B.cutPi G, ite_eq_right (by simp)])
  rw [← eq_add_of_sub_eq (B.cutDiff G i)] at h
  rw [B.cutFlag G, B.cutFlag G, B.rankIm, B.rankIm, B.rankIm, h, add_sub_cancel_right]

/-- **`IdemStabTheory.algebraMapMemCardIdentity`** (release proof): a second antitone family `P` opposite to the
same `W_<` is the flag family of a second grading `G'` with the same `W_<`. -/
theorem algebraMapMemCardIdentity_of (B : BuildFacts) {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (c : ∀ i, IsCompl (P i) (G.valuationStrictBound_2 i)) :
    ∃ G' : SubalgebraEndIdemSupportIdentityData_2 M, (∀ i, G'.oneLeFinrank i = P i) ∧
      ∀ i, G'.valuationStrictBound_2 i = G.valuationStrictBound_2 i := by
  have hRank : ∀ i, rank (P i) = rank (G.oneLeFinrank i) := fun i => by
    linarith [B.complRank (c i), B.complRank (B.compl G i)]
  refine B.build anti (B.coflagMono G) c ?_ ?_ (by simpa only [hRank, jumpRank G B] using G.sq)
  · have lim := B.limMono (a := fun i : ℤ => G.oneLeFinrank (-i)) fun i j h => B.flagAnti G (neg_le_neg h)
    rw [neg_surjective.iSup_comp G.oneLeFinrank, B.flagTop G] at lim
    exact B.rankEq le_top
      (le_of_tendsto' lim fun i => (hRank (-i)).ge.trans (B.rankMono (le_iSup P (-i))))
  · have lim := B.limAnti (B.flagAnti G)
    rw [B.flagBot G, B.valBot] at lim
    exact B.rankBot (ge_of_tendsto' lim fun i => (B.rankMono (iInf_le P i)).trans (hRank i).le)

section Pair
variable {G} {G' : SubalgebraEndIdemSupportIdentityData_2 M}
  (h : ∀ i, G'.valuationStrictBound_2 i = G.valuationStrictBound_2 i)
include F h

/-- (release `mulEqZero_18`) the two gradings are "triangular" to each other: `π_a π'_b = 0` for `b < a`. -/
theorem offZero {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  cutZeroLt F G ((F.pieceDown G' hab).trans (h a).le) le_rfl

omit F h in
/-- (release `mulIdentity_167`) a product with a single surviving block. -/
theorem blockOne (P : PairFacts) (c : ℤ) (hd : ∀ d ≠ c, f * G'.π d * g = 0) : f * g = f * G'.π c * g := by
  rw [P.blockSum G' {c} fun d hdd => hd d (Finset.notMem_singleton.1 hdd), Finset.sum_singleton]

omit F in
/-- (release `mulIdentity_297`) `π_i π'_i π_i = π_i`. -/
theorem sandwich (P : PairFacts) (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  rw [← blockOne P i fun d hd => ?_, G.idem]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [offZero P.cut h hd, zero_mul]
  · rw [mul_assoc, offZero P.cut (fun i => (h i).symm) hd, mul_zero]

omit F in
/-- **`IdemStabTheory.mulIdentityISupCongrEq`** (release proof): the regrading unit `u` carries the flag of `G`
onto the flag of `G'`. -/
theorem mulIdentityISupCongrEq_of (P : PairFacts) {u : M.toSubmoduleSystem.subalgebraEnd}
    (hu : ∀ i, u * G.π i = G'.π i * G.π i) (i : ℤ) :
    (G.oneLeFinrank i).subInProof_3 u = G'.oneLeFinrank i := by
  rw [P.flagImg G]
  refine iSup_congr fun l => iSup_congr fun _ => le_antisymm (hu l ▸ P.imMul _ _) ?_
  rw [hu]
  exact (congrArg integrableGtNorm (sandwich (fun i => (h i).symm) P l)).ge.trans (P.imMul _ _)

end Pair

end OwnAbc.S07R24Weyl.Regrade
/-! ## Plugs (every field explicit) and drop-ins -/
namespace OwnAbc.S07R24Weyl.Plug
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open ArithmeticProofFramework.ResidueGeometry.IdemStabTheory

theorem gradFacts : OwnAbc.S07R24Weyl.Weyl.GradFacts :=
  { ext := @SubalgebraEndIdemSupportIdentityData_2.fEqG
    ext2 := @SubalgebraEndIdemSupportIdentityData_2.fEqG_2
    diagL := @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_78
    diagR := @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_39
    diagMul := @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_91
    imgSum := @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_284
    rangeIn := @SubalgebraEndIdemSupportIdentityData_2.mulIff_40
    fix := @Stab.sIdentity_19
    imgAdd := @SubmoduleSystem.Sub.addBound_11
    imgMul := @SubmoduleSystem.Sub.mulIdentity_15
    imgMono := @SubmoduleSystem.Sub.monotoneLLe }

theorem defectFacts : OwnAbc.S07R24Weyl.Defect.DefectFacts :=
  { sections := @ComplIsComplStepRevData.aevalIdentityLeRangeBound
    rr := @ComplIsComplStepRevData.rangeEqPow_3
    valRange := @addLeRange
    latticeBot := @botIdentity_22
    valLe := @valBound
    rankMono := @FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe
    rankNonneg := @FiniteMassSubmoduleSystem.valueNonneg_5
    rankBot := @FiniteMassSubmoduleSystem.rank_bot }

theorem slabFacts : OwnAbc.S07R24Weyl.Slab.SlabFacts :=
  { up := @iSupMem
    down := @iSupMem_2
    pieceUp := @leISupLe_2
    pieceDown := @leISupLe_3
    zeroLe := @subalgebraEndLeS
    diag := @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_78
    compl := @SubalgebraEndIdemSupportIdentityData_2.isComplLinearMap
    mono := @hALe
    memSup := @SubmoduleSystem.Sub.addIff_3
    memSub := @iffIffSub_3 }

theorem cutFacts : OwnAbc.S07R24Weyl.Regrade.CutFacts :=
  { cutIdem := @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_67
    subIffMul := @ResidueGeometry.mulIff
    diag := @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_78
    pieceDown := @SubalgebraEndIdemSupportIdentityData_2.leISupOfLeLe_2
    cutFlagLt := @SubalgebraEndIdemSupportIdentityData_2.iioIdentity }

theorem buildFacts : OwnAbc.S07R24Weyl.Regrade.BuildFacts :=
  { cut := cutFacts
    build := @SubalgebraEndIdemSupportIdentityData_2.existsImCIdem
    rankSplit := @FiniteMassSubmoduleSystem.addIdentity_145
    cutDiff := @SubalgebraEndIdemSupportIdentityData_2.iciIdentity_2
    cutFlag := @SubalgebraEndIdemSupportIdentityData_2.iciIdentity
    cutPi := @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_88
    rankIm := @ResidueGeometry.stabEq
    compl := @SubalgebraEndIdemSupportIdentityData_2.isComplLinearMap
    complRank := @FiniteMassSubmoduleSystem.addIdentity_64
    flagAnti := @SubalgebraEndIdemSupportIdentityData_2.antitoneInProof_7
    coflagMono := @SubalgebraEndIdemSupportIdentityData_2.monotoneInProof_21
    flagTop := @SubalgebraEndIdemSupportIdentityData_2.topIdentity_18
    flagBot := @SubalgebraEndIdemSupportIdentityData_2.botIdentity_15
    limMono := @CompleteRankLattice.tendstoGtAtTop_7
    limAnti := @CompleteRankLattice.tendstoGtAtTop_6
    rankMono := @FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe
    rankEq := @FiniteMassSubmoduleSystem.aEqB_4
    rankBot := @CompleteRankLattice.aEqBot
    valBot := @CompleteRankLattice.val_bot }

theorem pairFacts : OwnAbc.S07R24Weyl.Regrade.PairFacts :=
  { cut := cutFacts
    flagImg := @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_142
    blockSum := @IdemStabTheory.mulEqSupport
    imMul := @ResidueGeometry.mulBoundInProof_24 }

open OwnAbc.S07R24Weyl

theorem morGtIdentity17' : type_of% @SubalgebraEndUZeroStabData.morGtIdentity_17 :=
  @fun _ _ _ S _ ht a => Weyl.weylU gradFacts S ht a

theorem morGtIdentity13' : type_of% @SubalgebraEndUZeroStabData.morGtIdentity_13 :=
  @fun _ _ _ S _ ht b => Weyl.weylV gradFacts S ht b

theorem mulEqTorS' : type_of% @SubalgebraEndUZeroStabData.mulEqTor :=
  @fun _ _ _ S t => Weyl.torus gradFacts S t

theorem steinbergFacts : Weyl.SteinbergFacts := { steinberg := @existsSpecialLinearGroup }

theorem idealBound2' : type_of% @SubalgebraEndUZeroStabData.idealBound_2 :=
  @fun _ _ _ S => Weyl.idealBound2_of gradFacts steinbergFacts S

theorem stepLePow' : type_of% @SubalgebraEndUZeroStabData.stepLePow :=
  @fun _ _ _ S => Weyl.stepLePow_of gradFacts steinbergFacts S

theorem mulEqTorSL' : type_of% @ResidueGeometry.mulEqTor := @fun _ _ t => Weyl.sl2Torus t

theorem scalarColumnImageStrictBound' :
    type_of% @ComplIsComplStepRevData.scalarColumnImageStrictBound :=
  @fun _ _ _ T _ _ hq _ _ hW hT => Defect.defectBound_of defectFacts T hq hW hT

theorem sumMemNotInPrime' : type_of% @sumMemNotInPrime :=
  @fun _ _ _ G _ _ h₁ h₂ _ _ _ _ _ h => Slab.sumMemNotInPrime_of slabFacts G h₁ h₂ h

theorem algebraMapMemCardIdentity' : type_of% @IdemStabTheory.algebraMapMemCardIdentity :=
  @fun _ _ _ G _ anti c => Regrade.algebraMapMemCardIdentity_of G buildFacts anti c

theorem mulIdentityISupCongrEq' : type_of% @IdemStabTheory.mulIdentityISupCongrEq :=
  @fun _ _ _ _ _ h _ hu i => Regrade.mulIdentityISupCongrEq_of h pairFacts hu i

end OwnAbc.S07R24Weyl.Plug

/-! ## Audit (runs M1–M3 recorded in `audit-output.txt`; uncomment to rerun) -/
-- (M0) #r24_deps <each leaf> | massSubgroupZMod
-- (M1) #r24_direct2 <every *_of>
-- (M2) #r24_p <*_of and drop-ins>; #r24_block massSubgroupZMod | <leaves and drop-ins>
-- (A6) consumers with drop-ins substituted: scratch copy importing OwnAbc.S07R23Real.Real (see audit-output.txt)

#check @OwnAbc.S07R24Weyl.Weyl.rigid
#check @OwnAbc.S07R24Weyl.Weyl.weylU
#check @OwnAbc.S07R24Weyl.Weyl.weylV
#check @OwnAbc.S07R24Weyl.Weyl.torus
#check @OwnAbc.S07R24Weyl.Weyl.sl2Torus
#check @OwnAbc.S07R24Weyl.Weyl.idealBound2_of
#check @OwnAbc.S07R24Weyl.Weyl.stepLePow_of
#check @OwnAbc.S07R24Weyl.Defect.pigeonhole
#check @OwnAbc.S07R24Weyl.Defect.defectBound_of
#check @OwnAbc.S07R24Weyl.Slab.sumMemNotInPrime_of
#check @OwnAbc.S07R24Weyl.Regrade.algebraMapMemCardIdentity_of
#check @OwnAbc.S07R24Weyl.Regrade.mulIdentityISupCongrEq_of
#print axioms OwnAbc.S07R24Weyl.Plug.morGtIdentity17'
#print axioms OwnAbc.S07R24Weyl.Plug.scalarColumnImageStrictBound'
#print axioms OwnAbc.S07R24Weyl.Weyl.sl2Torus
#print axioms OwnAbc.S07R24Weyl.Plug.stepLePow'
#print axioms OwnAbc.S07R24Weyl.Plug.mulIdentityISupCongrEq'
