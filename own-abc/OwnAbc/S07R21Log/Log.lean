import OwnAbc.Audit
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower

/-!
# Step 7 round 21: `LiftingModel.castGtNeSec : O.Z.m = logMeasure p` — layers

Plain math: `research/step7-core/round21/logmeasure-memo.md`.

* (A) `Log.castGtNeSec_of` (`CastFacts`): Z.m = (D.B ι).m = D.m = logMeasure p — comparison with the digit model
  (domination + equal mass + rigidity), then round 5's `PrimeDigitModel.measureIdentity_2`;
* (B) `Log.measureRealEq_of` (`RigidFacts`): the star functional determines the measure;
* (C) `Log.mIdentity3_of` (`InvFacts`): averaging over the scaling circle ℝ_{>0}/p^ℤ (ours, Mathlib only:
  `shift_continuous`, `shift_average`, `shift_eq`, `profile`, `kernel_eq`, `kernel_integral`), then the call-function
  inversion `constCountableGe` (field);
* (D) `Log.univFinsuppBound_of` (`DomFacts`): Z's star ≤ the digit model's star;
* (E) `Log.univBound2_of` (`UpperFacts p`): the upper bound in W by the digit configuration, with the star kernel named
  once (∃ Q) so that no release theorem occurs in the Facts statement;
* `Plug`: the Facts discharged by the release leaves (every field listed) and the drop-ins `castGtNeSec'` (top layer),
  `castGtNeSecDeep` (all layers), `measureRealEq'`, `mIdentity3'`, `univFinsuppBound'`, `univBound2'`.
Every `*_of` and the averaging lemmas cite 0 release theorems (strict check) and add 0 beyond vocabulary
(`audit-output.txt`). Tools copied from round 20 (`S07R20Pigeon/Lifts.lean`), renamed `#r21*`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Measurement tools (rounds 18–20, copied) -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
open Lean Meta Elab Command

namespace OwnAbc.S07R21Log.Tools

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

end OwnAbc.S07R21Log.Tools

open OwnAbc.S07R21Log.Tools in
syntax r21Pair := ident " => " ident

open OwnAbc.S07R21Log.Tools in
/-- `#b18[!] targets with a => a', … block b … bundle B … watch x … [add r …]`: (`add`: extra roots, the parts
of a blocked bundle that the target reads) for each target, the closure (substituted, blocked,
projection-aware through the `bundle`s), its size beyond the target's statement vocabulary, the readers of each bundle
with the fields they read, and (with `!`) how many of the beyond-vocabulary theorems each direct constituent of the
target's proof reaches (private helpers expanded one level). Substitutions are type-checked (`isDefEq`). -/
elab "#r21" att:("!")? ppSpace ts:ident* " with " ps:r21Pair,* " block " bs:ident* " bundle " bus:ident*
    " watch " ws:ident* xs:(" add " ident*)? : command => do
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

open OwnAbc.S07R21Log.Tools in
/-- `#r21_p c …`: plain closure / beyond vocabulary, with the first beyond-vocabulary names. -/
elab "#r21_p " ts:ident* : command => do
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

/-- `#r21_direct2 c …`: release theorems cited directly by the local closure of `c` (strict check of round 17:
equation lemmas, projections, instances and internal names skipped). Ours = the empty list. -/
elab "#r21_direct2 " ids:ident* : command => do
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


open OwnAbc.S07R21Log.Tools in
/-- `#r21_deps c | core₁ …`: the repository theorems cited directly by `c` (private helpers of `c` expanded one level),
each with its closure, its part outside the core C, and its own part (outside C and the other citations); then
`c` outside C ∪ (all citations). -/
elab "#r21_deps " c:ident " | " cs:ident* : command => do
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

open OwnAbc.S07R21Log.Tools in
/-- `#r21_block core₁ … | t₁ …`: with C = ∪ closure(coreᵢ): each target's closure and its part outside C; the
union and pairwise intersections outside C; the part shared by ≥ 2 targets; each target's own part (outside C and the
other targets). -/
elab "#r21_block " cs:ident* " | " ts:ident* : command => do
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

open OwnAbc.S07R21Log.Tools in
end

/-! ## Layers below `LiftingModel.castGtNeSec` -/
namespace OwnAbc.S07R21Log.Log
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open IsDenseAtTopTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ}
  {G : PrimePowerFiltrationRule W j} [W.IsDense]

/-! ### (A) the top layer: comparison with the digit model, then the digit measure -/

/-- Inputs of `castGtNeSec`. -/
structure CastFacts : Prop where
  /-- (round 5) the digit model's measure is the log measure (Weyl + self-similarity) -/
  digitLog : type_of% @PrimeDigitModel.measureIdentity_2
  /-- rigidity: equal mass and a one-sided star inequality at every scale force equal measures -/
  rigid : type_of% @WeightedProjectiveModel.measureRealEq
  /-- domination: the lifting model's star is below the digit model's star at every scale -/
  dominate : type_of% @LiftingModel.univFinsuppBound
  /-- the lifting model has mass `log p` -/
  massZ : type_of% @LiftingModel.realEqLog
  /-- the digit measure is finite, on `[1, p)`, of mass `log p` -/
  massD : type_of% @PrimeDigitModel.isFiniteMeasureEqReal

/-- **`LiftingModel.castGtNeSec`** (release proof, inputs as hypotheses): `O.Z.m = logMeasure p`. -/
theorem castGtNeSec_of (F : CastFacts) (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l)
    (hG : IsGoodRule D η l j G) : O.Z.m = logMeasure p := by
  rw [← F.digitLog D (by linarith [h.seven_le]), ← D.m_B evenEmbedding]
  refine F.rigid O.Z _ ?_ (F.dominate O h hG)
  rw [← measureReal_eq_measureReal_iff, F.massZ O h hG, D.m_B, (F.massD D).2.2]

/-! ### (B) rigidity: the star functional determines the measure -/

/-- Inputs of `measureRealEq`: the closed form of the star and the inversion lemma. -/
structure RigidFacts : Prop where
  /-- `univFinsupp l = (p+1)² l²/2 · mass + ∫ 2((p+1)l/2 − μ p^⌈log_p(l/μ)⌉)² dm` (spectral representation) -/
  starFormula : type_of% @WeightedProjectiveModel.univFinsuppEqReal
  /-- inversion: one-sided inequality of the kernel integrals at every scale + equal mass ⇒ equal measures -/
  invert : type_of% @mIdentity_3

/-- **`WeightedProjectiveModel.measureRealEq`** (release proof, inputs as hypotheses). -/
theorem measureRealEq_of (F : RigidFacts) {M M' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}
    (B : WeightedProjectiveModel p M) (B' : WeightedProjectiveModel p M') (hm : B.m Set.univ = B'.m Set.univ)
    (h : ∀ l, B.univFinsupp l ≤ B'.univFinsupp l) : B.m = B'.m := by
  refine F.invert B.B.supp B'.B.supp hm fun l hl => ?_
  have le := h l
  rwa [F.starFormula B hl, F.starFormula B' hl, Measure.real, Measure.real, hm, add_le_add_iff_left] at le

/-! ### (C) inversion: averaging over the scaling circle `ℝ_{>0}/p^ℤ`, then the call-function inversion -/

section Periodic
variable {w c : ℝ → ℝ} (hw : Continuous w) (hper : Function.Periodic w 1) (hc : Measurable c)
  (m m' : Measure ℝ) [IsFiniteMeasure m] [IsFiniteMeasure m']
include hw hper

theorem periodic_bdd : ∃ C, ∀ x, ‖w x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hper.isBounded_of_continuous one_ne_zero hw)
  exact ⟨C, fun x => hC _ ⟨x, rfl⟩⟩

include hc
theorem shift_continuous : Continuous fun u => ∫ μ, w (c μ - u) ∂m := by
  obtain ⟨C, hC⟩ := periodic_bdd hw hper
  refine continuous_of_dominated (bound := fun _ => C) (fun u => ?_) (fun u => ae_of_all _ fun μ => hC _)
    (integrable_const C) (ae_of_all _ fun μ => by fun_prop)
  exact (hw.measurable.comp (hc.sub_const u)).aestronglyMeasurable

/-- Haar averaging over one period: `∫_a^{a+1} ∫ w(c μ − u) dm du = m(ℝ) · ∫_0^1 w`. -/
theorem shift_average (a : ℝ) :
    ∫ u in a..a + 1, ∫ μ, w (c μ - u) ∂m = m.real Set.univ * ∫ t in (0 : ℝ)..0 + 1, w t := by
  obtain ⟨C, hC⟩ := periodic_bdd hw hper
  have inner : ∀ μ, ∫ u in a..a + 1, w (c μ - u) = ∫ t in (0 : ℝ)..0 + 1, w t := fun μ => by
    rw [intervalIntegral.integral_comp_sub_left, ← hper.intervalIntegral_add_eq (c μ - (a + 1))]
    congr 1
    ring
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a (a + 1))) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  rw [intervalIntegral_integral_swap]
  · simp only [inner, integral_const, smul_eq_mul]
  · refine Integrable.of_bound ?_ C (ae_of_all _ fun q => hC _)
    exact (hw.measurable.comp ((hc.comp measurable_snd).sub measurable_fst)).aestronglyMeasurable

/-- One-sided inequality of continuous periodic averages with equal mass is equality. -/
theorem shift_eq (hm : m Set.univ = m' Set.univ)
    (h : ∀ u, ∫ μ, w (c μ - u) ∂m ≤ ∫ μ, w (c μ - u) ∂m') (u : ℝ) :
    ∫ μ, w (c μ - u) ∂m = ∫ μ, w (c μ - u) ∂m' := by
  by_contra hne
  have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (lt_add_one u)
    (shift_continuous hw hper hc m).continuousOn (shift_continuous hw hper hc m').continuousOn (fun x _ => h x)
    ⟨u, ⟨le_rfl, (lt_add_one u).le⟩, (h u).lt_of_ne hne⟩
  rw [shift_average hw hper hc, shift_average hw hper hc, Measure.real, Measure.real, hm] at lt
  exact lt_irrefl _ lt
end Periodic

/-- The log-periodic profile `w(t) = 2((p+1)/2 − p^{frac t})²` of the star kernel. -/
noncomputable def profile (p : ℕ) (t : ℝ) : ℝ := 2 * ((p + 1) / 2 - (p : ℝ) ^ Int.fract t) ^ 2

theorem profile_continuous : Continuous (profile p) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ContinuousOn.comp_fract'' (f := fun t : ℝ => 2 * ((p + 1) / 2 - (p : ℝ) ^ t) ^ 2)
    (Continuous.continuousOn ?_) ?_
  · have := Real.continuous_const_rpow hp.ne'
    fun_prop
  · simp only [Real.rpow_zero, Real.rpow_one]
    ring

theorem profile_periodic : Function.Periodic (profile p) 1 := fun t => by
  rw [profile, profile, Int.fract_add_one]

/-- The star kernel at scale `l` is `l²` times the profile at `log_p μ − log_p l` (scaling covariance). -/
theorem kernel_eq {l μ : ℝ} (hl : 0 < l) (hμ : 0 < μ) :
    2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 =
      l ^ 2 * profile p (Real.logb p μ - Real.logb p l) := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp
  have fr : Int.fract (Real.logb p μ - Real.logb p l) =
      Real.logb p μ - Real.logb p l + (⌈Real.logb p (l / μ)⌉ : ℤ) := by
    rw [Int.fract, Real.logb_div hl.ne' hμ.ne', ← neg_sub (Real.logb p l), Int.floor_neg]
    push_cast
    ring
  rw [profile, fr, Real.rpow_add hp₀, Real.rpow_sub hp₀, Real.rpow_logb hp₀ hp.ne' hμ, Real.rpow_logb hp₀ hp.ne' hl,
    Real.rpow_intCast]
  field_simp

theorem kernel_integral {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ} (hl : 0 < l) :
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m =
      l ^ 2 * ∫ μ, profile p (Real.logb p μ - Real.logb p l) ∂m := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.2 h] with μ hμ using kernel_eq hl (zero_lt_one.trans_le hμ.1)

/-- Input of the inversion: the call-function inversion (equal star integrals at all scales ⇒ equal measures). -/
structure InvFacts : Prop where
  /-- `l ↦ ∫ k_l dm` determines a finite measure on `[1, p)` (second derivative in `l`; Breeden–Litzenberger) -/
  call : type_of% @constCountableGe

/-- **`mIdentity_3`** (release proof; the periodic averaging is ours, Mathlib only). -/
theorem mIdentity3_of (F : InvFacts) {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0) (hm : m Set.univ = m' Set.univ)
    (le : ∀ l : ℝ≥0, 0 < l → ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m ≤
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m') : m = m' := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp
  have hlog : Measurable (Real.logb p) := Real.measurable_log.div_const _
  have key := shift_eq (profile_continuous (p := p)) profile_periodic hlog m m' hm fun u => by
    have pos : 0 < (p : ℝ) ^ u := Real.rpow_pos_of_pos hp₀ u
    have := le (NNReal.mk _ pos.le) pos
    rw [NNReal.coe_mk, kernel_integral h pos, kernel_integral h' pos, Real.logb_rpow hp₀ hp.ne'] at this
    exact le_of_mul_le_mul_left this (by positivity)
  refine F.call h h' fun l hl => ?_
  have hl' : (0 : ℝ) < l := hl
  simp only [BoundedWeight.measureLogbPrime, BoundedWeight.const, BoundedWeight.logbPrime_2, hl'.ne', ite_false]
  rw [kernel_integral h hl', kernel_integral h' hl', key]

/-! ### (D) domination: the lifting model's star is below the digit model's -/

/-- Inputs of `univFinsuppBound`. -/
structure DomFacts : Prop where
  /-- upper bound in `W`: the star of `c·(low-digit extension, G.up)` over `P¹(F_p)` is
  `≤ 2(|P¹|c)² j m_W + (digit star at scale c)` -/
  upper : type_of% @IsDenseAtTopTheory.univBound_2
  /-- the star of `Z.F` plus a `Z`-orthogonal family splits orthogonally -/
  split : type_of% @WeightedProjectiveModel.indicatorIdentityIdentity
  indep01 : type_of% @IsDenseAtTopTheory.linearIndependentZMod_2
  bddConst : type_of% @IsBoundedWeight.const
  bddSmul : type_of% @IsBoundedWeight.smul
  /-- in the model, `embed (onePointZMod_11 G c v) = Z.F (c•1) (line v) ⊞ (lift part)`, lift part `Z`-orthogonal -/
  decomp : type_of% @LiftingModel.succConditionEqFinsupp
  /-- `embed` preserves radii -/
  isom : type_of% @LiftingModel.matrixIdentityEq_2
  /-- `embed` commutes with the Frobenius limit of `lab` data -/
  labEmbed : type_of% @labEqCard
  labData : type_of% @IsDenseAtTopTheory.finsuppSingle_22
  pyth : type_of% @RadialMetricAction.powEqMatrix.{0}
  starEq : type_of% @IsDenseAtTopTheory.univFinsuppEqUniv
  /-- lower bound on the lift part: `2(|C|c)² j m_W ≤ radius² (star of the lift part)` (Cauchy–Schwarz) -/
  liftLower : type_of% @LiftingModel.cardLePow_28

/-- **`LiftingModel.univFinsuppBound`** (release proof, inputs as hypotheses). -/
theorem univFinsuppBound_of (F : DomFacts) (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l)
    (hG : IsGoodRule D η l j G) (c : ℝ≥0) : O.Z.univFinsupp c ≤ (D.B evenEmbedding).univFinsupp c := by
  have one : IsBoundedWeight p 1 := F.bddConst 1
  have le := F.upper h hG c
  obtain ⟨split, supportIdentity⟩ := F.split O.Z (F.indep01 zero_ne_one) (F.bddSmul one c) Finset.univ
    (O.eqvInProof_8 c) (fun v _ => (F.decomp O h hG c v).1) OnePoint.infty
  rw [← F.isom O, LiftingModel.embed, F.labEmbed h hG O.T _ fun v _ => F.labData h hG c v,
    funext fun v => (F.decomp O h hG c v).2, split, F.pyth, supportIdentity, ← F.starEq] at le
  linarith [F.liftLower O h hG c Finset.univ OnePoint.infty]

/-! ### (E) the upper bound in `W`: the digit configuration -/

/-- Inputs of `univBound_2`. The star kernel `Q` is named once (release: `(powEqIntegral_2 C).choose`): the digit
configuration bound and the star formula of every weighted projective model use the same kernel. -/
structure UpperFacts (p : ℕ) [Fact p.Prime] : Prop where
  /-- the kernel: `Q_C` with: (i) the star of the lifted rule data over `C` is `≤ 2(|C|ϱ)² j m_W + ∫ Q_C(γ) dlogMeasure`
  (release `spanUnivGeMatrixCondition_2`, first half); (ii) in every weighted projective model the star of `B.F γ`
  over `C` along a line pair is `∫ Q_C(γ) dB.m` (release `powEqIntegral_2`) -/
  kernel : ∃ Q : Finset (OnePoint (ZMod p)) → ℝ → ℝ≥0 → ℝ,
    (∀ {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ},
      IsAdmissibleWindow p η l → ∀ {j : ℕ} {ϱ : ℝ≥0} {γ}, IsBoundedWeight p γ → ∀ {q y : PrimePowerFiltrationRule W (j + 1)},
      Eqv q → Eqv y →
      (∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (j + 1) L) (q L) (liftDigitFiltration D η l j ϱ γ L)) →
      (∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (j + 1) L) (y L) (liftDigitFiltration D η l j ϱ 0 L)) →
      ∀ {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))}, IsUniformLocal (pairVariables E₁ E₂) →
      ∀ (C : Finset (OnePoint (ZMod p))) (s), radius (fibZMod p C (lab q y E₁ E₂) s) ^ 2 ≤
        2 * (C.card * ϱ) ^ 2 * (j * windowMass η) + ∫ μ, Q C μ (γ μ) ∂logMeasure p) ∧
    ∀ (C : Finset (OnePoint (ZMod p))) (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p))
      (B : WeightedProjectiveModel p M) (d d' : FpSpace p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, IsBoundedWeight p γ → ∀ s, radius (fibZMod p C (fun v => B.F γ (onePointZMod_9 p d d' v)) s) ^ 2 =
        ∫ μ, Q C μ (γ μ) ∂B.m
  /-- `(c•γ)`-lift digit filtration is `c •` the `γ`-one -/
  scale : type_of% @IsDenseAtTopTheory.starIdentity_5
  eqvInd : type_of% @IsGoodRule.eqvReflInd
  eqvUp : type_of% @IsDenseAtTopTheory.eqvReflSubmoduleMatrix
  /-- asymptotics of the low-digit extension and of `G.up` (weights `(1,1)` and `(1,0)`) -/
  asym : type_of% @IsGoodRule.matrixInProof_207
  asymScale : type_of% @distMeasureIdentity
  pairUnif : type_of% @IsDenseAtTopTheory.submoduleZModFinrankIdentity
  starEq : type_of% @IsDenseAtTopTheory.univFinsuppEqUniv
  indep01 : type_of% @IsDenseAtTopTheory.linearIndependentZMod_2
  digitLog : type_of% @PrimeDigitModel.measureIdentity_2
  bddConst : type_of% @IsBoundedWeight.const
  bddSmul : type_of% @IsBoundedWeight.smul

/-- **`IsDenseAtTopTheory.univBound_2`** (release proof, inputs as hypotheses). -/
theorem univBound2_of (F : UpperFacts p) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) (c : ℝ≥0) :
    radius (fibZMod p Finset.univ (onePointZMod_11 G c) OnePoint.infty) ^ 2 ≤
      2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * windowMass η) +
        (D.B evenEmbedding).univFinsupp c := by
  obtain ⟨Q, hQ, hB⟩ := F.kernel
  have one : IsBoundedWeight p 1 := F.bddConst 1
  have eqv : ∀ {x : PrimePowerFiltrationRule W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  have asc : ∀ {Ξ x y : W.M.F}, IsAsymptotic Ξ x y → IsAsymptotic Ξ (c • x) (c • y) := fun hn => by
    rw [IsAsymptotic, F.asymScale, hn, mul_zero]
  have zero : ∀ L, IsUniformLocal L → liftDigitFiltration D η l j c 0 L = c • liftDigitFiltration D η l j 1 0 L :=
    fun L hL => by rw [← F.scale (γ := 0) c (F.bddConst 0) hL, _root_.smul_zero]
  have := hQ (D := D) h (F.bddSmul one c) (eqv (F.eqvInd h hG).eqv) (eqv (F.eqvUp h hG).eqv)
    (fun L hL => F.scale (D := D) c one hL ▸ asc (F.asym h hG hL).1)
    (fun L hL => zero L hL ▸ asc (F.asym h hG hL).2)
    F.pairUnif Finset.univ OnePoint.infty
  rwa [F.starEq, hB _ _ _ _ _ (F.indep01 zero_ne_one) _ (F.bddSmul one c), D.m_B,
    F.digitLog D (by linarith [h.seven_le])]

end OwnAbc.S07R21Log.Log

/-! ## Plugs (every field explicit) and drop-ins -/
namespace OwnAbc.S07R21Log.Plug
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open OwnAbc.S07R21Log.Log

theorem invFacts : InvFacts := { call := constCountableGe }

/-- Drop-in for `mIdentity_3` (the averaging over `ℝ_{>0}/p^ℤ` ours). -/
theorem mIdentity3' : type_of% @mIdentity_3 :=
  @fun _ _ _ _ _ _ h h' hm le => mIdentity3_of invFacts h h' hm le

theorem rigidFacts : RigidFacts :=
  { starFormula := WeightedProjectiveModel.univFinsuppEqReal
    invert := mIdentity3' }

/-- Drop-in for `WeightedProjectiveModel.measureRealEq`. -/
theorem measureRealEq' : type_of% @WeightedProjectiveModel.measureRealEq :=
  @fun _ _ _ _ B B' hm h => measureRealEq_of rigidFacts B B' hm h

theorem upperFacts (p : ℕ) [Fact p.Prime] : UpperFacts p :=
  { kernel := ⟨fun C => (powEqIntegral_2 C).choose,
      @fun _ _ _ _ _ h _ _ _ hγ _ _ hq hy hq' hy' _ _ hE C s => (spanUnivGeMatrixCondition_2 h hγ hq hy hq' hy' hE C s).1,
      fun C M B d d' hd γ hγ s => (powEqIntegral_2 C).choose_spec.2.2 M B d d' hd γ hγ s⟩
    scale := IsDenseAtTopTheory.starIdentity_5
    eqvInd := IsGoodRule.eqvReflInd
    eqvUp := IsDenseAtTopTheory.eqvReflSubmoduleMatrix
    asym := IsGoodRule.matrixInProof_207
    asymScale := distMeasureIdentity
    pairUnif := IsDenseAtTopTheory.submoduleZModFinrankIdentity
    starEq := IsDenseAtTopTheory.univFinsuppEqUniv
    indep01 := IsDenseAtTopTheory.linearIndependentZMod_2
    digitLog := PrimeDigitModel.measureIdentity_2
    bddConst := IsBoundedWeight.const
    bddSmul := IsBoundedWeight.smul }

/-- Drop-in for `IsDenseAtTopTheory.univBound_2`. -/
theorem univBound2' : type_of% @IsDenseAtTopTheory.univBound_2 :=
  @fun _ _ _ _ _ _ _ _ _ h hG c => univBound2_of (upperFacts _) h hG c

theorem domFacts : DomFacts :=
  { upper := univBound2'
    split := WeightedProjectiveModel.indicatorIdentityIdentity
    indep01 := IsDenseAtTopTheory.linearIndependentZMod_2
    bddConst := IsBoundedWeight.const
    bddSmul := IsBoundedWeight.smul
    decomp := LiftingModel.succConditionEqFinsupp
    isom := LiftingModel.matrixIdentityEq_2
    labEmbed := labEqCard
    labData := IsDenseAtTopTheory.finsuppSingle_22
    pyth := RadialMetricAction.powEqMatrix
    starEq := IsDenseAtTopTheory.univFinsuppEqUniv
    liftLower := LiftingModel.cardLePow_28 }

/-- Drop-in for `LiftingModel.univFinsuppBound`. -/
theorem univFinsuppBound' : type_of% @LiftingModel.univFinsuppBound :=
  @fun _ _ _ _ _ _ _ _ _ O h hG c => univFinsuppBound_of domFacts O h hG c

/-- Top-layer plug with the release leaves. -/
theorem castFacts : CastFacts :=
  { digitLog := PrimeDigitModel.measureIdentity_2
    rigid := WeightedProjectiveModel.measureRealEq
    dominate := LiftingModel.univFinsuppBound
    massZ := LiftingModel.realEqLog
    massD := PrimeDigitModel.isFiniteMeasureEqReal }

/-- Drop-in for `LiftingModel.castGtNeSec`, top layer only. -/
theorem castGtNeSec' : type_of% @LiftingModel.castGtNeSec :=
  @fun _ _ _ _ _ _ _ _ _ O h hG => castGtNeSec_of castFacts O h hG

/-- Plug with our deeper layers (`measureRealEq'`, `univFinsuppBound'`). -/
theorem castFactsDeep : CastFacts :=
  { digitLog := PrimeDigitModel.measureIdentity_2
    rigid := measureRealEq'
    dominate := univFinsuppBound'
    massZ := LiftingModel.realEqLog
    massD := PrimeDigitModel.isFiniteMeasureEqReal }

/-- Drop-in for `LiftingModel.castGtNeSec`, all our layers. -/
theorem castGtNeSecDeep : type_of% @LiftingModel.castGtNeSec :=
  @fun _ _ _ _ _ _ _ _ _ O h hG => castGtNeSec_of castFactsDeep O h hG

end OwnAbc.S07R21Log.Plug

/-! ## Audit (runs recorded in `audit-output.txt`; uncomment to rerun, ~1 h for the consumer lines) -/
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
-- (run) #r21_direct2 OwnAbc.S07R21Log.Log.castGtNeSec_of OwnAbc.S07R21Log.Log.measureRealEq_of OwnAbc.S07R21Log.Log.mIdentity3_of OwnAbc.S07R21Log.Log.univFinsuppBound_of OwnAbc.S07R21Log.Log.univBound2_of OwnAbc.S07R21Log.Log.shift_eq OwnAbc.S07R21Log.Log.kernel_integral OwnAbc.S07R21Log.Log.profile_continuous
-- (run) #r21_p OwnAbc.S07R21Log.Log.castGtNeSec_of OwnAbc.S07R21Log.Log.measureRealEq_of OwnAbc.S07R21Log.Log.mIdentity3_of OwnAbc.S07R21Log.Log.univFinsuppBound_of OwnAbc.S07R21Log.Log.univBound2_of
-- (run) #r21_p OwnAbc.S07R21Log.Plug.castGtNeSec' OwnAbc.S07R21Log.Plug.castGtNeSecDeep LiftingModel.castGtNeSec OwnAbc.S07R21Log.Plug.univFinsuppBound' LiftingModel.univFinsuppBound OwnAbc.S07R21Log.Plug.univBound2' IsDenseAtTopTheory.univBound_2 OwnAbc.S07R21Log.Plug.measureRealEq' WeightedProjectiveModel.measureRealEq OwnAbc.S07R21Log.Plug.mIdentity3' mIdentity_3
-- (run) #r21_block | LiftingModel.castGtNeSec PrimeDigitModel.measureIdentity_2 IsAdmissibleWindow.indicatorBaseIdentity
-- (run) #r21_deps OnePointMeasurableRealToNNRealTheory.realUniv | massSubgroupZMod
-- (run) #r21_deps spanUnivGeMatrixCondition_3 | massSubgroupZMod WeightedProjectiveModel.indicatorIdentityIdentity
-- (run) #r21_deps transcendentalEqAdjoin | massSubgroupZMod
-- (run) #r21_deps cardInProof_25 | massSubgroupZMod
-- (run) #r21_deps LiftingModel.realEqLog | massSubgroupZMod
-- (run) #r21_block massSubgroupZMod | LiftingModel.castGtNeSec LiftingModel.liftEqLab LiftingModel.distLePow_6 LiftingModel.Lift.algebIdentity
-- (run) #r21 LiftingModel.liftEqLab LiftingModel.distLePow_6 LiftingModel.Lift.algebIdentity strictMonoEqUniv with LiftingModel.castGtNeSec => OwnAbc.S07R21Log.Plug.castGtNeSecDeep block bundle watch
-- (run) #r21 LiftingModel.liftEqLab LiftingModel.distLePow_6 LiftingModel.Lift.algebIdentity strictMonoEqUniv with block LiftingModel.castGtNeSec bundle watch
-- (run) #r21 LiftingModel.castGtNeSec LiftingModel.liftEqLab LiftingModel.distLePow_6 LiftingModel.Lift.algebIdentity strictMonoEqUniv with block IsDenseAtTopTheory.univBound_2 WeightedProjectiveModel.indicatorIdentityIdentity bundle watch

-- final name checks (cheap)
#check @OwnAbc.S07R21Log.Log.castGtNeSec_of
#check @OwnAbc.S07R21Log.Log.measureRealEq_of
#check @OwnAbc.S07R21Log.Log.mIdentity3_of
#check @OwnAbc.S07R21Log.Log.univFinsuppBound_of
#check @OwnAbc.S07R21Log.Log.univBound2_of
#print axioms OwnAbc.S07R21Log.Plug.castGtNeSecDeep
