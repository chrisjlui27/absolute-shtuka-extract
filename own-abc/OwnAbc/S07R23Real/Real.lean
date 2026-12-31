import OwnAbc.Audit
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower

/-!
# Step 7 round 23: the realisation step `OnePointFlagTheory.stepEqOnePoint`

Plain math and verdict: `research/step7-core/round23/realisation-memo.md`. Tools copied from round 22 (`#r23*`).

* (L) `Bin`: Lucas (`lucas_nat`, `lucas_int`), the window identity `window` (release `powIdentity_320`), Pascal and
  Vandermonde for the binomial weights — Mathlib only.
* (S) `subBound24_of` (`DiagFacts`, 4 ring-map facts of the diagonal calculus): the two other binomial families.
* (U) `hasse_entry`, **`divided_power`** (`u_{a,b−n} u_{b−n,b} = C(b−a,n) u_{ab}`), `torus_scale`, `ga_action`
  (`CalcFacts`), `appBound_of` (`GraphFacts`), `existsStab_of` (`RevFacts`): divided-power unipotents.
* (E) `idealBound2_of`, `stepLePowSL_of` (`ExtendFacts`): extension to `SL₂(K)` by Steinberg's presentation.
* (I) `valLeNotInPrime_of` (`WindowFacts`), `relLeLab_of` (`DefectFacts`), `relLeNotInPrime_of` (`ScaleFacts`),
  `stepBoundGen_of` (`SmallFacts`), `stepBoundTop_of` (`FlagFacts`): integrality from the place condition.
* (R) `stepEqOnePoint_of` (`RealFacts` = the ten Facts above).
* `Plug`: every field listed; drop-ins `subBound24'`, `appBound'`, `existsStab'`, `idealBound2'`, `stepLePowSL'`,
  `powIdentity320'`, `valLeNotInPrime'`, `relLeLab'`, `relLeNotInPrime'`, `stepBoundGen'`, `stepBoundTop'`,
  `stepEqOnePoint'`. Every `*_of` cites 0 release theorems under the strict check (`audit-output.txt`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
open Lean Meta Elab Command

namespace OwnAbc.S07R23Real.Tools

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

end OwnAbc.S07R23Real.Tools

open OwnAbc.S07R23Real.Tools in
syntax r23Pair := ident " => " ident

open OwnAbc.S07R23Real.Tools in
/-- `#b18[!] targets with a => a', … block b … bundle B … watch x … [add r …]`: (`add`: extra roots, the parts
of a blocked bundle that the target reads) for each target, the closure (substituted, blocked,
projection-aware through the `bundle`s), its size beyond the target's statement vocabulary, the readers of each bundle
with the fields they read, and (with `!`) how many of the beyond-vocabulary theorems each direct constituent of the
target's proof reaches (private helpers expanded one level). Substitutions are type-checked (`isDefEq`). -/
elab "#r23" att:("!")? ppSpace ts:ident* " with " ps:r23Pair,* " block " bs:ident* " bundle " bus:ident*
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

open OwnAbc.S07R23Real.Tools in
/-- `#r23_p c …`: plain closure / beyond vocabulary, with the first beyond-vocabulary names. -/
elab "#r23_p " ts:ident* : command => do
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

/-- `#r23_direct2 c …`: release theorems cited directly by the local closure of `c` (strict check of round 17:
equation lemmas, projections, instances and internal names skipped). Ours = the empty list. -/
elab "#r23_direct2 " ids:ident* : command => do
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


open OwnAbc.S07R23Real.Tools in
/-- `#r23_deps c | core₁ …`: the repository theorems cited directly by `c` (private helpers of `c` expanded one level),
each with its closure, its part outside the core C, and its own part (outside C and the other citations); then
`c` outside C ∪ (all citations). -/
elab "#r23_deps " c:ident " | " cs:ident* : command => do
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

open OwnAbc.S07R23Real.Tools in
/-- `#r23_block core₁ … | t₁ …`: with C = ∪ closure(coreᵢ): each target's closure and its part outside C; the
union and pairwise intersections outside C; the part shared by ≥ 2 targets; each target's own part (outside C and the
other targets). -/
elab "#r23_block " cs:ident* " | " ts:ident* : command => do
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

open OwnAbc.S07R23Real.Tools in
end

/-! ## (L) Lucas and binomial identities — Mathlib only -/
namespace OwnAbc.S07R23Real.Bin
open ArithmeticProofFramework.ResidueGeometry

section Lucas
variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- `C(m + p^J, n) = C(m, n)` in characteristic `p` when `n < p^J`. -/
theorem choose_add_pow (m : ℤ) {J n : ℕ} (hn : n < p ^ J) :
    ((Ring.choose (m + (p ^ J : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K) := by
  rw [Ring.add_choose_eq n (Commute.all _ _), Int.cast_sum, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hab : a + b = n := by simpa using hab
    have hb : b ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hab)
    have hdvd : p ∣ (p ^ J).choose b := (Fact.out : p.Prime).dvd_choose_pow hb (by omega)
    rw [Ring.choose_natCast, Int.cast_mul, Int.cast_natCast, (CharP.cast_eq_zero_iff K p _).2 hdvd, mul_zero]
  · simp

theorem choose_add_pow_mul (m : ℤ) {J n : ℕ} (hn : n < p ^ J) (k : ℕ) :
    ((Ring.choose (m + (p ^ J * k : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, choose_add_pow K p _ hn, ih]

/-- Lucas, natural numbers: `C(m, p^j i) ≡ C(⌊m/p^j⌋, i)`. -/
theorem lucas_nat (m j i : ℕ) : ((m.choose (p ^ j * i) : ℕ) : K) = ((m / p ^ j).choose i : ℕ) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m) (k := p ^ (j + 1) * i) (p := p)
    rw [show p ^ (j + 1) * i = p * (p ^ j * i) by ring, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ hp] at h
    rw [show p ^ (j + 1) * i = p * (p ^ j * i) by ring, (CharP.natCast_eq_natCast K p).2 h, ih,
      Nat.div_div_eq_div_mul, pow_succ']

/-- Lucas, integers: `C(m, p^j i) ≡ C(⌊m/p^j⌋, i)`. -/
theorem lucas_int (m : ℤ) (j i : ℕ) :
    ((Ring.choose m (p ^ j * i) : ℤ) : K) = ((Ring.choose (m / (p ^ j : ℕ)) i : ℤ) : K) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hj : 0 < p ^ j := by positivity
  have hi : i < p ^ i := Nat.lt_pow_self hp
  have hji : p ^ j * i < p ^ (j + i) := by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hi hj
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (m' : ℤ) = m + (p ^ (j + i) * m.natAbs : ℕ) := by
    refine ⟨_, Int.toNat_of_nonneg ?_⟩
    have : m.natAbs ≤ p ^ (j + i) * m.natAbs := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hdiv : ((m' / p ^ j : ℕ) : ℤ) = m / (p ^ j : ℕ) + (p ^ i * m.natAbs : ℕ) := by
    rw [Int.natCast_ediv, hm', pow_add, mul_assoc, Nat.cast_mul, Int.add_mul_ediv_left _ _ (by exact_mod_cast hj.ne')]
  rw [← choose_add_pow_mul K p m hji m.natAbs, ← choose_add_pow_mul K p _ hi m.natAbs, ← hm', ← hdiv,
    Ring.choose_natCast, Ring.choose_natCast, Int.cast_natCast, Int.cast_natCast, lucas_nat]

/-- **The window identity** (release `powIdentity_320`): on the `H`-th window of length `p^q` below `p^{q+J}k`, the
Hasse coefficient of order `p^q n` at `t = 1` is the divided-power torus weight `C(−H−1, n)`. -/
theorem window (p : ℕ) [Fact p.Prime] [CharP K p] {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = stabInProof_2 K (-1) (-1) n H := by
  have hq : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have hdiv : (i : ℤ) / (p ^ q : ℕ) = -1 * H + -1 + (p ^ J * k : ℕ) :=
    (Int.ediv_eq_iff_of_pos hq).2 ⟨by linarith, by linarith⟩
  rw [stabInProof_2, ← choose_add_pow_mul K p _ hn k, ← hdiv, ← lucas_int, Ring.choose_natCast, Int.cast_natCast]
end Lucas

variable {K : Type} [Field K]

/-- Pascal: `C(−i, n+1) = C(−i−1, n) + C(−i−1, n+1)`. -/
theorem pascal (n : ℕ) :
    stabInProof_2 K (-1) 0 (n + 1) = stabInProof_2 K (-1) (-1) n + stabInProof_2 K (-1) (-1) (n + 1) := by
  funext i
  simp only [stabInProof_2, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ]
  congr 2
  ring

/-- Vandermonde at `0`: `C(i+1, n+1) = −Σ_{a ≤ n} C(i+1, a) C(−i−1, n+1−a)`. -/
theorem vandermonde (n : ℕ) : stabInProof_2 K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), stabInProof_2 K 1 1 a * stabInProof_2 K (-1) (-1) (n + 1 - a) := by
  funext i
  have h := Ring.add_choose_eq (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right,
    mul_one] at h
  simp only [stabInProof_2, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, neg_one_smul]
  rw [eq_neg_of_add_eq_zero_right h.symm]
  push_cast
  rfl

theorem choose_zero (a b : ℤ) : stabInProof_2 K a b 0 = 1 := by
  funext i; simp [stabInProof_2]

end OwnAbc.S07R23Real.Bin

/-! ## (S) `subBound_24`: the other two binomial families, from the diagonal calculus -/
namespace OwnAbc.S07R23Real.Real
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry OwnAbc.S07R23Real.Bin

/-- The diagonal-operator calculus `f ↦ Σ_i f(i) π_i` is a ring map (vocabulary-level facts of the grading). -/
structure DiagFacts : Prop where
  dAdd : type_of% @SubalgebraEndIdemSupportIdentityData_2.addIdentity_109
  dMul : type_of% @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_91
  dOne : type_of% @SubalgebraEndIdemSupportIdentityData_2.oneIdentity_22
  dSmul : type_of% @SubalgebraEndIdemSupportIdentityData_2.smulMulAssocMulIdentityEq

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- `f` lowers the filtration `P` by `n`. -/
def Lowers (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.toSubmoduleSystem.subalgebraEnd) : Prop :=
  ∀ j, (P j).subInProof_3 f ≤ P (j - n)

namespace Lowers
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.toSubmoduleSystem.subalgebraEnd}

theorem mono (anti : Antitone P) (h : Lowers P m f) (hmn : m ≤ n) : Lowers P n f :=
  fun j => (h j).trans (anti (by omega))

theorem one : Lowers P 0 1 := by
  rintro j _ ⟨x, hx, rfl⟩
  rw [Nat.cast_zero, sub_zero]
  exact hx

theorem zero : Lowers P n 0 := by
  rintro j _ ⟨x, -, rfl⟩
  exact (P _).1.zero_mem

theorem plus (hf : Lowers P n f) (hg : Lowers P n g) : Lowers P n (f + g) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.add_mem (hf j ⟨x, hx, rfl⟩) (hg j ⟨x, hx, rfl⟩)

theorem smul (c : K) (hf : Lowers P n f) : Lowers P n (c • f) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : Lowers P m f) (hg : Lowers P n g) : Lowers P (m + n) (f * g) := by
  rintro j _ ⟨x, hx, rfl⟩
  have := hf (j - n) ⟨_, hg j ⟨x, hx, rfl⟩, rfl⟩
  rwa [show j - n - m = j - (m + n : ℕ) by push_cast; ring] at this
end Lowers

theorem lowers_sum (F : DiagFacts) (G : SubalgebraEndIdemSupportIdentityData_2 M) {P : ℤ → M.Sub Unit} {n : ℕ}
    {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, Lowers P n (G.instMulIdentityCard (f a))) :
    Lowers P n (G.instMulIdentityCard (∑ a ∈ s, f a)) := by
  refine Finset.sum_induction f (fun g => Lowers P n (G.instMulIdentityCard g)) (fun g g' hg hg' => ?_) ?_ h
  · rw [F.dAdd]; exact hg.plus hg'
  · rw [← zero_smul K (0 : ℤ → K), F.dSmul, zero_smul]; exact Lowers.zero

/-- **`subBound_24`** (ours, from the diagonal calculus): if the divided-power operators `C(−i−1, n)` lower `P` by `n`,
so do `C(−i, n)` (Pascal) and `C(i+1, n)` (Vandermonde, strong induction). -/
theorem subBound24_of (F : DiagFacts) (G : SubalgebraEndIdemSupportIdentityData_2 M) (P : ℤ → M.Sub Unit)
    (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K 1 1 n)) ≤ P (j - n) := by
  have h' : ∀ n, Lowers P n (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) := h
  refine ⟨fun n => ?_, fun n => ?_⟩
  · cases n with
    | zero => rw [choose_zero, F.dOne]; exact Lowers.one
    | succ n => rw [pascal, F.dAdd]; exact ((h' n).mono anti n.le_succ).plus (h' (n + 1))
  · show Lowers P n _
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => rw [choose_zero, F.dOne]; exact Lowers.one
      | succ n =>
        rw [vandermonde, F.dSmul]
        refine (lowers_sum F G _ fun a ha => ?_).smul _
        have ha := Finset.mem_range.1 ha
        have := (ih a ha).mul (h' (n + 1 - a))
        rwa [Nat.add_sub_cancel' ha.le, ← F.dMul] at this

end OwnAbc.S07R23Real.Real

/-! ## (U) `existsStab`: divided-power unipotents from divided-power transversality -/
namespace OwnAbc.S07R23Real.Real
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry OwnAbc.S07R23Real.Bin
open ArithmeticProofFramework.ResidueGeometry.IdemStabTheory ArithmeticProofFramework.BinaryForms

/-- Plumbing of the operator calculus of a grading `(π_i)` (block entries `π_a f π_b`). -/
structure CalcFacts : Prop where
  entry : type_of% @IdemStabTheory.mulIdentity_164
  diagStab : type_of% @IdemStabTheory.stabInProof_8
  sumLe : type_of% @SubmoduleSystem.Sub.sumLeB.{0, 0}
  comp : type_of% @SubmoduleSystem.Sub.mulIdentity_15.{0}
  monoImg : type_of% @SubmoduleSystem.Sub.monotoneLLe.{0}
  oneImg : type_of% @SubmoduleSystem.Sub.aIdentity_4.{0}
  belowZero : type_of% @IdemStabTheory.mulEqZero_14
  imgMul : type_of% @ResidueGeometry.mulIdentity_48
  pieceLe : type_of% @SubalgebraEndIdemSupportIdentityData_2.leISupOfLeLe
  zeroOfEntries : type_of% @IdemStabTheory.mulEqZero_7
  oneEntry : type_of% @IdemStabTheory.mulIdentity_167
  support : type_of% @IdemStabTheory.mulEqSupport
  extEntries : type_of% @IdemStabTheory.fEqG_3

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
variable {G : SubalgebraEndIdemSupportIdentityData_2 M} {P : ℤ → M.Sub Unit} {u w : M.toSubmoduleSystem.subalgebraEnd}

/-- Entry of the `n`-th Hasse derivative of `t ↦ λ(t)⁻¹ u λ(t)`: `π_a D_n π_b = C(b − a, n) π_a u π_b`. -/
theorem hasse_entry (C : CalcFacts) (n : ℕ) (a b : ℤ) :
    G.π a * homogeneousComponentMemV G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  rw [homogeneousComponentMemV, Finset.mul_sum, Finset.sum_mul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all _ _)]
  simp only [C.entry, stabInProof_2, Int.cast_sum, Int.cast_mul, Finset.sum_smul, neg_mul, one_mul, add_zero]

/-- **The divided-power identity** (release `SubAntiAntitoneFlagData.mulEqSupport_3`): if `u` is unipotent upper
triangular with `u·W_{≥i} = P(i)` and the operators `C(−i, n)` lower `P` by `n`, then
`u_{a,b−n} u_{b−n,b} = C(b − a, n) u_{a b}` — so `U_l := Σ_j u_{j−l,j}` are divided powers, `U_m U_l = C(l+m, l) U_{l+m}`. -/
theorem divided_power (C : CalcFacts) (h : SubAntiAntitoneFlagData G P u w) (n : ℕ) (a b : ℤ) :
    G.π a * u * G.π (b - n) * u * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  -- the derivative is concentrated on the band `b − a ≥ n`
  have band : ∀ {a b : ℤ}, b - n < a → G.π a * homogeneousComponentMemV G u n * G.π b = 0 := fun {a b} hab => by
    rw [hasse_entry C]
    rcases lt_or_ge b a with hb | hb
    · rw [h.up a b hb, smul_zero]
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
      rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  -- transversality: `w D_n` lowers the weight filtration by `n`
  have lowers : ∀ j : ℤ, (G.oneLeFinrank j).subInProof_3 (w * homogeneousComponentMemV G u n) ≤ G.oneLeFinrank (j - n) :=
    fun j => by
      have le : (G.oneLeFinrank j).subInProof_3 (homogeneousComponentMemV G u n) ≤ P (j - n) := C.sumLe fun p hp => by
        rw [C.comp, C.comp]
        refine (C.monoImg _ ((C.monoImg _ (C.diagStab G _ j)).trans (h.flag j).le)).trans ?_
        exact (h.stepBoundInProof_2 p.1 j).trans (h.anti
          (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega))
      rw [C.comp]
      refine (C.monoImg w le).trans ?_
      rw [← h.flag, ← C.comp, h.inv_mul, C.oneImg]
  have off : ∀ {a b : ℤ}, a ≠ b - n → G.π a * (w * homogeneousComponentMemV G u n * G.π b) = 0 := fun {a b} hab => by
    rcases lt_or_gt_of_ne hab with hab | hab
    · refine C.belowZero G ?_ hab
      rw [C.imgMul]
      exact (C.monoImg _ (C.pieceLe G le_rfl)).trans (lowers b)
    · rw [mul_assoc, ← mul_assoc]
      refine C.zeroOfEntries G fun d => ?_
      rcases lt_or_ge d a with hd | hd
      · rw [h.hMulEqZero_7 a d hd, zero_mul]
      · rw [mul_assoc, ← mul_assoc (G.π d), band (hab.trans_le hd), mul_zero]
  have factor : ∀ c, G.π c * homogeneousComponentMemV G u n * G.π b =
      G.π c * u * G.π (b - n) * (w * homogeneousComponentMemV G u n * G.π b) := fun c => by
    rw [← C.oneEntry G (b - n) fun d hd => by rw [mul_assoc, off hd, mul_zero]]
    calc G.π c * homogeneousComponentMemV G u n * G.π b
        = G.π c * (u * w) * homogeneousComponentMemV G u n * G.π b := by rw [h.mul_inv, mul_one]
      _ = _ := by noncomm_ring
  have lead := factor (b - n)
  rw [h.diag, hasse_entry C, sub_sub_cancel, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one,
    one_smul] at lead
  rw [← hasse_entry C, factor, mul_assoc _ (G.π (b - n)) (w * _ * _), ← lead]
  noncomm_ring

/-- The `G_a`-action `α ↦ u(α)` with entries `α^{b−a} u_{ab}` (release `genEqAlgebraMap`, `addEqMul_14`). -/
theorem torus_scale (C : CalcFacts) (h : SubAntiAntitoneFlagData G P u w) (α : K) :
    ∃ f : M.toSubmoduleSystem.subalgebraEnd, ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [mul_one, G.supportIdentity a b hab.ne, zero_pow (by omega), zero_smul]
    · simp [h.diag, G.idem]
    · rw [mul_one, G.supportIdentity a b hab.ne', h.up a b hab, smul_zero]
  · refine ⟨G.instMulIdentityCard (fun i => α ^ (-i)) * u * G.instMulIdentityCard fun i => α ^ i, fun a b => ?_⟩
    rw [C.entry]
    rcases lt_or_ge b a with hb | hb
    · rw [h.up a b hb, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem ga_action (C : CalcFacts) (h : SubAntiAntitoneFlagData G P u w) :
    ∃ f : K → M.toSubmoduleSystem.subalgebraEnd, (∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) ∧
      ∀ α β, f (α + β) = f α * f β := by
  choose f hf using torus_scale C h
  refine ⟨f, hf, fun α β => C.extEntries G fun a b => ?_⟩
  have term : ∀ c, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun c => by
    calc _ = G.π a * f α * G.π c * (G.π c * f β * G.π b) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
      _ = _ := by
          rw [hf, hf, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
  have out : ∀ c, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun c hc => by
    rw [term]
    rcases hc with hc | hc
    · rw [h.up a c hc, zero_mul, zero_mul, smul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (G.π c), h.up c b hc, mul_zero, smul_zero]
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero, C.zeroOfEntries G fun c => out c (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rw [C.support G ((Finset.range (m + 1)).image fun l : ℕ => a + l) fun c hc => out c ?_,
    Finset.sum_image fun l _ l' _ e => by simpa using e, add_sub_cancel_left, Int.toNat_natCast, add_pow,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hl)
    have := divided_power C h n a (a + (l + n : ℕ))
    rw [show a + (l + n : ℕ) - n = a + l by omega, add_sub_cancel_left, Ring.choose_natCast] at this
    rw [term, this, smul_smul, add_sub_cancel_left, show a + (l + n : ℕ) - (a + l) = n by omega, Int.toNat_natCast,
      Int.toNat_natCast, Nat.add_sub_cancel_left, Int.cast_natCast, Nat.choose_symm_add]
  · by_contra hc'
    exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)


/-- Inputs of `IdemStabTheory.appBound` beyond the divided-power heart (ours above). -/
structure GraphFacts : Prop where
  /-- a complement `P(i)` of `W_{<i}` at every `i` is the filtration of a second grading `G'` with `W'_{<i} = W_{<i}` -/
  regrade : type_of% @IdemStabTheory.algebraMapMemCardIdentity
  span : type_of% @SubalgebraEndIdemSupportIdentityData_2.existsSpanUniv
  flagImg : type_of% @IdemStabTheory.mulIdentityISupCongrEq
  inv : type_of% @IdemStabTheory.mulEqOne_43
  upZero : type_of% @IdemStabTheory.mulEqZero_20
  upZero' : type_of% @IdemStabTheory.mulEqZero_16
  diag : type_of% @IdemStabTheory.mulIdentity_269
  stabIff : type_of% @SubalgebraEndIdemSupportIdentityData_2.stabIff_2
  stabEntries : type_of% @SubalgebraEndIdemSupportIdentityData_2.stabInProof_6
  ext : type_of% @SubalgebraEndIdemSupportIdentityData_2.fEqG
  stabMul : type_of% @Stab.mul

/-- **`IdemStabTheory.appBound`** (release proof; the divided-power heart `divided_power`, `ga_action` ours). -/
theorem appBound_of (C : CalcFacts) (F : GraphFacts) (G : SubalgebraEndIdemSupportIdentityData_2 M) {P : ℤ → M.Sub Unit}
    (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.valuationStrictBound_2 i))
    (k : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) ≤ P (j - n)) :
    ∃ U u, SubDegLowFlagData G P U u := by
  obtain ⟨G', ge, lt⟩ := F.regrade G anti c
  obtain ⟨u, hu⟩ := F.span G G'.π
  obtain ⟨w, hw⟩ := F.span G' G.π
  have h : SubAntiAntitoneFlagData G P u w := ⟨anti, k, fun i => (F.flagImg lt hu i).trans (ge i),
    F.inv (fun i => (lt i).symm) hw hu, F.inv lt hu hw, fun _ _ => F.upZero lt hu,
    fun _ _ => F.upZero' lt hw, F.diag lt hu⟩
  obtain ⟨f, hf, hadd⟩ := ga_action C h
  choose U hU using fun l : ℕ => F.span G fun j => G.π (j - l) * u
  refine ⟨U, f, F.ext G fun j => ?_, fun i l => F.ext G fun j => ?_, fun α i l => ?_, fun α i j hij => ?_,
    hadd, fun i => ?_, fun T hT hP l => F.stabEntries G fun i j => ?_⟩
  · rw [hU, Nat.cast_zero, sub_zero, h.diag, one_mul]
  · rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (i + l) j with rfl | hj
    · rw [G.idem (i + l), hU, add_sub_cancel_right, G.idem]
    · rw [G.supportIdentity _ _ hj, G.supportIdentity i _ (by omega), zero_mul, zero_mul, mul_zero]
  · rw [hf, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf, h.up i j hij, smul_zero]
  · rw [← h.flag, C.extEntries G (f := f 1) (g := u) fun a b => by rw [hf, one_pow, one_smul]]
  · have hT' := (F.stabIff G' T).2 fun i => by rw [ge, lt]; exact hP i
    rw [mul_assoc, hU, mul_assoc, hu]
    exact F.stabMul (hT i) (F.stabMul (hT _) (F.stabMul (hT' j) (hT j)))

/-- Inputs of `existsStab` beyond `appBound`: the reversed grading `π'_i = π_{−i−1}`. -/
structure RevFacts : Prop where
  revLt : type_of% @IdemStabTheory.leAntisymmISupEq_2
  revGe : type_of% @SubalgebraEndIdemSupportIdentityData_2.leAntisymmISupEq
  revPi : type_of% @IdemStabTheory.subIdentity_104
  revDiag : type_of% @IdemStabTheory.subIdentity_64

/-- **`existsStab`** (release proof, `appBound` ours as `appBound_of`): the unipotents `u = Σ U_l` (from `P` and
`W_{<}`) and `v = Σ V_l` (from `P` and `W_{≥}`, via the reversed grading) with divided powers. -/
theorem existsStab_of (C : CalcFacts) (F : GraphFacts) (R : RevFacts) (G : SubalgebraEndIdemSupportIdentityData_2 M)
    (P : ℤ → M.Sub Unit) (anti : Antitone P) (c₁ : ∀ i, IsCompl (P i) (G.valuationStrictBound_2 i))
    (c₂ : ∀ i, IsCompl (P i) (G.oneLeFinrank (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K 1 1 n)) ≤ P (j - n)) :
    ∃ S : SubalgebraEndUZeroStabData M, S.toSubalgebraEndIdemSupportIdentityData_2 = G ∧
      (∀ i, (G.oneLeFinrank i).subInProof_3 (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, LowOrbitRangeActionData (P i) (G.valuationStrictBound_2 i) T) →
        (∀ i, LowOrbitRangeActionData (P i) (G.oneLeFinrank (-i)) T) → S.DerivationIntermediateFieldCondition T := by
  obtain ⟨U, u, hu⟩ := appBound_of C F G anti c₁ k₁
  obtain ⟨V, v, hv⟩ := appBound_of C F G.evalEqZero_8 anti (fun i => R.revLt G i ▸ c₂ i) fun n j => by
    have : (fun i => stabInProof_2 K (-1) 0 n (-i - 1)) = stabInProof_2 K 1 1 n := funext fun i => by
      simp only [stabInProof_2]
      congr 2
      ring
    rw [R.revDiag, this]
    exact k₂ n j
  have top : ∀ i (l : ℕ), G.evalEqZero_8.π (-(i + l) - 1 + l) = G.π i := fun i l => congrArg G.π (by ring)
  refine ⟨⟨G, U, V, u, v, hu.zero, hv.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_, fun β i j hij => ?_,
    hu.add, hv.add, fun i => ?_⟩, rfl, hu.flag, fun T hT h₁ h₂ => ⟨hT, fun l => ⟨hu.adjoinLeSubmodule T hT h₁ l, ?_⟩⟩⟩
  · simpa only [top, R.revPi] using hv.deg (-(i + l) - 1) l
  · simpa only [top, R.revPi] using hv.low β (-(i + l) - 1) l
  · simpa only [R.revPi] using hv.up β (-i - 1) (-j - 1) (by omega)
  · rw [hu.flag, ← R.revGe, hv.flag]
  · exact hv.adjoinLeSubmodule T (fun i => hT _) (fun i => R.revLt G i ▸ h₂ i) l

end OwnAbc.S07R23Real.Real

/-! ## (E) `SubalgebraEndUZeroStabData.stepLePow`: extension to `SL₂(K)` (Steinberg's presentation) -/
namespace OwnAbc.S07R23Real.Real
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry Matrix

/-- Inputs: Steinberg's presentation of `SL₂` over a field, and the three relation families checked on `(u, v, λ)`. -/
structure ExtendFacts : Prop where
  /-- (Steinberg, rank one) `u, v : K → Γ` additive with `n(t) u(a) n(t)⁻¹ = v(−a/t²)`, `n(t) v(b) n(t)⁻¹ = u(−t²b)`,
  `h(s) h(t) = h(st)` (`n(t) = u(t) v(−t⁻¹) u(t)`, `h(t) = n(t) n(1)⁻¹`) define a homomorphism `SL₂(K) → Γ` -/
  steinberg : type_of% @existsSpecialLinearGroup
  uAdd : type_of% @SubalgebraEndUZeroStabData.addEqMul_49
  vAdd : type_of% @SubalgebraEndUZeroStabData.morGtIdentity_7
  /-- the Weyl element conjugates `u` into `v` (from `join` and rigidity of unipotents fixing the two flags) -/
  weylU : type_of% @SubalgebraEndUZeroStabData.morGtIdentity_17
  weylV : type_of% @SubalgebraEndUZeroStabData.morGtIdentity_13
  /-- `h(t) = λ(t)` with weights `−2i−1` -/
  torus : type_of% @SubalgebraEndUZeroStabData.mulEqTor
  torusMul : type_of% @SubalgebraEndIdemSupportIdentityData_2.torIdentity_3
  hInv : type_of% @ResidueGeometry.mulEqTor

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- **`SubalgebraEndUZeroStabData.idealBound_2`** (release proof, inputs as hypotheses). -/
theorem idealBound2_of (E : ExtendFacts) (S : SubalgebraEndUZeroStabData M) :
    ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleSystem.subalgebraEndˣ,
      (∀ α, ρ (specialLinearGroup_3 α) = S.mvPolynomialEqDet α) ∧ (∀ β, ρ (specialLinearGroup β) = S.morGt β) ∧
      ∀ t : Kˣ, ρ (specialLinearGroup_2 t) = S.toSubalgebraEndIdemSupportIdentityData_2.tor (fun i => -2 * i - 1) t := by
  obtain ⟨ρ, hu, hv⟩ := E.steinberg S.mvPolynomialEqDet S.morGt (E.uAdd S) (E.vAdd S) (fun _ => E.weylU S)
    (fun _ => E.weylV S) fun s hs t ht => by
      have h := E.torusMul S.toSubalgebraEndIdemSupportIdentityData_2 (fun i => -2 * i - 1) (Units.mk0 s hs) (Units.mk0 t ht)
      simpa only [← E.torus S, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, hv, fun t => ?_⟩
  rw [← E.torus S, ← E.hInv]
  simp only [addLeMax_2, map_mul, map_inv, hu, hv]

/-- **`SubalgebraEndUZeroStabData.stepLePow`** (release proof): the `B`- and `B⁻`-data extend to `SL₂(K)`. -/
theorem stepLePowSL_of (E : ExtendFacts) (S : SubalgebraEndUZeroStabData M) :
    ∃ S' : SpecialLinearGroupSubalgebraEndOne M, S'.toSubalgebraEndUZeroStabData = S := by
  obtain ⟨ρ, hu, hv, ht⟩ := idealBound2_of E S
  exact ⟨⟨S, ρ, fun α => congrArg _ (hu α), fun β => congrArg _ (hv β), fun t => congrArg _ (ht t)⟩, rfl⟩

end OwnAbc.S07R23Real.Real

/-! ## (I) integrality: the place condition at every Frobenius power gives the divided-power transversality -/
namespace OwnAbc.S07R23Real.Real
open Filter Topology
open scoped BigOperators NNReal
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction OwnAbc.S07R23Real.Bin

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- Inputs of `valLeNotInPrime` (the window computation): the section calculus of the 3-point modification. -/
structure WindowFacts : Prop where
  /-- on the slabs `H ∈ [−N, N)`, a diagonal operator agrees with a coefficient functional `Σ b_j f_j` modulo the
  small space `notInPrime` as soon as each `f_j` lies in the slab's upper part, its `L'`-part, or has `b_j = c(H)` -/
  slab : type_of% @SubAddChooseEqTheory.sumMemNotInPrime
  valMem : type_of% @SubAddChooseEqTheory.valIffSum
  secMem : type_of% @SubAddChooseEqTheory.subIff_18
  mono : type_of% @SubAddChooseEqTheory.hALe

/-- **`SubAddChooseEqTheory.valLeNotInPrime`** (release proof; the Lucas window identity `Bin.window` ours): on a value
`Σ f_i` at `t = 1` of a section of degree `2R + d`, the divided-power operator `C(−H−1, n)` acts — modulo `notInPrime` —
as the Hasse coefficient of order `p^q n`, which lowers the step at `1` by `p^q n`. -/
theorem valLeNotInPrime_of (Wf : WindowFacts) (p : ℕ) [Fact p.Prime] [CharP K p] (T : ComplIsComplStepRevData M)
    (G : SubalgebraEndIdemSupportIdentityData_2 M) {I : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}
    (h₁ : ∀ i, G.valuationStrictBound_2 i ≤ I i) (h₂ : ∀ i, I i ≤ G.valuationStrictBound_2 (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (hge : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.oneLeFinrank (H + 1))
    (hI : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ I H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ notInPrime G I N := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hy⟩ := Wf.valMem.1 (show y () ∈ analyticAtIdentity _ from hy)
  obtain ⟨hf, hco⟩ := Wf.secMem.1 hf
  have slab : (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)).1 (∑ i, f i) - co (p ^ q * n) f ∈
      analyticAtIdentity (notInPrime G I N) := by
    refine Wf.slab G h₁ h₂ fun H hH i => ?_
    have hR' : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by exact_mod_cast hR
    rcases le_or_gt ((p ^ q : ℕ) * (H + 1) : ℤ) (T.R - i) with hi | hi
    · exact .inl (Wf.mono ((T.x₀.anti (by exact_mod_cast hi)).trans (hge H hH)) (hf i).1)
    rcases le_or_gt (T.R - i + d : ℤ) ((p ^ q : ℕ) * H + W) with hi' | hi'
    · refine .inr (.inl (Wf.mono ((T.x'.anti ?_).trans (hI H hH)) (hf i).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - (2 * T.R + d - 1 - i : ℕ) := by have := i.2; omega
      exact_mod_cast this
    · have : (d : ℤ) ≤ W := by exact_mod_cast hd
      exact .inr (.inr (window K p hn (by linarith) (by linarith)))
  have := add_mem (Wf.mono (le_sup_left (b := notInPrime G I N)) (hco (p ^ q * n))) (Wf.mono le_sup_right slab)
  rwa [add_sub_cancel, hy] at this

end OwnAbc.S07R23Real.Real

namespace OwnAbc.S07R23Real.Real
open Filter Topology
open scoped BigOperators NNReal
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction OwnAbc.S07R23Real.Bin

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- Inputs of `relLeLab` beyond the window computation. -/
structure DefectFacts : Prop where
  /-- (Riemann–Roch for the 3-point modification + pigeonhole) the radius defect between `x₁` and the fibre at `q`
  bounds `W²·(rank P − rank Val)` on some window of length `W` -/
  defect : type_of% @SubAddChooseEqTheory.ComplIsComplStepRevData.scalarColumnImageStrictBound
  valLe : type_of% @SubAddChooseEqTheory.valBound
  relCard : type_of% @SubAddChooseEqTheory.relLeCard
  truncLe : type_of% @SubAddChooseEqTheory.zIdentityLeStep
  leTrunc : type_of% @SubAddChooseEqTheory.stepLeZIdentity
  scaleStep : type_of% @L2Filtration.stepBoundInProof.{0}
  shiftStep : type_of% @L2Filtration.natAbsEqStep.{0}
  imgMono : type_of% @SubmoduleSystem.Sub.monotoneLLe.{0}
  relL : type_of% @RealValuedLattice.relBound_3.{0}
  relR : type_of% @RealValuedLattice.relBound.{0}

/-- **`SubringGenEvalCanData.relLeLab`** (release proof; `valLeNotInPrime` ours as `valLeNotInPrime_of`). -/
theorem relLeLab_of (Wf : WindowFacts) (Df : DefectFacts) (S : SubringGenEvalCanData M) (p : ℕ) [Fact p.Prime]
    [CharP K p] [Infinite K] {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ}
    (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h) (hW : (W : ℝ) = Λ * θ) (hW0 : 0 < W) (hWLePow : W ≤ p ^ q) (hn : n < p ^ J)
    (hR : R = p ^ q * (p ^ J * k)) (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R)
    {v : K × K} (hv : v ≠ 0) :
    RealValuedLattice.rel ((S.L₁.step β).subInProof_3 (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - θ)) ≤
      (radius (S.lab hΛ R).x₁ ^ 2 - radius ((S.lab hΛ R).valuationLePow_3.saturatedFiltration.fiber v) ^ 2) / 2 / W ^ 2 +
        rank (notInPrime S.G (S.idealMvPolynomial_2 θ) N) := by
  have hΛ0 : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΛ)
  have hθ0 : 0 ≤ θ := (mul_nonneg_iff_of_pos_left hΛ0).1 (hW ▸ W.cast_nonneg)
  have hθh : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast hWLePow) hΛ0
  have hq0 : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast hW0.trans_le hWLePow
  have hWq : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast hWLePow
  obtain ⟨hβ₁, hβ₂⟩ := abs_le.1 (le_refl |⌊Λ * β⌋|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - ⌊Λ * β⌋ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  set T := S.lab hΛ R with hT
  obtain ⟨a, ha, u, hu, hcol⟩ := Df.defect T hv (s₀ := s₀) hW0 (show _ ≤ 4 * R by omega)
  set l : ℤ := T.R - (s₀ + a : ℕ) with hl
  have hl' : l = ⌊Λ * β⌋ - a := by rw [hl, Nat.cast_add, hs₀, show T.R = R from rfl]; ring
  have main := valLeNotInPrime_of Wf p T S.G (I := S.idealMvPolynomial_2 θ) (N := N) (W := W)
    (fun i => (S.lt i).le.trans (S.L'.anti (by linarith)))
    (fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge) hn hR
    (fun H hH => ?_) (fun H hH => ?_) (Nat.succ_le_of_lt hu) l
  · have low : S.L₁.step β ≤ T.P l := by
      refine le_trans ?_ (Df.leTrunc (Λ • S.L₁) (by omega))
      rw [Df.scaleStep hΛ]
      refine S.L₁.anti ((div_le_iff₀' hΛ0).2 (le_trans ?_ (Int.floor_le _)))
      exact_mod_cast (by omega : l ≤ ⌊Λ * β⌋)
    have high : T.P (l - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
      refine (Df.truncLe (Λ • S.L₁) (by omega)).trans ?_
      rw [Df.scaleStep hΛ]
      refine S.L₁.anti ((le_div_iff₀' hΛ0).2 ?_)
      have : ((⌊Λ * β⌋ + 1 - W : ℤ) : ℝ) ≤ l := by exact_mod_cast (by omega : ⌊Λ * β⌋ + 1 - W ≤ l)
      have := Int.lt_floor_add_one (Λ * β)
      rw [Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hQ]
      push_cast at *
      linarith
    refine (Df.relL (Df.imgMono _ low) _).trans ((Df.relR _ high).trans
      ((Df.relCard _ (Df.valLe _ _) main).trans (add_le_add ?_ le_rfl)))
    exact (le_div_iff₀' (by positivity)).2 hcol
  · have hH := Finset.mem_Ico.1 hH
    refine (Df.truncLe (Λ • S.L₀) (by nlinarith)).trans (le_of_eq ?_)
    rw [Df.scaleStep hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  · have hH := Finset.mem_Ico.1 hH
    refine (Df.truncLe _ (by nlinarith)).trans (le_of_eq ?_)
    rw [Df.shiftStep, Df.scaleStep hΛ, SubringGenEvalCanData.idealMvPolynomial_2, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, hQ, hW]
    congr 1
    field_simp
    simp

/-- Inputs of `relLeNotInPrime`: the defect is `O(Λ)` at scale `Λ` when the place condition holds there. -/
structure ScaleFacts : Prop where
  defectLin : type_of% @SubAddChooseEqTheory.SubringGenEvalCanData.labLeMul

/-- **`SubringGenEvalCanData.relLeNotInPrime`** (release proof): read the window identity at the Frobenius scale
`Λ = p^{j+a+b}`, `b → ∞`: the defect term `E·Λ/W² = E p^{j+a}/p^b` vanishes. -/
theorem relLeNotInPrime_of (Wf : WindowFacts) (Df : DefectFacts) (Sf : ScaleFacts) (S : SubringGenEvalCanData M)
    (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (hv : v ≠ 0)
    (hfix : ∀ e, S.DistCondition v ((p : ℝ≥0) ^ e)) (n a : ℕ) (β : ℝ) (N : ℤ) :
    RealValuedLattice.rel ((S.L₁.step β).subInProof_3 (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ rank (notInPrime S.G (S.idealMvPolynomial_2 (1 / p ^ (j + a))) N) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨E, hE⟩ := Sf.defectLin S v
  have lim : Tendsto (fun b : ℕ => E * p ^ (j + a) / (p : ℝ) ^ b +
      rank (notInPrime S.G (S.idealMvPolynomial_2 (1 / p ^ (j + a))) N)) atTop (𝓝 (0 + _)) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop _).add_const _
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun b => ?_
  have hΛ : (p : ℝ≥0) ^ (j + a + b) ≠ 0 := by positivity
  have mul : Tendsto (fun k : ℕ => p ^ (a + b) * (p ^ n * k)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by positivity)).const_mul_atTop' (by positivity)
  have int : ∀ c : ℤ, ∀ᶠ R : ℕ in atTop, c ≤ R := fun c => tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨k, hk, hN, hβ⟩ := (mul.eventually ((hE _ hΛ (one_le_pow₀ (by exact_mod_cast hp.le)) (hfix _)).and
    ((int ((p ^ (a + b) : ℕ) * N)).and (int (|⌊((p : ℝ≥0) ^ (j + a + b) : ℝ≥0) * β⌋| + 2 * (p ^ b : ℕ) +
      (p ^ (a + b) * n : ℕ)))))).exists
  refine (relLeLab_of Wf Df S p hΛ (θ := 1 / p ^ (j + a)) ?_ ?_ (by positivity) (Nat.pow_le_pow_right hp.le (by omega))
    (Nat.lt_pow_self hp) rfl hN hβ hv).trans (add_le_add ?_ le_rfl)
  · rw [hh]; push_cast; field_simp; ring
  · push_cast; field_simp; ring
  · refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    push_cast; field_simp; ring

/-- Inputs of `SubringGenEvalCanData.stepBoundInProof_2` beyond `relLeNotInPrime`. -/
structure SmallFacts : Prop where
  /-- atomlessness of `L₀`: the slab-mismatch space `notInPrime` has small rank for small `θ` -/
  small : type_of% @SubAddChooseEqTheory.SubringGenEvalCanData.notInPrimeBound_2
  relLe : type_of% @RealValuedLattice.aLeB.{0}
  relR : type_of% @RealValuedLattice.relBound.{0}

/-- **`SubringGenEvalCanData.stepBoundInProof_2`** (release proof): the divided-power operator `C(−i−1, n)` lowers the
filtration at `1` by `n h` exactly (`θ → 0` and `ε → 0`). -/
theorem stepBoundGen_of (Wf : WindowFacts) (Df : DefectFacts) (Sf : ScaleFacts) (Af : SmallFacts)
    (S : SubringGenEvalCanData M) (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] {j : ℕ} (hh : S.h = 1 / p ^ j)
    (ha : ∀ a, S.L₀.rankMeasure {a} = 0) {v : K × K} (hv : v ≠ 0) (hfix : ∀ e, S.DistCondition v ((p : ℝ≥0) ^ e))
    (n : ℕ) (β : ℝ) :
    (S.L₁.step β).subInProof_3 (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun a => Nat.le_add_left a j) tendsto_id)).const_div_atTop 1
  rw [S.L₁.left (β - n * S.h)]
  refine le_iInf₂ fun γ hγ => Af.relLe (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Af.small S (by rw [hh]; positivity) ha hε
  obtain ⟨a, h₁, h₂⟩ := ((lim.eventually hN).and (lim.eventually_le_const (sub_pos.2 (Set.mem_Iio.1 hγ)))).exists
  rw [zero_add]
  exact (Af.relR _ (S.L₁.anti (by linarith))).trans
    ((relLeNotInPrime_of Wf Df Sf S p hh hv hfix n a β N).trans (h₁ (by positivity)))

end OwnAbc.S07R23Real.Real

/-! ## (R) the realisation `stepEqOnePoint`, every leaf opened one or more layers -/
namespace OwnAbc.S07R23Real.Real
open Filter Topology
open scoped BigOperators NNReal
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open OnePointFlagTheory OwnAbc.S07R23Real.Bin

theorem emb_zero {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] :
    onePointEmbedding (K := K) p (0 : ZMod p) = (0 : K) :=
  congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))

theorem emb_one {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] :
    onePointEmbedding (K := K) p (1 : ZMod p) = (1 : K) :=
  congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))

/-- The flag-level inputs of the realisation (apartment of two opposite filtrations; the place condition read as a
3-point fibre bound; complements and stability transfer between opposite filtrations). -/
structure FlagFacts : Prop where
  grading : type_of% @existsStepStab
  placeFibre : type_of% @SubAddChooseEqTheory.distBound_21
  complStep : type_of% @FiniteMassSubmoduleSystem.isComplStep.{0}
  oppSteps : type_of% @L2Filtration.IsOpposite.sEqStep_2.{0}
  oppCompl : type_of% @L2Filtration.IsOpposite.isComplLinearMap.{0}
  cancelSymm : type_of% @L2Filtration.PairingsCancelAt.symm.{0}

/-- All inputs of the realisation after round 23. -/
structure RealFacts : Prop where
  flag : FlagFacts
  diag : DiagFacts
  calc' : CalcFacts
  graph : GraphFacts
  rev : RevFacts
  extend : ExtendFacts
  window : WindowFacts
  defect : DefectFacts
  scale : ScaleFacts
  small : SmallFacts

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

/-- **`OnePointTopPlaceData.stepBoundInProof_2`** (release proof; `SubringGenEvalCanData.stepBoundInProof_2` ours as
`stepBoundGen_of`): the place condition at every Frobenius power makes `C(−i−1, n)` lower `L(1)` by `n/p^j`. -/
theorem stepBoundTop_of (Fl : FlagFacts) (Wf : WindowFacts) (Df : DefectFacts) (Sf : ScaleFacts) (Af : SmallFacts)
    {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (ha : OnePointCondition_2 p L) (j : ℕ)
    (G : SubalgebraEndIdemSupportIdentityData_2 M)
    (hG : ∀ i : ℤ, G.oneLeFinrank i = (L (0 : K)).step (i / p ^ j) ∧
      G.valuationStrictBound_2 i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) ≤
      (L (1 : K)).step (β - n / p ^ j) := by
  have top : L2Filtration.IsOpposite (L (0 : K)) (L OnePoint.infty) :=
    emb_zero (K := K) (p := p) ▸ hL.topInProof (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have ha₀ : ∀ a, (L (0 : K)).rankMeasure {a} = 0 := emb_zero (K := K) (p := p) ▸ ha (0 : ZMod p)
  let S : SubAddChooseEqTheory.SubringGenEvalCanData M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => Fl.complStep top (ha₀ a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact stepBoundGen_of Wf Df Sf Af S p rfl ha₀ (v := (1, 1)) (by simp) (Fl.placeFibre p hL) n β

/-- **`OnePointFlagTheory.stepEqOnePoint`** (release proof, every leaf opened): an atomless top-place family is, at
scale `p^{-j}`, the weight-filtration family of an `SL₂(K)`-representation on `{0, 1, ∞}`. -/
theorem stepEqOnePoint_of (F : RealFacts) {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L)
    (ha : OnePointCondition_2 p L) (j : ℕ) :
    ∃ S : SpecialLinearGroupSubalgebraEndOne M,
      (∀ y, OnePointInftyCondition L y → ∀ a, S.DerivationIntermediateFieldCondition (y.step a)) ∧
      (∀ i : ℤ, S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i).subInProof_3 (S.u 1) =
        (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 i =
        (L OnePoint.infty).step (-(i / p ^ j)) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have o₀ : L2Filtration.IsOpposite (L (0 : K)) (L OnePoint.infty) :=
    emb_zero (K := K) (p := p) ▸ hL.topInProof (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ : L2Filtration.IsOpposite (L (1 : K)) (L OnePoint.infty) :=
    emb_one (K := K) (p := p) ▸ hL.topInProof (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₂ : L2Filtration.IsOpposite (L (1 : K)) (L (0 : K)) :=
    emb_one (K := K) (p := p) ▸ emb_zero (K := K) (p := p) ▸ hL.topInProof (1 : ZMod p) (0 : ZMod p) (by simp)
  have a₀ : ∀ a, (L (0 : K)).rankMeasure {a} = 0 := emb_zero (K := K) (p := p) ▸ ha (0 : ZMod p)
  have a₁ : ∀ a, (L (1 : K)).rankMeasure {a} = 0 := emb_one (K := K) (p := p) ▸ ha (1 : ZMod p)
  obtain ⟨G, ge, lt, stab⟩ := F.flag.grading o₀ (inv_pos.2 pos)
  simp only [← div_eq_mul_inv, a₀, forall_const] at ge lt
  have ge' : ∀ i : ℤ, G.oneLeFinrank (-i) = (L (0 : K)).step (-(i / p ^ j)) := fun i => by
    rw [ge, Int.cast_neg, neg_div]
  let P : ℤ → OneCoordSub M := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := fun i i' h => (L (1 : K)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)
  obtain ⟨k₁, k₂⟩ := subBound24_of F.diag G P anti fun n i => by
    simpa only [P, Int.cast_sub, Int.cast_natCast, sub_div] using
      stepBoundTop_of F.flag F.window F.defect F.scale F.small hL ha j G (fun i => ⟨ge i, lt i⟩) n (i / p ^ j)
  obtain ⟨S, rfl, flag, stab'⟩ := existsStab_of F.calc' F.graph F.rev G P anti
    (fun i => lt i ▸ F.flag.oppCompl o₁ (a₁ _)) (fun i => ge' i ▸ F.flag.oppCompl o₂ (a₁ _)) k₁ k₂
  obtain ⟨S, rfl⟩ := stepLePowSL_of F.extend S
  refine ⟨S, fun y hy a => stab' _ (stab _ (hy.2.1 a)) (fun i => ?_) fun i => ?_, ge, flag, lt⟩
  · rw [lt]
    exact (F.flag.oppSteps o₁ _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge']
    exact (F.flag.oppSteps o₂ _).1 (F.flag.cancelSymm (hy.1 a)) _ (a₁ _)

end OwnAbc.S07R23Real.Real

/-! ## Plugs (every field explicit) and drop-ins -/
namespace OwnAbc.S07R23Real.Plug
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open OnePointFlagTheory OwnAbc.S07R23Real.Real

theorem diagFacts : DiagFacts :=
  { dAdd := @SubalgebraEndIdemSupportIdentityData_2.addIdentity_109
    dMul := @SubalgebraEndIdemSupportIdentityData_2.mulIdentity_91
    dOne := @SubalgebraEndIdemSupportIdentityData_2.oneIdentity_22
    dSmul := @SubalgebraEndIdemSupportIdentityData_2.smulMulAssocMulIdentityEq }

theorem calcFacts : CalcFacts :=
  { entry := @IdemStabTheory.mulIdentity_164
    diagStab := @IdemStabTheory.stabInProof_8
    sumLe := @SubmoduleSystem.Sub.sumLeB
    comp := @SubmoduleSystem.Sub.mulIdentity_15
    monoImg := @SubmoduleSystem.Sub.monotoneLLe
    oneImg := @SubmoduleSystem.Sub.aIdentity_4
    belowZero := @IdemStabTheory.mulEqZero_14
    imgMul := @ResidueGeometry.mulIdentity_48
    pieceLe := @SubalgebraEndIdemSupportIdentityData_2.leISupOfLeLe
    zeroOfEntries := @IdemStabTheory.mulEqZero_7
    oneEntry := @IdemStabTheory.mulIdentity_167
    support := @IdemStabTheory.mulEqSupport
    extEntries := @IdemStabTheory.fEqG_3 }

theorem graphFacts : GraphFacts :=
  { regrade := @IdemStabTheory.algebraMapMemCardIdentity
    span := @SubalgebraEndIdemSupportIdentityData_2.existsSpanUniv
    flagImg := @IdemStabTheory.mulIdentityISupCongrEq
    inv := @IdemStabTheory.mulEqOne_43
    upZero := @IdemStabTheory.mulEqZero_20
    upZero' := @IdemStabTheory.mulEqZero_16
    diag := @IdemStabTheory.mulIdentity_269
    stabIff := @SubalgebraEndIdemSupportIdentityData_2.stabIff_2
    stabEntries := @SubalgebraEndIdemSupportIdentityData_2.stabInProof_6
    ext := @SubalgebraEndIdemSupportIdentityData_2.fEqG
    stabMul := @Stab.mul }

theorem revFacts : RevFacts :=
  { revLt := @IdemStabTheory.leAntisymmISupEq_2
    revGe := @SubalgebraEndIdemSupportIdentityData_2.leAntisymmISupEq
    revPi := @IdemStabTheory.subIdentity_104
    revDiag := @IdemStabTheory.subIdentity_64 }

theorem extendFacts : ExtendFacts :=
  { steinberg := @existsSpecialLinearGroup
    uAdd := @SubalgebraEndUZeroStabData.addEqMul_49
    vAdd := @SubalgebraEndUZeroStabData.morGtIdentity_7
    weylU := @SubalgebraEndUZeroStabData.morGtIdentity_17
    weylV := @SubalgebraEndUZeroStabData.morGtIdentity_13
    torus := @SubalgebraEndUZeroStabData.mulEqTor
    torusMul := @SubalgebraEndIdemSupportIdentityData_2.torIdentity_3
    hInv := @ResidueGeometry.mulEqTor }

theorem windowFacts : WindowFacts :=
  { slab := @SubAddChooseEqTheory.sumMemNotInPrime
    valMem := @SubAddChooseEqTheory.valIffSum
    secMem := @SubAddChooseEqTheory.subIff_18
    mono := @SubAddChooseEqTheory.hALe }

theorem defectFacts : DefectFacts :=
  { defect := @SubAddChooseEqTheory.ComplIsComplStepRevData.scalarColumnImageStrictBound
    valLe := @SubAddChooseEqTheory.valBound
    relCard := @SubAddChooseEqTheory.relLeCard
    truncLe := @SubAddChooseEqTheory.zIdentityLeStep
    leTrunc := @SubAddChooseEqTheory.stepLeZIdentity
    scaleStep := @L2Filtration.stepBoundInProof
    shiftStep := @L2Filtration.natAbsEqStep
    imgMono := @SubmoduleSystem.Sub.monotoneLLe
    relL := @RealValuedLattice.relBound_3
    relR := @RealValuedLattice.relBound }

theorem scaleFacts : ScaleFacts := { defectLin := @SubAddChooseEqTheory.SubringGenEvalCanData.labLeMul }

theorem smallFacts : SmallFacts :=
  { small := @SubAddChooseEqTheory.SubringGenEvalCanData.notInPrimeBound_2
    relLe := @RealValuedLattice.aLeB
    relR := @RealValuedLattice.relBound }

theorem flagFacts : FlagFacts :=
  { grading := @existsStepStab
    placeFibre := @SubAddChooseEqTheory.distBound_21
    complStep := @FiniteMassSubmoduleSystem.isComplStep
    oppSteps := @L2Filtration.IsOpposite.sEqStep_2
    oppCompl := @L2Filtration.IsOpposite.isComplLinearMap
    cancelSymm := @L2Filtration.PairingsCancelAt.symm }

theorem realFacts : RealFacts :=
  { flag := flagFacts, diag := diagFacts, calc' := calcFacts, graph := graphFacts, rev := revFacts,
    extend := extendFacts, window := windowFacts, defect := defectFacts, scale := scaleFacts, small := smallFacts }

theorem subBound24' : type_of% @subBound_24 := @fun _ _ _ G P anti h => subBound24_of diagFacts G P anti h

theorem appBound' : type_of% @IdemStabTheory.appBound :=
  @fun _ _ _ G _ anti c k => appBound_of calcFacts graphFacts G anti c k

theorem existsStab' : type_of% @existsStab :=
  @fun _ _ _ G P anti c₁ c₂ k₁ k₂ => existsStab_of calcFacts graphFacts revFacts G P anti c₁ c₂ k₁ k₂

theorem idealBound2' : type_of% @SubalgebraEndUZeroStabData.idealBound_2 :=
  @fun _ _ _ S => idealBound2_of extendFacts S

theorem stepLePowSL' : type_of% @SubalgebraEndUZeroStabData.stepLePow :=
  @fun _ _ _ S => stepLePowSL_of extendFacts S

theorem powIdentity320' : type_of% @SubAddChooseEqTheory.powIdentity_320 :=
  @fun K _ p _ _ _ _ _ _ _ hn _ h₁ h₂ => OwnAbc.S07R23Real.Bin.window K p hn h₁ h₂

theorem valLeNotInPrime' : type_of% @SubAddChooseEqTheory.valLeNotInPrime :=
  @fun _ _ _ p _ _ T G _ _ _ _ _ _ _ h₁ h₂ hn hR hge hI _ hd l =>
    valLeNotInPrime_of windowFacts p T G h₁ h₂ hn hR hge hI hd l

theorem relLeLab' : type_of% @SubAddChooseEqTheory.SubringGenEvalCanData.relLeLab :=
  @fun _ _ _ S p _ _ _ _ hΛ _ _ _ _ _ _ _ _ _ hQ hW h0 hWp hn hR hN hβ _ hv =>
    relLeLab_of windowFacts defectFacts S p hΛ hQ hW h0 hWp hn hR hN hβ hv

theorem relLeNotInPrime' : type_of% @SubAddChooseEqTheory.SubringGenEvalCanData.relLeNotInPrime :=
  @fun _ _ _ S _ p _ _ _ hh _ hv hfix n a β N =>
    relLeNotInPrime_of windowFacts defectFacts scaleFacts S p hh hv hfix n a β N

theorem stepBoundGen' : type_of% @SubAddChooseEqTheory.SubringGenEvalCanData.stepBoundInProof_2 :=
  @fun _ _ _ S _ p _ _ _ hh ha _ hv hfix n β =>
    stepBoundGen_of windowFacts defectFacts scaleFacts smallFacts S p hh ha hv hfix n β

theorem stepBoundTop' : type_of% @OnePointTopPlaceData.stepBoundInProof_2 :=
  @fun _ _ _ p _ _ _ _ _ hL ha j G hG n β =>
    stepBoundTop_of flagFacts windowFacts defectFacts scaleFacts smallFacts hL ha j G hG n β

/-- Drop-in for `OnePointFlagTheory.stepEqOnePoint` (every leaf opened, release leaves in the Facts). -/
theorem stepEqOnePoint' : type_of% @OnePointFlagTheory.stepEqOnePoint :=
  @fun _ _ _ p _ _ _ _ _ hL ha j => stepEqOnePoint_of (p := p) realFacts hL ha j

end OwnAbc.S07R23Real.Plug

/-! ## Audit (runs M0–M3 recorded in `audit-output.txt`; uncomment to rerun) -/
-- (M0) #r23_deps OnePointFlagTheory.stepEqOnePoint | massSubgroupZMod   (and each leaf, see audit-output.txt)
-- (M1/M2) #r23_direct2 <every *_of>;  #r23_p <*_of and drop-ins>;  #r23_block massSubgroupZMod | <residual leaves>
-- (M2) #r23 OnePointFlagTheory.stepEqOnePoint hLMonoFibreGt LiftingModel.castGtNeSec with <12 drop-ins> block bundle watch
-- (M3) #r23_block massSubgroupZMod | <drop-ins and release counterparts>

#check @OwnAbc.S07R23Real.Bin.lucas_int
#check @OwnAbc.S07R23Real.Bin.window
#check @OwnAbc.S07R23Real.Real.subBound24_of
#check @OwnAbc.S07R23Real.Real.divided_power
#check @OwnAbc.S07R23Real.Real.ga_action
#check @OwnAbc.S07R23Real.Real.appBound_of
#check @OwnAbc.S07R23Real.Real.existsStab_of
#check @OwnAbc.S07R23Real.Real.idealBound2_of
#check @OwnAbc.S07R23Real.Real.stepLePowSL_of
#check @OwnAbc.S07R23Real.Real.valLeNotInPrime_of
#check @OwnAbc.S07R23Real.Real.relLeLab_of
#check @OwnAbc.S07R23Real.Real.relLeNotInPrime_of
#check @OwnAbc.S07R23Real.Real.stepBoundGen_of
#check @OwnAbc.S07R23Real.Real.stepBoundTop_of
#check @OwnAbc.S07R23Real.Real.stepEqOnePoint_of
#print axioms OwnAbc.S07R23Real.Plug.stepEqOnePoint'
#print axioms OwnAbc.S07R23Real.Bin.window
