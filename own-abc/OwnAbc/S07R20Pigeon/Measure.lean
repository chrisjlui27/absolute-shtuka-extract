import OwnAbc.Audit
import P.AbcPolynomialMethod.TowerConstants.ArithmeticPrimeCondition

/-!
# Step 7 round 20 (b), measurement in round 18's state (G)

This file copies `S07R18Bundle/Bundle.lean` (tools `#b18…`, round 3's drop-ins `R3`, round 18's `Ren`, `Cons`, `BoxDeg`;
only `OwnAbc.Audit` and release modules may be imported) and then `Pigeon.lean`'s section (b) and its plugs, to measure
`locCastNonneg`, `levelLevelCondition`, `distLeLogFinrank` and `fieldIdentity_11` with round 3's drop-ins (state (D)) and
round 18's (G). Outputs in `audit-output.txt` (run M).
-/
/-!
# Step 7 round 18: the 10-part bundle `PrimesStepTheory.sumCongrMatrixBound` and the renaming readers of `leRflHyPrimes`

Plain math: `research/step7-core/round18/bundle-memo.md`.

Structure (imports: release modules and `OwnAbc.Audit` only):
* `Tools`: closure measurement with substitution, blocking and *projection-aware* bundles (a projection
  `S.fᵢ b` of a bundle `b := ⟨f₁, …⟩` walks only `fᵢ`; memoized on subterms, unlike round 3's `usedP`), strict check;
* `R3`: round 3's `S07R3Level/Level.lean` mathematics, copied verbatim (namespace renamed), for its drop-ins;
* `Ren`: the three renaming-bundle parts that read `leRflHyPrimes` (`subgroupEquiv_16`, `logBoundLtOfLtOfLe`, `hyHB_3`)
  with only bundle parts 4 (`ScalarColumnImageDistCondition`) and 32 (`SubgroupEquivSupportMonomial_2`) as hypotheses;
* new round-18 layers and the audit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section ToolsSec
open Lean Meta Elab Command

namespace OwnAbc.S07R18Bundle.Tools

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

end OwnAbc.S07R18Bundle.Tools

open OwnAbc.S07R18Bundle.Tools in
syntax b18Pair := ident " => " ident

open OwnAbc.S07R18Bundle.Tools in
/-- `#b18[!] targets with a => a', … block b … bundle B … watch x … [add r …]`: (`add`: extra roots, the parts
of a blocked bundle that the target reads) for each target, the closure (substituted, blocked,
projection-aware through the `bundle`s), its size beyond the target's statement vocabulary, the readers of each bundle
with the fields they read, and (with `!`) how many of the beyond-vocabulary theorems each direct constituent of the
target's proof reaches (private helpers expanded one level). Substitutions are type-checked (`isDefEq`). -/
elab "#b18" att:("!")? ppSpace ts:ident* " with " ps:b18Pair,* " block " bs:ident* " bundle " bus:ident*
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

open OwnAbc.S07R18Bundle.Tools in
/-- `#b18_p c …`: plain closure / beyond vocabulary, with the first beyond-vocabulary names. -/
elab "#b18_p " ts:ident* : command => do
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

/-- `#b18_direct2 c …`: release theorems cited directly by the local closure of `c` (strict check of round 17:
equation lemmas, projections, instances and internal names skipped). Ours = the empty list. -/
elab "#b18_direct2 " ids:ident* : command => do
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

end ToolsSec

/-! ## 1. The prime-set calculus (copied from round 1's `OwnAbc.S07Degree.PrimeSets`, which we cannot import) -/

open ArithmeticProofFramework ExplicitBounds

namespace OwnAbc.S07R18Bundle.R3

theorem ps_mono : PrimesCondition_5 := by
  intro A d n S m m' q q' h hm hq
  obtain ⟨B, hB, hBq⟩ := h
  exact ⟨B, le_trans hB hm, fun P hP hPB => hq P hP (hBq P hP hPB)⟩

theorem ps_and2 : PrimesCondition_7 := by
  intro A d n S m m' q q' h h'
  obtain ⟨B, hB, hBq⟩ := h
  obtain ⟨B', hB', hBq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hPB => ⟨hBq P hP fun h => hPB (Finset.mem_union_left _ h),
    hBq' P hP fun h => hPB (Finset.mem_union_right _ h)⟩⟩
  have : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le B B'
  linarith

/-- `2^(number of distinct prime factors of N) ≤ N` for `N ≠ 0`. -/
theorem two_pow_card_primeFactors_le {N : ℕ} (hN : N ≠ 0) : 2 ^ N.primeFactors.card ≤ N := by
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  exact le_trans h1 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N))

theorem ps_divisors : ExpIsUnitCondition_2 := by
  intro A d n S u T hu hT
  classical
  set B := S.idealNeZero.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u
  refine ⟨B, ?_, fun P hP hPB => ?_⟩
  · have hN : u.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hu
    have hBω : B.card ≤ u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_) ?_
      · have hd := (Finset.mem_filter.1 hP).2
        exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 hd, hN⟩
      · intro P _ P' _ h
        exact Subtype.ext h
    have hpow : (2 : ℝ) ^ B.card ≤ |(u : ℝ)| := by
      have h1 : 2 ^ B.card ≤ u.natAbs := le_trans (Nat.pow_le_pow_right (by norm_num) hBω)
        (two_pow_card_primeFactors_le hN)
      have h2 : ((2 ^ B.card : ℕ) : ℝ) ≤ (u.natAbs : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_natAbs] at h2
      push_cast at h2
      simpa [Int.cast_abs] using h2
    have hlog : (B.card : ℝ) * Real.log 2 ≤ T := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ B.card := by positivity
      have := Real.log_le_log hpos (le_trans hpow hT)
      rw [Real.log_pow, Real.log_exp] at this
      exact this
    have hl2 := Real.log_two_gt_d9
    have hc0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    nlinarith
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => hPB (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    have hpr : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
    have hcop : IsCoprime ((P : ℕ) : ℤ) u := (Irreducible.coprime_iff_not_dvd hpr.irreducible).2 hnd
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact hcop.pow_left

/-! ## 2. The two heavy parts of the residue-geometry bundle, without the window bundle

`leRfl_26` (shear `v_α ↦ β v_α + χ v_γ` of a uniform frame stays uniform, at extra exceptional cost `2T` where
`|β| ≤ e^T`) and `leRflCast` (integer-matrix image of a uniform frame) destructure `maxConditionCardCondition` for
`mono`, `and2` (and `divisors`) only. Here those are the round-1 lemmas; the one genuinely used fact about residue
distributions (the per-prime statement: a unit shear / a surjective linear image of a uniform residue law is
uniform) is an explicit hypothesis. -/

open ExplicitBounds.SubalgebraDifferentiableOnCondition in
theorem leRfl26_of (hcu : NeZeroSubmoduleCondition_22) : SubmoduleExpCondition_9 := by
  intro A d n S σ _ _ Z p m α γ β χ T hZImpl hαγ hβ hT
  refine ps_mono S _ _ _ _ (ps_and2 S _ _ _ _ hZImpl (ps_divisors S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, hcu _ Z E p α γ β χ hE hαγ hu⟩

open ExplicitBounds.SubalgebraDifferentiableOnCondition in
theorem leRflCast_of (hci : NeZeroSubmoduleCondition_16) : SubmoduleMatrixCondition_23 := by
  intro A d n S σ _ _ τ _ _ Z p m m' M hZImpl hM
  refine ps_mono S _ _ _ _ (ps_and2 S _ _ _ _ hZImpl hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  let Φ := (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom
  refine ⟨_, hci _ Z E p _ Φ hE hs fun ω => ?_⟩
  funext β
  simp [Φ, Matrix.mulVec, dotProduct]

/-- Drop-in for the release `leRfl_26`, per-prime fact discharged by the release's own `polynomialZMod`. -/
theorem leRfl26' : ExplicitBounds.SubalgebraDifferentiableOnCondition.SubmoduleExpCondition_9 :=
  leRfl26_of polynomialZMod

/-- Drop-in for the release `leRflCast`, per-prime fact discharged by the release's `pushNotInProof_5`. -/
theorem leRflCast' : ExplicitBounds.SubalgebraDifferentiableOnCondition.SubmoduleMatrixCondition_23 :=
  leRflCast_of pushNotInProof_5

open ExplicitBounds.SubalgebraDifferentiableOnCondition in
/-- The residue-geometry bundle `leRflHyPrimes` rebuilt with parts 2–3 replaced by the drop-ins above. -/
theorem leRflHyPrimes' : DistConditionMConditionCondition :=
  ⟨oneLePowPos, leRfl26', leRflCast', hyPrimes, hEAddNonneg,
    matrixLam, sqSqrtMaxLe, hZNonnegLiftSpec, hcardErr,
    lamZMod, explicitBounds_54, liftDistBound, eIdentityHE, explicitBounds_76, submoduleCondition_33,
    distCondition_2, distCondition_4, leRfl_16, hyHyPrimes, mCondition,
    submoduleCondition_39, dsimpLam, hunitFilterPrimes_2, hunitFilterPrimes,
    submoduleCondition_40, submoduleCondition_41, submoduleMCondition, submoduleMCondition_3,
    submoduleCondition_42, distLeMul_56, submoduleMCondition_2, explicitBounds_78, smulLeOfEq_2⟩

end OwnAbc.S07R18Bundle.R3

/-! # The level-condition calculus without the bundle (round 3)

`LevelHZ.lean`'s `mono`, `smul`, `valEMembership`, `distLevel`, `succBoxMem`, `levelConditionGeMul` read one to four
parts of the residue bundle `leRflHyPrimes` each, through `obtain ⟨-, …, h, -⟩ := leRflHyPrimes`. Here each is
proved with exactly the parts it reads as explicit hypotheses (`*_of`), and then as a drop-in with the release
statement (`*'`), the parts discharged by the release's own part theorems (not by the bundle). The two smallest
parts (`explicitBounds_54`, `submoduleCondition_33`: monotonicity in the error/level parameters, a renaming of the
frame) are re-proved here. -/

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ExplicitBounds
open ExplicitBounds.PrimeLevels ExplicitBounds.PrimeLevels.LevelLevelData
open ExplicitBounds.SubalgebraDifferentiableOnCondition (SubmodulePrimesSubmoduleCondition_2
  SubgroupEquivLocCondition_3 SubmodulePrimesSubmoduleCondition ExplicitBoundsCondition_10 SubmoduleMCondition_5
  SubmoduleMCondition_6 SubmoduleMCondition_7 SubmoduleCondition_64 SubmoduleCondition_63 SubmoduleExpCondition_6)
open scoped NNReal

namespace OwnAbc.S07R18Bundle.R3.Calc

/-- Part 11 of the bundle (`explicitBounds_54`), re-proved: the local condition is monotone in `e`, `p`, `m`. -/
theorem part11 : SubmodulePrimesSubmoduleCondition_2 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP hPB E hE => (h P hP hPB E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem mono_of (h11 : SubmodulePrimesSubmoduleCondition_2) (h : K.AddBoundPowBoundLevelLamLevelData)
    {Z : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' : ℝ} {i i' c c' : ℕ} (hy : K.LevelCondition Z a y e i c) (he : e ≤ e') (hi : i' ≤ i)
    (hc : c ≤ c') : K.LevelCondition Z a y e' i' c' :=
  ⟨hy.1.mono h hc, h11 _ _ _ _ _ _ _ _ _ _ hy.2 he
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.arithmeticOrder.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.valueNonneg_10)⟩

theorem smul_of (h14 : SubgroupEquivLocCondition_3) (h10 : ExplicitBoundsCondition_10)
    (h : K.AddBoundPowBoundLevelLamLevelData) {Z : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (g : subgroupEquiv) (hZImpl : ∀ α, Loc (Z α)) (hy : K.LevelCondition Z a y e i c) :
    K.LevelCondition (submoduleInProof_91 g Z) a (g • y) e i c :=
  ⟨hy.1.smul h g, h14 _ _ _ _ _ _ _ g hy.2 (h10 K.level a).1 hZImpl⟩

theorem valEMembership_of (h15 : SubmodulePrimesSubmoduleCondition) (h : K.AddBoundPowBoundLevelLamLevelData)
    {Z Z' : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i c : ℕ} (hZImpl : ExplicitBoundsCondition Z Z' K.π)
    (hy : K.LevelCondition Z a y e (i + 1) c) : K.LevelCondition Z' a y e i c := by
  refine ⟨hy.1, ?_⟩
  have h' := h15 _ _ _ _ _ _ _ Z' K.π hy.2 hZImpl
  rwa [Nat.cast_succ, add_one_mul, add_sub_cancel_right] at h'

theorem succBoxMem_of (h11 : SubmodulePrimesSubmoduleCondition_2) (h25 : SubmoduleCondition_64)
    (h : K.AddBoundPowBoundLevelLamLevelData) {Z : σ → submoduleInProof_63} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i c c' : ℕ} (hy : K.LevelCondition Z a y e i c)
    (hy' : K.LevelCondition Z b y' e' i c') (hc : c + c' ≤ K.Q ^ 60) :
    K.LevelCondition Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1) := by
  have hlowImpl := hy.1.low h ((Nat.le_add_right c c').trans hc)
  have hLowIdentity_3 := hy'.1.low h ((Nat.le_add_left c' c).trans hc)
  refine ⟨hy.1.succBoxMem h hy'.1 hc, h11 _ _ _ _ _ _ _ _ _ _
    (h25 _ _ _ _ _ _ _ _ _ _ _ hy.2 hy'.2 hlowImpl hLowIdentity_3) ?_ le_rfl ?_⟩
  · linarith [h.levelLeOne_2]
  · push_cast
    linarith [h.lamBinEntropy_2.2.1]

theorem levelConditionGeMul_of (h26 : SubmoduleCondition_63) (h : K.AddBoundPowBoundLevelLamLevelData)
    {Z : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i : ℕ} (hs : K.SupportMonomialCondition_5 y) (hy : K.LevelCondition Z a y e i 1) :
    K.LevelCondition Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1 := by
  have hrep := h26 _ _ _ _ _ _ _ (K.k : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  exact ⟨hs.smulMonoGe h hy.1.1, hrep⟩

theorem distLevel_of (h11 : SubmodulePrimesSubmoduleCondition_2) (h27 : SubmoduleMCondition_5)
    (h28 : SubmoduleMCondition_6) (h31 : SubmoduleMCondition_7)
    (h : K.AddBoundPowBoundLevelLamLevelData) {Z : σ → submoduleInProof_63} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i i' c c' : ℕ}
    (hZImpl : SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn K.level Z (10 * K.π) 0)
    (hy : K.LevelCondition Z a y e i c) (hy' : K.LevelCondition Z b y' e' i' c') (hi : 10 ≤ i)
    (hi' : 10 ≤ i') (hc : c + c' ≤ K.Q ^ 59) :
    |dist y y' - SubalgebraDifferentiableOnCondition.extIffInProof K.level a b| ≤ e + e' + 1 ∧
      |conePairing y.shiftByNegFirstMoment y'.shiftByNegFirstMoment -
          SubalgebraDifferentiableOnCondition.extIffInProof_2 K.level (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
        e * SubalgebraDifferentiableOnCondition.extIffInProof K.level b 0 +
          e' * (SubalgebraDifferentiableOnCondition.extIffInProof K.level a 0 + 2 * e) + 1 ∧
      |radius y.shiftByNegFirstMoment - SubalgebraDifferentiableOnCondition.extIffInProof K.level a 0| ≤ e ∧
        |y.firstMoment| ≤ e ∧ SubalgebraDifferentiableOnCondition.extIffInProof K.level a a = 0 := by
  have hμ := h.valueNonneg_10
  have hPowEqLeTrans_18 : c + c' ≤ K.Q ^ 60 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [h.hLe_4]) (by norm_num))
  have hAddLeFoldl : (c : ℝ) * K.μ + c' * K.μ + 0 + K.level.rootAck_2 < K.level.idealNeZero.card := by
    refine h.xLtLevel ?_
    have hcrImpl : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have hQ := h.powBoundInProof_37 (i := 59) (j := 60) (by norm_num)
    push_cast at hcrImpl
    nlinarith [h.lamBinEntropy_2.2.1, h.powBoundInProof_51 59]
  have hLevelEqBy_4 : (c : ℝ) * K.μ + 0 < K.level.idealNeZero.card := by
    nlinarith [h.lamBinEntropy_2.1, c'.cast_nonneg (α := ℝ)]
  have hLevelEqBy_3 : (c' : ℝ) * K.μ + 0 < K.level.idealNeZero.card := by
    nlinarith [h.lamBinEntropy_2.1, c.cast_nonneg (α := ℝ)]
  have hlowImpl := hy.1.low h ((Nat.le_add_right c c').trans hPowEqLeTrans_18)
  have hLowIdentity_3 := hy'.1.low h ((Nat.le_add_left c' c).trans hPowEqLeTrans_18)
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ j * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.arithmeticOrder.1.le
  have r : SubalgebraDifferentiableOnCondition.ExplicitBoundsCondition_2 K.level Z a y e (10 * K.π) (c * K.μ) :=
    h11 _ _ _ _ _ _ _ _ _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : SubalgebraDifferentiableOnCondition.ExplicitBoundsCondition_2 K.level Z b y' e' (10 * K.π)
      (c' * K.μ) :=
    h11 _ _ _ _ _ _ _ _ _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := h27 _ _ _ _ _ _ _ _ _ _ _ _ r r' hlowImpl hLowIdentity_3 hZImpl hAddLeFoldl
  have hI := h31 _ _ _ _ _ _ _ _ _ _ _ _ r r' hlowImpl hLowIdentity_3 hZImpl hAddLeFoldl
  have hN := h28 _ _ _ _ _ _ _ _ r hZImpl hLevelEqBy_4
  have hN' := h28 _ _ _ _ _ _ _ _ r' hZImpl hLevelEqBy_3
  have htrImpl := h.levelLeOne_2
  have hLevelEqSqrtNonneg : 0 ≤ K.level.dimCondition_2 := Real.sqrt_nonneg _
  have heImpl : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : radius y ≤ SubalgebraDifferentiableOnCondition.extIffInProof K.level a 0 + e := by
    linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans (by linarith), hI.trans ?_, hN.2.1, hN.2.2,
      by simp [SubalgebraDifferentiableOnCondition.extIffInProof,
        SubalgebraDifferentiableOnCondition.extIffInProof_2]⟩
  nlinarith [mul_le_mul_of_nonneg_left hny heImpl]

/-! ## Drop-ins (release statements; parts discharged by the release's part theorems, not by the bundle) -/

open ExplicitBounds.SubalgebraDifferentiableOnCondition in
theorem mono' : type_of% @LevelLevelData.LevelCondition.mono :=
  @fun _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ hy he hi hc => mono_of part11 h hy he hi hc

open ExplicitBounds.SubalgebraDifferentiableOnCondition in
theorem smul' : type_of% @LevelLevelData.LevelCondition.smul :=
  @fun _ _ _ _ _ _ _ h _ _ _ _ _ _ g hZ hy => smul_of explicitBounds_76 lamZMod h g hZ hy

open ExplicitBounds.SubalgebraDifferentiableOnCondition in
theorem valEMembership' : type_of% @LevelLevelData.LevelCondition.valEMembership :=
  @fun _ _ _ _ _ _ _ h _ _ _ _ _ _ _ hZ hy => valEMembership_of submoduleCondition_33 h hZ hy

open ExplicitBounds.SubalgebraDifferentiableOnCondition in
theorem succBoxMem' : type_of% @LevelLevelData.LevelCondition.succBoxMem :=
  @fun _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ hy hy' hc => succBoxMem_of part11 submoduleCondition_40 h hy hy' hc

open ExplicitBounds.SubalgebraDifferentiableOnCondition in
theorem levelConditionGeMul' : type_of% @LevelLevelData.LevelCondition.levelConditionGeMul :=
  @fun _ _ _ _ _ _ _ h _ _ _ _ _ hs hy => levelConditionGeMul_of submoduleCondition_41 h hs hy

open ExplicitBounds.SubalgebraDifferentiableOnCondition in
theorem distLevel' : type_of% @LevelLevelData.LevelCondition.distLevel :=
  @fun _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ hZ hy hy' hi hi' hc =>
    distLevel_of part11 submoduleMCondition submoduleMCondition_3 submoduleMCondition_2 h hZ hy hy' hi hi' hc

end OwnAbc.S07R18Bundle.R3.Calc

/-! ## Two more bundle readers used by the consumers: the frame lemma and the column-renaming invariance -/

namespace OwnAbc.S07R18Bundle.R3.Calc
open ExplicitBounds.SubalgebraDifferentiableOnCondition (AddSubmonoidIsOpenIsOpenAnalyticOn ExplicitBoundsCondition_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n}
  {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The frame lemma `levelInProof_3` (I3), with the equidistribution theorem (bundle part 1, `oneLePowPos`) and the
three local facts it reads (`explicitBounds_70`: monotone in `p`; `locZMod`: renaming by `g`; `addBoundAddLeAdd`:
`π`-perturbation of the frame) taken from the release directly, not through the bundles. -/
theorem levelInProof3' : type_of% @LevelLevelData.levelInProof_3 := by
  intro A d n K σ _ _ h Z Z' z g hZImpl hz hcard
  have mono : ∀ {p p' m : ℝ} {W : σ → submoduleInProof_63}, AddSubmonoidIsOpenIsOpenAnalyticOn K.level W p m →
      p ≤ p' → AddSubmonoidIsOpenIsOpenAnalyticOn K.level W p' m := by
    intro p p' m W hW hp
    obtain ⟨B, hB, hW⟩ := hW
    exact ⟨B, hB, fun P hP hPB => (hW P hP hPB).imp fun E hE => explicitBounds_70 _ W E p p' hE hp⟩
  have hsum : ∑ α, 2 * Real.exp (n * K.level.realInProof_18 - z α) ≤ K.π := calc
    _ ≤ ∑ _α : σ, 2 * Real.exp (n * K.level.realInProof_18 - K.realInProof_15) :=
        Finset.sum_le_sum fun α _ => by have := hz α; gcongr
    _ = Fintype.card σ * (2 * Real.exp (n * K.level.realInProof_18 - K.realInProof_15)) := by simp
    _ ≤ 100 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.level.realInProof_18 - K.realInProof_15) := by
        have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
        nlinarith [Real.exp_pos (n * K.level.realInProof_18 - K.realInProof_15), h.powStrictBound_3 15]
    _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.realInProof_18 - K.realInProof_15) := by
        gcongr; exact h.powBoundInProof_37 (by norm_num)
    _ ≤ K.π := h.arithmeticOrder.2.2
  have hπ := h.arithmeticOrder.1
  have h₁ : AddSubmonoidIsOpenIsOpenAnalyticOn K.level Z K.π 0 :=
    mono (SubalgebraDifferentiableOnCondition.oneLePowPos K.level Z z 0 hZImpl) (by linarith)
  refine ⟨h₁, mono h₁ (by linarith), fun hZ' => ?_⟩
  have h₂ : AddSubmonoidIsOpenIsOpenAnalyticOn K.level (submoduleInProof_91 g Z) K.π 0 := by
    obtain ⟨B, hB, hW⟩ := h₁
    exact ⟨B, hB, fun P hP hPB => (hW P hP hPB).elim fun E hE => ⟨_, locZMod _ Z E _ hE hZImpl.1 g⟩⟩
  have h₃ : AddSubmonoidIsOpenIsOpenAnalyticOn K.level Z' (K.π + K.π) 0 := by
    obtain ⟨B, hB, hW⟩ := h₂
    exact ⟨B, hB, fun P hP hPB => (hW P hP hPB).imp fun E hE => addBoundAddLeAdd _ _ Z' E _ _ hE hZ'⟩
  exact mono h₃ (by linarith)

/-! ### The column-renaming invariance `levelConditionIff_2`, with bundle part 23 as a hypothesis
(the three private frame identities of `LevelConditionIff.lean` are re-proved verbatim). -/

section TopBot
variable {B τ : Type} [Fintype B] [DecidableEq τ]

theorem topBotEqZ' (top bot : B → τ) {c : B → ℤ}
    (Z : τ → submoduleInProof_63) (hc : ∀ β, c β = 0) : submoduleInProof_211 (topBot_5 top bot c) Z = Z := by
  funext α ω
  simp [submoduleInProof_211, topBot_5, hc]

theorem topBotEqBot' {top bot : B → τ} (hs : InjectiveTopCondition top bot)
    (c : B → ℤ) (Z : τ → submoduleInProof_63) (β : B) :
    submoduleInProof_211 (topBot_5 top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp [submoduleInProof_211, topBot_5, hs.2]

theorem topBotIdentity3' [DecidableEq B] {top bot : B → τ}
    (hs : InjectiveTopCondition top bot) (c : B → ℤ) (Z : τ → submoduleInProof_63) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    submoduleInProof_211 (topBot_5 top bot fun β => if β ∈ insert b s then c β else 0) Z =
      submoduleInProof_131 (submoduleInProof_211 (topBot_5 top bot fun β => if β ∈ s then c β else 0) Z)
        (top b) (bot b) 1 (c b) := by
  funext α ω
  rw [submoduleInProof_131, topBotEqBot' hs]
  by_cases hα : α = top b
  · subst hα
    simp only [Function.update_self, submoduleInProof_211, topBot_5, hs.1.eq_iff]
    simp [hb]
  · simp only [Function.update_of_ne hα, submoduleInProof_211, topBot_5]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · simp [hβ, show β ≠ b by rintro rfl; exact hα hβ.symm]
    · simp [hβ]

end TopBot

theorem levelConditionIff_of (h23 : SubalgebraDifferentiableOnCondition.SubmoduleExpCondition_8)
    {B : Type} [Fintype B] {top bot : B → σ} (c : B → ℤ) (Z : σ → submoduleInProof_63) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i m : ℕ) (hs : InjectiveTopCondition top bot)
    (hc : ∀ β, c β = 0 ∨
      ∀ l, subMembership (fun j => a (top β, j)) l ≤ subMembership (fun j => a (bot β, j)) l) :
    K.LevelCondition (submoduleInProof_211 (topBot_5 top bot c) Z) a y e i m ↔ K.LevelCondition Z a y e i m := by
  classical
  refine and_congr_right' ?_
  have key : ∀ s : Finset B, ExplicitBoundsCondition_2 K.level
      (submoduleInProof_211 (topBot_5 top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
        (m * K.μ) ↔ ExplicitBoundsCondition_2 K.level Z a y e (i * K.π) (m * K.μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [topBotEqZ']
    | insert b s hb ih =>
      rw [topBotIdentity3' hs c Z hb, ← ih]
      rcases hc b with h0 | hl
      · simp [h0, submoduleInProof_131]
      · have h := h23 K.level
          (submoduleInProof_211 (topBot_5 top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
          (m * K.μ) (top b) (bot b) 1 (c b) 0 (hs.2 b b) one_ne_zero (by simp) hl
        simp only [mul_zero, add_zero] at h
        exact ⟨h.2, h.1⟩
  simpa using key Finset.univ

theorem levelConditionIff' : type_of% @LevelLevelData.levelConditionIff_2 :=
  @fun _ _ _ _ _ _ _ _ _ _ _ c Z a y e i m hs hc =>
    levelConditionIff_of SubalgebraDifferentiableOnCondition.hunitFilterPrimes_2 c Z a y e i m hs hc

/-! ## (I2)'s level condition (`AtomP.levelCond_imported`, 1,630 in round 2), redone with the drop-ins -/

section I2
open Arithmetic
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}

/-- Release proof (copied from round 2's `levelCond_imported`), for the before-number in this run. -/
theorem levelCond_release (h : K.AddBoundPowBoundLevelLamLevelData) (V : a.IterateClass)
    (x : G.DepTightData dep (ι → ℤ)) (hx : a.DepConditionCondition_24 x) :
    K.LevelCondition (G.finrankIdentity dep x.y a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep x.s x.t)
      (a.move x.y • V.rep x.s x.t) ((1 : ℕ) * K.logFinrank_3 52) 90 1 := by
  have hoff := a.imageIdentity_2 x.y hx.1
  have := (((V.rep_spec x.s x.t hx.2.1).2.1.smul h (a.move x.y) a.hElimGt.1).valEMembership (i := 99) h
    hoff).mono h (h.logFinrankBound_2 (by norm_num : 52 ≤ 60)) (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

/-- Same statement, through our calculus lemmas. -/
theorem levelCond' (h : K.AddBoundPowBoundLevelLamLevelData) (V : a.IterateClass)
    (x : G.DepTightData dep (ι → ℤ)) (hx : a.DepConditionCondition_24 x) :
    K.LevelCondition (G.finrankIdentity dep x.y a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep x.s x.t)
      (a.move x.y • V.rep x.s x.t) ((1 : ℕ) * K.logFinrank_3 52) 90 1 := by
  have hoff := a.imageIdentity_2 x.y hx.1
  have := mono' h (valEMembership' (i := 99) h hoff (smul' h (a.move x.y) a.hElimGt.1
    (V.rep_spec x.s x.t hx.2.1).2.1)) (h.logFinrankBound_2 (by norm_num : 52 ≤ 60)) (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

/-- Same, with the three bundle parts it reads as hypotheses. -/
theorem levelCond_of (h11 : SubmodulePrimesSubmoduleCondition_2) (h14 : SubgroupEquivLocCondition_3)
    (h10 : ExplicitBoundsCondition_10) (h15 : SubmodulePrimesSubmoduleCondition)
    (h : K.AddBoundPowBoundLevelLamLevelData) (V : a.IterateClass)
    (x : G.DepTightData dep (ι → ℤ)) (hx : a.DepConditionCondition_24 x) :
    K.LevelCondition (G.finrankIdentity dep x.y a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep x.s x.t)
      (a.move x.y • V.rep x.s x.t) ((1 : ℕ) * K.logFinrank_3 52) 90 1 := by
  have hoff := a.imageIdentity_2 x.y hx.1
  have := mono_of h11 h (valEMembership_of h15 (i := 99) h hoff (smul_of h14 h10 h (a.move x.y) a.hElimGt.1
    (V.rep_spec x.s x.t hx.2.1).2.1)) (h.logFinrankBound_2 (by norm_num : 52 ≤ 60)) (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

end I2

end OwnAbc.S07R18Bundle.R3.Calc


/-! ## The renaming bundle `lawLocSubMass` without the window

`DependsOnRenamingTheory.lawLocSubMass hV hW hR` (14 parts) is applied by `fieldIdentity_11/15`,
`LevelCondition.levelInProof` and others to `maxConditionCardCondition` as `hW`. Only parts 8 (`leRflZMod hW`) and 13
(`submoduleCondition_9 hW`) read `hW`, and each reads only its elementary fields `PrimesCondition_5` (mono) and
`PrimesCondition_7` (and2) — round 1's prime-set lemmas, ours above. The drop-in below has the release type but
ignores `hW`. -/

namespace OwnAbc.S07R18Bundle.R3.Calc
open ExplicitBounds.DependsOnRenamingTheory

theorem leRflZMod_of (primesCondition_5 : PrimesCondition_5) (hAnd : PrimesCondition_7) :
    SubgroupEquivCondition_4 := by
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine primesCondition_5 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => moveVar g⁻¹ (E α) ω, g⁻¹ • w, hind, fun h hh => ?_, ?_⟩
  · have hT : moveVar (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc moveVar (g * h * g⁻¹) (fun ω α => E α ω)
          = moveVar g (moveVar h (moveVar g⁻¹ (fun ω α => E α ω))) := rfl
        _ = moveVar (g * g⁻¹) (fun ω α => E α ω) := congrArg (moveVar g) hh
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α]
  · have hr : A.reduceFiltration P (g⁻¹ • y) = g⁻¹ • A.reduceFiltration P y :=
      ArithmeticGaussianGeometry.resIdentity_5 P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem submoduleCondition9_of (primesCondition_5 : PrimesCondition_5) : SubmoduleCondition_24 := by
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine primesCondition_5 S m m' _ _ hS hm fun P _ hq E hE => ?_
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

theorem lawLocSubMass' : type_of% @ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass :=
  fun hV _ hR => ⟨disjointMonoRight_2, lawLoc, subMass_2, subgroupEquiv_16 hR, logBoundLtOfLtOfLe hR,
    explicitBounds_75, existsDisjointRenaming hV, leRflZMod_of ps_mono ps_and2, hBCard_3 hV, hyHB_3 hR,
    submoduleCondition_35, huEvalBound, submoduleCondition9_of ps_mono, resAct_2⟩

end OwnAbc.S07R18Bundle.R3.Calc


/-! ## Three more calculus lemmas read by the consumers (found by the run-3 attribution) -/

namespace OwnAbc.S07R18Bundle.R3.Calc
open ExplicitBounds.SubalgebraDifferentiableOnCondition (SubmoduleRangeCondition_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n}
  {σ : Type} [Fintype σ] [DecidableEq σ]

/-- `renameToRingHom` (restriction of the frame along an injection `f : τ ↪ σ`), bundle part 22 as a hypothesis. -/
theorem renameToRingHom_of (h22 : SubmoduleRangeCondition_2) (h : K.AddBoundPowBoundLevelLamLevelData)
    {τ : Type} [Fintype τ] [DecidableEq τ] {f : τ → σ}
    {Z : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0} {b : τ × Fin n → ℝ≥0} {y : A.M.F} {e : ℝ} {i c : ℕ}
    (hf : Function.Injective f) (hab : ∀ β j, a (f β, j) = b (β, j))
    (ha : ∀ x, x.1 ∉ Set.range f → a x = 0) (hy : K.LevelCondition (Z ∘ f) b y e i c) :
    K.LevelCondition Z a y e i c := by
  have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
  refine ⟨hy.1, h22 _ ⟨f, hf⟩ _ _ _ _ _ _ ?_ ha⟩
  change SubalgebraDifferentiableOnCondition.ExplicitBoundsCondition_2 K.level (Z ∘ f)
      (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
  rw [hb]
  exact hy.2

theorem renameToRingHom' : type_of% @LevelLevelData.LevelCondition.renameToRingHom :=
  @fun _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ hf hab ha hy =>
    renameToRingHom_of SubalgebraDifferentiableOnCondition.dsimpLam h hf hab ha hy

/-- `valuationLeSize` (scaling by `N`), bundle parts 26 and 11 as hypotheses. -/
theorem valuationLeSize_of (h11 : SubmodulePrimesSubmoduleCondition_2) (h26 : SubmoduleCondition_63)
    (h : K.AddBoundPowBoundLevelLamLevelData) {Z : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (N : ℕ) (hy : K.LevelCondition Z a y e i c) :
    K.LevelCondition Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c) := by
  have hrep := h26 _ _ _ _ _ _ _ (N : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  refine ⟨(hy.1.valuationLeSize h N).mono h (Nat.mul_le_mul_right c N.le_succ),
    h11 _ _ _ _ _ _ _ _ _ _ hrep le_rfl le_rfl ?_⟩
  have := mul_nonneg (mul_nonneg N.cast_nonneg c.cast_nonneg) h.valueNonneg_10
  push_cast
  linarith

theorem valuationLeSize' : type_of% @LevelLevelData.LevelCondition.valuationLeSize :=
  @fun _ _ _ _ _ _ _ h _ _ _ _ _ _ N hy =>
    valuationLeSize_of part11 SubalgebraDifferentiableOnCondition.submoduleCondition_41 h N hy

/-- `LevelCondition.levelInProof` (forget to the renaming-theory condition), with part 9 of the renaming bundle
(`hBCard_3`) and bundle part 10 (`lamZMod`) as hypotheses; the release applies `lawLocSubMass` to
`maxConditionCardCondition` here. -/
theorem levelInProof_of (h9 : ExplicitBounds.DependsOnRenamingTheory.PrimesSubmodulePrimesCondition)
    (h10 : ExplicitBoundsCondition_10)
    (h : K.AddBoundPowBoundLevelLamLevelData) {Z : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (hy : K.LevelCondition Z a y e i c) :
    ExplicitBounds.DependsOnRenamingTheory.NatDegreeBoundedDegreeCondition_2 K.level Z y e (i * K.π) (c * K.μ) := by
  have hs := h9 K.level Z Z _ y e _ _ 0 (fun _ => AddMonoidHom.id _) hy.2
    (h10 K.level a).1 ⟨∅, by simp, fun _ _ _ => ⟨fun x => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  rwa [add_zero] at hs

theorem levelInProof' : type_of% @LevelLevelData.LevelCondition.levelInProof :=
  @fun _ _ _ _ _ _ _ h _ _ _ _ _ _ hy =>
    levelInProof_of (ExplicitBounds.DependsOnRenamingTheory.hBCard_3 ExplicitBounds.submoduleConditionLocMeasure)
      SubalgebraDifferentiableOnCondition.lamZMod h hy

end OwnAbc.S07R18Bundle.R3.Calc


/-! # Round 18 (a): the renaming-bundle parts that read the residue bundle `leRflHyPrimes`

`DependsOnRenamingTheory.lawLocSubMass hV hW hR` passes `hR := leRflHyPrimes` (33 parts, 727 after round 3) to three of
its 14 parts: `subgroupEquiv_16 hR` (part 4), `logBoundLtOfLtOfLe hR` (part 5), `hyHB_3 hR` (part 10). Source read:
`subgroupEquiv_16` destructures only parts 4 (`hT`, `ScalarColumnImageDistCondition`: at all but `rootAck₂` window primes
the reduction is compatible with `⊞` and with distances/pairings up to `dimCondition₂`) and 32 (`transferInProof_4`,
`SubgroupEquivSupportMonomial_2`: the renaming action preserves finite step generation, integer steps and the degree
`D`); `logBoundLtOfLtOfLe` reads `hR` only through `subgroupEquiv_16 hR`; `hyHB_3` reads only part 4. Below, each is
proved with exactly those as hypotheses (proofs copied from the release with the `obtain` replaced), then the drop-ins. -/

namespace OwnAbc.S07R18Bundle.Ren
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open ExplicitBounds ExplicitBounds.DependsOnRenamingTheory
open ExplicitBounds.SubalgebraDifferentiableOnCondition (ScalarColumnImageDistCondition SubgroupEquivSupportMonomial_2)

/-- Copy of the release's private `existsSupMono` (pure finset logic). -/
theorem existsSupMono' {ι : Type} (W : Finset ι) (q : ι → Finset MixedAlphabetIndex → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset MixedAlphabetIndex, ∀ i ∈ W, q i N := by
  classical
  choose! J hJImpl using h
  exact ⟨W.sup J, fun i hi => mono i _ _ (Finset.le_sup hi) (hJImpl i hi)⟩

/-- Copy of the release's private `xLeSqrt_7` (real arithmetic). -/
theorem xLeSqrt7' {X r D δ : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) :
    X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 ?_
  rcases le_total δ (Real.sqrt 2 * r) with hc | hc
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hc) hD 2, mul_nonneg (mul_nonneg hs0 hr) hδ]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr, sq_nonneg D]

/-- Copy of the release's private `powEqDist_2`: the parallelogram identity for `y ⊞ g•y` (`g` an isometry fixing the
first moment). -/
theorem powEqDist2' {A : ArithmeticGaussianGeometry} (g : subgroupEquiv) (y : A.M.F) :
    radius (y ⊞₂ g • y).shiftByNegFirstMoment ^ 2 = 4 * radius y.shiftByNegFirstMoment ^ 2 - dist y (g • y) ^ 2 := by
  have hENNRealGt : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have sqrtLog_7 : radius (g • y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment :=
    CastRingHomSeparableCondition.isometryDistEqEq_3 g y
  have spanUniv_33 : (g • y).firstMoment = y.firstMoment := GaussianGeometry.subgroupEquivMatrixEq A.toGaussianGeometry g y
  have prodMulDistribHprod := RadialMetricAction.powEqMatrix y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment
  have hdist := RadialMetricAction.integrableOnEqIoi y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment
  have hctr : dist y (g • y) ^ 2 = dist y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment ^ 2 := by
    rw [L2Filtration.distIdentity_12 hENNRealGt y (g • y), spanUniv_33]
    ring
  rw [← ExplicitBounds.NegAddRevTheory.addIdentityNegAddRevEq_2]
  rw [sqrtLog_7] at prodMulDistribHprod hdist
  linarith

/-- `subgroupEquiv_16` with residue-bundle parts 4 and 32 as hypotheses (release proof, `obtain` replaced). -/
theorem subgroupEquiv16_of (hT : ScalarColumnImageDistCondition) (transferInProof_4 : SubgroupEquivSupportMonomial_2) :
    RootAckCardCondition := by
  classical
  intro A d n S I y e m finrankLog_3 ⟨B₁, hB₁, valuationAlgebraMap_5⟩ he hAddLeFoldl
  have hSubmoduleEqBy_5 : ∀ g : subgroupEquiv, S.NumberFieldLogHeightCondition_3 (g • y) := fun g => by
    obtain ⟨onePointData, hInt, hD⟩ := finrankLog_3
    obtain ⟨h₁, h₂, h₃⟩ := transferInProof_4 d y S.dimCondition g onePointData hInt
    exact ⟨h₁, h₂, h₃.le.trans hD⟩
  have htrImpl : 0 ≤ S.dimCondition_2 := Real.sqrt_nonneg _
  have hred (P : Nat.Primes) (k : subgroupEquiv) : A.reduceFiltration P (k • y) = k • A.reduceFiltration P y :=
    A.resIdentity_5 P k y
  have hcard (B B' : Finset Nat.Primes) (h : (B.card : ℝ) ≤ m) (h' : (B'.card : ℝ) ≤ S.rootAck_2) :
      ((B ∪ B').card : ℝ) ≤ m + S.rootAck_2 := by
    have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  obtain ⟨N₀, hN₀⟩ := existsSupMono' S.idealNeZero (fun P J => P ∉ B₁ → ∃ (Γ : Type) (E : MixedSampleSpace → Γ)
      (w : (A.res P).M.F), DependsOn E ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) ∧
        Indep E (ResidueGeometry.submoduleSize I) ∧ (∀ h : subgroupEquiv, moveVar h E = E → h • w = w) ∧
          dist (A.reduceFiltration P y) w ≤ e)
    (fun P J J' hJImpl hq hP => by
      obtain ⟨Γ, E, w, hE, hw⟩ := hq hP
      exact ⟨Γ, E, w, hE.mono (Finset.coe_subset.2 (Finset.union_subset_union_right hJImpl)), hw⟩)
    (fun P hP => by
      by_cases logHeightInProof_8 : P ∈ B₁
      · exact ⟨∅, fun h => (h logHeightInProof_8).elim⟩
      obtain ⟨Γ, E, w, overIndep_2, hfix, hdist⟩ := valuationAlgebraMap_5 P hP logHeightInProof_8
      obtain ⟨J, hJImpl⟩ := overIndep_2.1
      exact ⟨J, fun _ => ⟨Γ, E, w, hJImpl.mono (Finset.coe_subset.2 Finset.subset_union_right), overIndep_2,
        hfix, hdist⟩⟩)
  set K := N₀ \ I
  have hIK : I ∪ K = I ∪ N₀ := Finset.union_sdiff_self_eq_union
  obtain ⟨g, K', hK', hEx⟩ := ResidueGeometry.existsDisjoint K I
  have hKK' : Disjoint K' K := (Finset.disjoint_union_right.1 hK').1
  have hDisjointEqDisjointUnionRight : Disjoint I (K ∪ K') := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_sdiff, (Finset.disjoint_union_right.1 hK').2.symm⟩
  have hSubmoduleDependsOn {Γ : Type} {E : MixedSampleSpace → Γ}
      (hE : DependsOn E ((I ∪ N₀ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex))
      (overIndep_2 : Indep E (ResidueGeometry.submoduleSize I)) :=
    disjointMonoRight_2 E I K K' g hDisjointEqDisjointUnionRight hKK' (by rwa [hIK]) hEx overIndep_2
  obtain ⟨g', N', hNN', hfarImpl, homogeneousComponentMemMove⟩ := subMass_2 y finrankLog_3.1 (I ∪ N₀)
  obtain ⟨B₃, hEncardLePow, h₃⟩ := hT S y (g' • y) finrankLog_3 (hSubmoduleEqBy_5 g')
  obtain ⟨P, hPW, logHeightInProof_8⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₃) (t := S.idealNeZero) <| by
    have : ((B₁ ∪ B₃).card : ℝ) < S.idealNeZero.card := by
      linarith [hcard B₁ B₃ hB₁ hEncardLePow, (Nat.cast_nonneg _ : (0 : ℝ) ≤ B₃.card).trans hEncardLePow]
    exact_mod_cast this
  rw [Finset.mem_union, not_or] at logHeightInProof_8
  obtain ⟨Γ, E, w, primesInProof_23, overIndep_2, hfix, hdist⟩ := hN₀ P hPW logHeightInProof_8.1
  obtain ⟨-, -, hHKK_2, -⟩ := h₃ P hPW logHeightInProof_8.2
  rw [hred P g'] at hHKK_2
  have heq := lawLoc E w g g' hfix (hSubmoduleDependsOn primesInProof_23 overIndep_2).1
    (ResidueGeometry.indepInProof (homogeneousComponentMemMove E primesInProof_23) primesInProof_23 hNN'.symm)
  have hlip : dist (A.reduceFiltration P y) (g • A.reduceFiltration P y) ≤ dist y (g • y) := by
    simpa [hred] using (A.distBound_3 P).dist_le_mul y (g • y)
  have a₁ := dist_triangle4 w (A.reduceFiltration P y) (g • A.reduceFiltration P y) (g • w)
  have a₂ := dist_triangle4 (A.reduceFiltration P y) w (g' • w) (g' • A.reduceFiltration P y)
  have b₁ := dist_smul g (A.reduceFiltration P y) w
  have b₂ := dist_smul g' w (A.reduceFiltration P y)
  have b₃ := dist_comm w (A.reduceFiltration P y)
  have hAlgebraMapIdentity_15 : Real.sqrt 2 * radius y.shiftByNegFirstMoment ≤ dist y (g' • y) := by
    have h₀ : 0 ≤ Real.sqrt 2 * radius y.shiftByNegFirstMoment :=
      mul_nonneg (Real.sqrt_nonneg _) (RadialMetricAction.valueNonneg _)
    refine (pow_le_pow_iff_left₀ h₀ dist_nonneg two_ne_zero).1 ?_
    rw [hfarImpl, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : radius (y ⊞₂ g • y).shiftByNegFirstMoment ≤
      Real.sqrt 2 * radius y.shiftByNegFirstMoment + (4 * e + S.dimCondition_2) :=
    xLeSqrt7' (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _) (by linarith)
      (powEqDist2' g y) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := hT S y (g • y) finrankLog_3 (hSubmoduleEqBy_5 g)
  refine ⟨g, ⟨K ∪ K', hDisjointEqDisjointUnionRight, (ResidueGeometry.EquivPermCondition.renaming hEx).1⟩, hnorm,
    B₁ ∪ B₂, hcard B₁ B₂ hB₁ hB₂, fun Q hQ hQLeB => ?_⟩
  rw [Finset.mem_union, not_or] at hQLeB
  obtain ⟨Γ, E, w, primesInProof_23, overIndep_2, hfix, hdist⟩ := hN₀ Q hQ hQLeB.1
  obtain ⟨-, prodMulDistribHprod, -, -⟩ := h₂ Q hQ hQLeB.2
  rw [hred Q g] at prodMulDistribHprod
  refine ⟨Γ × Γ, ResidueGeometry.pairVariables (moveVar g E) E, w ⊞₂ g • w,
    (hSubmoduleDependsOn primesInProof_23 overIndep_2).2, fun h hh => ?_, ?_⟩
  · have hgEImpl : moveVar h (moveVar g E) = moveVar g E := congrArg (fun F ω => (F ω).1) hh
    have hw : h • w = w := hfix h (congrArg (fun F ω => (F ω).2) hh)
    have hEvalEqZero : h • g • w = g • w := by
      have hc := hfix (g⁻¹ * h * g) <| by
        change moveVar g⁻¹ (moveVar h (moveVar g E)) = E
        rw [hgEImpl]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω)
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hc
    exact (GaussianGeometry.subgroupEquivNatAbsEq_2 (A.res Q) h w (g • w)).trans (congrArg₂ (· ⊞₂ ·) hw hEvalEqZero)
  · have := RadialMetricAction.distBound (A.reduceFiltration Q y) (g • A.reduceFiltration Q y) w (g • w)
    have := dist_smul g (A.reduceFiltration Q y) w
    linarith [dist_triangle (A.reduceFiltration Q (y ⊞₂ g • y)) (A.reduceFiltration Q y ⊞₂ g • A.reduceFiltration Q y)
      (w ⊞₂ g • w)]

/-- `logBoundLtOfLtOfLe` with its one use of the residue bundle (`subgroupEquiv_16 hR`) as a hypothesis. -/
theorem logBoundLtOfLtOfLe_of (hSE : RootAckCardCondition) : SumIdentityCondition := by
  intro A d _ S I Φ a a' μ hΦ ha ha' hμ hByIdentity_2 j
  have c0 : 0 ≤ S.rootAck := S.finrankFinrankPos_2.nonneg
  have matrixInProof_11 : 0 ≤ S.rootAck * (S.dimCondition : ℝ) ^ 2 := by positivity
  have htrImpl : 0 ≤ S.dimCondition_2 := Real.sqrt_nonneg _
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have hLe_89 : √2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBound_2 _ _ _
    simp only [pow_zero, one_mul] at hρ hMaxBound_2
    have h1 := hΦ.le y ⟨xEqZero, ly.mono hρ, by linarith⟩
    have h2 : 0 ≤ a' * radius y.shiftByNegFirstMoment := mul_nonneg ha' (valueNonneg _)
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBound_2 hsym he hm
    have hD0 := d.valueNonneg_4 xEqZero
    have hRStrictBound : ρ ≤ S.dimCondition := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algebraMapInProof_151 : 2 ^ j * (2 * ρ) ≤ S.dimCondition := by rwa [← mul_assoc, ← pow_succ]
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [pow_succ] at hMaxBound_2
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.rootAck_2 := mul_nonneg (Nat.cast_nonneg j) hByIdentity_2
    have hDD : D + 2 * S.rootAck * (S.dimCondition : ℝ) ^ 2 ≤ S.ackCondition := by nlinarith
    have low : S.NumberFieldLogHeightCondition_3 y := ⟨xEqZero, ly.mono hRStrictBound, by linarith⟩
    obtain ⟨g, hoff, hnorm, hIsSymmEqMatrix⟩ := hSE S I y e m low hsym he (by linarith)
    have fg : A.IsFiniteStepGenerated (g • y) := xEqZero.valuationStrictBound g
    have logLeNatAbs : BinaryForms.IsIntegerStepWithin (g • y) S.dimCondition :=
      TransIsBigOCeilLtAddOneTheory.mapTopMapBot (ly.mono hRStrictBound) g
    have Dg : d.D (g • y) = d.D y := d.actNatAbsEq g xEqZero
    have hMonoIdentity_8 : S.NumberFieldLogHeightCondition_3 (g • y) := ⟨fg, logLeNatAbs, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low hMonoIdentity_8
    have hi := hΦ.inv g y hoff low
    have mvPolynomialInProof_15 : BinaryForms.IsIntegerStepWithin (y ⊞₂ g • y) (2 * ρ) := by
      rw [two_mul]; exact ly.box (TransIsBigOCeilLtAddOneTheory.mapTopMapBot ly g)
    have prodMulDistribHprod := TransIsBigOCeilLtAddOneTheory.logBound_70 d c0 S.finrankFinrankPos_2.box
      S.hOneLeDimCondition xEqZero fg (ly.mono hRStrictBound) logLeNatAbs
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.rootAck * (S.dimCondition : ℝ) ^ 2) (2 *
        e + S.dimCondition_2)
      (m + S.rootAck_2) (xEqZero.box fg) mvPolynomialInProof_15 (by linarith) algebraMapInProof_151 (by linarith)
      hIsSymmEqMatrix (by linarith) (by linarith)
    have hT : a / √2 ^ (j + 1) * √2 = a / √2 ^ j := by
      rw [pow_succ]; field_simp
    have htle : a / √2 ^ j ≤ a := div_le_self ha (one_le_pow₀ hs1)
    have ht0Impl : 0 ≤ a / √2 ^ j := by positivity
    set t := a / √2 ^ j
    set T := a / √2 ^ (j + 1)
    set s := √2
    set Y := radius y.shiftByNegFirstMoment
    set Z := radius (y ⊞₂ g • y).shiftByNegFirstMoment
    have hY : 0 ≤ Y := valueNonneg _
    have hPowEqLeTrans_3 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hc : 0 ≤ 4 * e + S.dimCondition_2 := by linarith
    have k2Impl : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.dimCondition_2)) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have k3 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * hPowEqLeTrans_3
    have k4 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLe_89 hY) ha'
    have k5 : t * (4 * e + S.dimCondition_2) ≤ a * (4 * e + S.dimCondition_2) :=
        mul_le_mul_of_nonneg_right htle hc
    have frameInProof_7 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.dimCondition_2) := by positivity
    nlinarith

/-- `hyHB_3` with residue-bundle part 4 as its only hypothesis. -/
theorem hyHB3_of (hT : ScalarColumnImageDistCondition) : RootAckCondition_2 := by
  intro A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHeightInProof_8 E hE => ?_⟩
  · calc ((B ∪ B' ∪ C).card : ℝ) ≤ B.card + B'.card + C.card := by
          exact_mod_cast (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ m + m' + S.rootAck_2 := by gcongr
  simp only [Finset.mem_union, not_or] at logHeightInProof_8
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := logHeightInProof_8
  obtain ⟨u, hu, d₁⟩ := hw P hP hP₁ E hE
  obtain ⟨u', hu', d₂⟩ := hw' P hP hP₂ E hE
  refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
  · change (A.res P).actFiltration g (u ⊞₂ u') = u ⊞₂ u'
    rw [GaussianGeometry.subgroupEquivNatAbsEq_2]
    exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
  · have t := (hc P hP hP₃).2.1
    have powBoundCastInjective :=
      ArithmeticProofFramework.RadialMetricAction.distBound (A.reduceFiltration P y) (A.reduceFiltration P y') u u'
    have triImpl := dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y')
      (u ⊞₂ u')
    linarith

/-! ### Drop-ins: release statements, parts 4/32 discharged by the release part theorems `hyPrimes`,
`explicitBounds_78` directly (not through the 33-part bundle). -/

theorem subgroupEquiv16' : RootAckCardCondition :=
  subgroupEquiv16_of SubalgebraDifferentiableOnCondition.hyPrimes SubalgebraDifferentiableOnCondition.explicitBounds_78

theorem logBoundLtOfLtOfLe' : SumIdentityCondition := logBoundLtOfLtOfLe_of subgroupEquiv16'

theorem hyHB3' : RootAckCondition_2 := hyHB3_of SubalgebraDifferentiableOnCondition.hyPrimes

/-- The renaming bundle with neither the window (`hW`, round 3) nor the residue bundle (`hR`) read: same type as the
release `lawLocSubMass`, both arguments ignored. -/
theorem lawLocSubMass'' : type_of% @ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass :=
  fun hV _ _ => ⟨disjointMonoRight_2, lawLoc, subMass_2, subgroupEquiv16', logBoundLtOfLtOfLe',
    explicitBounds_75, existsDisjointRenaming hV, OwnAbc.S07R18Bundle.R3.Calc.leRflZMod_of
      OwnAbc.S07R18Bundle.R3.ps_mono OwnAbc.S07R18Bundle.R3.ps_and2, hBCard_3 hV, hyHB3',
    submoduleCondition_35, huEvalBound, OwnAbc.S07R18Bundle.R3.Calc.submoduleCondition9_of
      OwnAbc.S07R18Bundle.R3.ps_mono, resAct_2⟩

/-! ### Strict versions: every release theorem the proofs cite becomes a field of a hypothesis structure
(release statements verbatim via `type_of%`; the universe-polymorphic CAT(0) facts at universe 0). -/

/-- The framework facts `subgroupEquiv_16`/`hyHB_3` cite (none from the residue bundle). -/
structure SEFacts : Prop where
  distBound_3 : type_of% @ArithmeticGaussianGeometry.distBound_3
  resIdentity_5 : type_of% @ArithmeticGaussianGeometry.resIdentity_5
  isometryDistEqEq_3 : type_of% @CastRingHomSeparableCondition.isometryDistEqEq_3
  subgroupEquivMatrixEq : type_of% @GaussianGeometry.subgroupEquivMatrixEq
  subgroupEquivNatAbsEq_2 : type_of% @GaussianGeometry.subgroupEquivNatAbsEq_2
  distIdentity_12 : type_of% @L2Filtration.distIdentity_12.{0}
  distBound : type_of% @RadialMetricAction.distBound.{0}
  integrableOnEqIoi : type_of% @RadialMetricAction.integrableOnEqIoi.{0}
  powEqMatrix : type_of% @RadialMetricAction.powEqMatrix.{0}
  valueNonneg : type_of% @RadialMetricAction.valueNonneg.{0}
  renamingOf : type_of% @ResidueGeometry.EquivPermCondition.renaming
  existsDisjoint : type_of% @ResidueGeometry.existsDisjoint
  indepInProof : type_of% @ResidueGeometry.indepInProof
  disjointMonoRight_2 : type_of% @DependsOnRenamingTheory.disjointMonoRight_2
  lawLoc : type_of% @DependsOnRenamingTheory.lawLoc
  subMass_2 : type_of% @DependsOnRenamingTheory.subMass_2
  addIdentityNegAddRevEq_2 : type_of% @ExplicitBounds.NegAddRevTheory.addIdentityNegAddRevEq_2.{0}

/-- The facts `logBoundLtOfLtOfLe` cites: step-generation/integrality bookkeeping and the box-sum degree bound
`logBound_70` (the one real estimate). -/
structure LBFacts : Prop where
  actNatAbsEq : type_of% @ArakelovDegree.actNatAbsEq
  valueNonneg_4 : type_of% @ArakelovDegree.valueNonneg_4
  fbox : type_of% @ArithmeticGaussianGeometry.IsFiniteStepGenerated.box
  valuationStrictBound : type_of% @ArithmeticGaussianGeometry.IsFiniteStepGenerated.valuationStrictBound
  ibox : type_of% @BinaryForms.IsIntegerStepWithin.box
  mono : type_of% @BinaryForms.IsIntegerStepWithin.mono
  valueNonneg : type_of% @RadialMetricAction.valueNonneg.{0}
  logBound_70 : type_of% @TransIsBigOCeilLtAddOneTheory.logBound_70
  mapTopMapBot : type_of% @TransIsBigOCeilLtAddOneTheory.mapTopMapBot

theorem powEqDist2_strict (Fs : SEFacts) {A : ArithmeticGaussianGeometry} (g : subgroupEquiv) (y : A.M.F) :
    radius (y ⊞₂ g • y).shiftByNegFirstMoment ^ 2 = 4 * radius y.shiftByNegFirstMoment ^ 2 - dist y (g • y) ^ 2 := by
  have hENNRealGt : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have sqrtLog_7 : radius (g • y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment :=
    Fs.isometryDistEqEq_3 g y
  have spanUniv_33 : (g • y).firstMoment = y.firstMoment := Fs.subgroupEquivMatrixEq A.toGaussianGeometry g y
  have prodMulDistribHprod := Fs.powEqMatrix y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment
  have hdist := Fs.integrableOnEqIoi y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment
  have hctr : dist y (g • y) ^ 2 = dist y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment ^ 2 := by
    rw [Fs.distIdentity_12 hENNRealGt y (g • y), spanUniv_33]
    ring
  rw [← Fs.addIdentityNegAddRevEq_2]
  rw [sqrtLog_7] at prodMulDistribHprod hdist
  linarith

theorem subgroupEquiv16_strict (Fs : SEFacts) (hT : ScalarColumnImageDistCondition) (transferInProof_4 : SubgroupEquivSupportMonomial_2) :
    RootAckCardCondition := by
  classical
  intro A d n S I y e m finrankLog_3 ⟨B₁, hB₁, valuationAlgebraMap_5⟩ he hAddLeFoldl
  have hSubmoduleEqBy_5 : ∀ g : subgroupEquiv, S.NumberFieldLogHeightCondition_3 (g • y) := fun g => by
    obtain ⟨onePointData, hInt, hD⟩ := finrankLog_3
    obtain ⟨h₁, h₂, h₃⟩ := transferInProof_4 d y S.dimCondition g onePointData hInt
    exact ⟨h₁, h₂, h₃.le.trans hD⟩
  have htrImpl : 0 ≤ S.dimCondition_2 := Real.sqrt_nonneg _
  have hred (P : Nat.Primes) (k : subgroupEquiv) : A.reduceFiltration P (k • y) = k • A.reduceFiltration P y :=
    Fs.resIdentity_5 P k y
  have hcard (B B' : Finset Nat.Primes) (h : (B.card : ℝ) ≤ m) (h' : (B'.card : ℝ) ≤ S.rootAck_2) :
      ((B ∪ B').card : ℝ) ≤ m + S.rootAck_2 := by
    have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  obtain ⟨N₀, hN₀⟩ := existsSupMono' S.idealNeZero (fun P J => P ∉ B₁ → ∃ (Γ : Type) (E : MixedSampleSpace → Γ)
      (w : (A.res P).M.F), DependsOn E ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) ∧
        Indep E (ResidueGeometry.submoduleSize I) ∧ (∀ h : subgroupEquiv, moveVar h E = E → h • w = w) ∧
          dist (A.reduceFiltration P y) w ≤ e)
    (fun P J J' hJImpl hq hP => by
      obtain ⟨Γ, E, w, hE, hw⟩ := hq hP
      exact ⟨Γ, E, w, hE.mono (Finset.coe_subset.2 (Finset.union_subset_union_right hJImpl)), hw⟩)
    (fun P hP => by
      by_cases logHeightInProof_8 : P ∈ B₁
      · exact ⟨∅, fun h => (h logHeightInProof_8).elim⟩
      obtain ⟨Γ, E, w, overIndep_2, hfix, hdist⟩ := valuationAlgebraMap_5 P hP logHeightInProof_8
      obtain ⟨J, hJImpl⟩ := overIndep_2.1
      exact ⟨J, fun _ => ⟨Γ, E, w, hJImpl.mono (Finset.coe_subset.2 Finset.subset_union_right), overIndep_2,
        hfix, hdist⟩⟩)
  set K := N₀ \ I
  have hIK : I ∪ K = I ∪ N₀ := Finset.union_sdiff_self_eq_union
  obtain ⟨g, K', hK', hEx⟩ := Fs.existsDisjoint K I
  have hKK' : Disjoint K' K := (Finset.disjoint_union_right.1 hK').1
  have hDisjointEqDisjointUnionRight : Disjoint I (K ∪ K') := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_sdiff, (Finset.disjoint_union_right.1 hK').2.symm⟩
  have hSubmoduleDependsOn {Γ : Type} {E : MixedSampleSpace → Γ}
      (hE : DependsOn E ((I ∪ N₀ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex))
      (overIndep_2 : Indep E (ResidueGeometry.submoduleSize I)) :=
    Fs.disjointMonoRight_2 E I K K' g hDisjointEqDisjointUnionRight hKK' (by rwa [hIK]) hEx overIndep_2
  obtain ⟨g', N', hNN', hfarImpl, homogeneousComponentMemMove⟩ := Fs.subMass_2 y finrankLog_3.1 (I ∪ N₀)
  obtain ⟨B₃, hEncardLePow, h₃⟩ := hT S y (g' • y) finrankLog_3 (hSubmoduleEqBy_5 g')
  obtain ⟨P, hPW, logHeightInProof_8⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₃) (t := S.idealNeZero) <| by
    have : ((B₁ ∪ B₃).card : ℝ) < S.idealNeZero.card := by
      linarith [hcard B₁ B₃ hB₁ hEncardLePow, (Nat.cast_nonneg _ : (0 : ℝ) ≤ B₃.card).trans hEncardLePow]
    exact_mod_cast this
  rw [Finset.mem_union, not_or] at logHeightInProof_8
  obtain ⟨Γ, E, w, primesInProof_23, overIndep_2, hfix, hdist⟩ := hN₀ P hPW logHeightInProof_8.1
  obtain ⟨-, -, hHKK_2, -⟩ := h₃ P hPW logHeightInProof_8.2
  rw [hred P g'] at hHKK_2
  have heq := Fs.lawLoc E w g g' hfix (hSubmoduleDependsOn primesInProof_23 overIndep_2).1
    (Fs.indepInProof (homogeneousComponentMemMove E primesInProof_23) primesInProof_23 hNN'.symm)
  have hlip : dist (A.reduceFiltration P y) (g • A.reduceFiltration P y) ≤ dist y (g • y) := by
    simpa [hred] using (Fs.distBound_3 (A := A) P).dist_le_mul y (g • y)
  have a₁ := dist_triangle4 w (A.reduceFiltration P y) (g • A.reduceFiltration P y) (g • w)
  have a₂ := dist_triangle4 (A.reduceFiltration P y) w (g' • w) (g' • A.reduceFiltration P y)
  have b₁ := dist_smul g (A.reduceFiltration P y) w
  have b₂ := dist_smul g' w (A.reduceFiltration P y)
  have b₃ := dist_comm w (A.reduceFiltration P y)
  have hAlgebraMapIdentity_15 : Real.sqrt 2 * radius y.shiftByNegFirstMoment ≤ dist y (g' • y) := by
    have h₀ : 0 ≤ Real.sqrt 2 * radius y.shiftByNegFirstMoment :=
      mul_nonneg (Real.sqrt_nonneg _) (Fs.valueNonneg _)
    refine (pow_le_pow_iff_left₀ h₀ dist_nonneg two_ne_zero).1 ?_
    rw [hfarImpl, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : radius (y ⊞₂ g • y).shiftByNegFirstMoment ≤
      Real.sqrt 2 * radius y.shiftByNegFirstMoment + (4 * e + S.dimCondition_2) :=
    xLeSqrt7' (Fs.valueNonneg _) (Fs.valueNonneg _) (by linarith)
      (powEqDist2_strict Fs g y) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := hT S y (g • y) finrankLog_3 (hSubmoduleEqBy_5 g)
  refine ⟨g, ⟨K ∪ K', hDisjointEqDisjointUnionRight, (Fs.renamingOf hEx).1⟩, hnorm,
    B₁ ∪ B₂, hcard B₁ B₂ hB₁ hB₂, fun Q hQ hQLeB => ?_⟩
  rw [Finset.mem_union, not_or] at hQLeB
  obtain ⟨Γ, E, w, primesInProof_23, overIndep_2, hfix, hdist⟩ := hN₀ Q hQ hQLeB.1
  obtain ⟨-, prodMulDistribHprod, -, -⟩ := h₂ Q hQ hQLeB.2
  rw [hred Q g] at prodMulDistribHprod
  refine ⟨Γ × Γ, ResidueGeometry.pairVariables (moveVar g E) E, w ⊞₂ g • w,
    (hSubmoduleDependsOn primesInProof_23 overIndep_2).2, fun h hh => ?_, ?_⟩
  · have hgEImpl : moveVar h (moveVar g E) = moveVar g E := congrArg (fun F ω => (F ω).1) hh
    have hw : h • w = w := hfix h (congrArg (fun F ω => (F ω).2) hh)
    have hEvalEqZero : h • g • w = g • w := by
      have hc := hfix (g⁻¹ * h * g) <| by
        change moveVar g⁻¹ (moveVar h (moveVar g E)) = E
        rw [hgEImpl]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω)
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hc
    exact (Fs.subgroupEquivNatAbsEq_2 (A.res Q) h w (g • w)).trans (congrArg₂ (· ⊞₂ ·) hw hEvalEqZero)
  · have := Fs.distBound (A.reduceFiltration Q y) (g • A.reduceFiltration Q y) w (g • w)
    have := dist_smul g (A.reduceFiltration Q y) w
    linarith [dist_triangle (A.reduceFiltration Q (y ⊞₂ g • y)) (A.reduceFiltration Q y ⊞₂ g • A.reduceFiltration Q y)
      (w ⊞₂ g • w)]

theorem logBoundLtOfLtOfLe_strict (Fs : LBFacts) (hSE : RootAckCardCondition) : SumIdentityCondition := by
  intro A d _ S I Φ a a' μ hΦ ha ha' hμ hByIdentity_2 j
  have c0 : 0 ≤ S.rootAck := S.finrankFinrankPos_2.nonneg
  have matrixInProof_11 : 0 ≤ S.rootAck * (S.dimCondition : ℝ) ^ 2 := by positivity
  have htrImpl : 0 ≤ S.dimCondition_2 := Real.sqrt_nonneg _
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have hLe_89 : √2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBound_2 _ _ _
    simp only [pow_zero, one_mul] at hρ hMaxBound_2
    have h1 := hΦ.le y ⟨xEqZero, Fs.mono ly hρ, by linarith⟩
    have h2 : 0 ≤ a' * radius y.shiftByNegFirstMoment := mul_nonneg ha' (Fs.valueNonneg _)
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBound_2 hsym he hm
    have hD0 := Fs.valueNonneg_4 d xEqZero
    have hRStrictBound : ρ ≤ S.dimCondition := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algebraMapInProof_151 : 2 ^ j * (2 * ρ) ≤ S.dimCondition := by rwa [← mul_assoc, ← pow_succ]
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [pow_succ] at hMaxBound_2
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.rootAck_2 := mul_nonneg (Nat.cast_nonneg j) hByIdentity_2
    have hDD : D + 2 * S.rootAck * (S.dimCondition : ℝ) ^ 2 ≤ S.ackCondition := by nlinarith
    have low : S.NumberFieldLogHeightCondition_3 y := ⟨xEqZero, Fs.mono ly hRStrictBound, by linarith⟩
    obtain ⟨g, hoff, hnorm, hIsSymmEqMatrix⟩ := hSE S I y e m low hsym he (by linarith)
    have fg : A.IsFiniteStepGenerated (g • y) := Fs.valuationStrictBound xEqZero g
    have logLeNatAbs : BinaryForms.IsIntegerStepWithin (g • y) S.dimCondition :=
      Fs.mapTopMapBot (Fs.mono ly hRStrictBound) g
    have Dg : d.D (g • y) = d.D y := Fs.actNatAbsEq d g xEqZero
    have hMonoIdentity_8 : S.NumberFieldLogHeightCondition_3 (g • y) := ⟨fg, logLeNatAbs, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low hMonoIdentity_8
    have hi := hΦ.inv g y hoff low
    have mvPolynomialInProof_15 : BinaryForms.IsIntegerStepWithin (y ⊞₂ g • y) (2 * ρ) := by
      rw [two_mul]; exact Fs.ibox ly (Fs.mapTopMapBot ly g)
    have prodMulDistribHprod := Fs.logBound_70 d c0 S.finrankFinrankPos_2.box
      S.hOneLeDimCondition xEqZero fg (Fs.mono ly hRStrictBound) logLeNatAbs
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.rootAck * (S.dimCondition : ℝ) ^ 2) (2 *
        e + S.dimCondition_2)
      (m + S.rootAck_2) (Fs.fbox xEqZero fg) mvPolynomialInProof_15 (by linarith) algebraMapInProof_151 (by linarith)
      hIsSymmEqMatrix (by linarith) (by linarith)
    have hT : a / √2 ^ (j + 1) * √2 = a / √2 ^ j := by
      rw [pow_succ]; field_simp
    have htle : a / √2 ^ j ≤ a := div_le_self ha (one_le_pow₀ hs1)
    have ht0Impl : 0 ≤ a / √2 ^ j := by positivity
    set t := a / √2 ^ j
    set T := a / √2 ^ (j + 1)
    set s := √2
    set Y := radius y.shiftByNegFirstMoment
    set Z := radius (y ⊞₂ g • y).shiftByNegFirstMoment
    have hY : 0 ≤ Y := Fs.valueNonneg _
    have hPowEqLeTrans_3 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hc : 0 ≤ 4 * e + S.dimCondition_2 := by linarith
    have k2Impl : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.dimCondition_2)) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have k3 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * hPowEqLeTrans_3
    have k4 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLe_89 hY) ha'
    have k5 : t * (4 * e + S.dimCondition_2) ≤ a * (4 * e + S.dimCondition_2) :=
        mul_le_mul_of_nonneg_right htle hc
    have frameInProof_7 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.dimCondition_2) := by positivity
    nlinarith

theorem hyHB3_strict (Fs : SEFacts) (hT : ScalarColumnImageDistCondition) : RootAckCondition_2 := by
  intro A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHeightInProof_8 E hE => ?_⟩
  · calc ((B ∪ B' ∪ C).card : ℝ) ≤ B.card + B'.card + C.card := by
          exact_mod_cast (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ m + m' + S.rootAck_2 := by gcongr
  simp only [Finset.mem_union, not_or] at logHeightInProof_8
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := logHeightInProof_8
  obtain ⟨u, hu, d₁⟩ := hw P hP hP₁ E hE
  obtain ⟨u', hu', d₂⟩ := hw' P hP hP₂ E hE
  refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
  · change (A.res P).actFiltration g (u ⊞₂ u') = u ⊞₂ u'
    rw [Fs.subgroupEquivNatAbsEq_2]
    exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
  · have t := (hc P hP hP₃).2.1
    have powBoundCastInjective :=
      Fs.distBound (A.reduceFiltration P y) (A.reduceFiltration P y') u u'
    have triImpl := dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y')
      (u ⊞₂ u')
    linarith


theorem seFacts : SEFacts := ⟨ArithmeticGaussianGeometry.distBound_3, ArithmeticGaussianGeometry.resIdentity_5,
  CastRingHomSeparableCondition.isometryDistEqEq_3, GaussianGeometry.subgroupEquivMatrixEq,
  GaussianGeometry.subgroupEquivNatAbsEq_2, L2Filtration.distIdentity_12, RadialMetricAction.distBound,
  RadialMetricAction.integrableOnEqIoi, RadialMetricAction.powEqMatrix, RadialMetricAction.valueNonneg,
  ResidueGeometry.EquivPermCondition.renaming, ResidueGeometry.existsDisjoint, ResidueGeometry.indepInProof,
  disjointMonoRight_2, lawLoc, subMass_2, ExplicitBounds.NegAddRevTheory.addIdentityNegAddRevEq_2⟩

theorem lbFacts : LBFacts := ⟨ArakelovDegree.actNatAbsEq, ArakelovDegree.valueNonneg_4,
  ArithmeticGaussianGeometry.IsFiniteStepGenerated.box,
  ArithmeticGaussianGeometry.IsFiniteStepGenerated.valuationStrictBound, BinaryForms.IsIntegerStepWithin.box,
  BinaryForms.IsIntegerStepWithin.mono, RadialMetricAction.valueNonneg, TransIsBigOCeilLtAddOneTheory.logBound_70,
  TransIsBigOCeilLtAddOneTheory.mapTopMapBot⟩

/-- Drop-ins through the strict layers (same statements as the release, residue bundle not read). -/
theorem subgroupEquiv16'' : RootAckCardCondition :=
  subgroupEquiv16_strict seFacts SubalgebraDifferentiableOnCondition.hyPrimes
    SubalgebraDifferentiableOnCondition.explicitBounds_78
theorem logBoundLtOfLtOfLe'' : SumIdentityCondition := logBoundLtOfLtOfLe_strict lbFacts subgroupEquiv16''
theorem hyHB3'' : RootAckCondition_2 := hyHB3_strict seFacts SubalgebraDifferentiableOnCondition.hyPrimes

end OwnAbc.S07R18Bundle.Ren


/-! # Round 18 (b): the bundle's two direct consumers on the `fieldIdentity_11/15` path, fields as hypotheses

`valuationIdentity_5` (the three-part renaming-theory condition for `−λ_{q,n}`: box sub-additivity, near-invariance under
`g`, lower bound) reads exactly fields 4 (`succBoxMem`), 2 (`evalIdentity_25`) and 3 (`lipschitz`); `fieldIdentity_15`
reads exactly fields 9 (`mvPolynomialEqLam`) and 10 (`matrixSupportMonomial`). Release proofs copied, projections of the
bundle replaced by the hypotheses; private helpers copied (`logLePow20'`, `mulLePow29'`). -/

namespace OwnAbc.S07R18Bundle.Cons
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open ExplicitBounds ExplicitBounds.PrimeLevels
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem logLePow20' {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have differentiableOnEqExp : Real.log (2 * R) ≤ 2 * R :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := by gcongr
    _ = 2 * c * (R : ℝ) ^ 2 := by ring


theorem mulLePow29' {a b m c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hc : 2 * c ≤ 2 * m * a ^ 2 + m ^ 2 * b ^ 2) : √(2 * c) ≤ m * (2 * a + b) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg m),
    mul_nonneg (sq_nonneg a) (sub_nonneg.2 hm)]


variable {R : DepSubmoduleDisjointSpanDepData K dep τ} {q : Nat.Primes} {m : ℕ}
open ValuationCondition_4

theorem valuationIdentity5_of (h2 : PrimesStepTheory.PrimesSubgroupEquivCondition_4)
    (h3 : PrimesStepTheory.PrimesIntegralIdentityCondition_5) (h4 : PrimesStepTheory.PrimesIntegralIdentityCondition_9)
    (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m) :
    DependsOnRenamingTheory.NumberFieldOrderReductionCondition K.level R.I (fun y => -PrimesStepTheory.logInProof_34 d q (R.iffLinearIndependentSubmodule q m) y)
      ((K.Q : ℝ) ^ 8 * K.levelLam * K.J) (K.logFinrank_3 60 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
  have hvol : (A.pl q).integralIdentity (R.iffLinearIndependentSubmodule q m) = 0 := ((A.pl q).integralIdentityIdentity _ 0).2.1
  refine ⟨fun y z hy hz => ?_, fun g y hg' hy => ?_, fun y hy => ?_⟩
  · have := (h4 A d q (R.iffLinearIndependentSubmodule q m) hvol).2 K.level.rootAck y z
      K.level.dimCondition K.level.finrankFinrankPos_2.box
      K.level.hOneLeDimCondition hy.1 hz.1 hy.2.1 hz.2.1
    have := logLePow20' K.level.finrankFinrankPos_2.nonneg K.level.hOneLeDimCondition
    linarith [h.powLeAdd]
  · obtain ⟨I', hdisj, hAevalIdentity_4⟩ := hg'
    have edgeInProof_6 : ExplicitBoundsCondition (submoduleInProof_91 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [show submoduleInProof_91 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl from
        funext fun x => ResidueGeometry.Renaming.zIdentity_2 hAevalIdentity_4 hdisj.symm (R.dependsOnInl x)]
      exact (show ExplicitBoundsCondition (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 by simp [ExplicitBoundsCondition, ResidueGeometry.eventProbability]).trans
        h.arithmeticOrder.1.le
    have hd := hg.distLeLogFinrank h hs g edgeInProof_6
    have e1 := (h2 A d q g (g⁻¹ • R.iffLinearIndependentSubmodule q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (h3 A d q (g⁻¹ • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m)
      ((A.integralIdentityIdentity_3 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m) =
        dist (g • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hn : 0 ≤ radius y.shiftByNegFirstMoment := dist_nonneg
    have hMBound : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have := h.powBoundInProof_37 (i := 0) (j := 13) (by norm_num)
      have := h.powIdentity_81
      nlinarith [hg.hi, h.powLeLog.1, h.valuePos_36]
    have hstepImpl : Real.log ((q : ℕ) : ℝ) * (radius y.shiftByNegFirstMoment * dist (g⁻¹ • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m))
        ≤ K.logFinrank_3 60 * K.J * radius y.shiftByNegFirstMoment := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (radius y.shiftByNegFirstMoment * dist (g • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (radius y.shiftByNegFirstMoment * (m * (3 * K.logFinrank_3 60))) := by gcongr
        _ = K.logFinrank_3 60 * radius y.shiftByNegFirstMoment * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.logFinrank_3 60 * radius y.shiftByNegFirstMoment * K.J := by
          gcongr
          exact mul_nonneg (h.logFinrankPos 60).le hn
        _ = K.logFinrank_3 60 * K.J * radius y.shiftByNegFirstMoment := by ring
    change -PrimesStepTheory.logInProof_34 d q (R.iffLinearIndependentSubmodule q m) y - K.logFinrank_3 60 * K.J * radius y.shiftByNegFirstMoment ≤
      -PrimesStepTheory.logInProof_34 d q (R.iffLinearIndependentSubmodule q m) (A.toGaussianGeometry.actFiltration g y)
    rw [e1]
    linarith [(abs_le.1 e2).2]
  · calc -PrimesStepTheory.logInProof_34 d q (R.iffLinearIndependentSubmodule q m) y
        ≤ Real.log ((q : ℕ) : ℝ) * dist (R.iffLinearIndependentSubmodule q m) L2Point.o * radius y.shiftByNegFirstMoment :=
          (h3 A d q _ _ hvol hvol).2.2.2.1 y hy.1
      _ ≤ (K.Q : ℝ) ^ 8 * K.levelLam * K.J * radius y.shiftByNegFirstMoment :=
          mul_le_mul_of_nonneg_right (hg.levelLevelCondition h hs) dist_nonneg

theorem fieldIdentity15_of (h9 : PrimesStepTheory.PrimesMatrixCondition_12)
    (h10 : PrimesStepTheory.PrimesSupportMonomialCondition_8) (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m)
    (ω : ι → ℝ≥0) (hω : ∀ l, ω l = τ l ∨ ω l = 0) (hc : R.ScalarColumnImageLevelCondition q ω) :
    LevelConditionDepCondition K q (R.iffLinearIndependentSubmodule q m) R.fieldIdentity ω (R.depInProof_68 q m ω) := by
  intro x hx
  have evalEqZero_3 := (LevelLevelData.levelInProof_3 h (Z' := R.fieldIdentity) 1 R.depFilter (fun α => (depBound_10 h _).2)
    (cardBound_13 h hs).2.2).2.1
  have hOneDistinct_2 : ∀ β : FamElimInrDepNilData dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.FamElimInrDepNilData.submatrixIdentity β) ≤ 1 := fun β =>
    ⟨zero_le_one, by rcases hω (G.FamElimInrDepNilData.submatrixIdentity β) with e | e <;> simp [e, hs.hOneBound_13]⟩
  have hPowEqBy_395 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.powBoundInProof_56 (show 23 < 59 by norm_num)
    have := h.oneLePow_3 10
    have : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [h.hLe_4]) (by norm_num)
    have : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    linarith
  have valuePosOneNeZero : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.powBoundInProof_56 (show 10 < 59 by norm_num)
    omega
  have hSingleIdentity_5 := ((R.depMatrix ω).distLevel h evalEqZero_3 (hx.valuationLeSize h (K.Q ^ 13)) (by norm_num) le_rfl hPowEqBy_395).1
  have hxx := (hx.distLevel h evalEqZero_3 hx le_rfl le_rfl valuePosOneNeZero).2.2.1
  have hCutEqMin := levelLeLevelLam_3 h hs ω hω
  have hwt := (depLeLam h hs 1 0 _ hOneDistinct_2).1
  simp only [Nat.cast_one, one_smul, one_mul] at hwt
  have hJImpl := h.valuePos_3
  have hlam := h.oneLeLevelLam
  have hL := h.valuePos_36
  have hQl {i : ℕ} (hi : 0 < i) : 100 * K.levelLam ≤ (K.Q : ℝ) ^ i * K.levelLam := by
    have := h.powBoundInProof_37 hi
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have erImpl (i : ℕ) : K.logFinrank_3 i ≤ K.levelLam :=
    (h.logFinrankBound_2 (Nat.zero_le i)).trans_eq K.logFinrankEqLevelLam_2
  have hZeroLeIdentity_4 : ((K.Q ^ 13 : ℕ) : ℝ) * K.logFinrank_3 50 = K.logFinrank_3 37 := by
    rw [Nat.cast_pow]; exact h.logFinrankIdentity rfl
  have e11 : K.levelInProof_2 * ((K.Q : ℝ) ^ 2 * K.levelLam) = K.logFinrank_3 11 * K.J := by
    simp only [LevelLevelData.levelInProof_2, LevelLevelData.logFinrankEqLevelLam]; field_simp
  have subNeZero : 100 * K.logFinrank_3 11 ≤ K.logFinrank_3 10 := h.logFinrankBound (by norm_num)
  have hValuePosIdentity := h.logFinrankPos 11
  have ha : radius x.shiftByNegFirstMoment ≤ K.Q * K.levelLam := by
    linarith [(abs_le.1 hxx).2, erImpl 50, pow_one (K.Q : ℝ) ▸ hQl one_pos]
  have hδ : dist (R.Θ ω).shiftByNegFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment) ≤ (K.Q : ℝ) ^ 2 * K.levelLam := by
    rw [← L2Filtration.eqOrNeFieldSimpEq]
    refine (L2Filtration.distBound_2 (show ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 from A.mass) _ _).trans ?_
    linarith [(abs_le.1 hSingleIdentity_5).2, erImpl 60, erImpl 37, hQl two_pos]
  have ht : radius (R.Θ ω).shiftByNegFirstMoment ≤ (K.Q : ℝ) ^ 13 * radius x.shiftByNegFirstMoment + (K.Q : ℝ) ^ 2 * K.levelLam := by
    have h₁ : radius (R.Θ ω).shiftByNegFirstMoment ≤ dist (R.Θ ω).shiftByNegFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment) +
        radius (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment) := dist_triangle _ _ _
    rw [RadialMetricAction.valuationIdentity_3, NNReal.coe_natCast] at h₁
    push_cast at h₁ hδ
    linarith
  have differentiableOnEqExp : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have hIntegrableIdentity : (m : ℝ) * Real.log (q : ℕ) ≤ K.levelInProof_2 :=
    hg.hi.trans (sub_le_self _ h.powLeLog.1)
  have fieldRangeInProof_3 : (K.Q : ℝ) ^ 13 * K.levelInProof_2 = K.J := h.powIdentity_81
  have hLam_3 : K.logFinrank_3 11 * K.J ≤ K.logFinrank_3 10 * K.J :=
    mul_le_mul_of_nonneg_right (by linarith) hJImpl.le
  constructor
  ·
    have hd : dist (R.depInProof_68 q m ω) (R.iffLinearIndependentSubmodule q m) ≤ m * radius (R.Θ ω).shiftByNegFirstMoment := by
      unfold DepSubmoduleDisjointSpanDepData.depInProof_68 DepSubmoduleDisjointSpanDepData.iffLinearIndependentSubmodule
      rw [RadialMetricAction.boxIdentity]
      refine ((A.pl q).integralIdentityIdentity _ _).1.trans_eq ?_
      rw [← NegAddRevTheory.addIdentityNegAddRevEq_2, dist_comm, RadialMetricAction.distIdentity_4, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3,
        NNReal.coe_natCast]
    calc Real.log (q : ℕ) * dist (R.depInProof_68 q m ω) (R.iffLinearIndependentSubmodule q m)
        ≤ m * Real.log (q : ℕ) * radius (R.Θ ω).shiftByNegFirstMoment := by
          rw [mul_comm (m : ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hd differentiableOnEqExp.le
      _ ≤ K.levelInProof_2 * ((K.Q : ℝ) ^ 13 * radius x.shiftByNegFirstMoment + (K.Q : ℝ) ^ 2 * K.levelLam) :=
          mul_le_mul hIntegrableIdentity ht (valueNonneg _) hL.le
      _ = K.J * radius x.shiftByNegFirstMoment + K.logFinrank_3 11 * K.J := by rw [mul_add, e11, ← fieldRangeInProof_3]; ring
      _ ≤ K.J * (radius x.shiftByNegFirstMoment + K.logFinrank_3 10) := by linarith
  ·
    intro v
    have hvImpl := valueNonneg v.shiftByNegFirstMoment
    unfold DepSubmoduleDisjointSpanDepData.depInProof_68 DepSubmoduleDisjointSpanDepData.iffLinearIndependentSubmodule
    rw [RadialMetricAction.boxIdentity]
    have g1 := h9 A q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.matrixIdentity_2, NNReal.coe_natCast] at g1
    have g2 := h10 A d q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0)
        R.inlDep.1.1
      (R.depMatrix ω).1.1 R.inlDep.1.2.1 (R.depMatrix ω).1.2.1 (h.oneLePow_3 24)
    push_cast at g2
    have hcol : A.scalarColumnImage q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ (1 / (K.Q : ℝ) ^ 30) ^ 2 := by
      refine hc.trans (h.trace.2.trans_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    push_cast at hcol
    have hcd : 2 * PrimesStepTheory.matrixSupportMonomial q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hcol
        ((m : ℝ) * radius (R.Θ ω).shiftByNegFirstMoment ^ 2 / (2 * (K.Q : ℝ) ^ 24))) (Nat.cast_nonneg (α := ℝ) m)
      have e : 2 * ((m : ℝ) * ((1 / (K.Q : ℝ) ^ 30) ^ 2 +
          m * radius (R.Θ ω).shiftByNegFirstMoment ^ 2 / (2 * (K.Q : ℝ) ^ 24))) =
          2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12) ^ 2 := by
        field_simp
      linarith
    have hFrameIdentity_4 := valueNonneg (R.Θ ω).shiftByNegFirstMoment
    have hsq := mulLePow29' (by positivity) (by positivity) hm1 hcd
    have hb : 2 * (1 / (K.Q : ℝ) ^ 30) + radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12 ≤
        3 * ((K.Q : ℝ) ^ 2 * K.levelLam) := by
      have hPowBound_74 : 1 / (K.Q : ℝ) ^ 30 ≤ 1 := (div_le_one (h.powStrictBound_3 30)).2 (h.powBoundInProof_51 30)
      have h12 : radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12 ≤ 2 * ((K.Q : ℝ) ^ 2 * K.levelLam) := by
        rw [div_le_iff₀ (h.powStrictBound_3 12)]
        have := mul_le_mul_of_nonneg_left ha (h.powStrictBound_3 13).le
        have := mul_le_mul_of_nonneg_right (h.powBoundInProof_81 (show 2 ≤ 14 by norm_num))
          (show 0 ≤ K.levelLam by linarith)
        linarith
      linarith [hQl two_pos]
    have hPowIdentity_9 :
        Real.log (q : ℕ) * (radius v.shiftByNegFirstMoment * √(2 * PrimesStepTheory.matrixSupportMonomial q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0)
            • R.y₀))) ≤
          3 * (radius v.shiftByNegFirstMoment * (K.logFinrank_3 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg differentiableOnEqExp.le hvImpl)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hIntegrableIdentity hb (by positivity) hL.le) hvImpl
      rw [← e11]
      linarith
    have hip := RadialMetricAction.matrixLeDist v.shiftByNegFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment) (R.Θ ω).shiftByNegFirstMoment
    rw [RadialMetricAction.matrixIdentity_2, NNReal.coe_natCast, dist_comm] at hip
    have hMulLeMulOfNonnegLeftIdentity_49 := mul_le_mul_of_nonneg_left hip hu0
    have hdist := (mul_le_mul hIntegrableIdentity (mul_le_mul_of_nonneg_left hδ hvImpl) (mul_nonneg hvImpl dist_nonneg)
      hL.le).trans_eq (show _ = radius v.shiftByNegFirstMoment * (K.logFinrank_3 11 * K.J) by rw [← e11]; ring)
    have hN : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 := by
      have e : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
        h.powIdentity_64 _ rfl
      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.powStrictBound_3 13).le
      have h₂ := mul_le_mul_of_nonneg_left hIntegrableIdentity (h.powStrictBound_3 13).le
      rw [mul_sub] at h₁
      rw [abs_le]; constructor <;> linarith
    have hε : K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.levelLam) ≤ K.logFinrank_3 11 * K.J := by
      calc _ = K.logFinrank_3 46 * K.J := by rw [LevelLevelData.logFinrankEqLevelLam]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.logFinrankBound_2 (by norm_num)) hJImpl.le
    have hMatrixIdentity_19 : -(radius v.shiftByNegFirstMoment * (K.logFinrank_3 11 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * conePairing v.shiftByNegFirstMoment x.shiftByNegFirstMoment := by
      refine neg_le_of_abs_le ((abs_mul _ _).trans_le ?_)
      calc _ ≤ K.J / (K.Q : ℝ) ^ 47 * (radius v.shiftByNegFirstMoment * (K.Q * K.levelLam)) :=
            mul_le_mul hN ((RadialMetricAction.matrixLeMul _ _).trans (mul_le_mul_of_nonneg_left ha hvImpl))
              (abs_nonneg _) (by positivity)
        _ = radius v.shiftByNegFirstMoment * (K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.levelLam)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε hvImpl
    have hMulLeMulOfNonnegLeftIdentity_6 := mul_le_mul_of_nonneg_left subNeZero (mul_nonneg hvImpl hJImpl.le)
    have subalgebraCoreCondition := mul_le_mul_of_nonneg_left g1 differentiableOnEqExp.le
    have hMulNonnegIdentity_12 := mul_nonneg hvImpl (mul_pos hValuePosIdentity hJImpl).le
    push_cast at hMulLeMulOfNonnegLeftIdentity_49 hdist
    linarith


/-- Drop-in: the release statement, fields from the release field theorems directly (not the 10-part bundle). -/
theorem valuationIdentity5' : type_of% @ValuationCondition_4.valuationIdentity_5 :=
  @fun _ _ _ _ _ _ _ _ _ _ _ _ h hs hg => valuationIdentity5_of PrimesStepTheory.degLogAct
    PrimesStepTheory.hnPolynomialLog PrimesStepTheory.logLogNatCastNonneg_3 h hs hg

theorem fieldIdentity15' : type_of% @ValuationCondition_4.fieldIdentity_15 :=
  @fun _ _ _ _ _ _ _ _ _ _ _ _ h hs hg => fieldIdentity15_of PrimesStepTheory.matrixBound_148
    PrimesStepTheory.submoduleHN_4 h hs hg

end OwnAbc.S07R18Bundle.Cons


/-! # Round 18 (c): the box-sum degree estimate `logBound_30`, its two inputs as hypotheses

`ArakelovDegree.logBound_30`: for finitely step-generated `y, z` with steps in `[−R, R]` (mesh δ), and the "box"
hypothesis `LogPrimesLogCondition C` (the global defect `primesLog y z ≥ −C R log(2R/δ)`),
`suppLog(y ⊞ z) ≤ suppLog y + suppLog z + C R log(2R/δ)`. Proof (release, copied): add the box hypothesis to the sum over
`ν.supp` of the per-prime inequality `b_ℓ(y) + b_ℓ(z) − colImage_ℓ(y,z) ≤ b_ℓ(y ⊞ z)` (`scalarColumnImageBound_3`,
the local box lemma), and bound the finite sum of column images by the full sum (`summableGtLog_2`, nonnegativity). -/

namespace OwnAbc.S07R18Bundle.BoxDeg
open ArithmeticProofFramework ArithmeticProofFramework.ArakelovDegree ArithmeticProofFramework.ArithmeticGaussianGeometry

theorem logBound30_of (SCB : type_of% @ArakelovDegree.scalarColumnImageBound_3)
    (SUM : type_of% @ArakelovDegree.summableGtLog_2)
    (NN : type_of% @ArithmeticGaussianGeometry.scalarColumnImageNonneg) :
    type_of% @ArakelovDegree.logBound_30 := by
  intro A d y z δ R ν C hC hδ hR xEqZero subringInProof_8 hy hz
  have box := hC y z δ R hδ hR xEqZero subringInProof_8 hy hz
  have part := (SUM d hδ xEqZero subringInProof_8 hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (NN ℓ y z)
  have col := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (SCB d hδ xEqZero subringInProof_8 hy hz ℓ (ν.n ℓ) (ν.integralIdentity ℓ)) (Real.log_natCast_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at col
  simp only [primesLog] at box
  simp only [suppLog]
  linarith

theorem logBound30' : type_of% @ArakelovDegree.logBound_30 :=
  logBound30_of ArakelovDegree.scalarColumnImageBound_3 ArakelovDegree.summableGtLog_2
    ArithmeticGaussianGeometry.scalarColumnImageNonneg

end OwnAbc.S07R18Bundle.BoxDeg



/-! ## (b) `locCastNonneg`, `distLeLogFinrank`, `levelLevelCondition` (the place point `Λ = (m·y₀)_q`) -/
namespace OwnAbc.S07R20Pigeon.Place
open scoped NNReal BigOperators
open ExplicitBounds ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

/-- The level-condition core read by all three: the frame lemma, the distance estimate, and their side conditions. -/
structure CoreFacts : Prop where
  /-- the frame lemma (equidistribution of the renamed residue law; round 3's `levelInProof3'`) -/
  frame : type_of% @LevelLevelData.levelInProof_3
  /-- the level-condition distance estimate `|dist y y' − ext(a,b)| ≤ e + e' + 1`, … (round 3's `distLevel'`) -/
  distLevel : type_of% @LevelLevelData.LevelCondition.distLevel
  depBound : type_of% @depBound_10
  cardBound : type_of% @cardBound_13
  pow56 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_56

/-- The place map of a scaled filtration is Lipschitz. -/
structure ScaleFacts : Prop where
  /-- the place map is 1-Lipschitz on centred filtrations, lands on volume 0, … -/
  placeLip : type_of% @GeometryPlace.integralIdentityIdentity
  scaleShift : type_of% @L2Filtration.eqOrNeFieldSimpEq.{0}
  scaleDist : type_of% @RadialMetricAction.distIdentity.{0}
  /-- centring is 1-Lipschitz (rank 1) -/
  shiftDist : type_of% @L2Filtration.distBound_2.{0}

/-- The inputs of `locCastNonneg` beyond the core. -/
structure LocFacts : Prop where
  core : CoreFacts
  scale : ScaleFacts
  /-- composing the ≤ Q¹⁵ elementary column moves -/
  univDep : type_of% @univDep_3
  /-- moving the base point: `δ ↦ δ + 2 dist(pt, pt')` -/
  basept : type_of% @SubgroupEquivDistCondition.isTranscendenceBasisInProof
  sedMono : type_of% @SubgroupEquivDistCondition.mono
  levelLam4 : type_of% @levelLeLevelLam_4
  pow64 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.powIdentity_64
  pow37 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_37
  lfId : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankIdentity
  lfAnti : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankBound_2
  lfZero : type_of% @LevelLevelData.logFinrankEqLevelLam_2
  oneLeLam : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.oneLeLevelLam
  powPos : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.powStrictBound_3
  lfPos : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankPos

/-- The inputs of `distLeLogFinrank` beyond the core. -/
structure DistFacts : Prop where
  core : CoreFacts
  scale : ScaleFacts
  /-- the place map commutes with renamings -/
  renamePlace : type_of% @ArithmeticGaussianGeometry.placeEq
  renameScale : type_of% @GaussianGeometry.subgroupEquivNatAbsEq
  locMeasure : type_of% @submoduleConditionLocMeasure
  smul : type_of% @LevelLevelData.LevelCondition.smul
  valE : type_of% @LevelLevelData.LevelCondition.valEMembership
  oneLeLF : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.oneLeLogFinrank

/-- The inputs of `levelLevelCondition` beyond the core. -/
structure LDFacts : Prop where
  core : CoreFacts
  /-- `dist((y)_q, o) = radius(y)` -/
  radiusPlace : type_of% @GeometryPlace.distIdentity_5
  scaleShift : type_of% @L2Filtration.eqOrNeFieldSimpEq.{0}
  scaleRadius : type_of% @RadialMetricAction.valuationIdentity_3.{0}
  levelLam2 : type_of% @levelLeLevelLam_2
  lfAnti : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankBound_2
  pow37 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_37
  lfZero : type_of% @LevelLevelData.logFinrankEqLevelLam_2
  lamPos : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.levelLamPos
  pos3 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.valuePos_3
  pos36 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.valuePos_36
  lfId2 : type_of% @LevelLevelData.logFinrankIdentity_2

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

/-- (release private `distBound_95`) the place map of `m·y` is `m`-Lipschitz in `y`. -/
theorem placeScale_of (PF : ScaleFacts) (q : Nat.Primes) (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine (PF.placeLip (A.pl q) _ _).1.trans ?_
  rw [PF.scaleShift, PF.scaleShift, PF.scaleDist, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (PF.shiftDist (A.pl q).totalRank_eq_one y y') (Nat.cast_nonneg m)

/-- (release private `distBound_99`) a renaming moves the place point of `m·y` by at most `m · dist(g y, y)`. -/
theorem placeRename_of (PF : ScaleFacts) (renamePlace : type_of% @ArithmeticGaussianGeometry.placeEq)
    (renameScale : type_of% @GaussianGeometry.subgroupEquivNatAbsEq) (q : Nat.Primes) (g : subgroupEquiv) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ≤
      m * dist (g • y) y := by
  rw [← (renamePlace A q g _ y ((A.pl q).isUnitIffEval y)).1, renameScale A.toGaussianGeometry]
  exact placeScale_of PF q m (g • y) y

/-- (release private `addLePow_196`) -/
theorem twoLeQ59_of (pow56 : type_of% @LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_56) (h : K.AddBoundPowBoundLevelLamLevelData) : 1 + 1 ≤ K.Q ^ 59 := by
  have := pow56 h (i := 0) (j := 59) (by norm_num)
  rw [pow_zero] at this
  omega

namespace ValuationCondition_4
variable {R : DepSubmoduleDisjointSpanDepData K dep τ} {q : Nat.Primes} {m : ℕ}

/-- `locCastNonneg`: the composite column move `univInProof(q^m)` moves the place point `Λ` little (release proof). -/
theorem locCastNonneg_of (F : LocFacts)
    (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m) :
    R.UnivDepCondition q m := by
  have hloc : ∀ α, ResidueGeometry.Loc (R.Z α) := R.hElimGt.1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hfam := (F.core.frame (K := K) h (Z' := R.Z) 1 R.hElimGt (fun α => (F.core.depBound h α).2)
    (F.core.cardBound h hs).1).2.1
  have hc := twoLeQ59_of F.core.pow56 h
  have hy := (F.core.distLevel h hfam R.depInProof_9 R.toPDet.2 (by norm_num) (by norm_num) hc).1
  have hd : dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (R.iffLinearIndependentSubmodule q m) ≤
      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.levelLam + (K.logFinrank_3 60 + K.logFinrank_3 60 + 1)) := by
    refine (placeScale_of F.scale q m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [dist_comm]
    linarith [(abs_le.1 hy).2, F.levelLam4 h hs]
  have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
    rw [F.pow64 h K.π (a := 15) (i := 5) (j := 20) rfl]
    have := F.pow37 h (i := 0) (j := 5) (by norm_num)
    rw [pow_zero] at this
    exact div_le_div_of_nonneg_left h.arithmeticOrder.1.le (by norm_num) (by linarith)
  have e1 : (K.Q : ℝ) ^ 15 * (m * K.logFinrank_3 59) = m * K.logFinrank_3 44 := by
    rw [mul_left_comm, F.lfId h (a := 15) (i := 44) rfl]
  have hQ2Impl := F.pow37 h (i := 0) (j := 2) (by norm_num)
  have hLogIdentity_13 := F.lfAnti h (i := 0) (j := 44) (by norm_num)
  have relIndexInProof_2 := F.lfAnti h (i := 0) (j := 60) (by norm_num)
  rw [F.lfZero K] at hLogIdentity_13 relIndexInProof_2
  have hunit : K.logFinrank_3 44 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.levelLam + (K.logFinrank_3 60 + K.logFinrank_3 60 + 1)) ≤
      2 * (K.Q : ℝ) ^ 2 * K.levelLam := by
    nlinarith [F.oneLeLam h]
  refine F.sedMono (F.basept (R.iffLinearIndependentSubmodule q m) (F.univDep h hs hloc
    (div_nonneg h.arithmeticOrder.1.le (F.powPos h 20).le) (mul_nonneg hm (F.lfPos h 59).le) hg.step)) hp ?_
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hunit hm]

/-- `distLeLogFinrank`: an off renaming moves `Λ` by at most `3m·logFinrank₆₀` (release proof). -/
theorem distLeLogFinrank_of (F : DistFacts)
    (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (hg : ValuationCondition_4 R q m) (g : subgroupEquiv) (hoff : ExplicitBoundsCondition (submoduleInProof_91 g (R.Z ∘
        Sum.inl)) (R.Z ∘ Sum.inl) K.π) :
    dist (g • R.iffLinearIndependentSubmodule q m) (R.iffLinearIndependentSubmodule q m) ≤ m * (3 * K.logFinrank_3 60) := by
  have elimInProof_171 : LocMeasureCondition_4 (R.Z ∘ Sum.inl) (depInProof_35 K dep ∘ Sum.inl) 0 :=
    F.locMeasure.1 R.Z (depInProof_35 K dep) 0 R.hElimGt ⟨Sum.inl, Sum.inl_injective⟩
  have hfam := (F.core.frame (K := K) h (Z' := R.Z ∘ Sum.inl) 1 elimInProof_171 (fun α => (F.core.depBound h _).2)
    (F.core.cardBound h hs).2.1).2.1
  have hc := twoLeQ59_of F.core.pow56 h
  have algebraMapInProof_147 := F.valE h (i := 99) hoff (F.smul h g (fun α => R.hElimGt.1 (Sum.inl α)) R.inlDep)
  have hy := (F.core.distLevel h hfam algebraMapInProof_147 R.inlDep (by norm_num) (by norm_num) hc)
  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.logFinrank_3 60 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, F.oneLeLF h (i := 60) le_rfl]
  exact (placeRename_of F.scale F.renamePlace F.renameScale q g m R.y₀).trans (mul_le_mul_of_nonneg_left this m.cast_nonneg)

/-- `levelLevelCondition`: `log q · dist(Λ, o) ≤ Q⁸ λ J` (release proof). -/
theorem levelLevelCondition_of (F : LDFacts)
    (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m) :
    LogDistCondition_2 K q (R.iffLinearIndependentSubmodule q m) := by
  have hfam := (F.core.frame (K := K) h (Z' := R.Z) 1 R.hElimGt (fun α => (F.core.depBound h α).2)
    (F.core.cardBound h hs).1).2.1
  have hc := twoLeQ59_of F.core.pow56 h
  have hy := (F.core.distLevel h hfam R.depInProof_9 R.depInProof_9 (by norm_num) (by norm_num)
    hc).2.2.1
  have hN : 0 ≤ radius R.y₀.shiftByNegFirstMoment := by
    rw [← F.radiusPlace (A.pl q)]
    exact dist_nonneg
  have hlu : m * Real.log (q : ℕ) ≤ K.levelInProof_2 := by linarith [hg.hi, h.powLeLog.1]
  have hLamIdentity_6 : K.logFinrank_3 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.levelLam / 2 * K.J := by
    have h1 := F.lfAnti h (i := 0) (j := 73) (by norm_num)
    have h2 := F.pow37 h (i := 0) (j := 8) (by norm_num)
    rw [F.lfZero K, pow_zero] at *
    exact mul_le_mul_of_nonneg_right (by nlinarith [F.lamPos h]) (F.pos3 h).le
  unfold LogDistCondition_2 DepSubmoduleDisjointSpanDepData.iffLinearIndependentSubmodule
  rw [F.radiusPlace, F.scaleShift, F.scaleRadius, NNReal.coe_natCast]
  calc Real.log (q : ℕ) * (m * radius R.y₀.shiftByNegFirstMoment) = (m * Real.log (q : ℕ)) * radius R.y₀.shiftByNegFirstMoment := by ring
    _ ≤ K.levelInProof_2 * (SubalgebraDifferentiableOnCondition.extIffInProof K.level (depInProof_32 K dep τ) 0 + K.logFinrank_3 60) :=
        by
        gcongr
        · exact (F.pos36 h).le
        · linarith [(abs_le.1 hy).2]
    _ = K.levelInProof_2 * SubalgebraDifferentiableOnCondition.extIffInProof K.level (depInProof_32 K dep τ) 0 + K.logFinrank_3 73 *
        K.J := by
        rw [mul_add, F.lfId2 K]
    _ ≤ (K.Q : ℝ) ^ 8 * K.levelLam * K.J := by
        linarith [F.levelLam2 h hs]

end ValuationCondition_4
end OwnAbc.S07R20Pigeon.Place


/-! ## Plugs: every field given explicitly by the release leaf (drop-ins with the release statements) -/
namespace OwnAbc.S07R20Pigeon.Plug
open ExplicitBounds ExplicitBounds.PrimesStepTheory ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction
open OwnAbc.S07R20Pigeon.Place

theorem coreFacts : CoreFacts :=
  { frame := LevelLevelData.levelInProof_3
    distLevel := LevelLevelData.LevelCondition.distLevel
    depBound := depBound_10
    cardBound := cardBound_13
    pow56 := LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_56 }

theorem scaleFacts : ScaleFacts :=
  { placeLip := GeometryPlace.integralIdentityIdentity
    scaleShift := L2Filtration.eqOrNeFieldSimpEq
    scaleDist := RadialMetricAction.distIdentity
    shiftDist := L2Filtration.distBound_2 }

theorem locFacts : LocFacts :=
  { core := coreFacts
    scale := scaleFacts
    univDep := univDep_3
    basept := SubgroupEquivDistCondition.isTranscendenceBasisInProof
    sedMono := SubgroupEquivDistCondition.mono
    levelLam4 := levelLeLevelLam_4
    pow64 := LevelLevelData.AddBoundPowBoundLevelLamLevelData.powIdentity_64
    pow37 := LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_37
    lfId := LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankIdentity
    lfAnti := LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankBound_2
    lfZero := LevelLevelData.logFinrankEqLevelLam_2
    oneLeLam := LevelLevelData.AddBoundPowBoundLevelLamLevelData.oneLeLevelLam
    powPos := LevelLevelData.AddBoundPowBoundLevelLamLevelData.powStrictBound_3
    lfPos := LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankPos }

theorem distFacts : DistFacts :=
  { core := coreFacts
    scale := scaleFacts
    renamePlace := ArithmeticGaussianGeometry.placeEq
    renameScale := GaussianGeometry.subgroupEquivNatAbsEq
    locMeasure := submoduleConditionLocMeasure
    smul := LevelLevelData.LevelCondition.smul
    valE := LevelLevelData.LevelCondition.valEMembership
    oneLeLF := LevelLevelData.AddBoundPowBoundLevelLamLevelData.oneLeLogFinrank }

theorem ldFacts : LDFacts :=
  { core := coreFacts
    radiusPlace := GeometryPlace.distIdentity_5
    scaleShift := L2Filtration.eqOrNeFieldSimpEq
    scaleRadius := RadialMetricAction.valuationIdentity_3
    levelLam2 := levelLeLevelLam_2
    lfAnti := LevelLevelData.AddBoundPowBoundLevelLamLevelData.logFinrankBound_2
    pow37 := LevelLevelData.AddBoundPowBoundLevelLamLevelData.powBoundInProof_37
    lfZero := LevelLevelData.logFinrankEqLevelLam_2
    lamPos := LevelLevelData.AddBoundPowBoundLevelLamLevelData.levelLamPos
    pos3 := LevelLevelData.AddBoundPowBoundLevelLamLevelData.valuePos_3
    pos36 := LevelLevelData.AddBoundPowBoundLevelLamLevelData.valuePos_36
    lfId2 := LevelLevelData.logFinrankIdentity_2 }

theorem locCastNonneg' : type_of% @ValuationCondition_4.locCastNonneg :=
  @fun _ _ _ _ _ _ _ _ _ _ _ _ h hs hg =>
    Place.ValuationCondition_4.locCastNonneg_of locFacts h hs hg

theorem distLeLogFinrank' : type_of% @ValuationCondition_4.distLeLogFinrank :=
  @fun _ _ _ _ _ _ _ _ _ _ _ _ h hs hg g hoff =>
    Place.ValuationCondition_4.distLeLogFinrank_of distFacts h hs hg g hoff

theorem levelLevelCondition' : type_of% @ValuationCondition_4.levelLevelCondition :=
  @fun _ _ _ _ _ _ _ _ _ _ _ _ h hs hg =>
    Place.ValuationCondition_4.levelLevelCondition_of ldFacts h hs hg

end OwnAbc.S07R20Pigeon.Plug

/-! ## Audit (round 20, (b)) -/
open ExplicitBounds ExplicitBounds.PrimeLevels.LevelLevelData ExplicitBounds.PrimeLevels.ValuationCondition_4
  ExplicitBounds.PrimesStepTheory ExplicitBounds.PrimeLevels

-- (G) of round 18, validation, with attribution
-- (run M) #b18! fieldIdentity_11 with valuationIdentity_5 => OwnAbc.S07R18Bundle.Cons.valuationIdentity5', SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R18Bundle.R3.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R18Bundle.R3.Calc.mono', LevelCondition.smul => OwnAbc.S07R18Bundle.R3.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R18Bundle.R3.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R18Bundle.R3.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R18Bundle.R3.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R18Bundle.R3.Calc.distLevel', levelInProof_3 => OwnAbc.S07R18Bundle.R3.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R18Bundle.R3.Calc.levelConditionIff', LevelCondition.renameToRingHom => OwnAbc.S07R18Bundle.R3.Calc.renameToRingHom', LevelCondition.valuationLeSize => OwnAbc.S07R18Bundle.R3.Calc.valuationLeSize', LevelCondition.levelInProof => OwnAbc.S07R18Bundle.R3.Calc.levelInProof' block maxConditionCardCondition OwnAbc.S07R18Bundle.R3.leRflHyPrimes' DependsOnRenamingTheory.lawLocSubMass bundle watch sumCongrMatrixBound add OwnAbc.S07R18Bundle.Ren.logBoundLtOfLtOfLe'' OwnAbc.S07R18Bundle.R3.Calc.leRflZMod_of OwnAbc.S07R18Bundle.R3.ps_mono OwnAbc.S07R18Bundle.R3.ps_and2 DependsOnRenamingTheory.existsDisjointRenaming
-- (G) with our drop-ins for locCastNonneg / levelLevelCondition / distLeLogFinrank
-- (run M) #b18! fieldIdentity_11 with locCastNonneg => OwnAbc.S07R20Pigeon.Plug.locCastNonneg', levelLevelCondition => OwnAbc.S07R20Pigeon.Plug.levelLevelCondition', distLeLogFinrank => OwnAbc.S07R20Pigeon.Plug.distLeLogFinrank', valuationIdentity_5 => OwnAbc.S07R18Bundle.Cons.valuationIdentity5', SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R18Bundle.R3.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R18Bundle.R3.Calc.mono', LevelCondition.smul => OwnAbc.S07R18Bundle.R3.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R18Bundle.R3.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R18Bundle.R3.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R18Bundle.R3.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R18Bundle.R3.Calc.distLevel', levelInProof_3 => OwnAbc.S07R18Bundle.R3.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R18Bundle.R3.Calc.levelConditionIff', LevelCondition.renameToRingHom => OwnAbc.S07R18Bundle.R3.Calc.renameToRingHom', LevelCondition.valuationLeSize => OwnAbc.S07R18Bundle.R3.Calc.valuationLeSize', LevelCondition.levelInProof => OwnAbc.S07R18Bundle.R3.Calc.levelInProof' block maxConditionCardCondition OwnAbc.S07R18Bundle.R3.leRflHyPrimes' DependsOnRenamingTheory.lawLocSubMass bundle watch sumCongrMatrixBound add OwnAbc.S07R18Bundle.Ren.logBoundLtOfLtOfLe'' OwnAbc.S07R18Bundle.R3.Calc.leRflZMod_of OwnAbc.S07R18Bundle.R3.ps_mono OwnAbc.S07R18Bundle.R3.ps_and2 DependsOnRenamingTheory.existsDisjointRenaming
-- the three, release and ours, in round 3's (D) (constituents)
-- (run M) #b18! locCastNonneg levelLevelCondition distLeLogFinrank with SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R18Bundle.R3.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R18Bundle.R3.Calc.mono', LevelCondition.smul => OwnAbc.S07R18Bundle.R3.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R18Bundle.R3.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R18Bundle.R3.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R18Bundle.R3.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R18Bundle.R3.Calc.distLevel', levelInProof_3 => OwnAbc.S07R18Bundle.R3.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R18Bundle.R3.Calc.levelConditionIff', LevelCondition.renameToRingHom => OwnAbc.S07R18Bundle.R3.Calc.renameToRingHom', LevelCondition.valuationLeSize => OwnAbc.S07R18Bundle.R3.Calc.valuationLeSize', LevelCondition.levelInProof => OwnAbc.S07R18Bundle.R3.Calc.levelInProof' block bundle watch
-- (run M) #b18 OwnAbc.S07R20Pigeon.Plug.locCastNonneg' OwnAbc.S07R20Pigeon.Plug.levelLevelCondition' OwnAbc.S07R20Pigeon.Plug.distLeLogFinrank' with SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R18Bundle.R3.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R18Bundle.R3.Calc.mono', LevelCondition.smul => OwnAbc.S07R18Bundle.R3.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R18Bundle.R3.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R18Bundle.R3.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R18Bundle.R3.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R18Bundle.R3.Calc.distLevel', levelInProof_3 => OwnAbc.S07R18Bundle.R3.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R18Bundle.R3.Calc.levelConditionIff', LevelCondition.renameToRingHom => OwnAbc.S07R18Bundle.R3.Calc.renameToRingHom', LevelCondition.valuationLeSize => OwnAbc.S07R18Bundle.R3.Calc.valuationLeSize', LevelCondition.levelInProof => OwnAbc.S07R18Bundle.R3.Calc.levelInProof' block bundle watch

#check @OwnAbc.S07R20Pigeon.Plug.locCastNonneg'
#print axioms OwnAbc.S07R20Pigeon.Plug.locCastNonneg'
