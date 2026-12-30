import OwnAbc.Audit
import P.AbcPolynomialMethod.TowerConstants.ArithmeticPrimeCondition


/-! Measurement commands for round 3 (level-condition calculus). Same counting as `S07Degree`'s `#audit_proof`
(repository theorems in the closure, minus those reached by the statement's vocabulary), plus a *substituted*
closure: `#audit_subst c [a ↦ a', …]` walks the closure of `c` but, whenever it meets `a`, walks `a'` instead
(`a'` must have the same type as `a`; checked). `#audit_block c [b, …]` does not descend into the `b`s at all
(used only for parts that are provably not read; the memo says which). `#referrers c x` lists the constants in
the closure of `c` whose own type/value mentions `x` directly. No theorems. -/

open Lean Meta Elab Command

namespace OwnAbc.S07R3Level.Tools

def isRepoThm (env : Environment) (n : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? n | return false
  let mod := env.header.moduleNames[idx.toNat]!
  unless OwnAbc.Audit.isRepoModule mod do return false
  match env.find? n with
  | some (.thmInfo _) =>
    return !(n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
      env.isProjectionFn n)
  | _ => return false

/-- Closure with substitution (`subst`) and blocking (`block`). -/
partial def closureS (env : Environment) (roots : Array Name) (subst : NameMap Name) (block : NameSet) :
    NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := roots
  while !stack.isEmpty do
    let n0 := stack.back!
    stack := stack.pop
    let n := (subst.find? n0).getD n0
    if seen.contains n || block.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
  return seen

/-- Constants used by `e`, except that a structure projection applied to a *constant* bundle whose proof is a
constructor application (`b := ⟨f₁, …, fₖ⟩`, `S.fᵢ b`) contributes only the constants of the field `fᵢ` (and the
projection), not the whole bundle `b`. Used for "projection-aware" closures (`#audit_topP`).
Caution: not memoized on shared subterms; run 5 with it exhausted memory on `fieldIdentity_15`. -/
partial def usedP (env : Environment) (e : Expr) : StateM NameSet Unit := do
  match e with
  | .const n _ => modify (·.insert n)
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if let .const f _ := fn then
      if let some info := env.getProjectionFnInfo? f then
        if h : info.numParams < args.size then
          if let .const b _ := args[info.numParams] then
            if let some bv := (env.find? b).bind (·.value? (allowOpaque := true)) then
              let bargs := bv.getAppArgs
              if bv.getAppFn.isConst && info.numParams + info.i < bargs.size then
                modify (·.insert f)
                for j in [0:args.size] do
                  if j != info.numParams then usedP env args[j]!
                usedP env bargs[info.numParams + info.i]!
                return
    usedP env fn
    for a in args do usedP env a
  | .lam _ t b _ => usedP env t; usedP env b
  | .forallE _ t b _ => usedP env t; usedP env b
  | .letE _ t v b _ => usedP env t; usedP env v; usedP env b
  | .mdata _ b => usedP env b
  | .proj _ _ b => usedP env b
  | _ => pure ()

partial def closureSP (env : Environment) (roots : Array Name) (subst : NameMap Name) (block : NameSet) :
    NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := roots
  while !stack.isEmpty do
    let n0 := stack.back!
    stack := stack.pop
    let n := (subst.find? n0).getD n0
    if seen.contains n || block.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        let ((), us) := (usedP env v).run {}
        for d in us do
          unless seen.contains d do stack := stack.push d
  return seen

def vocab (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  let mut seen : NameSet := {}
  let mut stack : Array Name := ci.type.getUsedConstants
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
      if let .inductInfo iv := ci then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return seen

def beyond (env : Environment) (c : Name) (cl : NameSet) : Nat × Nat × Array Name := Id.run do
  let vb := vocab env c
  let mut tot := 0
  let mut ex : Array Name := #[]
  for n in cl do
    if isRepoThm env n then
      tot := tot + 1
      unless vb.contains n do ex := ex.push n
  return (tot, (vb.toList.filter (isRepoThm env)).length, ex.qsort (·.toString < ·.toString))

/-- Resolve a name, also allowing a private name given by its suffix (first match in the environment). -/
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

syntax substPair := ident " => " ident

/-- `#audit_subst c with a => a', … block b …`: size of `c` beyond its vocabulary, with substitutions/blocks. -/
elab "#audit_subst " c:ident " with " ps:substPair,* " block " bs:ident* : command => do
  let env ← getEnv
  let cn ← resolve c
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
  let cl := closureS env #[cn] sm bl
  let (tot, voc, ex) := beyond env cn cl
  let flags := [`ExplicitBounds.maxConditionCardCondition, `ExplicitBounds.hzErrPartsDep,
    `ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes,
    `ExplicitBounds.SubalgebraDifferentiableOnCondition.leRfl_26].map fun f =>
      s!"{f.componentsRev.head!}:{if cl.contains f then "IN" else "out"}"
  let readersOf (x : Name) : List Name := Id.run do
    let mut out : Array Name := #[]
    for m in cl do
      if let some ci := env.find? m then
        let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
        if used.contains x then out := out.push m
    return (out.qsort (·.toString < ·.toString)).toList
  let rB := readersOf `ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes
  let rM := readersOf `ExplicitBounds.maxConditionCardCondition
  logInfo m!"{cn} [subst {ps.getElems.size}, block {bs.size}]: {tot} repository theorems in closure, {voc} vocab, {ex.size} beyond the vocabulary; {flags}; readers of leRflHyPrimes (walked as leRflHyPrimes'): {rB}; readers of maxConditionCardCondition: {rM}; first: {ex.toList.take 12}"

/-- `#audit_top c with … block …`: the substituted closure of `c`, its theorems beyond `c`'s vocabulary, and for
each constant `x` named directly in `c`'s proof (or, one level down, in a private helper's proof), how many of
those it reaches. -/
elab "#audit_top " c:ident " with " ps:substPair,* " block " bs:ident* : command => do
  let env ← getEnv
  let cn ← resolve c
  let mut sm : NameMap Name := {}
  for p in ps.getElems do
    sm := sm.insert (← resolve p.raw[0]) (← resolve p.raw[2])
  let mut bl : NameSet := {}
  for b in bs do bl := bl.insert (← resolve b)
  let cl := closureS env #[cn] sm bl
  let (_, _, ex) := beyond env cn cl
  let exS : NameSet := ex.foldl (·.insert ·) {}
  let some ci := env.find? cn | throwError "?"
  let direct := ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  -- expand private helpers one level
  let mut roots : Array Name := #[]
  for x in direct do
    let x' := (sm.find? x).getD x
    if (x'.toString.splitOn "_private").length > 1 then
      if let some cx := env.find? x' then
        for y in ((cx.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
          roots := roots.push y
    roots := roots.push x
  let mut rows : Array (Nat × Name) := #[]
  let mut done : NameSet := {}
  for x in roots do
    if done.contains x then continue
    done := done.insert x
    let clx := closureS env #[x] sm bl
    let mut k := 0
    for m in clx do
      if exS.contains m then k := k + 1
    if k ≥ 20 then rows := rows.push (k, x)
  let sorted := rows.qsort (fun a b => a.1 > b.1)
  logInfo m!"{cn}: {ex.size} beyond; reached by direct constituents (≥ 20): {(sorted.toList.take 14).map fun r => m!"{r.2} {r.1}"}"

/-- `#audit_topP`: as `#audit_top`, with projection-aware closures (`closureSP`). -/
elab "#audit_topP " c:ident " with " ps:substPair,* " block " bs:ident* : command => do
  let env ← getEnv
  let cn ← resolve c
  let mut sm : NameMap Name := {}
  for p in ps.getElems do
    sm := sm.insert (← resolve p.raw[0]) (← resolve p.raw[2])
  let mut bl : NameSet := {}
  for b in bs do bl := bl.insert (← resolve b)
  let cl := closureSP env #[cn] sm bl
  let (_, _, ex) := beyond env cn cl
  let exS : NameSet := ex.foldl (·.insert ·) {}
  let some ci := env.find? cn | throwError "?"
  let direct := ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  -- expand private helpers one level
  let mut roots : Array Name := #[]
  for x in direct do
    let x' := (sm.find? x).getD x
    if (x'.toString.splitOn "_private").length > 1 then
      if let some cx := env.find? x' then
        for y in ((cx.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
          roots := roots.push y
    roots := roots.push x
  let mut rows : Array (Nat × Name) := #[]
  let mut done : NameSet := {}
  for x in roots do
    if done.contains x then continue
    done := done.insert x
    let clx := closureSP env #[x] sm bl
    let mut k := 0
    for m in clx do
      if exS.contains m then k := k + 1
    if k ≥ 20 then rows := rows.push (k, x)
  let sorted := rows.qsort (fun a b => a.1 > b.1)
  logInfo m!"{cn} [projection-aware]: {ex.size} beyond; reached by direct constituents (≥ 20): {(sorted.toList.take 14).map fun r => m!"{r.2} {r.1}"}"

/-- `#audit_p c …`: plain size beyond vocabulary (no substitution), short output. -/
elab "#audit_p " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let cn ← resolve id
    let cl := closureS env #[cn] {} {}
    let (tot, voc, ex) := beyond env cn cl
    logInfo m!"{cn}: {tot} repository theorems in closure, {voc} vocab, {ex.size} beyond the vocabulary: {ex.toList.take 25}"

/-- `#referrers c x`: constants in the closure of `c` that mention `x` directly. -/
elab "#referrers " c:ident x:ident : command => do
  let env ← getEnv
  let cn ← resolve c
  let xn ← resolve x
  let cl := closureS env #[cn] {} {}
  let mut out : Array Name := #[]
  for n in cl do
    if let some ci := env.find? n then
      let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      if used.contains xn then out := out.push n
  logInfo m!"{cn}: {out.size} constants mention {xn}: {out.qsort (·.toString < ·.toString) |>.toList}"

end OwnAbc.S07R3Level.Tools

/-! ## 1. The prime-set calculus (copied from round 1's `OwnAbc.S07Degree.PrimeSets`, which we cannot import) -/

open ArithmeticProofFramework ExplicitBounds

namespace OwnAbc.S07R3Level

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

end OwnAbc.S07R3Level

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

namespace OwnAbc.S07R3Level.Calc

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

end OwnAbc.S07R3Level.Calc

/-! ## Two more bundle readers used by the consumers: the frame lemma and the column-renaming invariance -/

namespace OwnAbc.S07R3Level.Calc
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

end OwnAbc.S07R3Level.Calc


/-! ## The renaming bundle `lawLocSubMass` without the window

`DependsOnRenamingTheory.lawLocSubMass hV hW hR` (14 parts) is applied by `fieldIdentity_11/15`,
`LevelCondition.levelInProof` and others to `maxConditionCardCondition` as `hW`. Only parts 8 (`leRflZMod hW`) and 13
(`submoduleCondition_9 hW`) read `hW`, and each reads only its elementary fields `PrimesCondition_5` (mono) and
`PrimesCondition_7` (and2) — round 1's prime-set lemmas, ours above. The drop-in below has the release type but
ignores `hW`. -/

namespace OwnAbc.S07R3Level.Calc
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

end OwnAbc.S07R3Level.Calc


/-! ## Three more calculus lemmas read by the consumers (found by the run-3 attribution) -/

namespace OwnAbc.S07R3Level.Calc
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

end OwnAbc.S07R3Level.Calc

/-! ## Audits. Runs 2–4's commands are kept as comments (output in `level-run2.txt` … `level-run4.txt`; line numbers there refer to the file as it was then); run 5's are live. -/

open ExplicitBounds.PrimeLevels.LevelLevelData ExplicitBounds.PrimeLevels.ValuationCondition_4
-- ours: 0 expected beyond vocabulary apart from release lemmas about the *other* half of `LevelCondition`
-- (run 2) #audit_p OwnAbc.S07R3Level.Calc.part11 OwnAbc.S07R3Level.Calc.mono_of OwnAbc.S07R3Level.Calc.smul_of OwnAbc.S07R3Level.Calc.valEMembership_of OwnAbc.S07R3Level.Calc.succBoxMem_of OwnAbc.S07R3Level.Calc.levelConditionGeMul_of OwnAbc.S07R3Level.Calc.distLevel_of OwnAbc.S07R3Level.Calc.levelConditionIff_of OwnAbc.S07R3Level.Calc.levelCond_of
-- drop-ins vs release
-- (run 2) #audit_p OwnAbc.S07R3Level.Calc.mono' LevelCondition.mono OwnAbc.S07R3Level.Calc.smul' LevelCondition.smul OwnAbc.S07R3Level.Calc.valEMembership' LevelCondition.valEMembership
-- (run 2) #audit_p OwnAbc.S07R3Level.Calc.succBoxMem' LevelCondition.succBoxMem OwnAbc.S07R3Level.Calc.levelConditionGeMul' LevelCondition.levelConditionGeMul OwnAbc.S07R3Level.Calc.distLevel' LevelCondition.distLevel
-- (run 2) #audit_p OwnAbc.S07R3Level.Calc.levelInProof3' levelInProof_3 OwnAbc.S07R3Level.Calc.levelConditionIff' levelConditionIff_2
-- (run 2) #audit_p OwnAbc.S07R3Level.Calc.levelCond_release OwnAbc.S07R3Level.Calc.levelCond'
-- consumers, release as is
-- (run 2) #audit_p BaseAlgebraMapCondition.levelLog BaseAlgebraMapCondition.depInProof_89 logLeLogFinrank fieldIdentity_11 fieldIdentity_15 levelLevelCondition
-- (A) bundle rebuilt without the window
-- (run 2) #audit_subst BaseAlgebraMapCondition.levelLog with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes' block
-- (run 2) #audit_subst BaseAlgebraMapCondition.depInProof_89 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes' block
-- (run 2) #audit_subst logLeLogFinrank with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes' block
-- (run 2) #audit_subst fieldIdentity_11 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes' block
-- (run 2) #audit_subst fieldIdentity_15 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes' block
-- (run 2) #audit_subst levelLevelCondition with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes' block
-- (B) = (A) + every calculus lemma replaced by our drop-in (each reads only its parts)
-- (run 2) #audit_subst BaseAlgebraMapCondition.levelLog with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff' block
-- (run 2) #audit_subst BaseAlgebraMapCondition.depInProof_89 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff' block
-- (run 2) #audit_subst logLeLogFinrank with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff' block
-- (run 2) #audit_subst fieldIdentity_11 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff' block
-- (run 2) #audit_subst fieldIdentity_15 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff' block
-- (run 2) #audit_subst levelLevelCondition with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff' block


-- run 3 (output in `level-run3.txt`)
-- (run 3) #audit_p OwnAbc.S07R3Level.Calc.lawLocSubMass' ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass OwnAbc.S07R3Level.Calc.leRflZMod_of OwnAbc.S07R3Level.Calc.submoduleCondition9_of
-- (run 3) #audit_subst fieldIdentity_11 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass' block
-- (run 3) #audit_subst fieldIdentity_11 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass' block ExplicitBounds.maxConditionCardCondition
-- (run 3) #audit_top BaseAlgebraMapCondition.levelLog with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass' block ExplicitBounds.maxConditionCardCondition
-- (run 3) #audit_top BaseAlgebraMapCondition.depInProof_89 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass' block ExplicitBounds.maxConditionCardCondition
-- (run 3) #audit_top logLeLogFinrank with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass' block ExplicitBounds.maxConditionCardCondition
-- (run 3) #audit_top fieldIdentity_11 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass' block ExplicitBounds.maxConditionCardCondition
-- (run 3) #audit_top fieldIdentity_15 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass' block ExplicitBounds.maxConditionCardCondition
-- (run 3) #audit_top levelLevelCondition with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass' block ExplicitBounds.maxConditionCardCondition


-- run 4 (output in `level-run4.txt`)
-- (run 4) #audit_p OwnAbc.S07R3Level.Calc.renameToRingHom_of OwnAbc.S07R3Level.Calc.renameToRingHom' LevelCondition.renameToRingHom OwnAbc.S07R3Level.Calc.valuationLeSize_of OwnAbc.S07R3Level.Calc.valuationLeSize' LevelCondition.valuationLeSize OwnAbc.S07R3Level.Calc.levelInProof_of OwnAbc.S07R3Level.Calc.levelInProof' LevelCondition.levelInProof
-- (run 4) #audit_top BaseAlgebraMapCondition.depInProof_89 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass', LevelCondition.renameToRingHom => OwnAbc.S07R3Level.Calc.renameToRingHom', LevelCondition.valuationLeSize => OwnAbc.S07R3Level.Calc.valuationLeSize', LevelCondition.levelInProof => OwnAbc.S07R3Level.Calc.levelInProof' block ExplicitBounds.maxConditionCardCondition
-- (run 4) #audit_top fieldIdentity_15 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass', LevelCondition.renameToRingHom => OwnAbc.S07R3Level.Calc.renameToRingHom', LevelCondition.valuationLeSize => OwnAbc.S07R3Level.Calc.valuationLeSize', LevelCondition.levelInProof => OwnAbc.S07R3Level.Calc.levelInProof' block ExplicitBounds.maxConditionCardCondition
-- (run 4) #audit_top fieldIdentity_11 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass', LevelCondition.renameToRingHom => OwnAbc.S07R3Level.Calc.renameToRingHom', LevelCondition.valuationLeSize => OwnAbc.S07R3Level.Calc.valuationLeSize', LevelCondition.levelInProof => OwnAbc.S07R3Level.Calc.levelInProof' block ExplicitBounds.maxConditionCardCondition
-- (run 4) #audit_subst fieldIdentity_11 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass', LevelCondition.renameToRingHom => OwnAbc.S07R3Level.Calc.renameToRingHom', LevelCondition.valuationLeSize => OwnAbc.S07R3Level.Calc.valuationLeSize', LevelCondition.levelInProof => OwnAbc.S07R3Level.Calc.levelInProof' block


-- run 5 (output in `level-run5.txt`): projection-aware attribution (structure projections of constant bundles)
-- (run 5, killed: usedP not memoized, blew up) #audit_topP fieldIdentity_15 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass', LevelCondition.renameToRingHom => OwnAbc.S07R3Level.Calc.renameToRingHom', LevelCondition.valuationLeSize => OwnAbc.S07R3Level.Calc.valuationLeSize', LevelCondition.levelInProof => OwnAbc.S07R3Level.Calc.levelInProof' block ExplicitBounds.maxConditionCardCondition
-- (run 5, killed: usedP not memoized, blew up) #audit_topP fieldIdentity_11 with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass', LevelCondition.renameToRingHom => OwnAbc.S07R3Level.Calc.renameToRingHom', LevelCondition.valuationLeSize => OwnAbc.S07R3Level.Calc.valuationLeSize', LevelCondition.levelInProof => OwnAbc.S07R3Level.Calc.levelInProof' block ExplicitBounds.maxConditionCardCondition
-- (run 5, killed: usedP not memoized, blew up) #audit_topP logLeLogFinrank with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass', LevelCondition.renameToRingHom => OwnAbc.S07R3Level.Calc.renameToRingHom', LevelCondition.valuationLeSize => OwnAbc.S07R3Level.Calc.valuationLeSize', LevelCondition.levelInProof => OwnAbc.S07R3Level.Calc.levelInProof' block ExplicitBounds.maxConditionCardCondition
-- (run 5, killed: usedP not memoized, blew up) #audit_topP BaseAlgebraMapCondition.levelLog with ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes => OwnAbc.S07R3Level.leRflHyPrimes', LevelCondition.mono => OwnAbc.S07R3Level.Calc.mono', LevelCondition.smul => OwnAbc.S07R3Level.Calc.smul', LevelCondition.valEMembership => OwnAbc.S07R3Level.Calc.valEMembership', LevelCondition.succBoxMem => OwnAbc.S07R3Level.Calc.succBoxMem', LevelCondition.levelConditionGeMul => OwnAbc.S07R3Level.Calc.levelConditionGeMul', LevelCondition.distLevel => OwnAbc.S07R3Level.Calc.distLevel', levelInProof_3 => OwnAbc.S07R3Level.Calc.levelInProof3', levelConditionIff_2 => OwnAbc.S07R3Level.Calc.levelConditionIff', ExplicitBounds.DependsOnRenamingTheory.lawLocSubMass => OwnAbc.S07R3Level.Calc.lawLocSubMass', LevelCondition.renameToRingHom => OwnAbc.S07R3Level.Calc.renameToRingHom', LevelCondition.valuationLeSize => OwnAbc.S07R3Level.Calc.valuationLeSize', LevelCondition.levelInProof => OwnAbc.S07R3Level.Calc.levelInProof' block ExplicitBounds.maxConditionCardCondition

#print axioms OwnAbc.S07R3Level.Calc.distLevel_of
#print axioms OwnAbc.S07R3Level.Calc.levelCond_of
#print axioms OwnAbc.S07R3Level.Calc.levelConditionIff'
#print axioms OwnAbc.S07R3Level.Calc.lawLocSubMass'
#print axioms OwnAbc.S07R3Level.Calc.renameToRingHom'
#print axioms OwnAbc.S07R3Level.Calc.valuationLeSize'
#print axioms OwnAbc.S07R3Level.Calc.levelInProof'
