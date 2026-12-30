import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower
import OwnAbc.Audit

/-!
# Step 7 round 5: the Pythagoras identity `IsGoodRule.injectiveNotMemRange`

Release: `ArithmeticProofFramework.ResidueGeometry.IsGoodRule.injectiveNotMemRange`
(src/P/Framework/PrimePowerFiltrations/GoodRuleTowers/IsGoodRule.lean:327), 932 theorems outside the spectral
theorem. For a good rule `G` at level `j` and a uniform `E : Ω → Z/p^j`:
`G E ⊞ Off E = Ent E` and `⟨G E, Off E⟩ = 0`, where `Off` is the off-window digit filtration.
Ours: `injectiveNotMemRange_of` (round-4 memo §4 steps 1–4), `powEqFinrank_of`, `digitEqv_of`, the elementary
weight lemmas and the abstract Pythagoras step `pyth_of`. Plain math:
`research/step7-core/round5/pythagoras-memo.md` §2.
-/

set_option autoImplicit false

/-! # Step 7 round 4: measurements inside `matrixBound_54` (nothing here is ours) -/

set_option autoImplicit false

/-! ## Audit commands (copied from `S07R3Model/Measure.lean`, renamed `#r5_*`) -/
open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R5Pyth.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R5Pyth.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R5Pyth.walkable env n do continue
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
def OwnAbc.S07R5Pyth.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R5Pyth.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R5Pyth.repoThmsOf env (OwnAbc.S07R5Pyth.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R5Pyth.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R5Pyth.repoThmsOf env (OwnAbc.S07R5Pyth.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r5_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r5_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R5Pyth.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r5_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r5_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R5Pyth.repoThms env c
    let sb := OwnAbc.S07R5Pyth.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r5_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r5_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R5Pyth.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r5_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r5_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R5Pyth.repoThms env ca
  let sb := OwnAbc.S07R5Pyth.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r5_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r5_direct " ids:ident* : command => do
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
/-- `#r5_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r5_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R5Pyth.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R5Pyth.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R5Pyth.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r5_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r5_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R5Pyth.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R5Pyth.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"




open Lean Meta Elab Command in
/-- `#r5_table b₁ … ; c₁ …`: for each c, closure size and size outside the union of the closures of the b's
(each closure computed once). -/
elab "#r5_table " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let mut base : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07R5Pyth.repoThms env cb do base := base.insert n
  let mut lines : Array String := #[]
  for c in cs do
    let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let s := OwnAbc.S07R5Pyth.repoThms env cc
    let mut k : Nat := 0
    for n in s do
      unless base.contains n do k := k + 1
    lines := lines.push s!"{cc}: {s.size} | outside base {k}"
  logInfo m!"base size {base.size}\n{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r5_split R ; b₁ … ; c₁ …`: own part of R beyond (∪b ∪ ∪c), and for each c, its part outside (∪b ∪ other c's)
and outside ∪b. -/
elab "#r5_split " r:ident " ; " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let cr ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo r
  let sr := OwnAbc.S07R5Pyth.repoThms env cr
  let mut base : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07R5Pyth.repoThms env cb do base := base.insert n
  let mut sets : Array (Name × NameSet) := #[]
  for c in cs do
    let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    sets := sets.push (cc, OwnAbc.S07R5Pyth.repoThms env cc)
  let mut uni : NameSet := base
  for (_, s) in sets do
    for n in s do uni := uni.insert n
  let mut rOwn : Array Name := #[]
  for n in sr do
    unless uni.contains n do rOwn := rOwn.push n
  let mut lines : Array String := #[]
  for i in [0:sets.size] do
    let (c, s) := sets[i]!
    let mut k : Nat := 0
    let mut kb : Nat := 0
    for n in s do
      unless base.contains n do
        kb := kb + 1
        let mut other := false
        for j in [0:sets.size] do
          if j != i && (sets[j]!).2.contains n then other := true
        unless other do k := k + 1
    lines := lines.push s!"{c}: {s.size} | outside base {kb} | own (outside base ∪ others) {k}"
  logInfo m!"{cr}: {sr.size}; outside base {(sr.toList.filter (fun n => !base.contains n)).length}; residue outside base ∪ leaves {rOwn.size}: {(rOwn.qsort (·.toString < ·.toString)).toList.take 60}\n{String.intercalate "\n" lines.toList}"


open Lean Meta Elab Command in
/-- `#r5_hist R ; b₁ … ; c₁ …`: module histogram of closure(R) outside ∪b, and of ∩c outside ∪b. -/
elab "#r5_hist " r:ident " ; " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let cr ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo r
  let sr := OwnAbc.S07R5Pyth.repoThms env cr
  let mut base : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07R5Pyth.repoThms env cb do base := base.insert n
  let mut inter : Option NameSet := none
  for c in cs do
    let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let s := OwnAbc.S07R5Pyth.repoThms env cc
    inter := match inter with
      | none => some s
      | some t => some (t.filter (fun n => s.contains n))
  let modOf : Name → String := fun n => match env.getModuleIdxFor? n with
    | some idx => (env.header.moduleNames[idx.toNat]!).toString
    | none => "local"
  let histo : List Name → String := fun l => Id.run do
    let mut m : Std.HashMap String Nat := {}
    for n in l do m := m.insert (modOf n) (m.getD (modOf n) 0 + 1)
    let arr := m.toArray.qsort (fun a b => a.2 > b.2)
    return String.intercalate "\n" (arr.toList.map fun (k, v) => s!"  {v} {k}")
  let rOut := sr.toList.filter (fun n => !base.contains n)
  logInfo m!"{cr} outside base: {rOut.length}\n{histo rOut}"
  if let some t := inter then
    let iOut := t.toList.filter (fun n => !base.contains n)
    logInfo m!"intersection of c's outside base: {iOut.length}\n{histo iOut}"



open Lean Meta Elab Command in
/-- `#r5_peel R ; b₁ … ; c₁ …`: budget of closure(R) outside ∪b, peeled in the order of the c's: for each c, the
number of theorems of closure(R) \ ∪b first reached by c (each closure computed once). -/
elab "#r5_peel " r:ident " ; " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let cr ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo r
  let sr := OwnAbc.S07R5Pyth.repoThms env cr
  let mut base : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07R5Pyth.repoThms env cb do base := base.insert n
  let mut seen : NameSet := base
  let total := (sr.toList.filter (fun n => !base.contains n)).length
  let mut lines : Array String := #[s!"{cr}: outside base {total}"]
  let mut acc : Nat := 0
  for c in cs do
    let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let s := OwnAbc.S07R5Pyth.repoThms env cc
    let mut k : Nat := 0
    for n in s do
      if sr.contains n && !seen.contains n then
        k := k + 1
        seen := seen.insert n
    acc := acc + k
    lines := lines.push s!"  + {cc}: {k} (cumulative {acc})"
  logInfo m!"{String.intercalate "\n" lines.toList}\n  rest: {total - acc}"

noncomputable section

namespace OwnAbc.S07R5Pyth.Pyth
open Filter MeasureTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

/-! ## The leaves (hypotheses) -/

/-- (Span) **Digit filtrations are additive in the weight, with the integral pairing formula** (release
`spanRangeIdentity`, parts 1 and 3; the scaling part is not used). -/
def DigitSpan : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {j : ℕ}
    {γ γ' : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (γ i)) → (∀ i, IsBoundedWeight p (γ' i)) →
    ∀ {E : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E →
      digitFiltration D j (γ + γ') E = digitFiltration D j γ E ⊞₂ digitFiltration D j γ' E ∧
      conePairing (digitFiltration D j γ E) (digitFiltration D j γ' E) =
        ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ) ∂D.m

/-- (Chain) **Weight 1 gives the entropy filtration** (release `spanRangeIdentity_2`; the chain rule over digits). -/
def DigitChain : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {j : ℕ}
    {E : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E → digitFiltration D j (fun _ => 1) E = entropyFiltration W E

/-- (DEqv) **Digit filtrations are equivariant** (release: the `eqv` half of `spanRange_5`). -/
def DigitEqv : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {j : ℕ}
    {γ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (γ i)) → Eqv (digitFiltration D j γ)

/-- (Opp) **The truncated entropy sum has an opposite against which every digit filtration cancels pairings on
steps** (release `existsIndRangeIdentity` + `matrixSpanRange`, parts 1 and 4). -/
def DigitOpposite : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {j : ℕ}
    {E : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E →
    ∃ Ξ' : W.M.F, L2Filtration.IsOpposite (truncEntropySum W j E) Ξ' ∧
      ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (γ i)) →
        L2Filtration.PairingsCancelOnSteps (truncEntropySum W j E) Ξ' (digitFiltration D j γ E)

/-- (Lip) **Pairing against a cancelling `u` is 1-Lipschitz for the asymptotic distance** (release `matrixBound_28`). -/
def PairingLipschitz : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Ξ Ξ' x y u : W.M.F}, L2Filtration.IsOpposite Ξ Ξ' →
    L2Filtration.PairingsCancelOnSteps Ξ Ξ' y → L2Filtration.PairingsCancelOnSteps Ξ Ξ' u →
    conePairing x u ≤ conePairing y u + asymptoticDist Ξ x y * radius u

/-- (EntAdd) **Pairing with the entropy filtration is additive on stabiliser-fixed elements** (release
`matrixIdentity_74`). -/
def EntropyAdditive : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {Γ : Type} [Fintype Γ]
    {E : MixedSampleSpace → Γ}, IsUniformLocal E → ∀ {x y : W.M.F}, IsFixedByStabilizer E x → IsFixedByStabilizer E y →
    conePairing (entropyFiltration W E) (x ⊞₂ y) = conePairing (entropyFiltration W E) x + conePairing (entropyFiltration W E) y

/-- (BoxNorm) **Norm of a box sum** (release `RadialMetricAction.powEqMatrix`; CAT(0) midpoint geometry). -/
def BoxNorm : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (x y : W.M.F),
    radius (x ⊞₂ y) ^ 2 = radius x ^ 2 + radius y ^ 2 + 2 * conePairing x y

/-- (AsymRad) **Asymptotic elements have the same radius** (release: part 2 of `IsAsymptotic.castGtNeSec`). -/
def AsymptoticRadius : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Ξ x y : W.M.F}, IsAsymptotic Ξ x y → radius x = radius y

/-- (WinMass) **The window has mass `m_W` for the digit measure** (release `PrimeDigitModel.measureIdentity_2`:
`D.m = logMeasure p`, with `IsAdmissibleWindow.indicatorBaseIdentity`). -/
def WindowMass : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {η l : ℝ},
    IsAdmissibleWindow p η l → ∫ μ, (windowIndicator η l μ : ℝ) ∂D.m = windowMass η

/-! ## Elementary facts about the window weight (ours) -/

theorem window_zero_or_one (η l μ : ℝ) : windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := by
  show (window η l).indicator 1 μ = 0 ∨ (window η l).indicator 1 μ = 1
  by_cases h : μ ∈ window η l
  · exact Or.inr (by rw [Set.indicator_of_mem h]; rfl)
  · exact Or.inl (Set.indicator_of_notMem h _)

theorem window_le_one (η l μ : ℝ) : windowIndicator η l μ ≤ 1 := by
  rcases window_zero_or_one η l μ with h | h <;> rw [h]
  exact zero_le_one

theorem window_bounded (p : ℕ) (η l : ℝ) : IsBoundedWeight p (windowIndicator η l) := by
  have hm : Measurable (windowIndicator η l) :=
    show Measurable ((Set.Ioo (l * (1 - η / 4)) (l * (1 + η / 2))).indicator (1 : ℝ → ℝ≥0)) from
      measurable_const.indicator measurableSet_Ioo
  exact ⟨hm, ⟨1, by rintro _ ⟨μ, -, rfl⟩; exact window_le_one η l μ⟩⟩

theorem offWindow_bounded (p : ℕ) (η l : ℝ) : IsBoundedWeight p (1 - windowIndicator η l) := by
  have hm : Measurable (windowIndicator η l) := (window_bounded p η l).1
  exact ⟨measurable_const.sub hm, ⟨1, by rintro _ ⟨μ, -, rfl⟩; exact tsub_le_self⟩⟩

theorem one_bounded (p : ℕ) : IsBoundedWeight p (1 : ℝ → ℝ≥0) :=
  ⟨measurable_const, ⟨1, by rintro _ ⟨μ, -, rfl⟩; exact le_rfl⟩⟩

theorem window_add_off (η l : ℝ) :
    ((fun _ : ℕ => windowIndicator η l) + fun _ : ℕ => 1 - windowIndicator η l) = fun _ : ℕ => (1 : ℝ → ℝ≥0) := by
  funext i μ
  show windowIndicator η l μ + (1 - windowIndicator η l μ) = 1
  exact add_tsub_cancel_of_le (window_le_one η l μ)

/-! ## Elementary metric facts (ours; `conePairing` is `(|x|² + |y|² − d(x,y)²)/2`) -/

theorem pairing_self {X : Type*} [MetricSpace X] [RadialMetricAction X] (x : X) : conePairing x x = radius x ^ 2 := by
  show (radius x ^ 2 + radius x ^ 2 - dist x x ^ 2) / 2 = radius x ^ 2
  rw [dist_self]; ring

theorem dist_sq {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) :
    dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * conePairing x y := by
  show dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * ((radius x ^ 2 + radius y ^ 2 - dist x y ^ 2) / 2)
  ring

theorem fixed_of_eqv {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} [Fintype Γ]
    {x : (MixedSampleSpace → Γ) → W.M.F} (h : Eqv x) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) :
    IsFixedByStabilizer E (x E) :=
  fun g hg => by rw [h g E hE, hg]

/-! ## Step 4: the equality case of Pythagoras (ours) -/

/-- **Pythagoras step.** If `x = w ⊞ o` with `⟨w, o⟩ = 0`, `|g| = |w|`, `⟨x, g⟩ = |w|²`, `⟨x, o⟩ = |o|²`,
`⟨x, ·⟩` additive on `g ⊞ o`, and `⟨g, o⟩ ≤ 0`, then `g ⊞ o = x` and `⟨g, o⟩ = 0`. -/
theorem pyth_of (BN : BoxNorm) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {x w g o : W.M.F}
    (hx : w ⊞₂ o = x) (hwo : conePairing w o = 0) (hg : radius g ^ 2 = radius w ^ 2)
    (hxg : conePairing x g = radius w ^ 2) (hxo : conePairing x o = radius o ^ 2)
    (hadd : conePairing x (g ⊞₂ o) = conePairing x g + conePairing x o) (hgo : conePairing g o ≤ 0) :
    g ⊞₂ o = x ∧ conePairing g o = 0 := by
  have hx2 := BN w o
  rw [hx, hwo] at hx2
  have hgo2 := BN g o
  have sq := dist_sq x (g ⊞₂ o)
  rw [hgo2, hadd, hxg, hxo, hx2, hg] at sq
  have nonneg := sq_nonneg (dist x (g ⊞₂ o))
  exact ⟨(dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith))).symm, by linarith⟩

/-! ## Step 3: `|G E|² = j·m_W` (ours; release `IsGoodRule.powEqFinrank`) -/

theorem windowRadius_of (SP : DigitSpan) (WM : WindowMass) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}
    [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ} (h : IsAdmissibleWindow p η l)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    radius (windowDigitFiltration D η l j E) ^ 2 = j * windowMass η := by
  have hw := fun _ : ℕ => window_bounded p η l
  rw [← pairing_self]
  show conePairing (digitFiltration D j (fun _ => windowIndicator η l) E) (digitFiltration D j (fun _ => windowIndicator η l) E) = _
  rw [(SP D hw hw hE).2]
  have sq : ∀ μ, (windowIndicator η l μ * windowIndicator η l μ : ℝ) = windowIndicator η l μ := fun μ => by
    rcases window_zero_or_one η l μ with e | e <;> simp [e]
  simp only [sq, WM D h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem powEqFinrank_of (SP : DigitSpan) (WM : WindowMass) (AR : AsymptoticRadius) {p : ℕ} [Fact p.Prime]
    {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : radius (G E) ^ 2 = j * windowMass η := by
  rw [AR (hG.isAsymptotic_digitFiltration E hE), windowRadius_of SP WM h hE]

/-! ## Steps 1–4 assembled (ours; release `IsGoodRule.injectiveNotMemRange`) -/

/-- **`G ⊞ Off = Ent` and `⟨G, Off⟩ = 0` (ours).** -/
theorem injectiveNotMemRange_of (SP : DigitSpan) (CH : DigitChain) (DE : DigitEqv) (OP : DigitOpposite)
    (LP : PairingLipschitz) (EA : EntropyAdditive) (BN : BoxNorm) (AR : AsymptoticRadius) (WM : WindowMass)
    {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 := by
  have hw := fun _ : ℕ => window_bounded p η l
  have ho := fun _ : ℕ => offWindow_bounded p η l
  have h1 := fun _ : ℕ => one_bounded p
  -- Step 1: the digit calculus.
  have split : windowDigitFiltration D η l j E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E := by
    rw [← CH D hE, ← window_add_off η l]
    exact (SP D hw ho hE).1.symm
  have orth : conePairing (windowDigitFiltration D η l j E) (offWindowDigitFiltration D η l j E) = 0 := by
    show conePairing (digitFiltration D j _ E) (digitFiltration D j _ E) = 0
    rw [(SP D hw ho hE).2]
    refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    rcases window_zero_or_one η l μ with e | e <;> simp [e]
  have entOff : conePairing (entropyFiltration W E) (offWindowDigitFiltration D η l j E) =
      radius (offWindowDigitFiltration D η l j E) ^ 2 := by
    rw [← pairing_self, ← CH D hE]
    show conePairing (digitFiltration D j _ E) (digitFiltration D j _ E) =
      conePairing (digitFiltration D j _ E) (digitFiltration D j _ E)
    rw [(SP D h1 ho hE).2, (SP D ho ho hE).2]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun μ => ?_)
    rcases window_zero_or_one η l μ with e | e <;> simp [e]
  -- Step 2: `⟨G, Off⟩ ≤ ⟨Win, Off⟩ + δ(G, Win)·|Off| = 0`.
  obtain ⟨Ξ', opp, cancel⟩ := OP D hE
  have le := LP (x := G E) opp (cancel _ hw) (cancel _ ho)
  have δ0 : asymptoticDist (truncEntropySum W j E) (G E) (windowDigitFiltration D η l j E) = 0 :=
    hG.isAsymptotic_digitFiltration E hE
  change conePairing (G E) (offWindowDigitFiltration D η l j E) ≤
    conePairing (windowDigitFiltration D η l j E) (offWindowDigitFiltration D η l j E) +
      asymptoticDist (truncEntropySum W j E) (G E) (windowDigitFiltration D η l j E) * _ at le
  rw [δ0, zero_mul, add_zero, orth] at le
  -- Steps 3–4.
  exact pyth_of BN split orth
    ((powEqFinrank_of SP WM AR h hG hE).trans (windowRadius_of SP WM h hE).symm)
    ((hG.mass E hE).trans (windowRadius_of SP WM h hE).symm) entOff
    (EA hE (fixed_of_eqv hG.isCenteredEquivariant.eqv hE) (fixed_of_eqv (DE D ho) hE)) le

/-! ## Layer under (WinMass) (ours) -/

/-- (MeasLog) **The digit measure is the logarithmic measure `dμ/μ` on `[1, p)`** (release
`PrimeDigitModel.measureIdentity_2`: `D.m` has mass `log p`, is supported on `[1, p)` and is invariant under the
rotation by `log √2` of the circle `ℝ / log p`, which is irrational, so `D.m` is Haar measure, `mEqMeasure_2`). -/
def DigitMeasureLog : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W), 3 ≤ p → D.m = logMeasure p

/-- (WinInt) **`∫ 1_window dμ/μ = m_W`** (release: part 1 of `IsAdmissibleWindow.indicatorBaseIdentity`). -/
def WindowIntegral : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {η l : ℝ}, IsAdmissibleWindow p η l → ∫ μ, (windowIndicator η l μ : ℝ) ∂logMeasure p = windowMass η

theorem windowMass_of (ML : DigitMeasureLog) (WI : WindowIntegral) : WindowMass := by
  intro p _ W _ D η l h
  rw [ML D (le_trans (by norm_num) h.seven_le)]
  exact WI h

/-! ## Layer under (DEqv): equivariance of digit filtrations from the model's own `eqv` (ours) -/

/-- (SmulBox) the renaming action commutes with `⊞` (release `isometrySmulLipschitzWithEq`). -/
def SmulBox : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (g : mixedRenamingGroup) (x y : W.M.F), g • (x ⊞₂ y) = g • x ⊞₂ g • y

/-- (SmulZero) the renaming action fixes `0` (release `valueEqZero_4`). -/
def SmulZero : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (g : mixedRenamingGroup), g • (0 : W.M.F) = 0

/-- (DigUnif) the digits of a uniform variable are uniform (release `zMod_17`). -/
def DigitUniform : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E → ∀ {i : ℕ}, i < j →
    IsUniformLocal (digitAt p i ∘ E)

theorem boxSum_congr {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} {s : Finset σ}
    {u v : σ → X} (e : ∀ i ∈ s, u i = v i) : boxSum s u = boxSum s v := by
  show (s.toList.map u).foldr (· ⊞₂ ·) 0 = (s.toList.map v).foldr (· ⊞₂ ·) 0
  rw [List.map_congr_left fun i hi => e i (Finset.mem_toList.1 hi)]

theorem smul_boxSum (SB : SmulBox) (SZ : SmulZero) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}
    (g : mixedRenamingGroup) {σ : Type} (s : Finset σ) (u : σ → W.M.F) : g • boxSum s u = boxSum s fun i => g • u i := by
  show g • (s.toList.map u).foldr (· ⊞₂ ·) 0 = (s.toList.map fun i => g • u i).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact SZ g
  | cons a l ih => rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, SB g, ih]

/-- **(DEqv) from the model's `eqv` field (ours; replaces the `eqv` half of `spanRange_5`).** -/
theorem digitEqv_of (SB : SmulBox) (SZ : SmulZero) (DU : DigitUniform) : DigitEqv := by
  intro p _ W _ D j γ hγ g E hE
  show g • boxSum (Finset.range j) _ = boxSum (Finset.range j) _
  rw [smul_boxSum SB SZ]
  exact boxSum_congr fun i hi => D.eqv _ (hγ i) g _ (DU hE (Finset.mem_range.1 hi))

/-- **Assembled (ours).** -/
theorem injectiveNotMemRange_of_leaves (SP : DigitSpan) (CH : DigitChain) (SB : SmulBox) (SZ : SmulZero)
    (DU : DigitUniform) (OP : DigitOpposite) (LP : PairingLipschitz) (EA : EntropyAdditive) (BN : BoxNorm)
    (AR : AsymptoticRadius) (WM : WindowMass)
    {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of SP CH (digitEqv_of SB SZ DU) OP LP EA BN AR WM h hG hE


/-! ## Layer under (Chain): the chain rule over the digits (ours; release `spanRangeIdentity_2`) -/
section Chain
open IndepIsDenseTheory

/-- (EntIndep) **Independent variables: the entropy filtration of the pair is the box sum** (release: part 1 of
`entropyFiltration_pair_and_orthogonal_of_indep`). -/
def EntropyIndep : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ Δ : Type} {Z : MixedSampleSpace → Γ}
    {Z' : MixedSampleSpace → Δ}, Indep Z Z' →
    entropyFiltration W (pairVariables Z Z') = entropyFiltration W Z ⊞₂ entropyFiltration W Z'

/-- (EntConst) **A constant variable has entropy filtration 0** (release `valueEqZero_20`). -/
def EntropyConst : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}, entropyFiltration W (fun _ : MixedSampleSpace => ()) = 0

/-- (BlockIndep) **For uniform `E : Ω → Z/p^j`, a digit is independent of any disjoint block of digits** (release:
`indepZMod` with `zMod_134`, as used in `zModIdentity_75`). Classical: the base-`p` digits of a uniform variable are
independent and uniform. -/
def DigitBlockIndep : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E →
    ∀ {a : ℕ} {s : Finset ℕ}, a ∉ s → insert a s ⊆ Finset.range j → Indep (digitAt p a ∘ E) (zMod_30 p s E)

/-- (DigitsDet) **An element of `Z/p^j` is determined by its `j` digits** (release `xEqY_10`). -/
def DigitsDetermine : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {j : ℕ} {x y : ZMod (p ^ j)}, (∀ i < j, digitAt p i x = digitAt p i y) → x = y

/-- (EntFlat) **The digit entropy filtrations of a uniform variable lie in one flat** (release `zModStrictBound`:
mutually independent, centred, fixed ⇒ a flat, `matrixConditionMembership`). -/
def EntropyFlat : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)},
    IsUniformLocal E → ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ i < j, entropyFiltration W (digitAt p i ∘ E) ∈ 𝒦

/-- (FlatInsert) **In a flat a box sum can be peeled at any index** (release `spanIdentity_4`; the list of
`insert a s` is a permutation of `a :: s.toList`, and `⊞` is commutative and associative in a flat). -/
def FlatInsert : Prop :=
  ∀ {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X}, SmulBoxMatrixInfixlData 𝒦 →
    ∀ {σ : Type} [DecidableEq σ] {s : Finset σ} {a : σ}, a ∉ s → ∀ {u : σ → X}, (∀ i ∈ insert a s, u i ∈ 𝒦) →
      boxSum (insert a s) u = u a ⊞₂ boxSum s u

theorem ent_det {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ Δ : Type} {Z : MixedSampleSpace → Γ}
    {Z' : MixedSampleSpace → Δ} (h : IsDeterminedBy Z Z') (h' : IsDeterminedBy Z' Z) :
    entropyFiltration W Z = entropyFiltration W Z' := by
  have e : Setoid.ker Z = Setoid.ker Z' :=
    Setoid.ext fun ω ω' => ⟨fun k => h' ω ω' (Setoid.ker_def.1 k), fun k => h ω ω' (Setoid.ker_def.1 k)⟩
  delta entropyFiltration
  rw [e]

theorem boxSum_empty {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (u : σ → X) :
    boxSum (∅ : Finset σ) u = 0 := by
  show ((∅ : Finset σ).toList.map u).foldr (· ⊞₂ ·) 0 = 0
  rw [Finset.toList_empty]
  rfl

theorem ent_insert (EI : EntropyIndep) (BI : DigitBlockIndep) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}
    {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) {a : ℕ} {s : Finset ℕ} (ha : a ∉ s)
    (hs : insert a s ⊆ Finset.range j) :
    entropyFiltration W (zMod_30 p (insert a s) E) =
      entropyFiltration W (digitAt p a ∘ E) ⊞₂ entropyFiltration W (zMod_30 p s E) := by
  rw [← EI (BI hE ha hs)]
  refine ent_det (fun ω ω' e => funext fun i => ?_) fun ω ω' e => Prod.ext ?_ (funext fun i => ?_)
  · obtain ⟨i, hi⟩ := i
    rcases Finset.mem_insert.1 hi with rfl | hi'
    · exact congrArg Prod.fst e
    · exact congrFun (congrArg Prod.snd e) ⟨i, hi'⟩
  · exact congrFun e ⟨a, Finset.mem_insert_self a s⟩
  · exact congrFun e ⟨i.1, Finset.mem_insert_of_mem i.2⟩

theorem ent_emptyBlock (EC : EntropyConst) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}
    (E : MixedSampleSpace → ZMod (p ^ j)) : entropyFiltration W (zMod_30 p ∅ E) = 0 := by
  rw [← EC]
  exact ent_det (fun _ _ _ => funext fun i : (∅ : Finset ℕ) => absurd i.2 (Finset.notMem_empty _)) fun _ _ _ => rfl

theorem ent_allDigits (DD : DigitsDetermine) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}
    (E : MixedSampleSpace → ZMod (p ^ j)) : entropyFiltration W E = entropyFiltration W (zMod_30 p (Finset.range j) E) :=
  ent_det (fun _ _ e => DD fun i hi => congrFun e ⟨i, Finset.mem_range.2 hi⟩)
    fun _ _ e => funext fun i => congrArg (digitAt p i) e

/-- **Chain rule (ours; release `zModEqSpan_2`).** For `s ⊆ [0, j)`, the entropy filtration of the block of digits
in `s` is the box sum of the entropy filtrations of the single digits. -/
theorem ent_block (EI : EntropyIndep) (EC : EntropyConst) (BI : DigitBlockIndep) (FI : FlatInsert) {p : ℕ}
    [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E)
    {𝒦 : Set W.M.F} (fl : SmulBoxMatrixInfixlData 𝒦) (hd : ∀ i < j, entropyFiltration W (digitAt p i ∘ E) ∈ 𝒦) :
    ∀ s : Finset ℕ, s ⊆ Finset.range j →
      entropyFiltration W (zMod_30 p s E) = boxSum s fun i => entropyFiltration W (digitAt p i ∘ E) := by
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => (ent_emptyBlock EC E).trans (boxSum_empty _).symm
  | insert a s ha ih =>
    intro hs
    rw [ent_insert EI BI hE ha hs, ih ((Finset.subset_insert a s).trans hs),
      FI fl ha fun i hi => hd i (Finset.mem_range.1 (hs hi))]

/-- **(Chain) from the chain rule (ours; release `spanRangeIdentity_2`).** -/
theorem digitChain_of (EI : EntropyIndep) (EC : EntropyConst) (BI : DigitBlockIndep) (DD : DigitsDetermine)
    (EF : EntropyFlat) (FI : FlatInsert) (DU : DigitUniform) : DigitChain := by
  intro p _ W _ D j E hE
  obtain ⟨𝒦, fl, hd⟩ := EF (W := W) hE
  rw [ent_allDigits DD E, ent_block EI EC BI FI hE fl hd _ subset_rfl]
  show boxSum (Finset.range j) (fun i => D.weightedFiltration 1 (digitAt p i ∘ E)) = _
  exact boxSum_congr fun i hi => D.one _ (DU hE (Finset.mem_range.1 hi))

end Chain

/-! ## Layer under (Span): additivity and the pairing formula (ours; release `spanRangeIdentity`) -/
section Span

/-- (DFlat) **All weighted filtrations of the digits of a uniform variable lie in one flat** (release
`PrimeDigitModel.flat` with `zModGt`, the private `indicatorIdentityMemMatrix`). -/
def DigitFlat : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {j : ℕ}
    {E : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E →
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧
      ∀ γ, IsBoundedWeight p γ → ∀ i < j, D.weightedFiltration γ (digitAt p i ∘ E) ∈ 𝒦

/-- (FlatShift) **Middle-four exchange in a flat** (release `shiftElimEq`). -/
def FlatShift : Prop :=
  ∀ {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X}, SmulBoxMatrixInfixlData 𝒦 →
    ∀ {x y z w : X}, x ∈ 𝒦 → y ∈ 𝒦 → z ∈ 𝒦 → w ∈ 𝒦 → (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w)

/-- (DAdd) **The weighted filtration of one `Z/p`-variable is additive in the weight** (release `PrimeDigitModel.add`). -/
def ModelAdd : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {γ γ' : ℝ → ℝ≥0},
    IsBoundedWeight p γ → IsBoundedWeight p γ' → ∀ {e : MixedSampleSpace → ZMod p}, IsUniformLocal e →
      D.weightedFiltration (γ + γ') e = D.weightedFiltration γ e ⊞₂ D.weightedFiltration γ' e

/-- (DLow) **Pairing of two weighted filtrations of one variable is `∫ γγ' dm`** (release `PrimeDigitModel.lowIdentity`). -/
def ModelPairing : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {γ γ' : ℝ → ℝ≥0},
    IsBoundedWeight p γ → IsBoundedWeight p γ' → ∀ {e : MixedSampleSpace → ZMod p}, IsUniformLocal e →
      conePairing (D.weightedFiltration γ e) (D.weightedFiltration γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m

/-- (DigitOrth) **Weighted filtrations of distinct digits are orthogonal** (release `matrixEqZero_3` with
`indepZMod_2` and `PrimeDigitModel.eqvRefl`: independent ⇒ orthogonal). -/
def DigitOrth : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) {j : ℕ}
    {E : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E → ∀ {γ γ' : ℝ → ℝ≥0}, IsBoundedWeight p γ →
    IsBoundedWeight p γ' → ∀ {i k : ℕ}, i < j → k < j → i ≠ k →
      conePairing (D.weightedFiltration γ (digitAt p i ∘ E)) (D.weightedFiltration γ' (digitAt p k ∘ E)) = 0

theorem pairing_symm {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : conePairing x y = conePairing y x := by
  show (radius x ^ 2 + radius y ^ 2 - dist x y ^ 2) / 2 = (radius y ^ 2 + radius x ^ 2 - dist y x ^ 2) / 2
  rw [dist_comm]; ring

theorem boxSum_mem (FI : FlatInsert) {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
    {𝒦 : Set X} (fl : SmulBoxMatrixInfixlData 𝒦) {σ : Type} [DecidableEq σ] {u : σ → X} :
    ∀ s : Finset σ, (∀ i ∈ s, u i ∈ 𝒦) → boxSum s u ∈ 𝒦 := by
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => (boxSum_empty u).symm ▸ fl.zero
  | insert a s ha ih =>
    intro hu
    rw [FI fl ha hu]
    exact fl.box _ (hu a (Finset.mem_insert_self a s)) _ (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem pairing_zero {X : Type*} [MetricSpace X] [RadialMetricAction X] (z : X) : conePairing z 0 = 0 := by
  show (dist z 0 ^ 2 + dist (0 : X) 0 ^ 2 - dist z 0 ^ 2) / 2 = 0
  rw [dist_self]; ring

theorem zero_box_zero {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X}
    (fl : SmulBoxMatrixInfixlData 𝒦) : (0 : X) ⊞₂ 0 = 0 := by
  have h := fl.add _ fl.zero _ fl.zero _ (fl.box _ fl.zero _ fl.zero)
  rw [pairing_self, pairing_zero, add_zero] at h
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h)

/-- In a flat, box sums add termwise (ours; release `spanIdentity_5`). -/
theorem boxSum_box (FI : FlatInsert) (FS : FlatShift) {X : Type} [MetricSpace X] [RadialMetricAction X]
    [IsCompleteCAT0 X] {𝒦 : Set X} (fl : SmulBoxMatrixInfixlData 𝒦) {σ : Type} [DecidableEq σ] {u v : σ → X} :
    ∀ s : Finset σ, (∀ i ∈ s, u i ∈ 𝒦) → (∀ i ∈ s, v i ∈ 𝒦) →
      (boxSum s fun i => u i ⊞₂ v i) = boxSum s u ⊞₂ boxSum s v := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    rw [boxSum_empty, boxSum_empty, boxSum_empty]
    exact (zero_box_zero fl).symm
  | insert a s ha ih =>
    intro hu hv
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have ma := Finset.mem_insert_self a s
    refine (FI fl ha (u := fun i => u i ⊞₂ v i) fun i hi => fl.box _ (hu i hi) _ (hv i hi)).trans ?_
    rw [ih hu' hv', FI fl ha hu, FI fl ha hv]
    exact FS fl (hu a ma) (hv a ma) (boxSum_mem FI fl s hu') (boxSum_mem FI fl s hv')

/-- In a flat, pairing with a box sum is the sum of the pairings (ours; release `matrixIdentity_40`). -/
theorem pairing_boxSum (FI : FlatInsert) {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
    {𝒦 : Set X} (fl : SmulBoxMatrixInfixlData 𝒦) {z : X} (hz : z ∈ 𝒦) {σ : Type} [DecidableEq σ] {u : σ → X} :
    ∀ s : Finset σ, (∀ i ∈ s, u i ∈ 𝒦) → conePairing z (boxSum s u) = ∑ i ∈ s, conePairing z (u i) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [boxSum_empty, Finset.sum_empty]
    show (radius z ^ 2 + radius (0 : X) ^ 2 - dist z 0 ^ 2) / 2 = 0
    show (radius z ^ 2 + dist (0 : X) 0 ^ 2 - radius z ^ 2) / 2 = 0
    rw [dist_self]; ring
  | insert a s ha ih =>
    intro hu
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [FI fl ha hu, fl.add _ (hu a (Finset.mem_insert_self a s)) _ (boxSum_mem FI fl s hu') _ hz, ih hu',
      Finset.sum_insert ha]

/-- **(Span) from the flat of digit filtrations (ours; release `spanRangeIdentity`).** -/
theorem digitSpan_of (DF : DigitFlat) (FI : FlatInsert) (FS : FlatShift) (DA : ModelAdd) (DL : ModelPairing)
    (DO : DigitOrth) (DU : DigitUniform) : DigitSpan := by
  intro p _ W _ D j γ γ' hγ hγ' E hE
  obtain ⟨𝒦, fl, mem⟩ := DF D hE
  have m : ∀ i ∈ Finset.range j, D.weightedFiltration (γ i) (digitAt p i ∘ E) ∈ 𝒦 :=
    fun i hi => mem _ (hγ i) i (Finset.mem_range.1 hi)
  have m' : ∀ i ∈ Finset.range j, D.weightedFiltration (γ' i) (digitAt p i ∘ E) ∈ 𝒦 :=
    fun i hi => mem _ (hγ' i) i (Finset.mem_range.1 hi)
  refine ⟨?_, ?_⟩
  · show boxSum (Finset.range j) (fun i => D.weightedFiltration ((γ + γ') i) (digitAt p i ∘ E)) =
      boxSum (Finset.range j) (fun i => D.weightedFiltration (γ i) (digitAt p i ∘ E)) ⊞₂
        boxSum (Finset.range j) (fun i => D.weightedFiltration (γ' i) (digitAt p i ∘ E))
    rw [← boxSum_box FI FS fl _ m m']
    exact boxSum_congr fun i hi => DA D (hγ i) (hγ' i) (DU hE (Finset.mem_range.1 hi))
  · show conePairing (boxSum (Finset.range j) fun i => D.weightedFiltration (γ i) (digitAt p i ∘ E))
      (boxSum (Finset.range j) fun i => D.weightedFiltration (γ' i) (digitAt p i ∘ E)) = _
    rw [pairing_boxSum FI fl (boxSum_mem FI fl _ m) _ m']
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [pairing_symm, pairing_boxSum FI fl (m' k hk) _ m, Finset.sum_eq_single_of_mem k hk fun i hi hik =>
      DO D hE (hγ' k) (hγ i) (Finset.mem_range.1 hk) (Finset.mem_range.1 hi) (Ne.symm hik), pairing_symm]
    exact DL D (hγ k) (hγ' k) (DU hE (Finset.mem_range.1 hk))

end Span

/-- **Assembled to the second layer (ours).** `injectiveNotMemRange` from the digit flat, the model's two
single-variable identities, independence facts and generic flat/CAT(0) geometry. -/
theorem injectiveNotMemRange_of_deep (DF : DigitFlat) (FI : FlatInsert) (FS : FlatShift) (DA : ModelAdd)
    (DL : ModelPairing) (DO : DigitOrth) (EI : EntropyIndep) (EC : EntropyConst) (BI : DigitBlockIndep)
    (DD : DigitsDetermine) (EF : EntropyFlat) (SB : SmulBox) (SZ : SmulZero) (DU : DigitUniform) (OP : DigitOpposite)
    (LP : PairingLipschitz) (EA : EntropyAdditive) (BN : BoxNorm) (AR : AsymptoticRadius) (ML : DigitMeasureLog)
    (WI : WindowIntegral)
    {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of_leaves (digitSpan_of DF FI FS DA DL DO DU) (digitChain_of EI EC BI DD EF FI DU) SB SZ DU
    OP LP EA BN AR (windowMass_of ML WI) h hG hE

/-! ## The leaves, discharged by the release (for measurement only; these cite release theorems) -/
section Imported
open IndepIsDenseTheory

theorem digitSpan_imp : DigitSpan := by
  intro p _ W _ D j γ γ' hγ hγ' E hE
  exact ⟨(spanRangeIdentity (D := D) hγ hγ' 0 hE).1, (spanRangeIdentity (D := D) hγ hγ' 0 hE).2.2⟩

theorem digitChain_imp : DigitChain := by
  intro p _ W _ D j E hE
  exact spanRangeIdentity_2 (D := D) hE

theorem digitEqv_imp : DigitEqv := by
  intro p _ W _ D j γ hγ
  exact (spanRange_5 (D := D) hγ).eqv

theorem digitOpposite_imp : DigitOpposite := by
  intro p _ W _ D j E hE
  obtain ⟨B, hB⟩ := existsIndRangeIdentity hE
  obtain ⟨o, -, -, c, -⟩ := matrixSpanRange (D := D) hE hB
  exact ⟨_, o, c⟩

theorem pairingLipschitz_imp : PairingLipschitz := fun o hy hu => matrixBound_28 o hy hu

theorem entropyAdditive_imp : EntropyAdditive := fun hE _ _ hx hy => matrixIdentity_74 hE hx hy

theorem boxNorm_imp : BoxNorm := fun x y => ArithmeticProofFramework.RadialMetricAction.powEqMatrix x y

theorem asymptoticRadius_imp : AsymptoticRadius := fun h => h.castGtNeSec.2.1

theorem windowMass_imp : WindowMass := by
  intro p _ W _ D η l h
  rw [D.measureIdentity_2 (le_trans (by norm_num) h.seven_le), h.indicatorBaseIdentity.1]

theorem digitMeasureLog_imp : DigitMeasureLog := fun D hp => D.measureIdentity_2 hp

theorem windowIntegral_imp : WindowIntegral := fun h => h.indicatorBaseIdentity.1

theorem smulBox_imp : SmulBox := fun g x y => isometrySmulLipschitzWithEq g x y

theorem smulZero_imp : SmulZero := fun g => valueEqZero_4 g

theorem digitUniform_imp : DigitUniform := fun hE _ hi => zMod_17 hE hi

/-- The release weight of `injectiveNotMemRange`, reproduced through our layers. -/
theorem pyth_imported {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of_leaves digitSpan_imp digitChain_imp smulBox_imp smulZero_imp digitUniform_imp
    digitOpposite_imp pairingLipschitz_imp entropyAdditive_imp boxNorm_imp asymptoticRadius_imp windowMass_imp h hG hE

theorem entropyIndep_imp : EntropyIndep := fun h => (entropyFiltration_pair_and_orthogonal_of_indep h).1

theorem entropyConst_imp : EntropyConst := valueEqZero_20 ()

theorem digitBlockIndep_imp : DigitBlockIndep := by
  intro p _ j E hE a s ha hs
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  exact (indepZMod hE (s := {a}) (by simpa using ha') hs' (by simpa)).mono (zMod_134 (i := a) (by simp)) fun _ _ e => e

theorem digitsDetermine_imp : DigitsDetermine := fun h => xEqY_10 h

theorem entropyFlat_imp : EntropyFlat := fun hE => zModStrictBound hE

theorem flatInsert_imp : FlatInsert := by
  intro X _ _ _ 𝒦 h σ _ s a ha u hu
  exact spanIdentity_4 h ha hu

theorem digitFlat_imp : DigitFlat := by
  intro p _ W _ D j E hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (zModGt hE)
  exact ⟨𝒦, flat, fun γ hγ i hi => mem γ ⟨i, hi⟩ hγ⟩

theorem flatShift_imp : FlatShift := by
  intro X _ _ _ 𝒦 h x y z w hx hy hz hw
  exact shiftElimEq h hx hy hz hw

theorem modelAdd_imp : ModelAdd := by
  intro p _ W _ D γ γ' hγ hγ' e he
  exact D.add hγ hγ' he

theorem modelPairing_imp : ModelPairing := by
  intro p _ W _ D γ γ' hγ hγ' e he
  exact D.lowIdentity hγ hγ' he

theorem digitOrth_imp : DigitOrth := by
  intro p _ W _ D j E hE γ γ' hγ hγ' i k hi hk hik
  exact matrixEqZero_3 (indepZMod_2 hE hi hk hik) ((D.eqvRefl hγ).isCentered _ (zMod_17 hE hi))
    ((D.eqv _ hγ).aevalEqU (zMod_17 hE hi)) ((D.eqv _ hγ').aevalEqU (zMod_17 hE hk))

/-- The release weight of `injectiveNotMemRange`, reproduced through the second layer. -/
theorem pyth_imported2 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of_deep digitFlat_imp flatInsert_imp flatShift_imp modelAdd_imp modelPairing_imp digitOrth_imp
    entropyIndep_imp entropyConst_imp digitBlockIndep_imp digitsDetermine_imp entropyFlat_imp smulBox_imp smulZero_imp
    digitUniform_imp digitOpposite_imp pairingLipschitz_imp entropyAdditive_imp boxNorm_imp asymptoticRadius_imp
    digitMeasureLog_imp windowIntegral_imp h hG hE

end Imported

end OwnAbc.S07R5Pyth.Pyth

/-! ## Audit (output in `audit-output.txt`) -/
section Audit
open OwnAbc.S07R5Pyth.Pyth
#r5_direct injectiveNotMemRange_of injectiveNotMemRange_of_leaves injectiveNotMemRange_of_deep pyth_of powEqFinrank_of
  windowRadius_of windowMass_of digitEqv_of digitChain_of digitSpan_of ent_block ent_det boxSum_box pairing_boxSum
  zero_box_zero
#r5_proof injectiveNotMemRange_of_deep injectiveNotMemRange_of_leaves injectiveNotMemRange_of powEqFinrank_of digitEqv_of
  digitChain_of digitSpan_of windowMass_of
#r5_size pyth_imported pyth_imported2 ArithmeticProofFramework.ResidueGeometry.IsGoodRule.injectiveNotMemRange
#r5_split pyth_imported ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  digitSpan_imp digitChain_imp smulBox_imp smulZero_imp digitUniform_imp digitOpposite_imp pairingLipschitz_imp
  entropyAdditive_imp boxNorm_imp asymptoticRadius_imp windowMass_imp
#r5_split pyth_imported2 ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  digitFlat_imp flatInsert_imp flatShift_imp modelAdd_imp modelPairing_imp digitOrth_imp entropyIndep_imp
  entropyConst_imp digitBlockIndep_imp digitsDetermine_imp entropyFlat_imp smulBox_imp smulZero_imp digitUniform_imp
  digitOpposite_imp pairingLipschitz_imp entropyAdditive_imp boxNorm_imp asymptoticRadius_imp digitMeasureLog_imp
  windowIntegral_imp
#r5_peel pyth_imported2 ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  entropyConst_imp entropyIndep_imp ArithmeticProofFramework.ResidueGeometry.matrixEqZero_3
  ArithmeticProofFramework.ResidueGeometry.matrixConditionMembership entropyFlat_imp
  ArithmeticProofFramework.ResidueGeometry.PrimeDigitModel.eqvRefl digitOrth_imp modelAdd_imp modelPairing_imp
  digitFlat_imp ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.existsIndRangeIdentity digitOpposite_imp
  entropyAdditive_imp ArithmeticProofFramework.ResidueGeometry.PrimeDigitModel.isFiniteMeasureEqReal
  ArithmeticProofFramework.ResidueGeometry.PrimeDigitModel.existsSubalgebraAlgebraicIndependent
  ArithmeticProofFramework.ResidueGeometry.mEqMeasure digitMeasureLog_imp windowIntegral_imp
  digitBlockIndep_imp digitsDetermine_imp digitUniform_imp smulBox_imp smulZero_imp flatInsert_imp flatShift_imp
  pairingLipschitz_imp asymptoticRadius_imp boxNorm_imp
#r5_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  ArithmeticProofFramework.ResidueGeometry.matrixConditionEqDist
  ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.matrixConditionSubmoduleMatrix_4
  ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.spanMatrixCondition
  ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.matrixIdentity_74
end Audit
