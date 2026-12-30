import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower
import OwnAbc.Audit

/-!
# Step 7 round 4: the rank invariance of the lifting model's limit data, layered

Plain math: `research/step7-core/round4/rank-invariance-memo.md`. Release:
`ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory.matrixConditionGtFinsuppSingle` (4,425 theorems without
projections; 1,334 outside the spectral theorem `ResidueGeometry.measurableSetEqIoc`).
Ours: every theorem below cites no release theorem; the imported facts are explicit hypotheses (`def … : Prop`).
-/

set_option autoImplicit false

/-! ## Audit commands (copied from `S07R3Model/Measure.lean`, renamed `#r4_*`) -/
open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R4Rank.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R4Rank.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R4Rank.walkable env n do continue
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
def OwnAbc.S07R4Rank.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R4Rank.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R4Rank.repoThmsOf env (OwnAbc.S07R4Rank.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R4Rank.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R4Rank.repoThmsOf env (OwnAbc.S07R4Rank.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r4_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r4_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R4Rank.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r4_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r4_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R4Rank.repoThms env c
    let sb := OwnAbc.S07R4Rank.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r4_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r4_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R4Rank.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r4_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r4_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R4Rank.repoThms env ca
  let sb := OwnAbc.S07R4Rank.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r4_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r4_direct " ids:ident* : command => do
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
/-- `#r4_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r4_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R4Rank.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R4Rank.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R4Rank.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r4_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r4_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R4Rank.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R4Rank.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"




open Lean Meta Elab Command in
/-- `#r4_table b₁ … ; c₁ …`: for each c, closure size and size outside the union of the closures of the b's
(each closure computed once). -/
elab "#r4_table " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let mut base : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07R4Rank.repoThms env cb do base := base.insert n
  let mut lines : Array String := #[]
  for c in cs do
    let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let s := OwnAbc.S07R4Rank.repoThms env cc
    let mut k : Nat := 0
    for n in s do
      unless base.contains n do k := k + 1
    lines := lines.push s!"{cc}: {s.size} | outside base {k}"
  logInfo m!"base size {base.size}\n{String.intercalate "\n" lines.toList}"

open Lean Meta Elab Command in
/-- `#r4_split R ; b₁ … ; c₁ …`: own part of R beyond (∪b ∪ ∪c), and for each c, its part outside (∪b ∪ other c's)
and outside ∪b. -/
elab "#r4_split " r:ident " ; " bs:ident* " ; " cs:ident* : command => do
  let env ← getEnv
  let cr ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo r
  let sr := OwnAbc.S07R4Rank.repoThms env cr
  let mut base : NameSet := {}
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    for n in OwnAbc.S07R4Rank.repoThms env cb do base := base.insert n
  let mut sets : Array (Name × NameSet) := #[]
  for c in cs do
    let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    sets := sets.push (cc, OwnAbc.S07R4Rank.repoThms env cc)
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


noncomputable section

namespace OwnAbc.S07R4Rank
open Filter Submodule
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
open ArithmeticProofFramework.FiniteMassSubmoduleSystem (mapFiltration rank)

/-! ## Layer R1: replacing one opposite by another (release `appCone_2`) -/

/-- (Swap) **Opposite replacement** (release `CastLEProdNonnegTheory.submoduleSystemSub_7`): if `b`, `b'` are both
opposite to `a`, and all `x i`, `y k` have cancelling pairings on steps for both pairs, then the rank of a
configuration of steps of the `x i` and of the `y k ⊞ b` does not change when `b` is replaced by `b'`. -/
def OppositeSwap : Prop :=
  ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {a b b' : M.F}, L2Filtration.IsOpposite a b →
    L2Filtration.IsOpposite a b' → ∀ {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (x : κ → M.F) (y : κ' → M.F),
    (∀ i, L2Filtration.PairingsCancelOnSteps a b (x i) ∧ L2Filtration.PairingsCancelOnSteps a b' (x i)) →
    (∀ k, L2Filtration.PairingsCancelOnSteps a b (y k) ∧ L2Filtration.PairingsCancelOnSteps a b' (y k)) →
    ∀ (v : κ → ρ → K) (v' : κ' → ρ → K) (α : κ → ℝ) (β : κ' → ℝ),
    rank (M := M) ((⨆ i, SubmoduleSystem.Sub.columnImage (v i) ((x i).step (α i))) ⊔
      (⨆ k, SubmoduleSystem.Sub.columnImage (v' k) ((y k ⊞₂ b).step (β k)))) =
    rank (M := M) ((⨆ i, SubmoduleSystem.Sub.columnImage (v i) ((x i).step (α i))) ⊔
      (⨆ k, SubmoduleSystem.Sub.columnImage (v' k) ((y k ⊞₂ b').step (β k))))

/-- (Cone) **Functoriality of the cone under a rank-preserving endomorphism** (release `coneIff`, `coneInProof_4`,
`coneIdentity`, `appMatrix_2`): `mapFiltration ψ` preserves opposition, cancelling pairings on steps and box sums,
and `ψ` maps a configuration of steps to the configuration of the images. -/
def ConeFunctorial : Prop :=
  ∀ {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} (ψ : N.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hψ : ∀ A : N.Sub Unit, rank (M := N) (ψ.app Unit A) = rank A),
    (∀ x y : N.F, L2Filtration.IsOpposite x y → L2Filtration.IsOpposite (mapFiltration ψ hψ x) (mapFiltration ψ hψ y)) ∧
    (∀ n n' x : N.F, L2Filtration.IsOpposite n n' → L2Filtration.PairingsCancelOnSteps n n' x →
      L2Filtration.PairingsCancelOnSteps (mapFiltration ψ hψ n) (mapFiltration ψ hψ n') (mapFiltration ψ hψ x)) ∧
    (∀ x y : N.F, mapFiltration ψ hψ (x ⊞₂ y) = mapFiltration ψ hψ x ⊞₂ mapFiltration ψ hψ y) ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ),
      ψ.app κ (subInProof_85 t x α) = subInProof_85 t (fun i => mapFiltration ψ hψ (x i)) α

/-- (Zero) the image of a step under the zero column is `⊥` (release `SubmoduleSystem.Sub.matrixEqBot`). -/
def ZeroColumn : Prop :=
  ∀ {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {κ : Type} [Fintype κ] (U : N.Sub Unit),
    SubmoduleSystem.Sub.columnImage (fun _ : κ => (0 : K)) U = ⊥

/-- Splitting a configuration with an `if` into two configurations (release `subSubmoduleSystemGt`; ours). -/
theorem split_of (ZC : ZeroColumn) {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type}
    [Fintype ι] [Fintype κ] (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F) (α : ι → ℝ) :
    subInProof_85 t (fun i => if c i then x i else y i) α =
      subInProof_85 (fun k i => if c i then t k i else 0) x α ⊔ subInProof_85 (fun k i => if c i then 0 else t k i) y α := by
  simp only [subInProof_85, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  have z : ∀ U : N.Sub Unit, SubmoduleSystem.Sub.columnImage (fun _ : κ => (0 : K)) U = ⊥ := fun U => ZC U
  by_cases hc : c i <;> simp [hc, z]

/-- The splitting predicate used by layer R0 (the statement of release `appCone_2`). -/
def ConfigTransport : Prop :=
  ∀ {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (ψ : N.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), rank (M := N) (ψ.app ι S) = rank S) {a b : N.F},
    L2Filtration.IsOpposite a b → mapFiltration ψ (hψ Unit) a = a → ∀ {x y x' y' : ι → N.F},
    (∀ i, mapFiltration ψ (hψ Unit) (x i) = x' i) → (∀ i, mapFiltration ψ (hψ Unit) (y i) = y' i) →
    (∀ i, L2Filtration.PairingsCancelOnSteps a b (x i) ∧ L2Filtration.PairingsCancelOnSteps a b (y i)) →
    (∀ i, L2Filtration.PairingsCancelOnSteps a b (x' i) ∧ L2Filtration.PairingsCancelOnSteps a b (y' i)) →
    ∀ (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (α : ι → ℝ),
    rank (subInProof_85 t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      rank (subInProof_85 t (fun i => if c i then x i else y i ⊞₂ b) α)

/-- **Layer R1 (ours; release `appCone_2`).** Transport the configuration by `ψ` (rank-preserving), then swap the
opposite `ψ b` back to `b`. -/
theorem transport_of (SW : OppositeSwap) (CF : ConeFunctorial) (ZC : ZeroColumn) : ConfigTransport := by
  intro K _ N ι κ _ _ ψ hψ a b o ha x y x' y' hx hy k k' c _ t α
  obtain ⟨cOpp, cCanc, cBox, cApp⟩ := CF ψ (hψ Unit)
  have o' : L2Filtration.IsOpposite a (mapFiltration ψ (hψ Unit) b) := by
    simpa only [ha] using cOpp a b o
  have canc : ∀ {z}, L2Filtration.PairingsCancelOnSteps a b z →
      L2Filtration.PairingsCancelOnSteps a (mapFiltration ψ (hψ Unit) b) (mapFiltration ψ (hψ Unit) z) := fun hz => by
    simpa only [ha] using cCanc a b _ o hz
  have img : (fun i => mapFiltration ψ (hψ Unit) (if c i then x i else y i ⊞₂ b)) =
      fun i => if c i then x' i else y' i ⊞₂ mapFiltration ψ (hψ Unit) b := by
    funext i
    by_cases hc : c i
    · have e1 : (if c i then x i else y i ⊞₂ b) = x i := ite_eq_left_of_eq_true _ _ (eq_true hc)
      have e2 : (if c i then x' i else y' i ⊞₂ mapFiltration ψ (hψ Unit) b) = x' i := ite_eq_left_of_eq_true _ _ (eq_true hc)
      rw [e1, e2, hx i]
    · have e1 : (if c i then x i else y i ⊞₂ b) = y i ⊞₂ b := ite_eq_right_of_eq_false _ _ (eq_false hc)
      have e2 : (if c i then x' i else y' i ⊞₂ mapFiltration ψ (hψ Unit) b) = y' i ⊞₂ mapFiltration ψ (hψ Unit) b :=
        ite_eq_right_of_eq_false _ _ (eq_false hc)
      rw [e1, e2, cBox, hy i]
  rw [← hψ κ (subInProof_85 t (fun i => if c i then x i else y i ⊞₂ b) α), cApp, img, split_of ZC, split_of ZC]
  exact SW o o' x' y' (fun i => ⟨(k' i).1, hx i ▸ canc (k i).1⟩) (fun i => ⟨(k' i).2, hy i ▸ canc (k i).2⟩)
    _ _ α α

/-! ## Layer R0: the rank invariance (release `matrixConditionGtFinsuppSingle`) -/

/-- (Lift) **Lifting from `F_p` to `Z/p^{j+1}` with support control** (release `subgroupIdentity`, third and second
components): an element of the stable `GL(F_p)` acting below `m` lifts to the stable `GL(Z/p^{j+1})`, acting
below `m`. Classical: `GL_m(Z/p^k) → GL_m(F_p)` is onto, since `Z/p^k` is local. -/
def LiftBelow : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (j : ℕ) (g : stableGL (ZMod p)) (m : ℕ), stableGL.ActsBelow g m →
    ∃ g₁ : stableGLModPow p j, stableGL.ActsBelow g₁ m ∧ ∀ a : VectorModPow p j, g.1 (reduceModP a) = reduceModP (g₁.1 a)

/-- (Move) **Equivariance of the limit subspace filtrations** (release `moveSubgroupZModEq`). -/
def MoveLimit : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G)),
    IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {d₀ : ℕ} {g : stableGLModPow p j}, stableGL.ActsBelow g d₀ → ∀ {g' : FpSpace p ≃ₗ[ZMod p] FpSpace p},
    (∀ a, g' (reduceModP a) = reduceModP (g.1 a)) → ∀ {B B' : Submodule (ZMod p) (FpSpace p)},
    B ≤ coordSubspace p d₀ → B' ≤ coordSubspace p d₀ → B' = B.map g'.toLinearMap →
    T.b.smul g (lowOnePoint T B) = lowOnePoint T B' ∧
      T.b.smul g (existsIsUnitFactorial T d₀ B) = existsIsUnitFactorial T d₀ B'

/-- (Hyp) **The limit hyperplane filtration splits at a level past the support** (release `linearMapIdentity_3`). -/
def HyperplaneSplit : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G)),
    IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {d₀ : ℕ} {φ : FpDual p}, IsNonzeroFinitelySupported p φ → (∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) →
    T.embed.mapFiltration (hyperplaneFiltration D η l G φ) =
      existsIsUnitFactorial T d₀ (LinearMap.ker φ ⊓ coordSubspace p d₀) ⊞₂ spanRangeSubgroupZMod T D η l d₀

/-- (Opp) **The opposite pair at level `d₀`** (release `leRfl_11`, `eventuallyGeAtTopMono`, `leRflEventuallyGeAtTop`,
all three from the private `rangeRenamingAtTop`): the embedded coordinate filtration and the embedded correction
are opposite, and every limit / embedded subspace filtration below `d₀` has cancelling pairings for them. -/
def OppositePair : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G)),
    IsAdmissibleWindow p η l → IsGoodRule D η l j G → ∀ d₀ : ℕ,
    L2Filtration.IsOpposite (existsIsUnitFactorial T d₀ (coordSubspace p d₀)) (spanRangeSubgroupZMod T D η l d₀) ∧
    ∀ {B : Submodule (ZMod p) (FpSpace p)}, B ≤ coordSubspace p d₀ →
      L2Filtration.PairingsCancelOnSteps (existsIsUnitFactorial T d₀ (coordSubspace p d₀))
        (spanRangeSubgroupZMod T D η l d₀) (lowOnePoint T B) ∧
      L2Filtration.PairingsCancelOnSteps (existsIsUnitFactorial T d₀ (coordSubspace p d₀))
        (spanRangeSubgroupZMod T D η l d₀) (existsIsUnitFactorial T d₀ B)

section Elementary
variable {p : ℕ} [Fact p.Prime]

/-- Every element of the stable group acts below `n` for all large `n` (release `stableGL.atTopSubgroup`; ours). -/
theorem actsBelow_eventually {R : Type} [CommRing R] (g : stableGL R) : ∀ᶠ n in atTop, stableGL.ActsBelow g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let S := (Finset.range N).biUnion fun l => (g.1 (Finsupp.single l 1)).support
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (S.sup id)] with n hn hS
  refine ⟨fun l hl => hN l (hn.trans hl), fun l hl k hk => Finset.mem_range.2 ?_⟩
  rcases lt_or_ge l N with hlt | hge
  · exact (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hlt, hk⟩)).trans_lt hS
  · rw [hN l hge] at hk
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hk) ▸ hl

/-- The subspace attached to a tag at level `d₀`: the line, or the hyperplane cut down to the first `d₀` coordinates. -/
def tagSpace (d₀ : ℕ) : Tag p → Submodule (ZMod p) (FpSpace p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ coordSubspace p d₀

/-- A tag lives below `d₀`. -/
def TagBelow (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ coordSubspace p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0

theorem mem_coord_eventually (v : FpSpace p) : ∀ᶠ d in atTop, v ∈ coordSubspace p d := by
  filter_upwards [eventually_gt_atTop (v.support.sup id)] with d hd
  refine (Finsupp.mem_supported _ _).2 fun i hi => ?_
  exact Finset.mem_coe.2 (Finset.mem_range.2 ((Finset.le_sup (f := id) (Finset.mem_coe.1 hi)).trans_lt hd))

theorem tagBelow_eventually : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, TagBelow d₀ τ
  | .inl d => mem_coord_eventually d
  | .inr φ => eventually_forall_ge_atTop.2 φ.2.2

theorem tagSpace_le {d₀ : ℕ} : ∀ {τ : Tag p}, TagBelow d₀ τ → tagSpace d₀ τ ≤ coordSubspace p d₀
  | .inl _, h => (span_singleton_le_iff_mem _ _).2 h
  | .inr _, _ => inf_le_right

theorem coord_map_le {g : stableGL (ZMod p)} {d : ℕ} (h : stableGL.ActsBelow g d) :
    (coordSubspace p d).map g.1.toLinearMap ≤ coordSubspace p d := by
  show (Finsupp.supported (ZMod p) (ZMod p) (Finset.range d : Set ℕ)).map g.1.toLinearMap ≤ coordSubspace p d
  rw [Finsupp.supported_eq_span_single, map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  refine (Finsupp.mem_supported _ _).2 fun k hk => ?_
  exact Finset.mem_coe.2 (h.2 i (by simpa using hi) (Finset.mem_coe.1 hk))

theorem coord_map_eq {g : stableGL (ZMod p)} {d : ℕ} (h : stableGL.ActsBelow g d) (h' : stableGL.ActsBelow g⁻¹ d) :
    (coordSubspace p d).map g.1.toLinearMap = coordSubspace p d :=
  le_antisymm (coord_map_le h) fun v hv => ⟨_, coord_map_le h' (mem_map_of_mem hv), g.1.apply_symm_apply v⟩

theorem tagSpace_move {d₀ : ℕ} {g : eventuallyFixingGL p}
    (hg : (coordSubspace p d₀).map g.1.toLinearMap = coordSubspace p d₀) :
    ∀ τ : Tag p, tagSpace d₀ (τ.move g) = (tagSpace d₀ τ).map g.1.toLinearMap
  | .inl d => by simp [Tag.move, tagSpace, map_span]
  | .inr φ => by
    show LinearMap.ker (φ.1 ∘ₗ g.1.symm.toLinearMap) ⊓ coordSubspace p d₀ =
      (LinearMap.ker φ.1 ⊓ coordSubspace p d₀).map g.1.toLinearMap
    rw [map_inf _ g.1.injective, hg, LinearMap.ker_comp, map_equiv_eq_comap_symm]

theorem move_isLeft (g : eventuallyFixingGL p) : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft
  | .inl _ => rfl
  | .inr _ => rfl

theorem tagBelow_move {d₀ : ℕ} {g : eventuallyFixingGL p}
    (hg : (coordSubspace p d₀).map g.1.toLinearMap = coordSubspace p d₀) {τ : Tag p} (hτ : TagBelow d₀ τ) :
    tagSpace d₀ (τ.move g) ≤ coordSubspace p d₀ := by
  rw [tagSpace_move hg, ← hg]
  exact map_mono (tagSpace_le hτ)
end Elementary

/-- **Layer R0 (ours; release `matrixConditionGtFinsuppSingle`).** GL-invariance of all ranks of finite
configurations of steps of the limit point/hyperplane data. -/
theorem rank_of (LB : LiftBelow) (MV : MoveLimit) (HY : HyperplaneSplit) (OP : OppositePair) (CT : ConfigTransport)
    {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G))
    (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) :
    MatrixCondition_17 (Sum.elim (fun d => lowOnePoint T (span (ZMod p) {d}))
      fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ.1)) (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  let g₀ : stableGL (ZMod p) := ⟨g.1, g.2⟩
  obtain ⟨d₀, ⟨in₁, in₂⟩, below⟩ := (((actsBelow_eventually g₀).and (actsBelow_eventually g₀⁻¹)).and
    (eventually_all.2 fun i => (tagBelow_eventually (a i)).and (tagBelow_eventually (Tag.move g (a i))))).exists
  obtain ⟨g₁, hg₁, lift⟩ := LB j g₀ d₀ in₁
  have mapA : (coordSubspace p d₀).map g.1.toLinearMap = coordSubspace p d₀ := coord_map_eq in₁ in₂
  obtain ⟨opp, canc⟩ := OP T h hG d₀
  have move : ∀ i, T.b.smul g₁ (lowOnePoint T (tagSpace d₀ (a i))) = lowOnePoint T (tagSpace d₀ (Tag.move g (a i))) ∧
      T.b.smul g₁ (existsIsUnitFactorial T d₀ (tagSpace d₀ (a i))) =
        existsIsUnitFactorial T d₀ (tagSpace d₀ (Tag.move g (a i))) := fun i =>
    MV T h hG hg₁ lift (tagSpace_le (below i).1) (tagSpace_le (below i).2) (tagSpace_move mapA (a i))
  have top := (MV T h hG hg₁ lift le_rfl le_rfl mapA.symm).2
  have shape : ∀ τ : Tag p, TagBelow d₀ τ →
      Sum.elim (fun d => lowOnePoint T (span (ZMod p) {d})) (fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ.1)) τ =
        if τ.isLeft then lowOnePoint T (tagSpace d₀ τ)
        else existsIsUnitFactorial T d₀ (tagSpace d₀ τ) ⊞₂ spanRangeSubgroupZMod T D η l d₀
    | .inl _, _ => rfl
    | .inr φ, hφ => HY T h hG φ.2 hφ
  have lhs : (fun i => Sum.elim (fun d => lowOnePoint T (span (ZMod p) {d}))
      (fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ.1)) (Tag.move g (a i))) =
      fun i => if (a i).isLeft then lowOnePoint T (tagSpace d₀ (Tag.move g (a i)))
        else existsIsUnitFactorial T d₀ (tagSpace d₀ (Tag.move g (a i))) ⊞₂ spanRangeSubgroupZMod T D η l d₀ := by
    funext i
    rw [shape _ (below i).2, move_isLeft]
  have rhs : (fun i => Sum.elim (fun d => lowOnePoint T (span (ZMod p) {d}))
      (fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ.1)) (a i)) =
      fun i => if (a i).isLeft then lowOnePoint T (tagSpace d₀ (a i))
        else existsIsUnitFactorial T d₀ (tagSpace d₀ (a i)) ⊞₂ spanRangeSubgroupZMod T D η l d₀ := by
    funext i
    rw [shape _ (below i).1]
  rw [lhs, rhs]
  exact CT (T.b.hom g₁) (T.b.rank_hom_app g₁) opp top (fun i => (move i).1) (fun i => (move i).2)
    (fun i => ⟨(canc (tagSpace_le (below i).1)).1, (canc (tagSpace_le (below i).1)).2⟩)
    (fun i => ⟨(canc (tagBelow_move mapA (below i).1)).1, (canc (tagBelow_move mapA (below i).1)).2⟩) _ t α


/-! ## Layer R2: the three limit facts from finite-level facts and generic ultralimit facts -/

/-- (FinMove) **Equivariance of the finite-level subspace filtrations** (release `subgroupZModEqMatrixZMod` +
`matrixZModEqOnePoint`): an element `g` of the stable `GL(Z/p^{j+1})` acting below `d` moves the subspace filtration
of `B` at level `d` to that of `B'` when `g mod p` maps `B` onto `B'`. -/
def FiniteMove : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {B B' : Submodule (ZMod p) (FpSpace p)} {d : ℕ}, B ≤ coordSubspace p d → ∀ {g : stableGLModPow p j},
    stableGL.ActsBelow g d → (∀ a, reduceModP a ∈ B ↔ reduceModP (g.1 a) ∈ B') →
    (stableGLAction W j).smul g (subspaceFiltration G B d) = subspaceFiltration G B' d

/-- (USI) **Subspace filtrations stay uniformly square-integrably close to the box sums** (release
`rangeRenamingOnePoint`), so that they have an ultralimit. -/
def SubspaceUSI : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {B : Submodule (ZMod p) (FpSpace p)} {d₀ : ℕ}, B ≤ coordSubspace p d₀ →
    UnifSqIntegrableDiff (coordBoxSum G) (subspaceFiltration G B)

/-- (LowEv) generic: the ultralimit only sees the tail (release `DirectionalUltralimit.lowIdentity_2`). -/
def LowEventually : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]
    {a : Action Γ M} {V : ℕ → M.F} (T : DirectionalUltralimit a V) {x y : ℕ → M.F},
    UnifSqIntegrableDiff V x → (∀ᶠ d in atTop, x d = y d) → T.low x = T.low y

/-- (EmbAct) generic: the embedding is equivariant (release `DirectionalUltralimit.stepEq`). -/
def EmbedAct : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]
    {a : Action Γ M} {V : ℕ → M.F} (T : DirectionalUltralimit a V) (g : Γ) (u : M.F),
    T.b.smul g (T.embed.mapFiltration u) = T.embed.mapFiltration (a.smul g u)

theorem coord_mono {p : ℕ} [Fact p.Prime] {d d' : ℕ} (h : d ≤ d') : coordSubspace p d ≤ coordSubspace p d' :=
  Finsupp.supported_mono (by simpa using h)

theorem actsBelow_mono {R : Type} [CommRing R] {g : stableGL R} {d d' : ℕ} (h : stableGL.ActsBelow g d) (hd : d ≤ d') :
    stableGL.ActsBelow g d' := by
  refine ⟨fun i hi => h.1 i (hd.trans hi), fun i hi => ?_⟩
  rcases lt_or_ge i d with hlt | hge
  · exact (h.2 i hlt).trans (Finset.range_mono hd)
  · rw [h.1 i hge]
    exact Finsupp.support_single_subset.trans (by simpa using hi)

/-- **Layer R2a (ours; release `moveSubgroupZModEq`).** -/
theorem moveLimit_of (FM : FiniteMove) (US : SubspaceUSI) (LE : LowEventually) (EA : EmbedAct) : MoveLimit := by
  intro p _ W _ D η l j G T h hG d₀ g hg g' lift B B' hB hB' e
  have move : ∀ d, d₀ ≤ d → (stableGLAction W j).smul g (subspaceFiltration G B d) = subspaceFiltration G B' d :=
    fun d hd => FM h hG (hB.trans (coord_mono hd)) (actsBelow_mono hg hd) fun a => by
      rw [← lift, e, mem_map_equiv, g'.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · show T.b.smul g (T.low (subspaceFiltration G B)) = T.low (subspaceFiltration G B')
    rw [T.act_low g _ (US h hG hB)]
    exact (LE T (US h hG hB') ((eventually_ge_atTop d₀).mono fun d hd => (move d hd).symm)).symm
  · show T.b.smul g (T.embed.mapFiltration (subspaceFiltration G B d₀)) = T.embed.mapFiltration (subspaceFiltration G B' d₀)
    rw [EA T, move d₀ le_rfl]

/-- (HypAt) **The hyperplane filtration is computed at any level past the support** (release
`finsuppSingleIdentity`). -/
def HyperplaneAt : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {d : ℕ} {φ : FpDual p}, IsNonzeroFinitelySupported p φ → (∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) →
    hyperplaneFiltration D η l G φ = hyperplaneFiltrationAt D η l G 1 φ d

/-- (FinAdd) **Additivity of the pairing with the box sums** (release `onePointIdentity_9` at `⊥` with
`onePointEqRangeRenaming`): for `d ≥ d₀`, pairing `V_d` with `subspace(B, d₀) ⊞ correction(d₀)` is additive. -/
def FiniteAdditive : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {B : Submodule (ZMod p) (FpSpace p)} {d₀ d : ℕ}, B ≤ coordSubspace p d₀ → d₀ ≤ d →
    conePairing (coordBoxSum G d) (subspaceFiltration G B d₀ ⊞₂ hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) =
      conePairing (coordBoxSum G d) (subspaceFiltration G B d₀) +
        conePairing (coordBoxSum G d) (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀)

/-- (EmbBox) generic: the embedding preserves a box sum whose pairing with `V_d` is eventually additive (release
`DirectionalUltralimit.distIdentity_27`, second component). -/
def EmbedBox : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]
    {a : Action Γ M} {V : ℕ → M.F} (T : DirectionalUltralimit a V) {u u' : M.F},
    (∀ᶠ d in atTop, conePairing (V d) (u ⊞₂ u') = conePairing (V d) u + conePairing (V d) u') →
    T.embed.mapFiltration (u ⊞₂ u') = T.embed.mapFiltration u ⊞₂ T.embed.mapFiltration u'

/-- **Layer R2b (ours; release `linearMapIdentity_3`).** -/
theorem hyperplaneSplit_of (HA : HyperplaneAt) (FA : FiniteAdditive) (EB : EmbedBox) : HyperplaneSplit := by
  intro p _ W _ D η l j G T h hG d₀ φ hφ hd
  rw [HA h hG hφ hd]
  exact EB T ((eventually_ge_atTop d₀).mono fun d hd' => FA h hG inf_le_right hd')

/-- (FinOpp) **The finite-level opposite pair** (release `supportSubsetRange` at `g = 1`, first and fourth
components, as used in `eqOrNeElim_2`): `Vf G d₀` and the correction at `d₀` are opposite, and every subspace
filtration of a `B` below `d₀` at a level `d ≥ d₀` has cancelling pairings for them. -/
def FiniteOpposite : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G → ∀ d₀ : ℕ,
    L2Filtration.IsOpposite (Vf G d₀) (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) ∧
    ∀ (B : Submodule (ZMod p) (FpSpace p)) (d : ℕ), B ≤ coordSubspace p d₀ → d₀ ≤ d →
      L2Filtration.PairingsCancelOnSteps (Vf G d₀) (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀)
        (subspaceFiltration G B d)

/-- (Bot) the subspace filtration of `0` is the coordinate box sum (release `onePointEqRangeRenaming`). -/
def BotIsBox : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G → ∀ d : ℕ,
    subspaceFiltration G ⊥ d = coordBoxSum G d

/-- (AtTop) generic: an opposite pair with eventually cancelling pairings against `V_d` embeds to an opposite pair,
and cancellation passes to embedded and limit filtrations (release `DirectionalUltralimit.atTopLow`). -/
def OppositeLimit : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]
    {a : Action Γ M} {V : ℕ → M.F} (T : DirectionalUltralimit a V) {n n' : M.F}, L2Filtration.IsOpposite n n' →
    (∀ᶠ d in atTop, L2Filtration.PairingsCancelOnSteps n n' (V d)) →
    L2Filtration.IsOpposite (T.embed.mapFiltration n) (T.embed.mapFiltration n') ∧
    (∀ u, L2Filtration.PairingsCancelOnSteps n n' u →
      L2Filtration.PairingsCancelOnSteps (T.embed.mapFiltration n) (T.embed.mapFiltration n') (T.embed.mapFiltration u)) ∧
    ∀ x, UnifSqIntegrableDiff V x → (∀ᶠ d in atTop, L2Filtration.PairingsCancelOnSteps n n' (x d)) →
      L2Filtration.PairingsCancelOnSteps (T.embed.mapFiltration n) (T.embed.mapFiltration n') (T.low x)

/-- **Layer R2c (ours; release `leRfl_11`, `eventuallyGeAtTopMono`, `leRflEventuallyGeAtTop`).** -/
theorem oppositePair_of (FO : FiniteOpposite) (BB : BotIsBox) (US : SubspaceUSI) (OL : OppositeLimit) :
    OppositePair := by
  intro p _ W _ D η l j G T h hG d₀
  obtain ⟨o, k⟩ := FO h hG d₀
  have AT := OL T o ((eventually_ge_atTop d₀).mono fun d hd => BB h hG d ▸ k ⊥ d bot_le hd)
  exact ⟨AT.1, fun {B} hB => ⟨AT.2.2 _ (US h hG hB) ((eventually_ge_atTop d₀).mono fun d hd => k B d hB hd),
    AT.2.1 _ (k B d₀ hB le_rfl)⟩⟩

/-- **R0 + R1 + R2 assembled (ours).** The rank invariance from the named finite-level and generic leaves. -/
theorem rank_of_leaves (LB : LiftBelow) (FM : FiniteMove) (US : SubspaceUSI) (HA : HyperplaneAt)
    (FA : FiniteAdditive) (FO : FiniteOpposite) (BB : BotIsBox) (LE : LowEventually) (EA : EmbedAct) (EB : EmbedBox)
    (OL : OppositeLimit) (SW : OppositeSwap) (CF : ConeFunctorial) (ZC : ZeroColumn)
    {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G))
    (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) :
    MatrixCondition_17 (Sum.elim (fun d => lowOnePoint T (span (ZMod p) {d}))
      fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ.1)) (Tag.move (p := p)) :=
  rank_of LB (moveLimit_of FM US LE EA) (hyperplaneSplit_of HA FA EB) (oppositePair_of FO BB US OL)
    (transport_of SW CF ZC) T h hG

/-! ## The leaves, discharged by the release (for measurement only; these cite release theorems) -/
section Imported

theorem liftBelow_imp : LiftBelow := by
  intro p _ j g m hm
  obtain ⟨b, -, hb, lift⟩ := subgroupIdentity (p := p) (n := j)
  obtain ⟨g₁, e, hg₁⟩ := lift g m hm
  exact ⟨g₁, hg₁, fun a => by rw [← hb, e]⟩

theorem finiteMove_imp : FiniteMove := by
  intro p _ W _ D η l j G h hG B B' d hB g hg hB'
  rw [subgroupZModEqMatrixZMod]
  exact matrixZModEqOnePoint h hG hB hg hB'

theorem subspaceUSI_imp : SubspaceUSI := by
  intro p _ W _ D η l j G h hG B d₀ hB
  exact rangeRenamingOnePoint h hG hB

theorem lowEventually_imp : LowEventually := by
  intro p _ M Γ _ a V T x y hx e
  exact T.lowIdentity_2 hx e

theorem embedAct_imp : EmbedAct := by
  intro p _ M Γ _ a V T g u
  exact T.stepEq g u

theorem hyperplaneAt_imp : HyperplaneAt := by
  intro p _ W _ D η l j G h hG d φ hφ hd
  exact finsuppSingleIdentity h hG hφ hd

theorem finiteAdditive_imp : FiniteAdditive := by
  intro p _ W _ D η l j G h hG B d₀ d hB hd
  exact onePointEqRangeRenaming h hG ▸ onePointIdentity_9 h hG bot_le hB hd

theorem embedBox_imp : EmbedBox := by
  intro p _ M Γ _ a V T u u' hu
  exact (T.distIdentity_27 hu).2

theorem finiteOpposite_imp : FiniteOpposite := by
  intro p _ W _ D η l j G h hG d₀
  exact ⟨(supportSubsetRange h hG (subgroupSubalgebra_2 d₀)).1, fun B d hB hd => eqOrNeElim_2 h hG hB hd⟩

theorem botIsBox_imp : BotIsBox := by
  intro p _ W _ D η l j G h hG d
  exact onePointEqRangeRenaming h hG

theorem oppositeLimit_imp : OppositeLimit := by
  intro p _ M Γ _ a V T n n' o hk
  exact T.atTopLow o hk

theorem oppositeSwap_imp : OppositeSwap := by
  intro K _ M a b b' o o' ρ κ κ' _ _ _ x y hx hy v v' α β
  exact CastLEProdNonnegTheory.submoduleSystemSub_7 o o' x y hx hy v v' α β

theorem coneFunctorial_imp : ConeFunctorial := by
  intro K _ N ψ hψ
  exact ⟨fun _ _ o => (FiniteMassSubmoduleSystem.coneIff ψ hψ).2 o,
    fun _ _ _ o k => FiniteMassSubmoduleSystem.coneInProof_4 ψ hψ o k,
    fun x y => FiniteMassSubmoduleSystem.coneIdentity ψ hψ x y, fun t x α => appMatrix_2 ψ hψ t x α⟩

theorem zeroColumn_imp : ZeroColumn := by
  intro K _ N κ _ U
  exact SubmoduleSystem.Sub.matrixEqBot U

/-- The release weight, reproduced through our layers. -/
theorem rank_imported {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G))
    (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) :
    MatrixCondition_17 (Sum.elim (fun d => lowOnePoint T (span (ZMod p) {d}))
      fun φ => T.embed.mapFiltration (hyperplaneFiltration D η l G φ.1)) (Tag.move (p := p)) :=
  rank_of_leaves liftBelow_imp finiteMove_imp subspaceUSI_imp hyperplaneAt_imp finiteAdditive_imp
    finiteOpposite_imp botIsBox_imp lowEventually_imp embedAct_imp embedBox_imp oppositeLimit_imp oppositeSwap_imp
    coneFunctorial_imp zeroColumn_imp T h hG

end Imported

end OwnAbc.S07R4Rank

/-! ## Audit (run Dec 30; output in `audit-output.txt`) -/
section Audit
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
open OwnAbc.S07R4Rank
#r4_direct split_of transport_of rank_of moveLimit_of hyperplaneSplit_of oppositePair_of rank_of_leaves
  actsBelow_eventually mem_coord_eventually tagBelow_eventually tagSpace_le coord_map_le coord_map_eq tagSpace_move
  move_isLeft tagBelow_move coord_mono actsBelow_mono
#r4_proof rank_of_leaves rank_of transport_of moveLimit_of hyperplaneSplit_of oppositePair_of
#r4_size rank_imported SupportedEqSpanSingleSupportSingleTheory.matrixConditionGtFinsuppSingle
#r4_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  rank_imported liftBelow_imp finiteMove_imp subspaceUSI_imp hyperplaneAt_imp finiteAdditive_imp finiteOpposite_imp
  botIsBox_imp lowEventually_imp embedAct_imp embedBox_imp oppositeLimit_imp oppositeSwap_imp coneFunctorial_imp
  zeroColumn_imp
#r4_split rank_imported ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  liftBelow_imp finiteMove_imp subspaceUSI_imp hyperplaneAt_imp finiteAdditive_imp finiteOpposite_imp
  botIsBox_imp lowEventually_imp embedAct_imp embedBox_imp oppositeLimit_imp oppositeSwap_imp coneFunctorial_imp
  zeroColumn_imp
#r4_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ArithmeticProofFramework.ResidueGeometry.onePointIdentity_3 ;
  rank_imported liftBelow_imp finiteMove_imp subspaceUSI_imp hyperplaneAt_imp finiteAdditive_imp finiteOpposite_imp
  botIsBox_imp lowEventually_imp embedAct_imp embedBox_imp oppositeLimit_imp oppositeSwap_imp
#r4_split rank_imported ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc
  ArithmeticProofFramework.ResidueGeometry.onePointIdentity_3 ;
  liftBelow_imp finiteMove_imp subspaceUSI_imp hyperplaneAt_imp finiteAdditive_imp finiteOpposite_imp
  botIsBox_imp lowEventually_imp embedAct_imp embedBox_imp oppositeLimit_imp oppositeSwap_imp coneFunctorial_imp
  zeroColumn_imp
end Audit
