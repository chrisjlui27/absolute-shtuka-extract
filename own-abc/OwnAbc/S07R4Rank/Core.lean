import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower
import OwnAbc.Audit

/-!
# Step 7 round 4: the shared core of the rank invariance — well-definedness of the subspace filtration

Release: `SupportSingleSubsetIsDenseTheory.rowHaEq` (two adapted bases of the same subspace give the same box sum),
used through `onePointIdentity_3`; 1,100 theorems outside the spectral theorem, shared by every finite-level leaf of
`Rank.lean`. Ours: `rowHaEq_of` (basis change + reindexing + row-operation invariance) and `boxRow_of`
(row-operation invariance from Gaussian elimination over `Z/p^{j+1}` and the three elementary invariances).
Plain math: `research/step7-core/round4/rank-invariance-memo.md` §3.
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

namespace OwnAbc.S07R4Rank.Core
open Filter
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
open ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory

/-! ## Layer R3a: two adapted bases give the same box sum (release `rowHaEq`) -/

/-- (Change) **Two adapted bases differ by a block-triangular-mod-`p` invertible matrix** (release
`SupportSingleSubsetIsDenseTheory.isUnitEqFinsupp`). -/
def BasisChange : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {j : ℕ} {g g' : stableGLModPow p j} {s s' : Finset ℕ} {d : ℕ}
    {B : Submodule (ZMod p) (FpSpace p)}, IsAdaptedBasis g s d B → IsAdaptedBasis g' s' d B →
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧
      (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → digitAt p 0 (M α β) = 0) ∧
      ∀ α, column g' (π α) = ∑ β, M α β • column g β

/-- (Reindex) **The adapted box sum can be read in any order** (release `spanIdentity_84`; needs the box sum of
independent centred equivariant filtrations to be commutative). -/
def BoxReindex : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ (g : stableGLModPow p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)),
    adaptedBoxSum G g s d = boxSum Finset.univ fun α : Fin d => mvPolynomialEqAeval G ((π α : ℕ) ∈ s) (evenForm (column g (π α)))

/-- (RowInv) **Row-operation invariance of the box sum** (release `spanIdentity_98`): for a uniform tuple `E` and an
invertible `M` with `M α β ≡ 0 mod p` for `α ∈ s`, `β ∉ s`, the box sum of `R_{α∈s}(Σ_β M α β E β)` equals that of
`R_{α∈s}(E α)`, where `R_true = lowDigitExtension G`, `R_false = G.up (j+1)`. -/
def BoxRowInvariance : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))},
    IsUniformLocal (fun ω α => E α ω) → ∀ {M : Matrix σ σ (ZMod (p ^ (j + 1)))}, IsUnit M →
    (∀ a ∈ s, ∀ b ∉ s, digitAt p 0 (M a b) = 0) →
    boxSum Finset.univ (fun α => mvPolynomialEqAeval G (α ∈ s) (natDegreeNeEval (M α) E)) =
      boxSum Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (E α)

/-- (LinForm) the linear form of a combination of columns (release `fromBlocksIdentity_3`). -/
def LinearFormSum : Prop :=
  ∀ {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q) (a : σ → ℕ →₀ ZMod q),
    linearForm q ι (∑ β, c β • a β) = natDegreeNeEval c fun β => linearForm q ι (a β)

/-- (Unif) the columns of a stable matrix form a uniform tuple (release `submoduleZModGt`). -/
def ColumnsUniform : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {j : ℕ} (g : stableGLModPow p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ),
    IsUniformLocal fun ω α => evenForm (column g (i α)) ω

theorem rule_congr {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} (G : PrimePowerFiltrationRule W j)
    {c c' : Prop} [Decidable c] [Decidable c'] (hc : c ↔ c') (L : MixedSampleSpace → ZMod (p ^ (j + 1))) :
    mvPolynomialEqAeval G c L = mvPolynomialEqAeval G c' L :=
  show (if c then lowDigitExtension G L else G.up (j + 1) L) = (if c' then lowDigitExtension G L else G.up (j + 1) L) from
    if_congr hc rfl rfl

/-- **Layer R3a (ours; release `rowHaEq`).** -/
theorem rowHaEq_of (BC : BasisChange) (RE : BoxReindex) (RI : BoxRowInvariance) (LF : LinearFormSum)
    (CU : ColumnsUniform) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {g g' : stableGLModPow p j} {s s' : Finset ℕ} {d : ℕ} {B : Submodule (ZMod p) (FpSpace p)}
    (ha : IsAdaptedBasis g s d B) (ha' : IsAdaptedBasis g' s' d B) : adaptedBoxSum G g' s' d = adaptedBoxSum G g s d := by
  obtain ⟨π, M, hM, hπ, hs, row⟩ := BC ha ha'
  have key := RI h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) (CU g Fin.valEmbedding) hM
    fun a ha b hb => hs a b (by simpa using ha) (by simpa using hb)
  rw [RE h hG g' s' π, RE h hG g s 1]
  refine (congrArg (boxSum Finset.univ) (funext fun α => ?_)).trans (key.trans
    (congrArg (boxSum Finset.univ) (funext fun α => ?_)))
  · rw [rule_congr G (hπ α) (evenForm (column g' (π α))), row α]
    refine (rule_congr G (by simp) _).trans (congrArg _ ?_)
    exact LF evenEmbedding (M α) fun β => column g β
  · exact rule_congr G (by simp) _


/-! ## Layer R3b: row-operation invariance from Gaussian elimination and three elementary invariances
(release `spanIdentity_98`) -/

/-- (Elim) **Gaussian elimination over `Z/p^{n+1}` respecting a block** (release `zModIsUnit`): a property of square
matrices that holds for `1` and is preserved by (i) scaling a row by a unit, (ii) adding row `l'` to row `l` when
`l' ∈ s` or both `l, l' ∉ s`, (iii) adding `p` times any row, holds for every invertible matrix that is block
upper-triangular mod `p`. Classical (Z/p^{n+1} is local). -/
def GaussElim : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop), P 1 →
    (∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g → P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l))) →
    (∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g → P (g.updateRow l (g l + g l'))) →
    (∀ g (l l' : σ), l ≠ l' → P g → P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l'))) →
    ∀ g : Matrix σ σ (ZMod (p ^ (n + 1))), IsUnit g → (∀ l ∈ s, ∀ l' ∉ s, digitAt p 0 (g l l') = 0) → P g

/-- The common shape of the three elementary invariances: replacing `E a` by `f (E a) (E b)` keeps the tuple uniform
and the box sum `⊞_α R_{α ∈ s}(E α)` unchanged. -/
def RowStep {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} (G : PrimePowerFiltrationRule W j)
    {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) (E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))) (a : σ)
    (L : MixedSampleSpace → ZMod (p ^ (j + 1))) : Prop :=
  IsUniformLocal (fun ω α => Function.update E a L α ω) ∧
    boxSum Finset.univ (fun α => mvPolynomialEqAeval G (α ∈ s) (Function.update E a L α)) =
      boxSum Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (E α)

/-- (Scale) **Unit scaling of one entry** (release: `valuationEqOne_23` = unit invariance of `G.up` and of
`lowDigitExtension G`, with `updateGt_2`). -/
def RowScale : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))},
    IsUniformLocal (fun ω α => E α ω) → ∀ (a : σ) (β : (ZMod (p ^ (j + 1)))ˣ),
    RowStep G s E a fun ω => β * E a ω

/-- (Add) **Adding one entry to another, compatibly with the block** (release: `spanIdentity_85` with `iioLePow`, i.e.
the shear identities `Le R_c R_{c'}` for `c → c'`). -/
def RowAdd : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))},
    IsUniformLocal (fun ω α => E α ω) → ∀ {a b : σ}, a ≠ b → (b ∈ s ∨ a ∉ s ∧ b ∉ s) →
    RowStep G s E a fun ω => E a ω + E b ω

/-- (Carry) **Adding `p` times one entry to another** (release: `spanIdentity_85` with `addIdentity_287`, i.e. the
digit-carry identity `lowDigitExtension G (L + pL') ⊞ G.up L' = lowDigitExtension G L ⊞ G.up L'`). -/
def RowCarry : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))},
    IsUniformLocal (fun ω α => E α ω) → ∀ {a b : σ}, a ≠ b →
    RowStep G s E a fun ω => E a ω + (p : ZMod (p ^ (j + 1))) * E b ω

theorem rows_one {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → R) (α : σ) :
    natDegreeNeEval ((1 : Matrix σ σ R) α) E = E α := by
  funext ω
  show ∑ β, (1 : Matrix σ σ R) α β * E β ω = E α ω
  simp [Matrix.one_apply]

theorem rows_update {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R)
    (E : σ → MixedSampleSpace → R) (a : σ) (r : σ → R) :
    (fun α => natDegreeNeEval (M.updateRow a r α) E) = Function.update (fun α => natDegreeNeEval (M α) E) a (natDegreeNeEval r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

theorem rows_smul {R σ : Type} [CommRing R] [Fintype σ] (c : R) (r : σ → R) (E : σ → MixedSampleSpace → R) :
    natDegreeNeEval (c • r) E = fun ω => c * natDegreeNeEval r E ω := by
  funext ω
  show ∑ β, (c • r) β * E β ω = c * ∑ β, r β * E β ω
  simp [Finset.mul_sum, mul_assoc]

theorem rows_add {R σ : Type} [CommRing R] [Fintype σ] (r r' : σ → R) (E : σ → MixedSampleSpace → R) :
    natDegreeNeEval (r + r') E = fun ω => natDegreeNeEval r E ω + natDegreeNeEval r' E ω := by
  funext ω
  show ∑ β, (r + r') β * E β ω = ∑ β, r β * E β ω + ∑ β, r' β * E β ω
  simp [add_mul, Finset.sum_add_distrib]

theorem step_transfer {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {G : PrimePowerFiltrationRule W j}
    {σ : Type} [Fintype σ] [DecidableEq σ] {s : Finset σ} {M' : Matrix σ σ (ZMod (p ^ (j + 1)))}
    {E E' : σ → MixedSampleSpace → ZMod (p ^ (j + 1))} {a : σ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))}
    (row : (fun α => natDegreeNeEval (M' α) E) = Function.update E' a L) (st : RowStep G s E' a L)
    (e : boxSum Finset.univ (fun α => mvPolynomialEqAeval G (α ∈ s) (E' α)) =
      boxSum Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (E α)) :
    IsUniformLocal (fun ω α => natDegreeNeEval (M' α) E ω) ∧
      boxSum Finset.univ (fun α => mvPolynomialEqAeval G (α ∈ s) (natDegreeNeEval (M' α) E)) =
        boxSum Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (E α) := by
  have h1 : (fun ω α => natDegreeNeEval (M' α) E ω) = fun ω α => Function.update E' a L α ω :=
    funext fun ω => funext fun α => congrFun (congrFun row α) ω
  have h2 : (fun α => mvPolynomialEqAeval G (α ∈ s) (natDegreeNeEval (M' α) E)) =
      fun α => mvPolynomialEqAeval G (α ∈ s) (Function.update E' a L α) :=
    funext fun α => congrArg (mvPolynomialEqAeval G (α ∈ s)) (congrFun row α)
  rw [h1, h2]
  exact ⟨st.1, st.2.trans e⟩

/-- **Layer R3b (ours; release `spanIdentity_98`).** -/
theorem boxRow_of (GE : GaussElim) (SC : RowScale) (AD : RowAdd) (CA : RowCarry) : BoxRowInvariance := by
  intro p _ W _ D η l j G h hG σ _ _ s E hE M hM hs
  refine (GE s (fun M => IsUniformLocal (fun ω α => natDegreeNeEval (M α) E ω) ∧
    boxSum Finset.univ (fun α => mvPolynomialEqAeval G (α ∈ s) (natDegreeNeEval (M α) E)) =
      boxSum Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (E α)) ?_ ?_ ?_ ?_ M hM hs).2
  · have h1 : (fun ω α => natDegreeNeEval ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E ω) = fun ω α => E α ω :=
      funext fun ω => funext fun α => congrFun (rows_one E α) ω
    have h2 : (fun α => mvPolynomialEqAeval G (α ∈ s) (natDegreeNeEval ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E)) =
        fun α => mvPolynomialEqAeval G (α ∈ s) (E α) :=
      funext fun α => congrArg (mvPolynomialEqAeval G (α ∈ s)) (rows_one E α)
    rw [h1, h2]
    exact ⟨hE, rfl⟩
  · rintro M a β ⟨u, e⟩
    have row := rows_update M E a ((β : ZMod (p ^ (j + 1))) • M a)
    rw [rows_smul] at row
    exact step_transfer row (SC h hG s u a β) e
  · rintro M a b hab hs' ⟨u, e⟩
    have row := rows_update M E a (M a + M b)
    rw [rows_add] at row
    exact step_transfer row (AD h hG s u hab hs') e
  · rintro M a b hab ⟨u, e⟩
    have row := rows_update M E a (M a + (p : ZMod (p ^ (j + 1))) • M b)
    rw [rows_add, rows_smul] at row
    exact step_transfer row (CA h hG s u hab) e

/-- **R3 assembled (ours).** Two adapted bases give the same box sum, from the basis change, reindexing, Gaussian
elimination and the three elementary invariances. -/
theorem rowHaEq_of_leaves (BC : BasisChange) (RE : BoxReindex) (LF : LinearFormSum) (CU : ColumnsUniform)
    (GE : GaussElim) (SC : RowScale) (AD : RowAdd) (CA : RowCarry) {p : ℕ} [Fact p.Prime]
    {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {g g' : stableGLModPow p j} {s s' : Finset ℕ} {d : ℕ} {B : Submodule (ZMod p) (FpSpace p)}
    (ha : IsAdaptedBasis g s d B) (ha' : IsAdaptedBasis g' s' d B) : adaptedBoxSum G g' s' d = adaptedBoxSum G g s d :=
  rowHaEq_of BC RE (boxRow_of GE SC AD CA) LF CU h hG ha ha'


/-! ## The leaves, discharged by the release (for measurement only; these cite release theorems) -/
section Imported

theorem basisChange_imp : BasisChange := by
  intro p _ j g g' s s' d B ha ha'
  exact isUnitEqFinsupp ha ha'

theorem boxReindex_imp : BoxReindex := by
  intro p _ W _ D η l j G h hG g s d π
  exact spanIdentity_84 h hG g s π

theorem linearFormSum_imp : LinearFormSum := by
  intro q ι σ _ c a
  exact fromBlocksIdentity_3 ι c a

theorem columnsUniform_imp : ColumnsUniform := by
  intro p _ j g σ _ _ i
  exact submoduleZModGt g i

theorem gaussElim_imp : GaussElim := by
  intro p _ n σ _ _ s P h1 hu ha hp g hg hs
  exact zModIsUnit s P h1 hu ha hp g hg hs

theorem rowScale_imp : RowScale := by
  intro p _ W _ D η l j G h hG σ _ _ s E hE a β
  refine ⟨updateGt_2 hE a (fun v => β * v a) fun v w _ e => by simpa using e, ?_⟩
  refine congrArg (boxSum Finset.univ) (funext fun α => ?_)
  rcases eq_or_ne α a with rfl | hα
  · rw [Function.update_self, valuationEqOne_23 h hG β ((iffCardSubmoduleIndep.1 hE).1 α)]
  · rw [Function.update_of_ne hα]

theorem rowAdd_imp : RowAdd := by
  intro p _ W _ D η l j G h hG σ _ _ s E hE a b hab hs
  have := spanIdentity_85 h hG s hE hab 1 (by simpa only [one_mul] using iioLePow h hG (by tauto) _ _ (coordGt_2 hE hab))
    (E' := Function.update E a fun ω => E a ω + E b ω) (by simp only [one_mul])
  exact this

theorem rowCarry_imp : RowCarry := by
  intro p _ W _ D η l j G h hG σ _ _ s E hE a b hab
  exact spanIdentity_85 h hG s hE hab p (addIdentity_287 h hG (coordGt_2 hE hab)) rfl

/-- The release weight of `rowHaEq`, reproduced through our layers. -/
theorem core_imported {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {g g' : stableGLModPow p j} {s s' : Finset ℕ} {d : ℕ} {B : Submodule (ZMod p) (FpSpace p)}
    (ha : IsAdaptedBasis g s d B) (ha' : IsAdaptedBasis g' s' d B) : adaptedBoxSum G g' s' d = adaptedBoxSum G g s d :=
  rowHaEq_of_leaves basisChange_imp boxReindex_imp linearFormSum_imp columnsUniform_imp gaussElim_imp rowScale_imp
    rowAdd_imp rowCarry_imp h hG ha ha'

end Imported

end OwnAbc.S07R4Rank.Core

/-! ## Audit (run Dec 30; output in `audit-output.txt`) -/
section Audit
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open OwnAbc.S07R4Rank.Core
#r4_direct rowHaEq_of boxRow_of rowHaEq_of_leaves step_transfer rule_congr rows_one rows_update rows_smul rows_add
#r4_proof rowHaEq_of_leaves rowHaEq_of boxRow_of
#r4_size core_imported ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory.rowHaEq
#r4_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  core_imported basisChange_imp boxReindex_imp linearFormSum_imp columnsUniform_imp gaussElim_imp rowScale_imp
  rowAdd_imp rowCarry_imp
#r4_split core_imported ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  basisChange_imp boxReindex_imp linearFormSum_imp columnsUniform_imp gaussElim_imp rowScale_imp rowAdd_imp rowCarry_imp
#r4_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  ArithmeticProofFramework.ResidueGeometry.IsGoodRule.injectiveNotMemRange
  ArithmeticProofFramework.ResidueGeometry.matrixSpanRange
  ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.existsIndRangeIdentity
  ArithmeticProofFramework.ResidueGeometry.matrixBound_28
  ArithmeticProofFramework.ResidueGeometry.spanRangeIdentity
  ArithmeticProofFramework.ResidueGeometry.spanRangeIdentity_2
  ArithmeticProofFramework.ResidueGeometry.matrixIdentity_74
  ArithmeticProofFramework.ResidueGeometry.IsGoodRule.powEqFinrank
  ArithmeticProofFramework.ResidueGeometry.spanRange_5
#r4_split ArithmeticProofFramework.ResidueGeometry.IsGoodRule.injectiveNotMemRange ;
  ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  ArithmeticProofFramework.ResidueGeometry.matrixSpanRange
  ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.existsIndRangeIdentity
  ArithmeticProofFramework.ResidueGeometry.matrixBound_28
  ArithmeticProofFramework.ResidueGeometry.spanRangeIdentity
  ArithmeticProofFramework.ResidueGeometry.spanRangeIdentity_2
  ArithmeticProofFramework.ResidueGeometry.matrixIdentity_74
  ArithmeticProofFramework.ResidueGeometry.IsGoodRule.powEqFinrank
end Audit
