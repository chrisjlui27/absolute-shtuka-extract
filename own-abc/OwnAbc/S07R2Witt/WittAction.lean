import OwnAbc.Audit
import P.AbcPolynomialMethod.GradedOperatorSlices.ExistsAtTop
import P.AbcPolynomialMethod.WittExtensionAxioms.NeZeroPowNeZero
import P.AbcPolynomialMethod.WittExtensionAxioms.FgSpanSingletonAdm
import P.CellFunctionalCalculus.FrobeniusLimitApproximation.MvPolynomialIdentity
import P.ResidueGeometry.GroupActionModules.GroupWithZeroEqZeroOrUnit
import P.ResidueGeometry.GroupActionModules.Low
import P.ResidueGeometry.GroupActionModules.SubfieldActSubgroupZModModulesDataOver
import P.ResidueGeometry.GroupActionModules.MonoidAlgebraMapDomainAdd

/-! ## Audit commands (ours, this folder). Same definitions as `S07Pinch` (`#audit_proof`: raw = release theorems in the
closure, the `#audit_ours` count without `.eq_N` lemmas; proof-added = those outside the closure of the statement's
constants and not projections of Prop-structure fields). Faster walk: the closure is not entered at Mathlib/core
constants, which cannot refer to the release; the counts are unchanged by this. -/
section FastAudit
open Lean Meta Elab Command
def isOwnOrRepo (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    OwnAbc.Audit.isRepoModule m || m.getRoot == `OwnAbc

partial def fastClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless isOwnOrRepo env n do continue
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
      -- a structure of hypotheses (our `Leaves…`) is its constructor's fields
      if let .inductInfo iv := ci then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  return seen

def isCountedThm (env : Environment) (n : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? n | return false
  unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do return false
  let some (.thmInfo _) := env.find? n | return false
  if n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
    (match n with | .str _ s => s.startsWith "eq_" | _ => false) then return false
  return true

elab "#audit_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let some ci := env.find? c | throwError "unknown"
    let full := fastClosure env #[c]
    let voc := fastClosure env ci.type.getUsedConstants
    let mut thms : Array Name := #[]
    let mut projs : Nat := 0
    let mut raw : Nat := 0
    for n in full do
      unless isCountedThm env n do continue
      raw := raw + 1
      if voc.contains n then continue
      let pre := n.getPrefix
      if (getStructureInfo? env pre).isSome && ((getStructureInfo? env pre).get!.fieldNames.contains n.getString!.toName) then
        projs := projs + 1; continue
      thms := thms.push n
    let shown := if thms.size ≤ 40 then m!"{thms.qsort (·.toString < ·.toString) |>.toList}" else m!"(list omitted)"
    logInfo m!"AUDIT {c}: raw {raw}; proof-added {thms.size} (field projections {projs}): {shown}"

/-- Number of release theorems in the union of the closures of the given constants. -/
elab "#audit_union " lbl:str ids:ident* : command => do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for id in ids do
    roots := roots.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id)
  let full := fastClosure env roots
  let mut raw : Nat := 0
  for n in full do
    if isCountedThm env n then raw := raw + 1
  logInfo m!"UNION {lbl.getString} ({roots.size} constants): {raw} release theorems"
end FastAudit

section FindAudit
open Lean Meta Elab Command
/-- `#audit_named "s₁" "s₂" …`: audit every release theorem whose last name component is one of the given strings. -/
elab "#audit_named " ss:str* : command => do
  let env ← getEnv
  let mut hits : Array Name := #[]
  for (n, ci) in env.constants.toList do
    match n with
    | .str _ last =>
      if ss.any (·.getString == last) then
        if let .thmInfo _ := ci then
          if isCountedThm env n then hits := hits.push n
    | _ => pure ()
  for n in hits do
    let some ci := env.find? n | continue
    let full := fastClosure env #[n]
    let voc := fastClosure env ci.type.getUsedConstants
    let mut raw : Nat := 0
    let mut add : Nat := 0
    for m in full do
      unless isCountedThm env m do continue
      raw := raw + 1
      if voc.contains m then continue
      let pre := m.getPrefix
      if (getStructureInfo? env pre).isSome && ((getStructureInfo? env pre).get!.fieldNames.contains m.getString!.toName) then continue
      add := add + 1
    logInfo m!"SIZE {n} raw {raw} added {add}"
end FindAudit

section DirectAudit
open Lean Meta Elab Command
/-- Fast check (ours): the repository theorems cited directly by the proof of `c` or by one of our own lemmas it uses;
repository definitions/structures/projections/instances are opaque leaves and not entered. For a theorem that is ours
this list is empty. -/
elab "#direct_thms " id:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[c]
  let mut thms : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let isRepo : Bool := match env.getModuleIdxFor? n with
      | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
      | none => false
    if isRepo then
      if let some (.thmInfo _) := env.find? n then
        let last := match n with | .str _ s => s | _ => ""
        unless env.isProjectionFn n || n.isInternal || (n.toString.splitOn "_eq_").length > 1 ||
            n.toString.endsWith ".eq_def" || last.startsWith "eq_" || Lean.Meta.isInstanceCore env n do
          thms := thms.push n
      continue
    -- do not enter Mathlib/core either
    if (env.getModuleIdxFor? n).isSome && !((`OwnAbc).isPrefixOf n) then continue
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
  logInfo m!"{c}: {thms.size} repository theorems cited directly: {(thms.qsort (·.toString < ·.toString)).toList}"
end DirectAudit

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators

namespace OwnAbc.S07R2Witt
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry

/-! ## Part (b): the calculus of step comparisons (ours)

Plain math (memo §2). A *step comparison* `x ≈_c y` (`CondSuccCondition x y c`) says `x_a ≤ y_{a-c}` and `y_a ≤ x_{a-c}`
for all `a`. It is reflexive (`c ≥ 0`), symmetric, `c`-additive under composition (triangle), monotone in `c`, preserved
by rank-preserving lattice automorphisms (the group acting), and `c`-additive under the box sum `⊞`.
The last needs one imported fact, the formula for the steps of a box sum (`L2Filtration.stepEqIcc`):
`(x ⊞ y)_c = ⨅_{c' < c} ⨆_a x_a ⊓ y_{c'-a}` (the box sum is the sum filtration).
Cancelling an opposite summand needs one more (`IsOpposite.xIdentity_4`: `x ⊞ n ⊞ n' = x` when `x` is in the
apartment of the opposite pair `n, n'`). `AtTopCondition` (`≈` with constant `c/p^D` for all large `D`) inherits
everything; a finite partition of the index set costs the maximum of the constants. -/

section Calculus
variable {L : Type} [CompleteRankLattice L]

/-- The box sum of two step shifts (the release's `stepBoundInProof_50`), from the box-sum step formula. -/
theorem box_shift
    (hBox : ∀ (x y : L2Filtration L) (c : ℝ), (x ⊞₂ y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a))
    {f : L → L} (mono : Monotone f) (sup : ∀ A : ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y' : L2Filtration L} {c c' : ℝ} (h : ∀ a, f (x.step a) ≤ y.step (a - c))
    (h' : ∀ a, f (x'.step a) ≤ y'.step (a - c')) (a : ℝ) :
    f ((x ⊞₂ x').step a) ≤ (y ⊞₂ y').step (a - (c + c')) := by
  rw [hBox, hBox]
  refine le_iInf₂ fun b hb => ?_
  have lt : b + (c + c') ∈ Set.Iio a := lt_sub_iff_add_lt.1 (Set.mem_Iio.1 hb)
  refine (mono (iInf₂_le (b + (c + c')) lt)).trans ?_
  rw [sup]
  refine iSup_le fun t => le_iSup_of_le (t - c) ((mono.map_inf_le _ _).trans (inf_le_inf (h t) ?_))
  exact (h' _).trans_eq (congrArg y'.step (by ring))

namespace Cmp
variable {x y z x' y' : L2Filtration L} {c c' : ℝ}
theorem refl (x : L2Filtration L) (hc : 0 ≤ c) : CondSuccCondition x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩
theorem symm (h : CondSuccCondition x y c) : CondSuccCondition y x c := ⟨h.2, h.1⟩
theorem trans (h : CondSuccCondition x y c) (h' : CondSuccCondition y z c') : CondSuccCondition x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 _).trans_eq (by rw [sub_sub])),
    fun a => (h'.2 a).trans ((h.2 _).trans_eq (by rw [sub_sub, add_comm]))⟩
theorem mono (h : CondSuccCondition x y c) (hc : c ≤ c') : CondSuccCondition x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (sub_le_sub_left hc a)), fun a => (h.2 a).trans (x.anti (sub_le_sub_left hc a))⟩
theorem smul (e : subgroupInProof_17 L) (h : CondSuccCondition x y c) : CondSuccCondition (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
theorem box
    (hBox : ∀ (x y : L2Filtration L) (c : ℝ), (x ⊞₂ y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a))
    (h : CondSuccCondition x y c) (h' : CondSuccCondition x' y' c') : CondSuccCondition (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  ⟨box_shift hBox monotone_id (fun _ => rfl) h.1 h'.1, box_shift hBox monotone_id (fun _ => rfl) h.2 h'.2⟩
theorem cancel
    (hBox : ∀ (x y : L2Filtration L) (c : ℝ), (x ⊞₂ y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a))
    (hOpp : ∀ {n n' x : L2Filtration L}, L2Filtration.IsOpposite n n' → L2Filtration.PairingsCancelOnSteps n n' x →
      x ⊞₂ n ⊞₂ n' = x)
    {z' : L2Filtration L} (hz : L2Filtration.IsOpposite z z') (hx : L2Filtration.PairingsCancelOnSteps z z' x)
    (hy : L2Filtration.PairingsCancelOnSteps z z' y)
    (h : CondSuccCondition (x ⊞₂ z) (y ⊞₂ z) c) : CondSuccCondition x y c := by
  have sum := box hBox h (refl z' le_rfl)
  rwa [hOpp hz hx, hOpp hz hy, add_zero] at sum
end Cmp

namespace AtTop
variable {p : ℕ} {ι ι' : Type} {x y z x' y' : ℕ → ι → L2Filtration L}
theorem refl (x : ℕ → ι → L2Filtration L) : AtTopCondition p x x :=
  ⟨0, .of_forall fun D i => Cmp.refl (x D i) (zero_div _).ge⟩
theorem of_eq (h : ∀ D i, x D i = y D i) : AtTopCondition p x y := by
  obtain rfl : x = y := funext₂ h
  exact refl x
theorem symm (h : AtTopCondition p x y) : AtTopCondition p y x := h.imp fun _ hc => hc.mono fun _ hD i => Cmp.symm (hD i)
theorem trans (h : AtTopCondition p x y) (h' : AtTopCondition p y z) : AtTopCondition p x z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ Cmp.trans (hD i) (hD' i)
theorem smul (e : ℕ → ι → subgroupInProof_17 L) (h : AtTopCondition p x y) :
    AtTopCondition p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => Cmp.smul (e D i) (hD i)
theorem box
    (hBox : ∀ (x y : L2Filtration L) (c : ℝ), (x ⊞₂ y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a))
    (h : AtTopCondition p x y) (h' : AtTopCondition p x' y') :
    AtTopCondition p (fun D i => x D i ⊞₂ x' D i) fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ Cmp.box hBox (hD i) (hD' i)
theorem comp (h : AtTopCondition p x y) (f : ℕ → ι' → ι) : AtTopCondition p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
/-- A finite partition of the index set: the constant is the largest of the finitely many constants. -/
theorem finite_partition {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, AtTopCondition p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : AtTopCondition p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, (eventually_all.2 hc).mono fun D hD i => Cmp.mono (hD (f i) ⟨i, rfl⟩) ?_⟩
  exact div_le_div_of_nonneg_right (hC (Set.mem_range_self _)) (by positivity)
theorem cancel
    (hBox : ∀ (x y : L2Filtration L) (c : ℝ), (x ⊞₂ y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a))
    (hOpp : ∀ {n n' x : L2Filtration L}, L2Filtration.IsOpposite n n' → L2Filtration.PairingsCancelOnSteps n n' x →
      x ⊞₂ n ⊞₂ n' = x)
    {z z' : L2Filtration L} (hz : L2Filtration.IsOpposite z z')
    (hx : ∀ D i, L2Filtration.PairingsCancelOnSteps z z' (x D i))
    (hy : ∀ D i, L2Filtration.PairingsCancelOnSteps z z' (y D i))
    (h : AtTopCondition p (fun D i => x D i ⊞₂ z) fun D i => y D i ⊞₂ z) : AtTopCondition p x y :=
  h.imp fun _ hc => hc.mono fun D hD i => Cmp.cancel hBox hOpp hz (hx D i) (hy D i) (hD i)
end AtTop
end Calculus

/-! One-sided comparisons through an operator `φ` (`LocSubmoduleCondition_2 φ x y c`: `φ(x_a) ≤ y_{a-c}`). Leaves:
the image of a subspace under `φψ` is the image under `φ` of the image under `ψ` (`Sub.mulIdentity_15`), images are
monotone (`Sub.monotoneLLe`), the image under `1` is the identity (`Sub.aIdentity_4`), images commute with
suprema (`subIdentity_11`). -/
section Operators
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace Op
variable {φ ψ : mvPolynomialMatrix M} {x y z x' y' : M.F} {c c' : ℝ}
theorem mono (h : LocSubmoduleCondition_2 φ x y c) (hc : c ≤ c') : LocSubmoduleCondition_2 φ x y c' :=
  fun a => (h a).trans (y.anti (sub_le_sub_left hc a))
theorem of_stab (h : ∀ a, Stab φ (x.step a)) : LocSubmoduleCondition_2 φ x x 0 := fun a => by
  rw [sub_zero]
  exact h a
theorem mul
    (hSubMul : ∀ (f g : mvPolynomialMatrix M) (A : M.Sub Unit),
      (A.subInProof_3 (f * g)) = (A.subInProof_3 g).subInProof_3 f)
    (hSubMono : ∀ (f : mvPolynomialMatrix M) {A B : M.Sub Unit}, A ≤ B → A.subInProof_3 f ≤ B.subInProof_3 f)
    (h : LocSubmoduleCondition_2 φ y z c) (h' : LocSubmoduleCondition_2 ψ x y c') :
    LocSubmoduleCondition_2 (φ * ψ) x z (c + c') := fun a => by
  rw [hSubMul, add_comm, ← sub_sub]
  exact (hSubMono φ (h' a)).trans (h _)
theorem box
    (hBox : ∀ (x y : L2Filtration (M.Sub Unit)) (c : ℝ), (x ⊞₂ y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a))
    (hSubMono : ∀ (f : mvPolynomialMatrix M) {A B : M.Sub Unit}, A ≤ B → A.subInProof_3 f ≤ B.subInProof_3 f)
    (hSubSup : ∀ (f : mvPolynomialMatrix M) (A : ℝ → M.Sub Unit), (⨆ j, A j : M.Sub Unit).subInProof_3 f = ⨆ j, (A j).subInProof_3 f)
    (h : LocSubmoduleCondition_2 φ x y c) (h' : LocSubmoduleCondition_2 φ x' y' c') :
    LocSubmoduleCondition_2 φ (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  box_shift hBox (fun _ _ => hSubMono φ) (hSubSup φ) h h'
end Op

theorem stab_one (hSubOne : ∀ (A : M.Sub Unit), A.subInProof_3 1 = A) (S : M.Sub Unit) :
    Stab (1 : mvPolynomialMatrix M) S := (hSubOne S).le
theorem stab_mul
    (hSubMul : ∀ (f g : mvPolynomialMatrix M) (A : M.Sub Unit),
      (A.subInProof_3 (f * g)) = (A.subInProof_3 g).subInProof_3 f)
    (hSubMono : ∀ (f : mvPolynomialMatrix M) {A B : M.Sub Unit}, A ≤ B → A.subInProof_3 f ≤ B.subInProof_3 f)
    {f g : mvPolynomialMatrix M} {S : M.Sub Unit} (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (hSubMul f g S).trans_le ((hSubMono f hg).trans hf)

/-- A two-sided comparison after acting by a unit is a pair of one-sided comparisons (the release's `subgroupSubIff`). -/
theorem cmp_unit_iff {u : (mvPolynomialMatrix M)ˣ} {x y : M.F} {c : ℝ} :
    CondSuccCondition (subgroupSub u • x) y c ↔ LocSubmoduleCondition_2 u.1 x y c ∧ LocSubmoduleCondition_2 u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => (subgroupSub u).1.symm_apply_le.symm)
end Operators

/-! ## Layer 1: the product over the blocks (ours) — `CardSubMembershipCondition.existsAtTop`

Plain math (memo §3, node 20). For each block `β` (a Witt coordinate of one digit `l`), the per-block action
`existsAtTop_2` (node 19) gives units `U_β(ξ)` of the endomorphism algebra, defined for all large `D`, with error
`c_β/p^D`, commuting with everything that respects block `β`'s two opposite filtrations. Take `C = max_β c_β`.
1. The product `U(ξ) = ∏_β U_β(ξ_β)` (in a fixed order) is a unit: different blocks commute, because each `U_β`
   commutes with the functional calculus of every other block (`prodIdentity_15`: block `β`'s filtrations are cells
   for block `β'`, and `topStabIff`: then the calculus of `β'` commutes with anything `β` respects).
2. `U(0) = 1`. Polynomiality in `ξ` of `U` and `U⁻¹` on the digit boxes: products of polynomial blocks
   (`prodMemAddSubmonoid`, `mulMemAddSubmonoid`) and the box idempotent of a product grading is the product of the
   per-block idempotents (`maxIdentity_11`).
3. Commutation with the cell idempotents `e(F)` and stability of the cells: each `U_β` stabilises every cell
   (`prodIdentityCell`, `lamInProof_4`, the per-block `stabInProof_10`), so the product does, and a unit stabilising a
   measurable cell and its complement commutes with its idempotent (`commuteInProof_16`). A unit that stabilises a
   cell maps it onto itself (rank, `aEqB_4`).
4. Cocycle: `U(ε)⁻¹U(ξ)⁻¹U(ξ+ε)` moves block `β`'s filtration by at most `|σ|·C/p^D`: its own factor by `C/p^D`
   (per-block cocycle), every other factor by `0` (it stabilises the steps).
5. Integer points: `U(ẑ)` carries the cell filtration `Y(0,T,·)` to `Y(z,T,·)` within `|σ|·C/p^D`: induction on the
   list of blocks, each factor moving only its own coordinate (`offIteEqRight`): the filtration of `T` is the box sum
   over `β ∈ T` of the block filtrations (`singleEqProdIdentity_2`, `addIdentity_143`), and a block-`β` unit fixes the
   summands of the other blocks; the integer-point estimate of block `β` moves its own summand by `C/p^D`.
Everything here is bookkeeping over a finite product. -/

namespace Asm
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

section Over
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
variable {Z Z' : Type} {L : Z → MatrixZModCondition M} {L' : Z' → MatrixZModCondition M} {φ φ' : mvPolynomialMatrix M}

theorem over_calc (z : Z) (f : ℝ → K) : Over L ((L z).instMulIdentityCard f) := fun _ h => (h z f).symm
theorem over_mul (h : Over L φ) (h' : Over L φ') : Over L (φ * φ') := fun ψ hψ => (h ψ hψ).mul_right (h' ψ hψ)
theorem over_inv {u : (mvPolynomialMatrix M)ˣ} (h : Over L u.1) : Over L u⁻¹.1 := fun ψ hψ => (h ψ hψ).units_inv_right
theorem over_commute (hTopStab : type_of% @MatrixZModCondition.topStabIff)
    (keep : ∀ z z', (L z).DifferentiableOnIccCondition (L' z').up ∧ (L z).DifferentiableOnIccCondition (L' z').totalDegreeIffEval)
    (h : Over L φ) (h' : Over L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => hTopStab (keep z z').1 (keep z z').2 f
end Over

section Prod
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {σ : Type}

theorem prod_mul_prod {A : Type} [Monoid A] {f g : σ → A} (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) : (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have hc : Commute (g β) (l.map f).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      exact h β β' fun e => hβ (e ▸ hβ')
    simp only [List.map_cons, List.prod_cons, ih hl]
    rw [mul_assoc, ← mul_assoc (g β), hc.eq, mul_assoc, mul_assoc]

variable [Fintype σ]
theorem uprod_one {A : Type} [Monoid A] : univToList (fun _ : σ => (1 : A)) = 1 := by simp [univToList]

variable {Z : σ → Type} {L : ∀ β, Z β → MatrixZModCondition M}

theorem uprod_mul (hTopStab : type_of% @MatrixZModCondition.topStabIff)
    (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).DifferentiableOnIccCondition (L β' z').up ∧
      (L β z).DifferentiableOnIccCondition (L β' z').totalDegreeIffEval)
    {f g : σ → mvPolynomialMatrix M} (hf : ∀ β, Over (L β) (f β)) (hg : ∀ β, Over (L β) (g β)) :
    univToList f * univToList g = univToList fun β => f β * g β :=
  (prod_mul_prod (fun β β' h => over_commute hTopStab (keep β β' h) (hg β) (hf β')) (Finset.nodup_toList _)).symm

/-- The product unit (ours; the release's `valInvMulIdentity`). -/
def unitProd (hTopStab : type_of% @MatrixZModCondition.topStabIff)
    (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).DifferentiableOnIccCondition (L β' z').up ∧
      (L β z).DifferentiableOnIccCondition (L β' z').totalDegreeIffEval)
    (u : σ → (mvPolynomialMatrix M)ˣ) (hu : ∀ β, Over (L β) (u β).1) : (mvPolynomialMatrix M)ˣ where
  val := univToList fun β => (u β).1
  inv := univToList fun β => (u β)⁻¹.1
  val_inv := by simp only [uprod_mul hTopStab keep hu fun β => over_inv (hu β), Units.mul_inv, uprod_one]
  inv_val := by simp only [uprod_mul hTopStab keep (fun β => over_inv (hu β)) hu, Units.inv_mul, uprod_one]

theorem stab_uprod (hSubOne : ∀ (A : M.Sub Unit), A.subInProof_3 1 = A)
    (hSubMul : ∀ (f g : mvPolynomialMatrix M) (A : M.Sub Unit),
      (A.subInProof_3 (f * g)) = (A.subInProof_3 g).subInProof_3 f)
    (hSubMono : ∀ (f : mvPolynomialMatrix M) {A B : M.Sub Unit}, A ≤ B → A.subInProof_3 f ≤ B.subInProof_3 f)
    {f : σ → mvPolynomialMatrix M} {S : M.Sub Unit} (h : ∀ β, Stab (f β) S) (l : List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact stab_one hSubOne S
  | cons β l ih => exact stab_mul hSubMul hSubMono (h β) ih

theorem op_uprod (hSubOne : ∀ (A : M.Sub Unit), A.subInProof_3 1 = A)
    (hSubMul : ∀ (f g : mvPolynomialMatrix M) (A : M.Sub Unit),
      (A.subInProof_3 (f * g)) = (A.subInProof_3 g).subInProof_3 f)
    (hSubMono : ∀ (f : mvPolynomialMatrix M) {A B : M.Sub Unit}, A ≤ B → A.subInProof_3 f ≤ B.subInProof_3 f)
    {f : σ → mvPolynomialMatrix M} {x : M.F} {c : ℝ} (h : ∀ β, LocSubmoduleCondition_2 (f β) x x c) (l : List σ) :
    LocSubmoduleCondition_2 (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using Op.of_stab (M := M) (φ := 1) (x := x) fun a => stab_one hSubOne (x.step a)
  | cons β l ih => simpa [add_mul, add_comm] using Op.mul hSubMul hSubMono (h β) ih
end Prod

section Main
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}

/-- The leaves of layer 1 other than the per-block action, bundled only to keep the statements short; every field is
the statement of a release theorem (checked against the release at the end of the file). -/
structure Leaves1 : Prop where
  single : type_of% @CardSubMembershipCondition.singleEqProdIdentity_2
  add143 : type_of% @CardSubMembershipCondition.addIdentity_143
  aevalU : type_of% @CardSubMembershipCondition.aevalEqU
  keep : type_of% @CardSubMembershipCondition.prodIdentity_15
  cellIff : type_of% @CardSubMembershipCondition.cellIff_2
  cellMeas : type_of% @CardSubMembershipCondition.prodIdentityCell
  lam : type_of% @CardSubMembershipCondition.lamInProof_4
  single38 : type_of% @CardSubMembershipCondition.singleIdentity_38
  comm16 : type_of% @MatrixMvPolynomialMatrixZeroLocus.commuteInProof_16
  max11 : type_of% @MatrixMvPolynomialMatrixZeroLocus.maxIdentity_11
  topStab : type_of% @MatrixZModCondition.topStabIff
  prodMem : type_of% @prodMemAddSubmonoid
  mulMem : type_of% @IsLocalRingIdealCondition.mulMemAddSubmonoid
  measMor : type_of% @measurableMorGt
  aEqB : type_of% @FiniteMassSubmoduleSystem.aEqB_4.{0}
  rank : type_of% @ArithmeticProofFramework.ResidueGeometry.appIdentitySubalgebraEnd
  subOne : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (A : M.Sub Unit), A.subInProof_3 1 = A
  subMul : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (f g : mvPolynomialMatrix M) (A : M.Sub Unit),
      (A.subInProof_3 (f * g)) = (A.subInProof_3 g).subInProof_3 f
  subMono : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (f : mvPolynomialMatrix M) {A B : M.Sub Unit},
      A ≤ B → A.subInProof_3 f ≤ B.subInProof_3 f
  subSup : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (f : mvPolynomialMatrix M) (A : ℝ → M.Sub Unit),
      (⨆ j, A j : M.Sub Unit).subInProof_3 f = ⨆ j, (A j).subInProof_3 f
  box : ∀ {L : Type} [CompleteRankLattice L] (x y : L2Filtration L) (c : ℝ),
      (x ⊞₂ y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)

variable (H : Leaves1) (d : CardSubMembershipCondition ζ κ j E)
include H

omit [Fintype σ] H in
theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) : aevalIdentity_3 (insert β T) = Pi.single β 1 + aevalIdentity_3 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [aevalIdentity_3, e, h]
  · simp [aevalIdentity_3, e]

theorem insert_box (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionRingSubring ζ j E z (aevalIdentity_3 (insert β T)) 0 = (d.prodIdentity_5 β (z β)).up ⊞₂ fractionRingSubring ζ j E z (aevalIdentity_3 T) 0 := by
  rw [← H.single d, ← H.add143 d, insertEqSingle h, add_zero]

include d in
theorem cells_congr {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    fractionRingSubring ζ j E z (aevalIdentity_3 T) 0 = fractionRingSubring ζ j E z' (aevalIdentity_3 T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (H.aevalU d z fun _ => le_rfl).trans (H.aevalU d z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [insert_box H d z hβ, insert_box H d z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, PrimeZModWittVectorStabData (d.prodIdentity_5 β) D c)

omit H in
theorem u_over (β : σ) (ξ : WittVector p (intermediateFieldAlgebraicClosure p)) : Over (d.prodIdentity_5 β) ((u β).U ξ).1 :=
  fun ψ h => ((u β).mvPolynomialNeAeval ψ h).1 ξ
omit H in
theorem u_stab (β : σ) (ξ : WittVector p (intermediateFieldAlgebraicClosure p)) {T : W.M.Sub Unit}
    (h : ∀ z, (d.prodIdentity_5 β z).MeasurableSetCellCondition T) : Stab ((u β).U ξ).1 T := (((u β).adjoinLeSubmodule T h).1 ξ).1
omit H in
theorem u_stab_inv (β : σ) (ξ : WittVector p (intermediateFieldAlgebraicClosure p)) {T : W.M.Sub Unit}
    (h : ∀ z, (d.prodIdentity_5 β z).MeasurableSetCellCondition T) : Stab ((u β).U ξ)⁻¹.1 T := (((u β).adjoinLeSubmodule T h).1 ξ).2

/-- The product action `U(ξ) = ∏_β U_β(ξ_β)`. -/
def act (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) : (mvPolynomialMatrix W.M)ˣ :=
  unitProd H.topStab (fun _ _ h => H.keep d h) (fun β => (u β).U (ξ β)) fun β => u_over u β (ξ β)

theorem act_val (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) :
    (act H u ξ).1 = univToList fun β => ((u β).U (ξ β)).1 := rfl
theorem act_inv (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) :
    (act H u ξ)⁻¹.1 = univToList fun β => ((u β).U (ξ β))⁻¹.1 := rfl

theorem act_zero : act H u 0 = 1 := Units.ext (by
  simp only [act_val, Pi.zero_apply, PrimeZModWittVectorStabData.U_zero]
  exact uprod_one)

theorem act_poly {f : σ → WittVector p (intermediateFieldAlgebraicClosure p) → mvPolynomialMatrix W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → mvPolynomialMatrix W.M}
    (hf : ∀ β ξ, Over (d.prodIdentity_5 β) (f β ξ)) (grImpl : ∀ β, IsLocalRingIdealCondition (d.prodIdentity_5 β 0) D (f β) (co β)) :
    d.aMemIntermediateField.SubalgebraEndSupportCondition D fun ξ => univToList fun β => f β (ξ β) := fun k k' => by
  have cell := H.max11 d.aMemIntermediateField (H.cellIff d).hCellEqProdIdentity (H.cellIff d).hCellEqProdIdentity_2 D
  have pr : ∀ (k : σ → ℤ) β, Over (d.prodIdentity_5 β) ((d.prodIdentity_5 β 0).degreeOfEqMinpoly p D (k β)) := fun _ _ => over_calc 0 _
  obtain ⟨x, wt, val⟩ := H.prodMem (fun β => H.mulMem (grImpl β) (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, uprod_mul H.topStab (fun _ _ h => H.keep d h) (pr k') fun β => hf β _,
      uprod_mul H.topStab (fun _ _ h => H.keep d h) (fun β => over_mul (pr k' β) (hf β _)) (pr k)]
    exact val ξ

theorem act_stab {S : W.M.Sub Unit} (h : ∀ β w, (d.prodIdentity_5 β w).MeasurableSetCellCondition S)
    (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) :
    Stab (act H u ξ).1 S := stab_uprod H.subOne H.subMul H.subMono (fun β => u_stab u β _ (h β)) _

theorem act_commute (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (act H u ξ).1 (d.aMemIntermediateField.e (morGt ⁻¹' F)) :=
  H.comm16 d.aMemIntermediateField (H.measMor hF) (act_stab H u (fun β w => H.cellMeas d β w hF) ξ)
    (act_stab H u (fun β w => H.cellMeas d β w hF.compl) ξ)

theorem act_cell (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).subInProof_3 (act H u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [(H.cellIff d).hCellEqStep, ← H.single38 d 0]
  exact H.aEqB (act_stab H u (fun β' w => H.lam d β' w 0 rfl a) ξ) (H.rank _ _).ge

variable (hc : 0 ≤ c)
include hc

theorem act_cocycle (ξ ε : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) (β : σ) :
    LocSubmoduleCondition_2 ((act H u ε)⁻¹ * (act H u ξ)⁻¹ * act H u (ξ + ε)).1 (d.prodIdentity_5 β 0).up (d.prodIdentity_5 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : PrimePowerModules.WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) β,
      Over (d.prodIdentity_5 β) ((u β).U (ξ β))⁻¹.1 := fun ξ β => over_inv (u_over u β _)
  rw [Units.val_mul, Units.val_mul, act_inv, act_inv, act_val,
    uprod_mul H.topStab (fun _ _ h => H.keep d h) (inv ε) (inv ξ),
    uprod_mul H.topStab (fun _ _ h => H.keep d h) (fun β => over_mul (inv ε β) (inv ξ β)) fun β => u_over u β _,
    ← Finset.card_univ, ← Finset.length_toList]
  refine op_uprod H.subOne H.subMul H.subMono (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (cmp_unit_iff.1 ((u β').castGtDistinct (ξ β') (ε β'))).1
  · have hk := fun a w => (H.keep d h w 0).1 a
    refine Op.mono (Op.of_stab fun a => ?_) (by positivity)
    exact stab_mul H.subMul H.subMono (stab_mul H.subMul H.subMono (u_stab_inv u β' _ (hk a)) (u_stab_inv u β' _ (hk a)))
      (u_stab u β' _ (hk a))

theorem act_off {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : LocSubmoduleCondition_2 ((u β).U (z' β)).1 (fractionRingSubring ζ j E z (aevalIdentity_3 T) 0)
      (fractionRingSubring ζ j E z' (aevalIdentity_3 T) 0) (c / (p : ℝ) ^ D) := by
  have other : ∀ T : Finset σ, β ∉ T → LocSubmoduleCondition_2 ((u β).U (z' β)).1 (fractionRingSubring ζ j E z (aevalIdentity_3 T) 0)
      (fractionRingSubring ζ j E z' (aevalIdentity_3 T) 0) 0 := fun T hT => by
    rw [cells_congr H d (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact Op.of_stab fun a => u_stab u β _ fun w => H.lam d β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, insert_box H d z (T.notMem_erase β), insert_box H d z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using Op.box (H.box) H.subMono H.subSup (cmp_unit_iff.1 ((u β).pt (z' β))).1 (other _ (T.notMem_erase β))
  · exact Op.mono (other T hβ) (by positivity)

theorem act_list (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    LocSubmoduleCondition_2 (l.map fun β => ((u β).U (z β)).1).prod (fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0)
      (fractionRingSubring ζ j E (fun β => if β ∈ l then z β else 0) (aevalIdentity_3 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using Op.of_stab (φ := (1 : mvPolynomialMatrix W.M)) fun a => stab_one H.subOne ((fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := act_off H u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact Op.mono (Op.mul H.subMul H.subMono step (ih hl)) (add_comm _ _).le

theorem act_int (z : σ → ℤ) (T : Finset σ) :
    LocSubmoduleCondition_2 (act H u (PrimePowerModules.WittCoordinatePolynomials.wittVector_2 p (intermediateFieldAlgebraicClosure p) z)).1
      (fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0)
      (fractionRingSubring ζ j E z (aevalIdentity_3 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := act_list H u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end Main
end Asm

open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry in
/-- **Layer 1, ours.** The approximate `W_{m+1}(F̄_p)^σ`-action on the digit cells (`CardSubMembershipCondition.existsAtTop`)
from the per-block action (`hBlock` = `existsAtTop_2`, node 19) and the bookkeeping leaves `Asm.Leaves1`. -/
theorem existsAtTop_of (hBlock : type_of% @existsAtTop_2) (H : Asm.Leaves1) :
    type_of% @CardSubMembershipCondition.existsAtTop := by
  intro p _ _ W n ζ κ σ _ _ j E d hp
  choose c hc using fun β => hBlock hp (d.b.X β) (d.b.logLeNatAbs β)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨Fintype.card σ * ⌈C⌉₊, (eventually_all.2 hc).mono fun D hD => ?_⟩
  let u : ∀ β, PrimeZModWittVectorStabData (d.prodIdentity_5 β) D ⌈C⌉₊ := fun β =>
    { (hD β).some with
      castGtDistinct := fun ξ ε => Cmp.mono ((hD β).some.castGtDistinct ξ ε)
        (by gcongr; exact (hC ⟨β, rfl⟩).trans (Nat.le_ceil C))
      pt := fun z => Cmp.mono ((hD β).some.pt z) (by gcongr; exact (hC ⟨β, rfl⟩).trans (Nat.le_ceil C)) }
  have const : ((Fintype.card σ * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * (⌈C⌉₊ / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := Asm.act H u
            zero := Asm.act_zero H u
            poly := Asm.act_poly H (fun β => Asm.u_over u β) fun β => (u β).submoduleIdentity
            hGt_5 := Asm.act_poly H (fun β ξ => Asm.over_inv (Asm.u_over u β ξ)) fun β => (u β).hGt_6
            measurableSetCommute := fun ξ _ => Asm.act_commute H u ξ
            hCellIdentity_3 := Asm.act_cell H u
            castGtDistinct := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ Asm.act_int H u (Nat.cast_nonneg _) z T a }⟩
  rw [const]
  exact (congrArg _ ((H.cellIff d).hCellEqProdIdentity β a)).trans_le
    ((Asm.act_cocycle H u (Nat.cast_nonneg _) ξ ε β a).trans_eq ((H.cellIff d).hCellEqProdIdentity β _).symm)

/-! ## Layer 2: one block (ours) — `existsAtTop_2` (node 19)

Plain math (memo §3, node 19). Fix one block: a digit coordinate with its `m+1` Witt levels, i.e. the family of line
filtrations `L_z = (X.finsuppEqAdd z).up` for `z ∈ ℤ/p^{m+1}`, transported to the cell geometry by the morphism `Φ`
(`.map h`). The candidate action is the Teichmüller product
`U_D(ξ) = ∏_{j ≤ m} torUnits(p^j, ξ_j^{p^{m-j}})` (`ofFnTorUnits`): the image of the group-ring element `c_{m+1}(ξ)` of
node 17. Its structural fields (polynomial on boxes, commuting with everything that respects the `L_z`, stabilising
their cells) are `existsCommuteStab`; transport along `Φ` is `unitsIdentity`, `isHomogeneousIff`,
`isHomogeneousEqSubgroupSub`. The two error bounds are the two node-18 statements:
* cocycle (`wittVectorSubfield_3`): `U(ε)⁻¹U(ξ)⁻¹U(ξ+ε)` fixes `L_0` within `c₁/p^D`;
* integer points (`neZeroPowNeZero`): `U(ẑ)·L_0 ≈ L_z` within `c₂/p^D`;
for all large `D`, so both hold with `c = max(c₁, c₂)`. -/

namespace Blk
open ArithmeticProofFramework.PrimePowerModules

structure Leaves2 : Prop where
  cocycle : type_of% @SubfieldActSubgroupZModModulesData.wittVectorSubfield_3
  integer : type_of% @SubfieldActSubgroupZModModulesData.neZeroPowNeZero
  struct : type_of% @existsCommuteStab
  zero : type_of% @oneIdentity_35
  mapUnits : type_of% @unitsIdentity
  mapCmp : type_of% @isHomogeneousIff
  mapAct : type_of% @isHomogeneousEqSubgroupSub

variable {p m : ℕ} [Fact p.Prime] {Ω M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}

theorem package (H : Leaves2) {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → MatrixZModCondition Ω)
    (hL : ∀ z, (L z).totalDegreeIffEval = (L 0).totalDegreeIffEval)
    {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ)
    (cocycle : ∀ ξ ε, CondSuccCondition (subgroupSub ((ofFnTorUnits L D ε)⁻¹ * (ofFnTorUnits L D ξ)⁻¹ * ofFnTorUnits L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, CondSuccCondition (subgroupSub (ofFnTorUnits L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (PrimeZModWittVectorStabData (fun z => (L z).map h) D c) := by
  obtain ⟨co, co', g, g', comm, stab⟩ := H.struct (fun z => (L z).map h) D fun z => congrArg (isHomogeneousInProof h) (hL z)
  refine ⟨⟨ofFnTorUnits _ D, H.zero _ D, co, co', g, g', comm, stab, fun ξ ε => ?_, fun z => ?_⟩⟩
  · have := (H.mapCmp h).2 (cocycle ξ ε)
    have inv : ∀ η, Units.map (appIdentitySub Φ).toMonoidHom (ofFnTorUnits L D η)⁻¹ = (ofFnTorUnits (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (H.mapUnits L D h η))
    rwa [H.mapAct, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, H.mapUnits L D h] at this
  · have := (H.mapCmp h).2 (pt z)
    rwa [H.mapAct, H.mapUnits L D h] at this
end Blk

/-- **Layer 2, ours.** The per-block approximate Witt action (`existsAtTop_2`, node 19) from the two node-18
estimates and the structural leaves `Blk.Leaves2`. -/
theorem existsAtTop_2_of (H : Blk.Leaves2) : type_of% @existsAtTop_2 := by
  intro p m _ Ω M κ hp X Φ h
  obtain ⟨c₁, cocycle⟩ := H.cocycle X hp
  obtain ⟨c₂, pt⟩ := H.integer X hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [cocycle, pt] with D cocycle pt
  refine Blk.package H X.finsuppEqAdd (fun z => rfl) h (fun ξ ε => ?_) fun z => ?_
  · exact Cmp.mono (cocycle (ξ, ε)) (by gcongr; exact le_max_left _ _)
  · exact Cmp.mono (pt z) (by gcongr; exact le_max_right _ _)

/-! ## Layer 3: the Witt action from the group ring (ours) — node 18 (`wittVectorSubfield_3`, `neZeroPowNeZero`)

Plain math (memo §4). `A = k̄^ι` (a perfect `F_p`-algebra), `ℤ[A]` the monoid ring of `(A,·)`, `I ⊂ ℤ[A]` the ideal
generated by `[s] + [t] − [s+t]`. Fix `h` with `2h ≡ 1 mod p^{m+1}` (here `p ≠ 2`). For a Witt vector `ξ` over `A` put
`c(ξ) = Σ_{j≤m} p^j h ([ξ_j^{p^{m-j}}] − [−ξ_j^{p^{m-j}}]) ∈ ℤ[A]` (`colIdentityCoeff`).
1. (node 17, classical: Cuntz–Deninger) `c(ξ+ε) − c(ξ) − c(ε) ∈ I^{m+1}` (`addMemPow`) and `c(z) − z[1] ∈ I^{m+1}`
   for `z ∈ ℤ` (`wittVectorMemPow`).
2. (node 16) group-ring elements congruent mod `I^{m+1}` act alike on the base line filtration, up to `O(1/p^D)`
   for all large `D` (`submoduleSubfield_15`; made ours in layer 4).
3. The action of a group-ring element written as a list of atoms `(w, τ)` is the product of the `gam` operators of
   its atoms, and moves the filtration attached to `x` to the one attached to `atoms + x` (`addGt_32`). For the atom
   list of `c(ξ)` (`ofFnSubmoduleSubfield`) that product is the Teichmüller product `U_D(ξ)` (`torUnitsEqTor`, which
   rewrites one `torUnits` factor as the two `gam`s of the pair `(±c·e₁, ±τ)`).
4. Hence `U(ξ+ε)·L_0 ≈ [c(ξ+ε)]·L_0 ≈ [c(ξ)+c(ε)]·L_0 ≈ U(ξ)U(ε)·L_0` (cocycle, applied with the generic Witt
   vectors `ξ = (q ↦ q.1)`, `ε = (q ↦ q.2)` over `A = k̄^{W×W}`, so the constant is uniform in `(ξ, ε)`), and
   `U(ẑ)·L_0 ≈ [z·1]·L_0 ≈ L_z` (`subfieldGtMvPolynomial`), uniformly in `z` because `U(ẑ)` only depends on `z mod
   p^{m+1}` (first `m+1` Witt coordinates, `ofFnProdEq`) and there are finitely many residues. -/

namespace Witt
open ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData

structure Leaves3 : Prop where
  ring16 : type_of% @SubfieldActSubgroupZModModulesData.submoduleSubfield_15
  atoms : type_of% @SubfieldActSubgroupZModModulesData.addGt_32
  basePt : type_of% @SubfieldActSubgroupZModModulesData.subfieldGtMvPolynomial
  torGam : type_of% @SubfieldActSubgroupZModModulesData.torUnitsEqTor
  addPow : type_of% @addMemPow
  intPow : type_of% @wittVectorMemPow
  smAdd : type_of% @addIdentity_37
  smInt : type_of% @colIdentityEqFinsupp
  adjAppend : type_of% @addIdentity_112
  smZero : type_of% @subringMvPowerSeries_3
  gamAppend : type_of% @SubfieldActSubgroupZModModulesData.mulIdentity_337
  pxZero : type_of% @SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_18
  lineZero : type_of% @SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_2
  base0 : type_of% @SubfieldActSubgroupZModModulesData.mvPolynomialIdentity_33
  resid : type_of% @ofFnProdEq
  box : ∀ {L : Type} [CompleteRankLattice L] (x y : L2Filtration L) (c : ℝ),
      (x ⊞₂ y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}
  (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

theorem half_exists (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ : Odd ((p : ℤ) ^ n) := ((Fact.out : p.Prime).odd_of_ne_two hp).natCast.pow
  refine ⟨k + 1, (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)⟩
  rw [hk]; ring

omit [Fact p.Prime] in
theorem half_eq {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e : ((2 * h : ℤ) : ZMod (p ^ n)) = ((1 : ℤ) : ZMod (p ^ n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by exact_mod_cast hh)
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by exact_mod_cast e)

theorem perfect_pi (ι : Type) : PerfectRing (ι → PrimeFieldClosure p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := PrimeFieldClosure p) (p := p)).comp_left⟩

theorem witt_coeff_eq {n : ℕ} {z r : ℤ} (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (PrimeFieldClosure p)).coeff j = (r : WittVector p (PrimeFieldClosure p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  have e : (z : WittVector p (PrimeFieldClosure p)) - r = (k : WittVector p (PrimeFieldClosure p)) * (p : WittVector p (PrimeFieldClosure p)) ^ n := by
    rw [← Int.cast_sub, hk]; push_cast; ring
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero, e]
  exact fun j hj => WittVector.mul_pow_charP_coeff_zero _ hj

abbrev at_ (ξ : WittVector p (ι → PrimeFieldClosure p)) (i : ι) : WittVector p (PrimeFieldClosure p) :=
  WittVector.map (Pi.evalRingHom (fun _ => PrimeFieldClosure p) i) ξ

/-- The two atoms `(c·e₁, τ)`, `(−c·e₁, −τ)` of one Teichmüller pair. -/
def pair (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → PrimeFieldClosure p) : submoduleSubfieldSubfield_2 p m ι :=
  [(c • basisVec 1, τ), (-(c • basisVec 1), -τ)]

/-- The atom list of `c(ξ)`. -/
def atomsOf (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → PrimeFieldClosure p)) : submoduleSubfieldSubfield_2 p m ι :=
  (List.ofFn fun j : Fin (m + 1) => pair p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

variable (H : Leaves3)
include H

theorem pair_sum (c : ℤ) (τ : ι → PrimeFieldClosure p) :
    finiteDimensionalAdjoin (pair p m c τ) = smImpl (c • (colIdentity τ - colIdentity (-τ))) (basisVec 1) := by
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, H.smAdd, H.smInt, H.smInt, neg_smul]
  simp [finiteDimensionalAdjoin, pair]

theorem flatten_sum (l : List (submoduleSubfieldSubfield_2 p m ι)) : finiteDimensionalAdjoin l.flatten = (l.map finiteDimensionalAdjoin).sum := by
  induction l with
  | nil => simp [finiteDimensionalAdjoin]
  | cons 𝔴 l ih => rw [List.flatten_cons, H.adjAppend, ih, List.map_cons, List.sum_cons]

theorem sm_sum {J : Type} (s : Finset J) (χ : J → monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (w : VectorModPow p m) :
    smImpl (∑ j ∈ s, χ j) w = ∑ j ∈ s, smImpl (χ j) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H.smZero w
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, H.smAdd, ih]

theorem atoms_sum [CharP (ι → PrimeFieldClosure p) p] [PerfectRing (ι → PrimeFieldClosure p) p] (h : ℤ) (ξ : WittVector p (ι → PrimeFieldClosure p)) :
    finiteDimensionalAdjoin (atomsOf m h ξ) = smImpl (colIdentityCoeff (m + 1) h ξ) (basisVec 1) := by
  rw [atomsOf, flatten_sum H, List.map_ofFn, List.sum_ofFn, colIdentityCoeff, sm_sum H]
  exact Finset.sum_congr rfl fun j _ => pair_sum H _ _

include X in
theorem pair_gam {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c) (τ : ι → PrimeFieldClosure p) (D : ℕ) (i : ι) :
    X.subInProof_11 (pair p m c τ) D i = subgroupSub (torUnits X.finsuppEqAdd D w (τ i)) := by
  rw [H.torGam, hc, Int.cast_smul_eq_zsmul]
  simp [subInProof_11, subInProof_6, submoduleSubfieldSubfield_2.at, pair]

include X in
theorem flatten_gam (l : List (submoduleSubfieldSubfield_2 p m ι)) (D : ℕ) (i : ι) :
    X.subInProof_11 l.flatten D i = (l.map fun 𝔴 => X.subInProof_11 𝔴 D i).prod := by
  induction l with
  | nil => simp [subInProof_11, subInProof_6, submoduleSubfieldSubfield_2.at]
  | cons 𝔴 l ih => rw [List.flatten_cons, H.gamAppend, ih, List.map_cons, List.prod_cons]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
theorem atoms_gam (ξ : WittVector p (ι → PrimeFieldClosure p)) (D : ℕ) (i : ι) :
    X.subInProof_11 (atomsOf m h ξ) D i = subgroupSub (ofFnTorUnits X.finsuppEqAdd D (at_ ξ i)) := by
  rw [atomsOf, flatten_gam X H, ofFnTorUnits, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  exact pair_gam X H (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [half_eq hh]; push_cast; rfl) _ D i

section Perfect
variable [CharP (ι → PrimeFieldClosure p) p] [PerfectRing (ι → PrimeFieldClosure p) p]
include hh

theorem move (ξ : WittVector p (ι → PrimeFieldClosure p)) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) :
    AtTopCondition p (fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (at_ ξ i)) • X.pxImpl (smImpl χ (basisVec 1)) D i)
      (X.pxImpl (smImpl (colIdentityCoeff (m + 1) h ξ + χ) (basisVec 1))) := by
  simpa only [atoms_gam X H hh, atoms_sum H, H.smAdd] using H.atoms X (atomsOf m h ξ) (smImpl χ (basisVec 1))

theorem move_base (ξ : WittVector p (ι → PrimeFieldClosure p)) :
    AtTopCondition p (fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (at_ ξ i)) • (X.finsuppEqAdd 0).up) (X.pxImpl (smImpl (colIdentityCoeff (m + 1) h ξ) (basisVec 1))) := by
  have e0 : X.finsuppEqAdd 0 = X.nlImpl 0 := by rw [SubfieldActSubgroupZModModulesData.finsuppEqAdd, zero_smul, H.base0]
  simpa only [H.smZero, H.pxZero, add_zero, e0, H.lineZero] using move X H hh ξ 0

theorem cocycle_generic (hp : p ≠ 2) (ξ ε : WittVector p (ι → PrimeFieldClosure p)) :
    AtTopCondition p (fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (at_ (ξ + ε) i)) • (X.finsuppEqAdd 0).up)
      fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (at_ ξ i)) • subgroupSub (ofFnTorUnits X.finsuppEqAdd D (at_ ε i)) • (X.finsuppEqAdd 0).up :=
  AtTop.trans (AtTop.trans (move_base X H hh (ξ + ε)) (H.ring16 X (H.addPow hp hh ξ ε)))
    (AtTop.symm (AtTop.trans (AtTop.smul _ (move_base X H hh ε)) (move X H hh ξ _)))
end Perfect

end Witt

open ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData in
/-- **Layer 3a, ours.** The cocycle estimate of the Witt action (node 18, first half). -/
theorem wittVectorSubfield_3_of (H : Witt.Leaves3) : type_of% @SubfieldActSubgroupZModModulesData.wittVectorSubfield_3 := by
  intro p m _ Ω κ X hp
  obtain ⟨h, hh⟩ := Witt.half_exists hp (m + 1)
  have := Witt.perfect_pi (p := p) (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p))
  let ξ : WittVector p (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p) → PrimeFieldClosure p) := WittVector.mk p fun j q => q.1.coeff j
  let ε : WittVector p (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p) → PrimeFieldClosure p) := WittVector.mk p fun j q => q.2.coeff j
  have hξ : ∀ q, Witt.at_ ξ q = q.1 := fun q => WittVector.ext fun _ => rfl
  have hε : ∀ q, Witt.at_ ε q = q.2 := fun q => WittVector.ext fun _ => rfl
  have hadd : ∀ q, Witt.at_ (ξ + ε) q = q.1 + q.2 := fun q => by rw [← hξ, ← hε]; exact map_add _ _ _
  have key := AtTop.smul (fun D q => subgroupSub ((ofFnTorUnits X.finsuppEqAdd D q.2)⁻¹ * (ofFnTorUnits X.finsuppEqAdd D q.1)⁻¹))
    (Witt.cocycle_generic X H hh hp ξ ε)
  simp only [hξ, hε, hadd, ← mul_smul, ← map_mul] at key
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, map_one, one_smul] using key

open ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData in
/-- **Layer 3b, ours.** The integer-point estimate of the Witt action (node 18, second half). -/
theorem neZeroPowNeZero_of (H : Witt.Leaves3) : type_of% @SubfieldActSubgroupZModModulesData.neZeroPowNeZero := by
  intro p m _ Ω κ X hp
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have one : ∀ r : ℤ, AtTopCondition p (ι := Unit) (fun D _ => subgroupSub (ofFnTorUnits X.finsuppEqAdd D r) • (X.finsuppEqAdd 0).up)
      fun _ _ => (X.finsuppEqAdd r).up := fun r => by
    obtain ⟨h, hh⟩ := Witt.half_exists hp (m + 1)
    have := Witt.perfect_pi (p := p) Unit
    have key := AtTop.trans (Witt.move_base X H hh (r : WittVector p (Unit → PrimeFieldClosure p)))
      (H.ring16 X (H.intPow hp hh r))
    rw [H.smInt] at key
    simpa only [map_intCast, SubfieldActSubgroupZModModulesData.finsuppEqAdd, Int.cast_smul_eq_zsmul] using AtTop.trans key (H.basePt X _)
  refine AtTop.finite_partition (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have res : ∀ z : {z : ℤ // (z : ZMod (p ^ (m + 1))) = j},
      ((z : ℤ) : ZMod (p ^ (m + 1))) = ((j.val : ℤ) : ZMod (p ^ (m + 1))) := fun z => by simp [z.2]
  refine AtTop.trans (AtTop.of_eq fun D z => ?_) (AtTop.trans (AtTop.comp (one j.val) fun _ _ => ()) (AtTop.of_eq fun D z => ?_))
  · rw [H.resid X.finsuppEqAdd D (Witt.witt_coeff_eq (res z))]
  · rw [res z]

/-! ## Layer 4: congruence mod `I^{m+1}` acts trivially (ours) — node 16 (`submoduleSubfield_15`)

Plain math (memo §5). Write `x ↦ P_D(x)` for the filtration attached to an element `x` of the group ring tensored
with the digit vectors (`pxImpl`), and say `x` is *negligible over `N`* (`subgroupRingAut N x`) when
`P_D(x) ⊞ ζ(N) ≈ P_D(0) ⊞ ζ(N)` within `O(1/p^D)` for all large `D`.
1. Translation (`shift`): acting by the operator of `y` moves `P(z)` to `P(y+z)` up to `O(1/p^D)` (`mvPolynomialGt_5`)
   and fixes `ζ(N)` exactly when `N` lies in the first coordinate hyperplane (`mvPolynomialIdentity_116`). Hence if
   `x` is negligible then `P(y+x) ⊞ ζN ≈ P(y) ⊞ ζN`.
2. So negligible elements form an additive group (`add`, `neg`), containing `0`.
3. (node 15, imported) Each product `∏_{j≤m} ([s_j]+[t_j]−[s_j+t_j])` (with `s_j + t_j ≠ 0`), placed on the
   coordinate `e₁`, is negligible over `⊥` (`matrixSubmoduleSubfield`).
4. These products generate `I^{m+1}` additively (`addEqMatrix_3`; uses that `k̄` is infinite to avoid `s+t = 0`), so
   every element of `I^{m+1}` is negligible over `⊥` (closure induction).
5. If `χ − χ' ∈ I^{m+1}`, translate by `χ'`: `P(χ) ⊞ ζ⊥ ≈ P(χ') ⊞ ζ⊥`, and `ζ⊥ = 0` is neutral for `⊞`. -/

namespace Ring
open ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData

/-- The calculus of negligible elements: translation, the shear fixing `ζ(N)`, and the box sum. -/
structure Base : Prop where
  transl : type_of% @SubfieldActSubgroupZModModulesData.mvPolynomialGt_5
  fixN : type_of% @SubfieldActSubgroupZModModulesData.mvPolynomialIdentity_116
  pxZero : type_of% @SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_18
  smAdd : type_of% @addIdentity_37
  smNeg : type_of% @submoduleSubfieldSubfieldEq
  smZero : type_of% @subringMvPowerSeries_3
  box : ∀ {L : Type} [CompleteRankLattice L] (x y : L2Filtration L) (c : ℝ),
      (x ⊞₂ y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)
  boxZero : ∀ {L : Type} [CompleteRankLattice L] (x : L2Filtration L), x ⊞₂ 0 = x
  boxAct : ∀ {L : Type} [CompleteRankLattice L] (e : subgroupInProof_17 L) (x y : L2Filtration L), e • (x ⊞₂ y) = e • x ⊞₂ e • y

structure Leaves4 : Prop extends Base where
  level15 : type_of% @SubfieldActSubgroupZModModulesData.matrixSubmoduleSubfield
  gen : type_of% @addEqMatrix_3

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}
  {X : SubfieldActSubgroupZModModulesData m Ω κ} {ι : Type} {N : subringInProof_5 p m} {x y : toAffinePoint_9 p m ι}
variable (H : Base)
include H

theorem negl_zero : X.subgroupRingAut N (0 : toAffinePoint_9 p m ι) := AtTop.of_eq fun D i => by rw [H.pxZero]

theorem negl_shift (h : ModulesCondition N) (hN : N ≤ hyp 1 0) (hx : X.subgroupRingAut N x) (y : toAffinePoint_9 p m ι) :
    AtTopCondition p (fun D i => X.pxImpl (y + x) D i ⊞₂ X.ζ N) fun D i => X.pxImpl y D i ⊞₂ X.ζ N := by
  have e : ∀ z : toAffinePoint_9 p m ι, AtTopCondition p (fun D i => X.mvPolynomialInProof_10 y D i • (X.pxImpl z D i ⊞₂ X.ζ N))
      fun D i => X.pxImpl (y + z) D i ⊞₂ X.ζ N := fun z =>
    AtTop.trans (AtTop.of_eq fun D i => by rw [H.boxAct, H.fixN X y D i h hN])
      (AtTop.box H.box (H.transl X y z) (AtTop.refl _))
  have e₀ := e 0
  rw [add_zero] at e₀
  exact AtTop.trans (AtTop.symm (e x)) (AtTop.trans (AtTop.smul _ (AtTop.trans hx (AtTop.symm (negl_zero H)))) e₀)

theorem negl_add (h : ModulesCondition N) (hN : N ≤ hyp 1 0) (hx : X.subgroupRingAut N x) (hy : X.subgroupRingAut N y) :
    X.subgroupRingAut N (x + y) :=
  AtTop.trans (negl_shift H h hN hy x) hx

theorem negl_neg (h : ModulesCondition N) (hN : N ≤ hyp 1 0) (hx : X.subgroupRingAut N x) : X.subgroupRingAut N (-x) := by
  have e := negl_shift H h hN hx (-x)
  have e0 : -x + x = (0 : toAffinePoint_9 p m ι) := neg_add_cancel x
  rw [e0] at e
  exact AtTop.trans (AtTop.symm e) (negl_zero H)
end Ring

open ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData in
/-- **Layer 4, ours.** Group-ring elements congruent modulo `I^{m+1}` act alike (node 16), from node 15 and the
generation of `I^{m+1}` by products of additivity defects. -/
theorem submoduleSubfield_15_of (H : Ring.Leaves4) : type_of% @SubfieldActSubgroupZModModulesData.submoduleSubfield_15 := by
  intro p m _ Ω κ X ι χ χ' h
  have adm : ModulesCondition (⊥ : subringInProof_5 p m) := .inl Submodule.fg_bot
  have fx : X.subgroupRingAut ⊥ (smImpl (χ - χ') (basisVec 1)) := by
    refine AddSubgroup.closure_induction (p := fun ψ _ => X.subgroupRingAut ⊥ (smImpl ψ (basisVec 1))) ?_ ?_ ?_ ?_ (H.gen m h)
    · rintro _ ⟨s, t, hst, rfl⟩
      exact H.level15 X s t hst
    · rw [H.smZero]; exact Ring.negl_zero H.toBase
    · intro ψ ψ' _ _ hψ hψ'
      rw [H.smAdd]; exact Ring.negl_add H.toBase adm bot_le hψ hψ'
    · intro ψ _ hψ
      rw [H.smNeg]; exact Ring.negl_neg H.toBase adm bot_le hψ
  have e := Ring.negl_shift H.toBase adm bot_le fx (smImpl χ' (basisVec 1))
  rw [← H.smAdd, add_sub_cancel, X.bGt.bot] at e
  simpa only [H.boxZero] using e

/-! ## Layer 5: climbing the digit levels (ours) — node 15 (`matrixSubmoduleSubfield`)

Plain math (memo §10). Work over the auxiliary lattice `Λ₅₇ = ⨁_{2 ≤ l ≤ m+2} p^{l-2}·e_l` (`lat57`): the coordinates
`e_2, …, e_{m+2}` are scratch space, and coordinate `e_{i+2}` holds level `i`. Put `d(i) = i + 2` for `i ≤ m` and
`d(m+1) = 1`.
1. Start: `[1]·e_{d(0)} = [1]·e_2` is negligible over `Λ₅₇` (`e_2 ∈ Λ₅₇`, base point `subfieldGtMvPolynomial`).
2. Step `i → i+1` (`step`): if `χ·e_{d(i)}` is negligible over `Λ₅₇`, so is `χ·([s]+[t]−[s+t])·e_{d(i+1)}`. The
   additivity defect `γ(t)⁻¹γ(s+t)γ(s)⁻¹` of the shear `γ = gam(d(i), e_{d(i+1)})` fixes `ζ(Λ₅₇)` up to `O(1/p^D)`
   (node 14 `gamGt_2` on the plane `(d(i), d(i+1))` at level `i`, plus `gamIdentity_10` for the other summands), and
   acting by it on `P(χ·e_{d(i)})` produces `P(χ e_{d(i)} − χ·defect·e_{d(i+1)})` (the atom shifts `gamGt_3`, `gamGt_4`).
   Subtract, using that negligible elements form a group (layer 4).
3. After `m+1` steps: `∏_j defect_j · e_1` is negligible over `Λ₅₇`; drop the scratch summand coordinate by coordinate
   (`inductionOnEmpty`, `overInProof_11`): negligible over `⊥`. -/

namespace Climb
open ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData

structure Leaves : Prop where
  ring : Ring.Base
  gam2 : type_of% @SubfieldActSubgroupZModModulesData.gamGt_2
  gam3 : type_of% @SubfieldActSubgroupZModModulesData.gamGt_3
  gam4 : type_of% @SubfieldActSubgroupZModModulesData.gamGt_4
  gamFix : type_of% @SubfieldActSubgroupZModModulesData.gamIdentity_10
  over11 : type_of% @SubfieldActSubgroupZModModulesData.overInProof_11
  induct : type_of% @SubfieldActSubgroupZModModulesData.inductionOnEmpty
  overZeta : type_of% @SubfieldActSubgroupZModModulesData.Over.zeta
  basePt : type_of% @SubfieldActSubgroupZModModulesData.subfieldGtMvPolynomial
  boxDisj : type_of% @SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_11
  smInt : type_of% @colIdentityEqFinsupp
  hypMem : type_of% @PrimePowerModules.subgroupZModIff
  hypTop : type_of% @filterUpwardsEventuallyNeAtTop

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}
  (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

/-- The level-to-coordinate map `d`. -/
def dIdx (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1
/-- `⨁_{l ∈ s} p^{l-2} e_l`. -/
def lat (p m : ℕ) (s : Finset ℕ) : subringInProof_5 p m := ⨆ l ∈ s, isHomogeneousMemAlgebraMap (ResidueGeometry.column 1 l) (m + 3 - l)
/-- The scratch lattice. -/
def lat57 (p m : ℕ) : subringInProof_5 p m := lat p m (Finset.Ico 2 (m + 3))

theorem lat_fg (s : Finset ℕ) : (lat p m s).FG := Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

theorem smul_basis_mem {s : Set ℕ} {l : ℕ} (h : l ∈ s) (c : ZMod (p ^ (m + 1))) :
    c • (basisVec l : VectorModPow p m) ∈ Finsupp.supported (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) s :=
  Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ h)

theorem lat_le_supported (s : Finset ℕ) : lat p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2 (smul_basis_mem (Finset.mem_coe.2 hl) _)

variable (H : Leaves)
include H

theorem lat_le_hyp {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : lat p m s ≤ hyp 1 a := fun _ hv =>
  H.hypMem.2 ((Finsupp.mem_supported' _ _).1 (lat_le_supported s hv) a h)

theorem lat57_le : lat57 p m ≤ hyp 1 0 := lat_le_hyp H (by simp)

omit H in
theorem lat_insert {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    lat p m s = isHomogeneousMemAlgebraMap (basisVec a) (m + 3 - a) ⊔ lat p m (s.erase a) := by
  conv_lhs => rw [← Finset.insert_erase h]
  exact Finset.iSup_insert _ _ _

omit H in
theorem level_eq {i : ℕ} (hi : i ≤ m + 1) (a : VectorModPow p m) :
    isHomogeneousMemAlgebraMap a (m + 3 - (i + 2)) = aevalIdentity_2 (p ^ i • a) := by
  rw [isHomogeneousMemAlgebraMap, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit H in
theorem plane_eq (i a b : ℕ) : (primrecGtUnpair_2 i a b 0 : subringInProof_5 p m) =
    aevalIdentity_2 (p ^ i • basisVec a) ⊔ aevalIdentity_2 (p ^ (i + 1) • basisVec b) := by
  rw [primrecGtUnpair_2, zero_smul, add_zero]

omit H in
theorem plane_le (i a b : ℕ) : (primrecGtUnpair_2 i a b 0 : subringInProof_5 p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [plane_eq, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (smul_basis_mem (by simp) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (smul_basis_mem (by simp) _))

omit H in
theorem lat57_split {i : ℕ} (hi : i ≤ m) : lat57 p m = primrecGtUnpair_2 i (dIdx m i) (dIdx m (i + 1)) 0 ⊔
    lat p m (((Finset.Ico 2 (m + 3)).erase (dIdx m i)).erase (dIdx m (i + 1))) := by
  rw [lat57, lat_insert (a := i + 2) (by simp; omega), level_eq (by omega), plane_eq, dIdx, ite_eq_left hi, sup_assoc]
  congr 1
  rcases hi.lt_or_eq with hi | rfl
  · rw [dIdx, ite_eq_left (by omega), lat_insert (a := i + 1 + 2) (by simp; omega), level_eq (by omega)]
  · rw [dIdx, ite_eq_right (by omega), Finset.erase_eq_of_notMem (a := 1) (by simp),
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (i + 1))), ZMod.natCast_self, zero_smul, aevalIdentity_2, Submodule.span_zero_singleton,
      bot_sup_eq]

theorem line_disjoint {v : VectorModPow p m} (hv : v 0 = 1) {N : subringInProof_5 p m} (hN : N ≤ hyp 1 0) :
    Disjoint (aevalIdentity_2 v) N := by
  refine Submodule.disjoint_def.2 fun w hw hw' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have : c = 0 := by simpa [hv] using H.hypMem.1 (hN hw')
  rw [this, zero_smul]

omit H in
theorem line_add {v w : VectorModPow p m} {N : subringInProof_5 p m} (hw : w ∈ N) :
    aevalIdentity_2 (v + w) ⊔ N = aevalIdentity_2 v ⊔ N := by
  have key : ∀ {v w : VectorModPow p m}, w ∈ N → aevalIdentity_2 (v + w) ⊔ N ≤ aevalIdentity_2 v ⊔ N := fun hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) hw)) le_sup_right
  refine le_antisymm (key hw) ?_
  simpa using key (v := v + w) (N.neg_mem hw)

omit H in
theorem sm_off {a b : ℕ} (h : a ≠ b) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (t : ι → PrimeFieldClosure p) :
    smImpl χ (basisVec b : VectorModPow p m) t a = 0 := by
  simp [smImpl, Finsupp.single_eq_of_ne h]

theorem start : X.subgroupRingAut (lat57 p m) (smImpl (1 : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (basisVec (dIdx m 0))) := by
  have one : smImpl (1 : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (basisVec (dIdx m 0) : VectorModPow p m) = Finsupp.single 1 (basisVec 2) := by
    simpa [colIdentity, dIdx, MonoidAlgebra.one_def] using H.smInt (p := p) (m := m) (ι := ι) 1 1 (basisVec 2)
  have mem : (basisVec 2 : VectorModPow p m) ∈ lat57 p m := by
    rw [lat57, lat_insert (a := 0 + 2) (by simp), level_eq (by omega), pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have sum : ∀ v : VectorModPow p m, v 0 = 1 → X.ζ (aevalIdentity_2 v) ⊞₂ X.ζ (lat57 p m) = X.ζ (aevalIdentity_2 v ⊔ lat57 p m) := fun _ hv =>
    (H.boxDisj X (.inl (Submodule.fg_span_singleton _)) (.inl (lat_fg _)) (line_disjoint H hv (lat57_le H))).symm
  rw [subgroupRingAut, one]
  refine AtTop.trans (AtTop.box H.ring.box (H.basePt X _) (AtTop.refl _)) (AtTop.of_eq fun _ _ => ?_)
  change X.ζ (aevalIdentity_2 (basisVec 0 + (basisVec 2).erase 0)) ⊞₂ _ = _
  rw [Finsupp.erase_single_ne (by omega), sum _ (by simp), sum _ (by simp), line_add mem]

section Step
variable {a b : ℕ} (s t : ι → PrimeFieldClosure p)

omit H in
variable (a b) in
/-- The additivity defect of the shear `γ = gam(a, e_b)`. -/
def defect (D : ℕ) (x : ι) : subgroupInProof_17 (Ω.Sub Unit) :=
  (X.gam a (basisVec b) D (t x))⁻¹ * X.gam a (basisVec b) D (s x + t x) * (X.gam a (basisVec b) D (s x))⁻¹

theorem defect_fix {N : subringInProof_5 p m} (D : ℕ) (x : ι) (h : ModulesCondition N) (hN : N ≤ hyp 1 a) :
    defect X a b s t D x • X.ζ N = X.ζ N := by
  have inv : ∀ r, (X.gam a (basisVec b) D r)⁻¹ • X.ζ N = X.ζ N := fun r => inv_smul_eq_iff.2 (H.gamFix X _ _ _ _ h hN).symm
  rw [defect, mul_smul, mul_smul, inv, H.gamFix X _ _ _ _ h hN, inv]

theorem defect_move (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) :
    AtTopCondition p (fun D x => defect X a b s t D x • X.pxImpl (smImpl χ (basisVec a)) D x)
      (X.pxImpl (smImpl χ (basisVec a) + -smImpl (χ * matrixInProof_73 s t) (basisVec b))) := by
  have off : ∀ (χ' : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) {y : toAffinePoint_9 p m ι}, (∀ r, y r a = 0) →
      ∀ r, (smImpl χ' (basisVec b) + y : toAffinePoint_9 p m ι) r a = 0 :=
    fun χ' y hy r => by rw [Finsupp.add_apply, Finsupp.add_apply, sm_off hab, hy, add_zero]
  have h₀ : ∀ r, (0 : toAffinePoint_9 p m ι) r a = 0 := fun _ => rfl
  have h₁ := H.gam4 X ha χ h₀ hb hab s
  have h₂ := H.gam3 X ha χ (off (-(colIdentity s * χ)) h₀) hb hab (s + t)
  have h₃ := H.gam4 X ha χ (off (colIdentity (s + t) * χ) (off (-(colIdentity s * χ)) h₀)) hb hab t
  have e : smImpl (-(colIdentity t * χ)) (basisVec b) + (smImpl (colIdentity (s + t) * χ) (basisVec b) +
      (smImpl (-(colIdentity s * χ)) (basisVec b) + 0)) = -smImpl (χ * matrixInProof_73 s t) (basisVec b : VectorModPow p m) := by
    rw [add_zero, ← H.ring.smAdd, ← H.ring.smAdd, ← H.ring.smNeg, matrixInProof_73]
    congr 1
    ring
  rw [e] at h₃
  rw [add_zero (smImpl χ (basisVec a))] at h₁
  exact AtTop.trans (AtTop.of_eq fun D x => by rw [defect, mul_smul, mul_smul]; rfl)
    (AtTop.trans (AtTop.smul _ (AtTop.trans (AtTop.smul _ h₁) h₂)) h₃)

theorem step (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) {N : subringInProof_5 p m} (h : ModulesCondition N) (hN : N ≤ hyp 1 0)
    (rel : AtTopCondition p (fun D x => defect X a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)}
    (hχ : X.subgroupRingAut N (smImpl χ (basisVec a))) : X.subgroupRingAut N (smImpl (χ * matrixInProof_73 s t) (basisVec b)) := by
  have hZ : aevalIdentity_2 (basisVec 0 : VectorModPow p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (H.hypMem.2 (Finsupp.single_eq_of_ne ha))
  have diff : X.subgroupRingAut N (smImpl χ (basisVec a) + -smImpl (χ * matrixInProof_73 s t) (basisVec b)) := by
    refine AtTop.trans (AtTop.box H.ring.box (AtTop.symm (defect_move X H s t ha hb hab χ)) (AtTop.symm rel)) ?_
    refine AtTop.trans (AtTop.of_eq fun D x => (H.ring.boxAct _ _ _).symm) (AtTop.trans (AtTop.smul _ hχ) ?_)
    refine AtTop.trans (AtTop.of_eq fun D x => ?_) (AtTop.box H.ring.box (AtTop.refl _) rel)
    rw [H.ring.boxAct, defect_fix X H s t D x (.inl (Submodule.fg_span_singleton _)) hZ]
  have sum := Ring.negl_add H.ring h hN hχ (Ring.negl_neg H.ring h hN diff)
  have e : smImpl χ (basisVec a) + -(smImpl χ (basisVec a) + -smImpl (χ * matrixInProof_73 s t) (basisVec b)) =
      (smImpl (χ * matrixInProof_73 s t) (basisVec b) : toAffinePoint_9 p m ι) := by abel
  rwa [e] at sum

theorem level {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    AtTopCondition p (fun D x => defect X (dIdx m i) (dIdx m (i + 1)) s t D x • X.ζ (lat57 p m)) fun _ _ => X.ζ (lat57 p m) := by
  have ne : dIdx m i ≠ dIdx m (i + 1) := by unfold dIdx; split_ifs <;> omega
  have fg : (primrecGtUnpair_2 i (dIdx m i) (dIdx m (i + 1)) 0 : subringInProof_5 p m).FG :=
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  rw [lat57_split hi, H.boxDisj X (.inl fg) (.inl (lat_fg _)) ((Finsupp.disjoint_supported_supported (by
    simp +contextual [Set.disjoint_left])).mono (plane_le _ _ _) (lat_le_supported _))]
  refine AtTop.trans (AtTop.of_eq fun D x => ?_) (AtTop.box H.ring.box (H.gam2 X hi ne s t hst) (AtTop.refl _))
  rw [H.ring.boxAct, defect_fix X H s t D x (.inl (lat_fg _)) (lat_le_hyp H (by simp)), defect]

end Step

theorem climb (s t : ℕ → ι → PrimeFieldClosure p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ} (hi : i ≤ m + 1) :
    X.subgroupRingAut (lat57 p m) (smImpl (∏ j ∈ Finset.range i, matrixInProof_73 (s j) (t j)) (basisVec (dIdx m i))) := by
  induction i with
  | zero => exact start X H
  | succ i ih =>
    rw [Finset.prod_range_succ]
    refine step X H _ _ ?_ ?_ ?_ (.inl (lat_fg _)) (lat57_le H) (level X H _ _ (by omega) (h i)) (ih (by omega))
    all_goals unfold dIdx; split_ifs <;> omega

theorem drop {χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)} (h : X.subgroupRingAut (lat57 p m) (smImpl χ (basisVec 1))) :
    X.subgroupRingAut ⊥ (smImpl χ (basisVec 1)) := by
  have line : ∀ l, l ≠ 0 → ∀ u ∈ hyp (1 : stableGLModPow p m) l, FinrankIdentityCondition 1 l (aevalIdentity_2 (basisVec 0 + u.erase 0)) := fun l hl u hu =>
    .inl ⟨Submodule.fg_span_singleton _, (Submodule.span_singleton_le_iff_mem _ _).2 (H.hypMem.2 (by
      simp [Finsupp.single_eq_of_ne hl, Finsupp.erase_ne hl, H.hypMem.1 hu]))⟩
  refine AtTop.box H.ring.box ?_ (AtTop.refl _)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun D hD x => H.induct 1 (Finset.Ico 2 (m + 3)) (j := fun l => m + 3 - l) (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_) (hD x)⟩
  all_goals have hl₂ : 2 ≤ l := (Finset.mem_Ico.1 hl).1
  · omega
  · exact H.over11 X (line l (by omega)) (.inr ⟨H.hypTop 1 0, H.hypMem.2 (Finsupp.single_eq_of_ne (by omega))⟩)
      (fun r => H.hypMem.2 (sm_off (by omega) χ r)) D x
  · exact H.overZeta (by simpa using line l (by omega) 0 (zero_mem _))

end Climb

open ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData in
/-- **Layer 5, ours.** Node 15: the product of `m+1` additivity defects, placed on `e₁`, is negligible over `⊥`. -/
theorem matrixSubmoduleSubfield_of (H : Climb.Leaves) : type_of% @SubfieldActSubgroupZModModulesData.matrixSubmoduleSubfield := by
  intro p m _ Ω κ X ι s t h
  have e := Climb.climb X H (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ => h _) le_rfl
  rw [Finset.prod_range, Climb.dIdx, ite_eq_right (by omega)] at e
  simp only [Fin.ofNat_val_eq_self] at e
  exact Climb.drop X H e

/-! ## Part (a): the Frobenius limit of an integer-step three-point datum is a torus translate (ours) — node 9a
(`mvPolynomialIdentity_81`)

Plain math (memo §6). `G` is a `ℤ`-grading `W = ⊕_H W_H` of the module (commuting idempotents `G_H`), and
`f(N) = Σ_H f(H) G_H` its functional calculus. `A_a = G_{≥⌈a⌉}` and `A'_a = G_{<1-⌈a⌉}` are the two opposite
filtrations of the grading (`mvPolynomialInProof_3`, `natAbsInProof_2`), `b` an integer-step filtration that is
*low*: for every `n` the operator `binom(-N-1, n)` maps `b_l` into `b_{l-n}`. Put the three filtrations at
`0, 1, ∞` of `P¹`. Claim: for `t ≠ 0, 1`, the Frobenius limit of `(A, b, A')` at `t` is `t^{-N}·b`.
1. Truncate to `[-R, R]` (`lab G b R`, rounded truncations). For a truncated, integer-step, split configuration the
   Frobenius limit is the fibre at `(t:1)` of the saturated filtration of the configuration (`subfieldOnePointEq`);
   the Frobenius limit is 1-Lipschitz in each of the three filtrations (`distBound_141`) and truncations converge
   (`tendstoGtDist_7`), so the fibres converge to the Frobenius limit of `(A, b, A')` (`tendstoGtLab_3`, ours here).
2. Explicit section (`powMemLab`): for `v ∈ b_l ∩ G_{[-R,R]}`, `l = R − m`, the vector polynomial
   `f(X) = Σ_H (X − 1)^m X^{R−H} G_H v` is a section of degree `2R+m+1` (at `0` and `∞` by the grading, at `1` by
   lowness: its Taylor coefficients at `1` are `binom(R−N, j−m) v ∈ b_{R−j}`), and `f(t) = (t−1)^m t^R · t^{-N} v`.
   So `t^{-N}(b_l)` lies in the fibre's step `l`, up to the mass outside `[-R, R]` (`relLeSub`).
3. Let `R → ∞`: closeness in the `L²` metric plus vanishing error gives inclusion in the limit (`aLeStep`, ours here,
   from `rel(A, x_a) ≤ rel(A, x_{a-r}) + dist²/r²`, `relLeDist`). So `t^{-N} b ≤ FL(t)` stepwise.
4. Both sides have the same degree: `deg FL(t) = deg A + deg b + deg A'` (`sumIdentity_12`, additivity of the Frobenius
   limit's first moment), `deg A + deg A' = 0` (`mvPolynomialEqZero_20`), and `t^{-N}` preserves ranks. An inclusion
   of filtrations with equal degree is an equality (`xEqY_5`). -/

namespace Frob
open ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory
open BinaryForms FiniteMassSubmoduleSystem ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory

structure Leaves5 : Prop where
  fibre : type_of% @subfieldOnePointEq
  lipschitz : type_of% @distBound_141
  truncConv : type_of% @tendstoGtDist_7
  stepA : type_of% @mvPolynomialIdentity_53
  stepA' : type_of% @natAbsEqSub
  section_ : type_of% @powMemLab
  massOut : type_of% @relLeSub
  massConv : type_of% @tendstoGtIcc
  relLe : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {a b : M.Sub Unit},
      RealValuedLattice.rel a b ≤ 0 → a ≤ b
  relTri : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (A B C : M.Sub Unit),
      RealValuedLattice.rel A C ≤ RealValuedLattice.rel A B + RealValuedLattice.rel B C
  relDist : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (x y : M.F) (a : ℝ) {r : ℝ}, 0 < r →
      r ^ 2 * RealValuedLattice.rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2
  eqOfLe : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {x y : M.F},
      (∀ a, x.step a ≤ y.step a) → y.firstMoment ≤ x.firstMoment → x = y
  unitStep : type_of% @ArithmeticProofFramework.ResidueGeometry.stepIdentity_6
  degAdd : type_of% @sumIdentity_12
  sum3 : type_of% @sumEqIdealInclusion
  at0 : type_of% @subfieldEqA
  at1 : type_of% @subfieldEqB
  atInf : type_of% @onePointEqC
  degOpp : type_of% @mvPolynomialEqZero_20
  degUnit : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (u : M.toSubmoduleSystem.subalgebraEndˣ) (x : M.F),
      (ArithmeticProofFramework.ResidueGeometry.subalgebraEndStep u x).firstMoment = x.firstMoment

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- Closeness in the `L²` metric plus a vanishing error gives inclusion in the limit (the release's `aLeStep`). -/
theorem le_step_of_tendsto (H : Leaves5) {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ} (h : ∀ᶠ n in atTop, RealValuedLattice.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => H.relLe ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, c = a - r := ⟨a - c, sub_pos.2 hc, by ring⟩
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / r ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((hx.dist (tendsto_const_nhds (x := x₀))).pow 2).div_const (r ^ 2))
  refine ge_of_tendsto lim (h.mono fun n hn => (H.relTri _ _ _).trans (add_le_add hn ?_))
  exact (le_div_iff₀' (by positivity)).2 (H.relDist (x n) x₀ a hr)

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}
  (G : SubalgebraEndIdemSupportIdentityData_2 M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))

include int in
/-- The fibres of the truncated configurations converge to the Frobenius limit (the release's `tendstoGtLab_3`). -/
theorem fibres_tendsto (H : Leaves5) (t : PrimeFieldClosure p) :
    Tendsto (fun R => (lab G b R).valuationLePow_3.saturatedFiltration.fiber (t, 1)) atTop
      (𝓝 (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 (mvPolynomialInProof_3 G) b (natAbsInProof_2 G)) t)) := by
  have lim := ((H.truncConv (z := mvPolynomialInProof_3 G) fun a => by rw [H.stepA, H.stepA, Int.ceil_intCast]).add
    (H.truncConv int)).add (H.truncConv (z := natAbsInProof_2 G) fun a => by rw [H.stepA', H.stepA', Int.ceil_intCast])
  rw [add_zero, add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun R => ?_) lim)
  rw [← H.fibre]
  exact H.lipschitz ..

end Frob

open ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory in
/-- **Part (a), ours.** The Frobenius limit of `(A, b, A')` at `t ≠ 0, 1` is the torus translate `t^{-N}·b`
(`mvPolynomialIdentity_81`), from the explicit section, the fibre identification and the analytic leaves
`Frob.Leaves5`. -/
theorem frobeniusLimit_torus_of (H : Frob.Leaves5) : type_of% @mvPolynomialIdentity_81 := by
  intro p _ M G b int low t h₀ h₁ u hu
  have incl : ∀ l : ℤ, (b.step l).subInProof_3 u.1 ≤
      (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 (mvPolynomialInProof_3 G) b (natAbsInProof_2 G)) t).step l := fun l => by
    refine Frob.le_step_of_tendsto H (Frob.fibres_tendsto G int H t) (H.massConv G) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop l] with R hR
    exact H.massOut fun v hb hv => hu ▸ H.section_ G low hv hR hb h₀ h₁
  refine (H.eqOfLe (fun a => ?_) (le_of_eq ?_)).symm
  · rw [H.unitStep, int]
    exact (incl _).trans (L2Filtration.anti _ (Int.le_ceil a))
  · rw [H.degAdd, H.sum3, H.at0, H.at1, H.atInf, add_right_comm, H.degOpp G, zero_add, H.degUnit]

/-! ## The four layers composed (ours)

`existsAtTop_deep`: the Witt action under the pinch from the leaves of layers 1–4. Compared with round 1, the imported
leaf `CardSubMembershipCondition.existsAtTop` (one statement) is replaced by: node 15 (`matrixSubmoduleSubfield`,
climbing the digit levels), the atom calculus (`addGt_32` and its two corollaries `mvPolynomialGt_5`,
`subfieldGtMvPolynomial`), the Teichmüller-product structure (`existsCommuteStab`, `torUnitsEqTor`), the classical
group-ring facts (`addMemPow`, `wittVectorMemPow`, `addEqMatrix_3`), and bookkeeping about the cells. -/

structure Leaves2s : Prop where
  struct : type_of% @existsCommuteStab
  zero : type_of% @oneIdentity_35
  mapUnits : type_of% @unitsIdentity
  mapCmp : type_of% @isHomogeneousIff
  mapAct : type_of% @isHomogeneousEqSubgroupSub

open ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData in
structure Leaves3s : Prop where
  atoms : type_of% @SubfieldActSubgroupZModModulesData.addGt_32
  basePt : type_of% @SubfieldActSubgroupZModModulesData.subfieldGtMvPolynomial
  torGam : type_of% @SubfieldActSubgroupZModModulesData.torUnitsEqTor
  addPow : type_of% @addMemPow
  intPow : type_of% @wittVectorMemPow
  smInt : type_of% @colIdentityEqFinsupp
  adjAppend : type_of% @addIdentity_112
  gamAppend : type_of% @SubfieldActSubgroupZModModulesData.mulIdentity_337
  lineZero : type_of% @SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_2
  base0 : type_of% @SubfieldActSubgroupZModModulesData.mvPolynomialIdentity_33
  resid : type_of% @ofFnProdEq

open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry in
/-- **The Witt action under the pinch, ours down to node 15** (layers 1–4 composed). -/
theorem existsAtTop_deep (H1 : Asm.Leaves1) (H2 : Leaves2s) (H3 : Leaves3s) (H4 : Ring.Leaves4) :
    type_of% @CardSubMembershipCondition.existsAtTop :=
  have H3' : Witt.Leaves3 := ⟨submoduleSubfield_15_of H4, H3.atoms, H3.basePt, H3.torGam, H3.addPow, H3.intPow,
    H4.smAdd, H3.smInt, H3.adjAppend, H4.smZero, H3.gamAppend, H4.pxZero, H3.lineZero, H3.base0, H3.resid, H4.box⟩
  existsAtTop_of (existsAtTop_2_of ⟨wittVectorSubfield_3_of H3', neZeroPowNeZero_of H3', H2.struct, H2.zero,
    H2.mapUnits, H2.mapCmp, H2.mapAct⟩) H1


open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry in
/-- **The Witt action under the pinch, ours down to node 14** (layers 1–5 composed): node 15 is ours too, its leaves
are node 14 (`gamGt_2`), the atom shifts (`gamGt_3/4`) and bookkeeping. -/
theorem existsAtTop_deeper (H1 : Asm.Leaves1) (H2 : Leaves2s) (H3 : Leaves3s) (H15 : Climb.Leaves)
    (gen : type_of% @addEqMatrix_3) : type_of% @CardSubMembershipCondition.existsAtTop :=
  existsAtTop_deep H1 H2 H3 { H15.ring with level15 := matrixSubmoduleSubfield_of H15, gen := gen }

end OwnAbc.S07R2Witt

/-! ## Checks: the leaves are exactly the release's statements

Each `…_imported` applies an ours theorem to the release theorems; it type-checks only if every hypothesis is the
release statement. Its audit count is the size of what is still imported. -/
namespace OwnAbc.S07R2Witt.Check
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData
open ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory RadialMetricAction

theorem leaves1 : Asm.Leaves1 :=
  ⟨@CardSubMembershipCondition.singleEqProdIdentity_2, @CardSubMembershipCondition.addIdentity_143,
    @CardSubMembershipCondition.aevalEqU, @CardSubMembershipCondition.prodIdentity_15,
    @CardSubMembershipCondition.cellIff_2, @CardSubMembershipCondition.prodIdentityCell,
    @CardSubMembershipCondition.lamInProof_4, @CardSubMembershipCondition.singleIdentity_38,
    @MatrixMvPolynomialMatrixZeroLocus.commuteInProof_16, @MatrixMvPolynomialMatrixZeroLocus.maxIdentity_11,
    @MatrixZModCondition.topStabIff, @prodMemAddSubmonoid, @IsLocalRingIdealCondition.mulMemAddSubmonoid,
    @measurableMorGt, @FiniteMassSubmoduleSystem.aEqB_4, @ArithmeticProofFramework.ResidueGeometry.appIdentitySubalgebraEnd,
    fun A => SubmoduleSystem.Sub.aIdentity_4 A, fun f g A => SubmoduleSystem.Sub.mulIdentity_15 f g A,
    fun f _ _ h => SubmoduleSystem.Sub.monotoneLLe f h, fun f A => FiniteMassSubmoduleSystem.subIdentity_11 f A,
    fun x y c => L2Filtration.stepEqIcc x y c⟩

theorem leaves2s : Leaves2s :=
  ⟨@existsCommuteStab, @oneIdentity_35, @unitsIdentity, @isHomogeneousIff, @isHomogeneousEqSubgroupSub⟩

theorem leaves3s : Leaves3s :=
  ⟨@addGt_32, @subfieldGtMvPolynomial, @torUnitsEqTor, @addMemPow, @wittVectorMemPow, @colIdentityEqFinsupp,
    @addIdentity_112, @mulIdentity_337, @aevalIdentityIdentity_2, @mvPolynomialIdentity_33, @ofFnProdEq⟩

theorem base4 : Ring.Base :=
  ⟨@mvPolynomialGt_5, @mvPolynomialIdentity_116, @aevalIdentityIdentity_18,
    @addIdentity_37, @submoduleSubfieldSubfieldEq, @subringMvPowerSeries_3, fun x y c => L2Filtration.stepEqIcc x y c,
    fun x => RadialMetricAction.boxEqTop x, fun e x y => subgroupInProof_17.boxIdentity e x y⟩

theorem leaves4 : Ring.Leaves4 := { base4 with level15 := @matrixSubmoduleSubfield, gen := @addEqMatrix_3 }

theorem leaves5 : Frob.Leaves5 :=
  ⟨@subfieldOnePointEq, @distBound_141, @tendstoGtDist_7, @mvPolynomialIdentity_53, @natAbsEqSub, @powMemLab,
    @relLeSub, @tendstoGtIcc, fun h => RealValuedLattice.aLeB h, fun A B C => RealValuedLattice.relBound_2 A B C,
    fun x y a _ hr => L2Filtration.relLeDist x y a hr, fun h hm => L2Filtration.xEqY_5 h hm,
    @ArithmeticProofFramework.ResidueGeometry.stepIdentity_6, @ArithmeticProofFramework.ResidueGeometry.sumIdentity_12, @sumEqIdealInclusion, @subfieldEqA,
    @subfieldEqB, @onePointEqC, @mvPolynomialEqZero_20,
    fun u x => by rw [ArithmeticProofFramework.ResidueGeometry.subalgebraEndStep, FiniteMassSubmoduleSystem.mapFiltration,
      L2Filtration.measurableSndEq]⟩

/-- Round 1's imported leaf, now: our layers 1–4 applied to the release's leaves. -/
theorem existsAtTop_imported : type_of% @CardSubMembershipCondition.existsAtTop :=
  existsAtTop_deep leaves1 leaves2s leaves3s leaves4

/-- Layer by layer. -/
theorem layer1_imported : type_of% @CardSubMembershipCondition.existsAtTop := existsAtTop_of @existsAtTop_2 leaves1
theorem layer2_imported : type_of% @existsAtTop_2 :=
  existsAtTop_2_of ⟨@wittVectorSubfield_3, @neZeroPowNeZero, @existsCommuteStab, @oneIdentity_35, @unitsIdentity,
    @isHomogeneousIff, @isHomogeneousEqSubgroupSub⟩
theorem layer4_imported : type_of% @submoduleSubfield_15 := submoduleSubfield_15_of leaves4
theorem frob_imported : type_of% @mvPolynomialIdentity_81 := frobeniusLimit_torus_of leaves5
theorem climb : Climb.Leaves :=
  ⟨base4, @gamGt_2, @gamGt_3, @gamGt_4, @gamIdentity_10, @overInProof_11, @SubfieldActSubgroupZModModulesData.inductionOnEmpty,
    @SubfieldActSubgroupZModModulesData.Over.zeta, @subfieldGtMvPolynomial, @aevalIdentityIdentity_11, @colIdentityEqFinsupp,
    @ArithmeticProofFramework.PrimePowerModules.subgroupZModIff, @filterUpwardsEventuallyNeAtTop⟩
theorem layer5_imported : type_of% @matrixSubmoduleSubfield := matrixSubmoduleSubfield_of climb
/-- Round 1's imported leaf, now with layers 1–5 ours. -/
theorem existsAtTop_imported5 : type_of% @CardSubMembershipCondition.existsAtTop :=
  existsAtTop_deeper leaves1 leaves2s leaves3s climb @addEqMatrix_3
end OwnAbc.S07R2Witt.Check
#audit_proof OwnAbc.S07R2Witt.existsAtTop_of OwnAbc.S07R2Witt.existsAtTop_2_of OwnAbc.S07R2Witt.wittVectorSubfield_3_of OwnAbc.S07R2Witt.neZeroPowNeZero_of OwnAbc.S07R2Witt.submoduleSubfield_15_of OwnAbc.S07R2Witt.matrixSubmoduleSubfield_of OwnAbc.S07R2Witt.existsAtTop_deep OwnAbc.S07R2Witt.existsAtTop_deeper OwnAbc.S07R2Witt.frobeniusLimit_torus_of
#audit_proof OwnAbc.S07R2Witt.Check.existsAtTop_imported OwnAbc.S07R2Witt.Check.existsAtTop_imported5 OwnAbc.S07R2Witt.Check.layer5_imported OwnAbc.S07R2Witt.Check.frob_imported ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.CardSubMembershipCondition.existsAtTop ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData.matrixSubmoduleSubfield
#print axioms OwnAbc.S07R2Witt.existsAtTop_deeper
#print axioms OwnAbc.S07R2Witt.frobeniusLimit_torus_of
