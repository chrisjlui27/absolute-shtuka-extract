import P.ResidueGeometry.ResidueBoundAssembly.Arithmetic
import OwnAbc.Audit

/-!
# Step 7 round 2, lifts: `fibre` (release `logBoundPlaceForm`), ours modulo four structural facts

**Plain math** (release `logBoundPlaceForm`, statement `ArithmeticCondition_97`). Write `T = 2 + ⌈t⁷⌉/2`
(`disjointUnionImpl t`), `lo = λ(1 − η/4)`, `η = t⁻²`, `u = t^{−11/2}`, `N = T·lo`.
1. `fibreSum` (`_13`) gives a global `h` with `IsRat(λ⁴, N(D₁ + D₂ + κ log Q + λ²¹))` and, at all but an
   `(ε₁ + ε₂ + 3t⁻¹)`-fraction of window primes, `d(red h, Z) ≤ T(lo(ε₁ + ε₂) + 14)`, where `Z` is the local weighted
   interpolation of the scaled `U.x` at `Q`.
2. `w = N⁻¹·h`: `IsRat` scales (`IsRatSmul`), and `N ≥ 1` (`T ≥ 2`, `lo ≥ λ/2 ≥ 1/2`) so the range `N⁻¹λ⁴ ≤ λ⁴`
   (`IsRatMono`); the degree becomes exactly `D₁ + D₂ + κ log Q + λ²¹`.
3. At a good prime: `averaging` (`_59`) gives `d(T⁻¹Z, q(Q)) ≤ 3 lo (u + t⁻⁸)`, with `q(Q) = lo·b`,
   `b = G_{j+1}(E₁ + QE₂) ⊞ G_j(E₂)`. Transport to the residue model by the isometry `S.evalEqZero_2`, which commutes
   with scalars (`EvalIso`); reduction commutes with scalars (`ResSmul`).
4. Triangle inequality: `d(red w, b) = N⁻¹ d(red h, N b) ≤ N⁻¹(T(lo(ε₁+ε₂) + 14) + T·3lo(u + t⁻⁸))
   = ε₁ + ε₂ + 14/lo + 3(u + t⁻⁸) ≤ ε₁ + ε₂ + 7u/2`, by `14/lo + 3t⁻⁸ ≤ u/2` for `t ≥ 10⁶`, `λ ≥ t²⁰`
   (`numerics`, ours).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace OwnAbc.S07R2Lifts
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition (existsIdealMvPolynomial)
open Arithmetic.E.WidthExponentTheory
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl valuationIdentity_5)
open scoped NNReal

/-! ## Numerics (ours; the release's `ArithmeticCondition_97.integralConstMulLe`, `logBound_15`, re-proved) -/

theorem lo_half {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem numerics {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ arithmeticInProof_22 t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (lo_half t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ arithmeticInProof_22 t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [arithmeticInProof_22, pow_succ, div_eq_mul_inv]
    gcongr
  have e3 : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have e4 : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have e5 : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

/-! ## The four structural facts -/

/-- `IsRat` scales (release `IsRat.smul`). -/
def IsRatSmul : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {y : A.M.F} {R B : ℝ},
    d.NumberFieldAlgebraMapCondition C → IsRat d y R B → ∀ c : ℝ≥0, IsRat d (c • y) (c * R) (c * B)

/-- `IsRat` is monotone in the range and the degree (release `IsRat.mono`: `StepCondition.mono`). -/
def IsRatMono : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {y : A.M.F} {R B R' B' : ℝ},
    IsRat d y R B → R ≤ R' → B ≤ B' → IsRat d y R' B'

/-- The residue-model embedding `S.evalEqZero_2` is an isometry commuting with scalars (release
`LamDenseIsDenseLamData.distIdentity_8`, `isometryDistEqEq`). -/
def EvalIso : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {lam η : ℝ}
    (S : LamDenseIsDenseLamData W n lam η),
    (∀ x y : S.W.M.F, dist (S.evalEqZero_2 x) (S.evalEqZero_2 y) = dist x y) ∧
    ∀ (c : ℝ≥0) (x : S.W.M.F), S.evalEqZero_2 (c • x) = c • S.evalEqZero_2 x

/-- Reduction mod `P` commutes with scalars (release `ArithmeticGaussianGeometry.resIdentity`). -/
def ResSmul : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (P : Nat.Primes) (ξ : ℝ≥0) (y : A.M.F),
    A.reduceFiltration P (ξ • y) = ξ • A.reduceFiltration P y

/-- **`fibre` (release `logBoundPlaceForm`), ours from the four facts.** -/
theorem fibre_of (smulR : IsRatSmul) (monoR : IsRatMono) (iso : EvalIso) (res : ResSmul) :
    ArithmeticCondition_97 := by
  intro logBound aevalEqAlgebraMap placeForm K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hS hj hQ hlogQ he₁ he₂ hD₁ hD₂
  obtain ⟨h, hh, good⟩ := aevalEqAlgebraMap U hA hW hj hQ hlogQ he₁ he₂ hD₁ hD₂
  obtain ⟨hT, hal, -, -⟩ := hW.ok
  have hT' : subringInProof.T = 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3 := rfl
  have hm1 : (1 : ℝ) ≤ ((K.m : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [K.m.cast_nonneg (α := ℝ)])
  have ht : 10 ^ 6 ≤ sumIffAeval s := by rw [hT'] at hT; nlinarith
  have hl : sumIffAeval s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans hal
  have hl1 : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (subringMembership s) s.lam := lo_half (by linarith) (by linarith)
  have hT2 : (2 : ℝ) ≤ disjointUnionImpl (sumIffAeval s) := by
    exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + sumIdentity_11 (sumIffAeval s) / 2)
  have hL0 : (0 : ℝ) < lo (subringMembership s) s.lam := by linarith
  have hN1 : 1 ≤ (disjointUnionImpl (sumIffAeval s) : ℝ) * lo (subringMembership s) s.lam := by nlinarith
  set N : ℝ≥0 := disjointUnionImpl (sumIffAeval s) * toNNRealSubmodule_2 (subringMembership s) s.lam with hNdef
  have coe : ((N⁻¹ : ℝ≥0) : ℝ) = ((disjointUnionImpl (sumIffAeval s) : ℝ) * lo (subringMembership s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, hNdef, NNReal.coe_mul, toNNRealSubmodule_2, Real.coe_toNNReal _ hL0.le]
  have hN0 : N ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [hNdef, NNReal.coe_mul, toNNRealSubmodule_2, Real.coe_toNNReal _ hL0.le, NNReal.coe_zero] at this
    linarith
  refine ⟨N⁻¹ • h, monoR (smulR hA hh N⁻¹) ?_ ?_, ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hN1)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · obtain ⟨F, hF, H⟩ := good
    refine ⟨F, hF, fun p hp => ?_⟩
    have hp' := H p hp
    have tr := placeForm (𝒮 p) (Q : ℤ) (logBound hW p) (hS p) hj (U.valuationIdentity_2 p)
    have hT0 : disjointUnionImpl (sumIffAeval s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at hT2
      linarith
    set Z := hZImpl p.1 (existsIdealMvPolynomial (sumIdentity_11 (sumIffAeval s) + 2)) (fun v => ncardCard v • U.x p v) Q
    set b := (𝒮 p).T.ValuationMvPolynomialCondition j 1 (isHomogeneousMemAlgebraMap (U.E₁ p) (U.E₂ p) Q) ⊞₂
      (𝒮 p).T.G j (U.E₂ p)
    have e0 : disjointUnionImpl (sumIffAeval s) • aevalNeIdeal (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = N • b := by
      rw [hNdef, ← smul_smul]
      rfl
    have e1 : (𝒮 p).evalEqZero_2 b = N⁻¹ • (𝒮 p).evalEqZero_2 (N • b) := by
      rw [(iso (𝒮 p)).2, smul_smul, inv_mul_cancel₀ hN0, one_smul]
    have d2 : dist ((𝒮 p).evalEqZero_2 Z) ((𝒮 p).evalEqZero_2 (N • b)) ≤
        disjointUnionImpl (sumIffAeval s) * (3 * lo (subringMembership s) s.lam *
          (arithmeticInProof_22 (sumIffAeval s) + (sumIffAeval s)⁻¹ ^ 8)) := by
      rw [← e0, (iso (𝒮 p)).1]
      calc dist Z _ = dist (disjointUnionImpl (sumIffAeval s) • (disjointUnionImpl (sumIffAeval s))⁻¹ • Z)
            (disjointUnionImpl (sumIffAeval s) • aevalNeIdeal (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ hT0, one_smul]
        _ = disjointUnionImpl (sumIffAeval s) * dist ((disjointUnionImpl (sumIffAeval s))⁻¹ • Z)
            (aevalNeIdeal (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := RadialMetricAction.dist_smul_eq_mul _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := numerics ht hl
    have hη : subringMembership s = (sumIffAeval s)⁻¹ ^ 2 := rfl
    rw [← hη] at key
    beta_reduce
    rw [res, e1, RadialMetricAction.dist_smul_eq_mul, coe]
    have tri := dist_triangle (A.reduceFiltration p.1 h) ((𝒮 p).evalEqZero_2 Z) ((𝒮 p).evalEqZero_2 (N • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have h14 : (14 : ℝ) = lo (subringMembership s) s.lam * (14 / lo (subringMembership s) s.lam) := by field_simp
    have hTpos : (0 : ℝ) < disjointUnionImpl (sumIffAeval s) := by linarith
    have hsum : dist (A.reduceFiltration p.1 h) ((𝒮 p).evalEqZero_2 Z) + disjointUnionImpl (sumIffAeval s) *
        (3 * lo (subringMembership s) s.lam * (arithmeticInProof_22 (sumIffAeval s) + (sumIffAeval s)⁻¹ ^ 8)) ≤
        (disjointUnionImpl (sumIffAeval s) : ℝ) * lo (subringMembership s) s.lam *
          (ε₁ + ε₂ + 7 / 2 * arithmeticInProof_22 (sumIffAeval s)) := by
      have hp'' : dist (A.reduceFiltration p.1 h) ((𝒮 p).evalEqZero_2 Z) ≤
          disjointUnionImpl (sumIffAeval s) * (lo (subringMembership s) s.lam * (ε₁ + ε₂) + 14) := hp'
      rw [h14] at hp''
      have : (disjointUnionImpl (sumIffAeval s) : ℝ) * lo (subringMembership s) s.lam *
          (14 / lo (subringMembership s) s.lam + 3 * (sumIffAeval s)⁻¹ ^ 8) ≤
          (disjointUnionImpl (sumIffAeval s) : ℝ) * lo (subringMembership s) s.lam *
            (arithmeticInProof_22 (sumIffAeval s) / 2) := by gcongr
      nlinarith
    linarith

/-! ## The release's facts plugged in -/

theorem isRatSmul_imported : IsRatSmul := by
  intro A d C y R B hA h c
  exact h.smul hA c

theorem isRatMono_imported : IsRatMono := by
  intro A d y R B R' B' h hR hB
  exact h.mono hR hB

theorem evalIso_imported : EvalIso := fun S =>
  ⟨S.distIdentity_8, S.isometryDistEqEq⟩

theorem resSmul_imported : ResSmul := fun A P ξ y => ArithmeticGaussianGeometry.resIdentity P ξ y

theorem fibre_imported : ArithmeticCondition_97 :=
  fibre_of isRatSmul_imported isRatMono_imported evalIso_imported resSmul_imported

end OwnAbc.S07R2Lifts
/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R2Lifts.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R2Lifts.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R2Lifts.walkable env n do continue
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
def OwnAbc.S07R2Lifts.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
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
def OwnAbc.S07R2Lifts.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R2Lifts.repoThmsOf env (OwnAbc.S07R2Lifts.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R2Lifts.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R2Lifts.repoThmsOf env (OwnAbc.S07R2Lifts.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r2_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r2_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R2Lifts.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r2_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r2_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R2Lifts.repoThms env c
    let sb := OwnAbc.S07R2Lifts.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r2_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r2_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R2Lifts.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r2_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r2_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R2Lifts.repoThms env ca
  let sb := OwnAbc.S07R2Lifts.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r2_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r2_direct " ids:ident* : command => do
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
/-- `#r2_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r2_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R2Lifts.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R2Lifts.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R2Lifts.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r2_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r2_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R2Lifts.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R2Lifts.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"


/-! ## Check -/
section Check
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry Arithmetic.E.WidthExponentTheory
#r2_direct OwnAbc.S07R2Lifts.fibre_of OwnAbc.S07R2Lifts.numerics
#r2_proof OwnAbc.S07R2Lifts.fibre_of
#r2_size OwnAbc.S07R2Lifts.fibre_imported logBoundPlaceForm OwnAbc.S07R2Lifts.isRatSmul_imported
  OwnAbc.S07R2Lifts.isRatMono_imported OwnAbc.S07R2Lifts.evalIso_imported OwnAbc.S07R2Lifts.resSmul_imported
#r2_minusU logBoundPlaceForm OwnAbc.S07R2Lifts.fibre_imported
#print axioms OwnAbc.S07R2Lifts.fibre_of
#print axioms OwnAbc.S07R2Lifts.fibre_imported
end Check
