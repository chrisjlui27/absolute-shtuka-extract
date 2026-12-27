import OwnAbc.Audit
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.DegLog3

/-!
# Step 7, part C (i): the degree bound at 2000, assembled by us

Release: `degLog_2 d : d.NumberFieldAlgebraMapCondition 2000 := degLog_4 d gaussianRealBound _`
(`P/GaussianGeometryEstimates/BoundedFiltrationIntegrals/DegLog3.lean`, `DegLog4.lean`).

`NumberFieldAlgebraMapCondition C` is a structure of ten fields: `0 ≤ C` and nine estimates, each with the constant
`C` in an error term. The release proves each estimate at its own threshold and caps them all with `2000`.
Two thresholds bind: the Gaussian one `(3 + 4√E[Z⁴])·π ≈ 31.1`, and the node/mass one `16·90 + 416 = 1856`.
So "2000 caps 1856" and "(3 + 4√3)π ≤ 2000" are both true: `degLog_4` asks for both.

What is ours here (checked at the bottom): `gaussian_cap` has 0 release theorems in its closure; `assemble` and
`degreeBound_of_estimates` have 0 release theorems beyond those their *statement's vocabulary* already reaches
(`#audit_proof`; the vocabulary alone reaches 780, because the `BinaryForms` definitions are built with proofs).

* `assemble`: the ten fields give the structure (layer 0).
* `gaussian_cap`: `(3 + 4√3)·π ≤ 2000` (Mathlib only).
* `degreeBound_of_estimates` (layer 1): the bound at 2000 from the **base estimates at their own constants** and the
  **derivation lemmas** of the release, all explicit hypotheses. The work done here is the constant bookkeeping:
  which base constant feeds which derived field, and that each derived threshold is `≤ 2000`:
  `C_box = 18·96 + 33 = 1761`, `C_mass = 16·90 + 416 = 1856`, `C_log3 = 90 + 96 = 186`, `C_coprimeLog = 8·90 + 200 = 920`,
  `C_coprimeSupp = 4·90 + 200 + 10 = 570`, `C_monomial = 200 + 8·90 + 2·160 + 329 = 1569`, `C_evalPrimes = 90`,
  `C_boxLog = 96`, `C_inl = (3 + 4√3)·π`.
* `degreeBound_imported`: the same theorem applied to the release's lemmas; its audit count is the imported size.
-/

open ArithmeticProofFramework ArithmeticProofFramework.ArakelovDegree
open ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds

namespace OwnAbc.S07Degree

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

/-- Layer 0 (ours): the structure from its ten fields. -/
theorem assemble {C : ℝ} (h0 : 0 ≤ C) (inl : d.InlBoundCondition C) (box : d.LogPrimesLogCondition C)
    (subgroupEquiv : d.SubgroupEquivPrimesCondition C) (coprimeLog : d.IsCoprimeLogCondition C)
    (coprimeSupp : d.IsCoprimeSuppCondition C) (evalPrimes : d.EvalPrimesCondition C)
    (mass : d.IsCoprimeMassCondition C) (primesLog3 : d.PrimesLogCondition_3 C)
    (monomial : d.SupportMonomialDataCondition C) : d.NumberFieldAlgebraMapCondition C :=
  { nonneg := h0, filterLocal := inl, box := box, clsInProof_5 := subgroupEquiv, clsInProof := coprimeLog,
    clsInProof_3 := coprimeSupp, goodReduction := evalPrimes, node := mass, stepBoundInProof_2 := primesLog3,
    clsInProof_4 := monomial }

/-- Ours (Mathlib only): `√3 < 7/4`, `π < 3.15`, so `(3 + 4√3)π < 10 · 3.15 < 2000`. -/
theorem gaussian_cap : (3 + 4 * √(3 : ℝ)) * Real.pi ≤ 2000 := by
  have hs : √(3 : ℝ) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have h1 : 3 + 4 * √(3 : ℝ) ≤ 11 := by linarith
  have h2 : 0 ≤ 3 + 4 * √(3 : ℝ) := by positivity
  calc (3 + 4 * √(3 : ℝ)) * Real.pi ≤ 11 * 4 := mul_le_mul h1 hpi Real.pi_pos.le (by norm_num)
    _ ≤ 2000 := by norm_num

/-- Layer 1 (ours): the degree bound at 2000 from the base estimates and the derivation lemmas.

Hypotheses, in plain words (all release statements; constants are the release's):
* `gauss`: `E[Z⁴] = 3` for a standard Gaussian `Z`.
* `inl C`: the Gaussian truncation estimate holds with any `C ≥ (3 + 4√E[Z⁴])π`.
* `boxLog C`: the two-filtration box estimate `primesLog y z ≥ −C R log(2R/δ)` with any `C ≥ 96`.
* `logDeg90`: `LogDegCondition 90` (lower bound on the degree of the section spaces, plus the prime error δ_P).
* `logSupp90`: `LogCondition_6 90` (the same with the ν-twisted degree).
* `star200`: `PrimesIsCoprimeCondition 200`.
* `poly160`: the row-polynomial defect bound with constant `160`.
* `evalPrimes C`: `EvalPrimesCondition` with any `C ≥ 90`.
* the six derivation lemmas `box→subgroupEquiv`, `logDeg→mass`, `logDeg→primesLog3`, `(logSupp, star)→coprimeLog`,
  `(logSupp, star)→coprimeSupp`, `(star, logSupp, poly)→monomial`, each with its linear threshold. -/
theorem degreeBound_of_estimates
    (gauss : gaussianRealInProof = 3)
    (inl : ∀ C : ℝ, (3 + 4 * √gaussianRealInProof) * Real.pi ≤ C → d.InlBoundCondition C)
    (boxLog : ∀ C : ℝ, 96 ≤ C → d.LogPrimesLogCondition C)
    (logDeg90 : d.LogDegCondition 90) (logSupp90 : d.LogCondition_6 90) (star200 : d.PrimesIsCoprimeCondition 200)
    (poly160 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.IsFiniteStepGenerated z → BinaryForms.IsIntegerStepWithin z R → 1 ≤ |x| →
      d.rationalMapDegreeDefect (ArithmeticGaussianGeometry.subInProof_37 z R) (matrixInProof_110 x R) ≤
        z.firstMoment * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R))
    (evalPrimes : ∀ C : ℝ, 90 ≤ C → d.EvalPrimesCondition C)
    (toSubgroupEquiv : ∀ {C₀ C : ℝ}, d.LogPrimesLogCondition C₀ → 0 ≤ C₀ → 18 * C₀ + 33 ≤ C →
      d.SubgroupEquivPrimesCondition C)
    (toMass : ∀ {C₀ C : ℝ}, 0 ≤ C₀ → d.LogDegCondition C₀ → 16 * C₀ + 416 ≤ C → d.IsCoprimeMassCondition C)
    (toPrimesLog3 : ∀ {C₀ C : ℝ}, d.LogDegCondition C₀ → C₀ + 96 ≤ C → d.PrimesLogCondition_3 C)
    (toCoprimeLog : ∀ {C₁ C₂ C : ℝ}, d.LogCondition_6 C₁ → 0 ≤ C₁ → d.PrimesIsCoprimeCondition C₂ → 0 ≤ C₂ →
      8 * C₁ + C₂ ≤ C → d.IsCoprimeLogCondition C)
    (toCoprimeSupp : ∀ {C₁ C₂ C : ℝ}, d.LogCondition_6 C₁ → 0 ≤ C₁ → d.PrimesIsCoprimeCondition C₂ → 0 ≤ C₂ →
      4 * C₁ + C₂ + 10 ≤ C → d.IsCoprimeSuppCondition C)
    (toMonomial : ∀ {C₁ C₂ C₃ C : ℝ}, d.PrimesIsCoprimeCondition C₁ → 0 ≤ C₁ → d.LogCondition_6 C₂ → 0 ≤ C₂ →
      0 ≤ C₃ →
      (∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.IsFiniteStepGenerated z → BinaryForms.IsIntegerStepWithin z R → 1 ≤ |x| →
        d.rationalMapDegreeDefect (ArithmeticGaussianGeometry.subInProof_37 z R) (matrixInProof_110 x R) ≤
          z.firstMoment * Real.log |(x : ℝ)| + C₃ * R ^ 2 * Real.log (2 * R)) →
      C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C → d.SupportMonomialDataCondition C) :
    d.NumberFieldAlgebraMapCondition 2000 := by
  refine assemble d (by norm_num) (inl _ ?_) (boxLog _ (by norm_num))
    (toSubgroupEquiv (boxLog 96 le_rfl) (by norm_num) (by norm_num))
    (toCoprimeLog logSupp90 (by norm_num) star200 (by norm_num) (by norm_num))
    (toCoprimeSupp logSupp90 (by norm_num) star200 (by norm_num) (by norm_num))
    (evalPrimes _ (by norm_num))
    (toMass (by norm_num) logDeg90 (by norm_num))
    (toPrimesLog3 logDeg90 (by norm_num))
    (toMonomial star200 (by norm_num) logSupp90 (by norm_num) (by norm_num : (0 : ℝ) ≤ 160) poly160 (by norm_num))
  rw [gauss]
  exact gaussian_cap

/-- The same, fed with the release's lemmas: the imported size of the degree bound. -/
theorem degreeBound_imported : d.NumberFieldAlgebraMapCondition 2000 :=
  degreeBound_of_estimates d gaussianRealIdentity_8 (fun _ h => finInlBound d h) (fun _ h => degLog_3 d h)
    (eNNRealToRealNonneg d le_rfl) (logBound_58 d le_rfl) (mulLeMulOfNonnegRightMulNonneg d le_rfl)
    (fun _ _ _ hfin hz hx => FromColsCardSumTheory.oneLeLog_4 d hfin hz hx)
    (fun _ h => hpSumLeSum d h)
    (fun box h0 hC => fixedSizeLe d box h0 hC) (fun h0 gam hC => massFin d h0 gam hC)
    (fun gam hC => finInProof_7 d gam hC)
    (fun gam h1 star h2 hC => lowGam d gam h1 star h2 hC) (fun gam h1 star h2 hC => dataShare d gam h1 star h2 hC)
    (fun star h1 gam h2 h3 poly hC => finRangeInProof d star h1 gam h2 h3 poly hC)

end OwnAbc.S07Degree

/-! ## Check (counts only; `#audit_ours` lists names) -/

open Lean Meta Elab Command in
/-- Number of repository theorems in the closure (same filter as `#audit_ours`). -/
def OwnAbc.S07Degree.repoThms (env : Environment) (c : Name) : NameSet := Id.run do
  let cl := OwnAbc.Audit.closure env c
  let mut out : NameSet := {}
  for n in cl do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      -- projections of Prop-valued structures are field accessors (vocabulary), not proofs
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
elab "#audit_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let s := OwnAbc.S07Degree.repoThms env c
    logInfo m!"{c}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- Repository theorems reachable from the *statement* of `c` alone (its type's constants): the vocabulary. -/
def OwnAbc.S07Degree.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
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
      -- a structure in the statement brings its fields' types: push the constructors
      if let .inductInfo iv := ci then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  let mut out : NameSet := {}
  for n in seen do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      -- projections of Prop-valued structures are field accessors (vocabulary), not proofs
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
/-- `#audit_proof c`: repository theorems in the closure of `c` that its statement's vocabulary does not already
reach. "Ours" in the strict sense of the brief, corrected for release definitions whose bodies use theorems. -/
elab "#audit_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07Degree.repoThms env c
    let sb := OwnAbc.S07Degree.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 60}"

open Lean Meta Elab Command in
/-- Which projections of a structure occur in the closure of `c`. -/
elab "#fields_read " c:ident s:ident : command => do
  let env ← getEnv
  let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let sn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
  let cl := OwnAbc.Audit.closure env cc
  let some info := getStructureInfo? env sn | throwError "not a structure"
  let mut out : Array String := #[]
  for f in info.fieldNames do
    let pn := sn ++ f
    out := out.push s!"{f}: {if cl.contains pn then "READ" else "-"}"
  let rec_ := cl.contains (sn ++ `rec) || cl.contains (sn ++ `casesOn)
  logInfo m!"{cc} / {sn}: {", ".intercalate out.toList}; rec/casesOn in closure: {rec_}"

#audit_ours OwnAbc.S07Degree.gaussian_cap
#audit_proof OwnAbc.S07Degree.assemble OwnAbc.S07Degree.degreeBound_of_estimates OwnAbc.S07Degree.degreeBound_imported
#audit_count ArithmeticProofFramework.ArakelovDegree.NumberFieldAlgebraMapCondition.mk
-- (counts recorded in audit-output.txt)
-- counts from run 1: degreeBound_imported 2668, degLog_2 2677 (full closures); per-leaf full closures in audit-output.txt
#audit_proof ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.gaussianRealIdentity_8 ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.finInlBound ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.degLog_3 ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.eNNRealToRealNonneg ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.logBound_58 ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.mulLeMulOfNonnegRightMulNonneg ArithmeticProofFramework.FromColsCardSumTheory.oneLeLog_4 ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.hpSumLeSum ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.fixedSizeLe ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.massFin ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.finInProof_7 ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.lowGam ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.dataShare ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.finRangeInProof
-- per-leaf counts: run once, recorded in audit-output.txt (slow)
-- #audit_count ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.gaussianRealIdentity_8 ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.finInlBound ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.degLog_3 ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.eNNRealToRealNonneg ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.logBound_58 ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.mulLeMulOfNonnegRightMulNonneg ArithmeticProofFramework.FromColsCardSumTheory.oneLeLog_4 ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.hpSumLeSum ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.fixedSizeLe ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.massFin ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.finInProof_7 ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.lowGam ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.dataShare ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.finRangeInProof
#print axioms OwnAbc.S07Degree.degreeBound_of_estimates
#print axioms OwnAbc.S07Degree.degreeBound_imported
