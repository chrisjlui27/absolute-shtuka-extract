import OwnAbc.Audit
import P.AbcPolynomialMethod.GradedOperatorSlices.PrimeConditionDepCoeff

/-!
# Step 7c. The digit-model pinch, assembled from its inputs

Status: **ours** (`pinch_of_inputs`), every input an explicit hypothesis. Release analogue:
`Arithmetic.AbcPolynomialMethod.signIdentityScale` (applied in `primeConditionDepCoeff`, which is
`AbsoluteShtuka.Proof.digitModelPinch`).

Plain math (memo §B.1). Fix the size package `scale` (`DistBoundCondition`: `80b ≤ Δ`, `2bΔ = eN`, …).
For an arbitrary package `S` (Witt cells `X`, Artin–Hasse elements `E` with duality, operator model `Z` with lift `L`):
1. (SL) the lift sandwiches the ideal part between two weight boxes (`signIdentity scale`);
2. (CL) polynomial-side atoms lie below lifted atoms, with relative rank `≤ (18b/5 + 3/4)/σ` (`isOpenMemTarget …`);
3. (Wd) the same for every formula, error `w(K)·5b/σ` (`word …`);
4. (Box) the Gaussian box mass `m₀ − (3/2)b/σ` survives the kernel (`kernel scale (box scale) (block scale len)`);
5. (Kill) a polynomial that kills a low box kills it coordinatewise (`hValueEqZero_4 scale (SL)`);
6. upper pinch `rel ≤ 5b/σ` from (Sh), (Len), (SL), (CL), (Wd) and interpolation Π (`upper …`);
7. lower pinch `rel ≥ m₀ − (w+1)5b/σ` from (Res), (Box), (Kill) and the rest (`lower …`);
8. the package exists at every prime `p ≥ σ³` (cells, trace, lift data: `submoduleIdentity subInProof trace`, `cells`),
   and the glue turns 6–7 into `F·rel ≤ 1/k` and `F·rel ≥ 1` (`glue`).
-/

/-! Refined audit (ours, this folder only): the release theorems that the **proof** of `c` adds, i.e. those in the
closure of `c` that are neither in the closure of the constants of its statement (its vocabulary: release definitions
and instances carry proofs of their own) nor projections of Prop-valued structure fields (field access on a
hypothesis). `raw` is the count of `#audit_ours`. -/
section RefinedAudit
open Lean Meta Elab Command
partial def closureFrom (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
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
  return seen
elab "#audit_proof " id:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some ci := env.find? c | throwError "unknown"
  let full := closureFrom env #[c]
  let voc := closureFrom env ci.type.getUsedConstants
  let mut thms : Array Name := #[]
  let mut projs : Nat := 0
  let mut raw : Nat := 0
  for n in full do
    let some idx := env.getModuleIdxFor? n | continue
    unless OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! do continue
    let some (.thmInfo _) := env.find? n | continue
    if n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
      (match n with | .str _ s => s.startsWith "eq_" | _ => false) then continue
    raw := raw + 1
    if voc.contains n then continue
    let pre := n.getPrefix
    if (getStructureInfo? env pre).isSome && ((getStructureInfo? env pre).get!.fieldNames.contains n.getString!.toName) then
      projs := projs + 1; continue
    thms := thms.push n
  let shown := if thms.size ≤ 60 then m!"{thms.qsort (·.toString < ·.toString) |>.toList}" else m!"(list omitted)"
  logInfo m!"{c}: raw repository theorems {raw}; proof-added release theorems {thms.size} (field projections {projs}): {shown}"
end RefinedAudit

set_option autoImplicit false
noncomputable section

namespace OwnAbc.S07Pinch
open Arithmetic.AbcPolynomialMethod

/-- **The digit-model pinch from its 24 inputs** (ours: the order of the argument above). -/
theorem pinch_of_inputs
    (blocksExist : PrimeNeZeroCondition_81) (liftData : PrimeCondition_35) (traceCells : PrimeCellCondition)
    (packageAtTop : PrimeConditionLiftConditionCondition) (artinHasseCells : PrimeDepCondition_33)
    (shiftRule : AddSubmonoidPderivCondition) (coordinates : PrimeDepCondition_32) (liftLen : PrimeSubCondition)
    (sizes : DistBoundCondition) (gaussTail : RealDepCondition) (boxMass : LiftConditionCondition_28)
    (sandwich : LiftConditionCondition_27) (atomLift : LiftConditionCondition_23) (formulaLift : LiftConditionCondition_29)
    (kernelTail : LiftConditionCondition_6) (boxKernel : LiftCondition_5) (killing : ArithmeticCondition_420)
    (interpolation : PrimeDepCondition_34) (upperPinch : DepConditionHeightTransferCondition)
    (lowerPinch : ArithmeticCondition_35) (localInverse : PrimeDepCondition_35) (congruence : PrimeDepCondition_23)
    (sizeArith : DepCardCondition_4) (glue : ArithmeticCondition_53) : DepCardCondition logSqrtLog := by
  -- 1.–5. the package facts, for every package
  have SL : SubmoduleMatrixLiftCondition := sandwich sizes
  have CL : CardIdentityLiftCondition := atomLift sizes shiftRule liftLen gaussTail SL
  have Wd : SubmoduleForAllDataCondition_3 := formulaLift sizes liftLen SL CL
  have Box : DepBoxCondition := boxKernel sizes (boxMass sizes) (kernelTail sizes liftLen)
  have Kill : DepSubmoduleCondition_3 := killing sizes SL
  -- 6.–7. the two pinches, for every package
  have U : PrimesSubCondition_2 := upperPinch sizes shiftRule liftLen SL CL Wd interpolation
  have Lo : SpaceAnalyticOnNhdCondition := lowerPinch sizes shiftRule liftLen SL coordinates CL Wd Box Kill
  -- 8. existence of the package at every large prime, and the glue
  have P : PrimeAtTopCondition := packageAtTop liftData traceCells
  have G := @glue sizes blocksExist P artinHasseCells U Lo localInverse congruence sizeArith
  assumption

end OwnAbc.S07Pinch

namespace OwnAbc.S07Pinch.Check
open Arithmetic.AbcPolynomialMethod

/-- Our assembly applied to the release's 24 inputs: the imported size of the pinch. -/
theorem pinch_imported : DepCardCondition logSqrtLog :=
  OwnAbc.S07Pinch.pinch_of_inputs prodIdentityStep_2 primeCondition_11 measurableSetSubring_7 traceFilterUpwards
    depLiftIdentity depMvPolynomial_4 depCoeff_3 subRel_2 arithmeticInProof_251 toNNRealHVdef scaleDep_2 scaleDep
    shiftLen lenSignIdentity scaleLen boxBlock scaleSignIdentity depLinearMap_2 hdistLog scaleLen_2 depUniv_5
    depConstantTuple depSqrtLog hzeroDepDepHcont

end OwnAbc.S07Pinch.Check

#audit_proof OwnAbc.S07Pinch.pinch_of_inputs
#audit_proof OwnAbc.S07Pinch.Check.pinch_imported
#audit_proof Arithmetic.AbcPolynomialMethod.primeConditionDepCoeff
#audit_proof Arithmetic.AbcPolynomialMethod.prodIdentityStep_2
#audit_proof Arithmetic.AbcPolynomialMethod.primeCondition_11
#audit_proof Arithmetic.AbcPolynomialMethod.measurableSetSubring_7
#audit_proof Arithmetic.AbcPolynomialMethod.traceFilterUpwards
#audit_proof Arithmetic.AbcPolynomialMethod.depLiftIdentity
#audit_proof Arithmetic.AbcPolynomialMethod.depMvPolynomial_4
#audit_proof Arithmetic.AbcPolynomialMethod.depCoeff_3
#audit_proof Arithmetic.AbcPolynomialMethod.subRel_2
#audit_proof Arithmetic.AbcPolynomialMethod.arithmeticInProof_251
#audit_proof Arithmetic.AbcPolynomialMethod.toNNRealHVdef
#audit_proof Arithmetic.AbcPolynomialMethod.scaleDep_2
#audit_proof Arithmetic.AbcPolynomialMethod.scaleDep
#audit_proof Arithmetic.AbcPolynomialMethod.shiftLen
#audit_proof Arithmetic.AbcPolynomialMethod.lenSignIdentity
#audit_proof Arithmetic.AbcPolynomialMethod.scaleLen
#audit_proof Arithmetic.AbcPolynomialMethod.boxBlock
#audit_proof Arithmetic.AbcPolynomialMethod.scaleSignIdentity
#audit_proof Arithmetic.AbcPolynomialMethod.depLinearMap_2
#audit_proof Arithmetic.AbcPolynomialMethod.hdistLog
#audit_proof Arithmetic.AbcPolynomialMethod.scaleLen_2
#audit_proof Arithmetic.AbcPolynomialMethod.depUniv_5
#audit_proof Arithmetic.AbcPolynomialMethod.depConstantTuple
#audit_proof Arithmetic.AbcPolynomialMethod.depSqrtLog
#audit_proof Arithmetic.AbcPolynomialMethod.hzeroDepDepHcont
#print axioms OwnAbc.S07Pinch.pinch_of_inputs
#print axioms OwnAbc.S07Pinch.Check.pinch_imported
