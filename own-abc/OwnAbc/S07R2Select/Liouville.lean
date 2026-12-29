import OwnAbc.Audit
import P.GaussianGeometryEstimates.IndependenceAndRenaming.LogLeLevel

/-!
# Step 7, round 2, piece 3 (b): the Liouville estimate at `q` (`logLeLevel`), written by us

Release: `ExplicitBounds.PrimeLevels.logLeLevel`
(`P/GaussianGeometryEstimates/IndependenceAndRenaming/LogLeLevel.lean`), Lemma 7.4.1 of the human proof
(`research/human-proof-6-11/part1-steps-6-7.md` §7.4, with (L2)–(L4) from `addendum-2-I3-L2-L3-L4.md`).

Our `logLeLevel_of` has the release statement, plus the deeper facts as explicit hypotheses, and its proof uses no
release theorem (`#audit_proof`: 0 beyond the statement's vocabulary). The hypotheses are:

* (L1) `PrimesSubCondition_3`: twisted submodularity, `deg_n S + deg_n K + Δ_q(S, K) ≤ deg_n(S+K) + deg_n(S∩K) + 4`
  (Theorem 6.B with the `q`-part moved into the twist). Release proof: `finSummableHSClosed`.
* (L2) `PrimesIntegralIdentityCondition_5`: `|deg_n T − deg_{n'} T| ≤ log q · d(n, n')` (first clause used).
  Release proof: `hnPolynomialLog`.
* (L3) `PrimesSubgroupEquivCondition_4`: `deg_{g·n}(gT) = deg_n T` (second clause used). Release proof: `degLogAct`.
* (P1) Lipschitz pairing `⟨u, y⟩ − ⟨u, y'⟩ ≤ |u| d(y, y')` (`matrixLeDist`, the CAT(0) cone).
* (P2) the two subquotient bounds (`matrixLeMul_2`, `mulLeMatrix_2`).
* (P3) the shift formula `⟨ū, ȳ⟩ = ⟨u, y⟩ − m(u) m(y)` (`matrixIdentity_23`), `m(T̂) = val T` (`matrixIdentityEq`), and
  its equivariant form for `g⁻¹ S` (renaming is an isometry fixing `0` and first moments).
* `|T̂| ≤ 1` (`oneBound_3`, total rank 1), renaming preserves integral points and step generation.

**Plain math (Lemma 7.4.1).** Assume (upper) `deg_p U ≤ J⟨Û, x̄⟩ + u` for `U = S + K, S ∩ K`; (lower)
`deg_Λ U + J⟨Û, x̄⟩ − e_L ≤ deg_p U` for every `U`; (move) `log q · d(g·p, p) ≤ e_g`. Then
`Δ_q(S, K) ≤ J c rel(S, K) − deg_{gΛ} S − deg_Λ K + 4 + 2u + 2e_L + e_g + J (d(gx, x) + 2 d(x, x'))`.

1. (L1) at `p`: `Δ_q ≤ deg_p(S+K) + deg_p(S∩K) − deg_p S − deg_p K + 4`.
2. (upper) bounds the first two terms by `J(⟨(S+K)^,x̄⟩ + ⟨(S∩K)^,x̄⟩) + 2u`.
3. (lower) at `K`: `−deg_p K ≤ −deg_Λ K − J⟨K̂, x̄⟩ + e_L`.
4. (L2)+(move): `−deg_p S ≤ −deg_{g·p} S + e_g`; (L3): `deg_{g·p} S = deg_p(g⁻¹S)`; (lower) at `g⁻¹S`; (L3) again:
   `deg_Λ(g⁻¹S) = deg_{gΛ}(S)`.
5. (L4, the pairing lemma; ours here from P1–P3) `⟨(S+K)^,x̄⟩ + ⟨(S∩K)^,x̄⟩ − ⟨K̂,x̄⟩ − ⟨(g⁻¹S)^,x̄⟩ ≤ c·rel(S,K) + d(gx,x) + 2d(x,x')`:
   shift out the first moments (they cancel by modularity of `val`); first pair by (P2) with `(S+K) ∩ x_c ⊆ K`;
   second pair telescoped through `x'` and `x` with (P1), `|T̂| ≤ 1`, and (P2) at `c = 0` using `S ⊆ x'_0`.
6. Add.
-/

open scoped NNReal
noncomputable section

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ExplicitBounds

namespace OwnAbc.S07R2Select

/-- `rel a b = val (a ⊔ b) − val b` from modularity (ours; release `relEqSub_2`). -/
theorem rel_eq_sub {L : Type*} [Lattice L] [RealValuedLattice L] (a b : L) :
    RealValuedLattice.rel a b = RealValuedLattice.val (a ⊔ b) - RealValuedLattice.val b := by
  unfold RealValuedLattice.rel
  linarith [RealValuedLattice.val_sup_add_val_inf a b]

/-- `g (g⁻¹ S) = S` from the action axioms (ours; release private `sIdentity_38`). -/
theorem act_inv {A : ArithmeticGaussianGeometry} (g : subgroupEquiv) (S : A.M.Sub Unit) :
    PrimesStepTheory.subInProof_99 A g (PrimesStepTheory.subInProof_99 A g⁻¹ S) = S := by
  simp only [PrimesStepTheory.subInProof_99]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

/-- **Lemma 7.4.1 (`logLeLevel`), ours.** Same statement as the release, with (L1)–(L3) and the cone facts
(P1)–(P3) as hypotheses. -/
theorem logLeLevel_of {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)
    -- (L1), (L2), (L3)
    (hL1 : PrimesStepTheory.PrimesSubCondition_3) (hL2 : PrimesStepTheory.PrimesIntegralIdentityCondition_5)
    (hL3 : PrimesStepTheory.PrimesSubgroupEquivCondition_4)
    -- (P1) Lipschitz pairing
    (hP1 : ∀ x y y' : A.M.F, conePairing x y - conePairing x y' ≤ radius x * dist y y')
    -- (P2) subquotient bounds
    (hP2a : ∀ {T K : A.M.Sub Unit} {x : A.M.F} {c : ℝ}, K ≤ T → T ⊓ x.step c ≤ K →
      conePairing (L2Filtration.ofLatticeElement T) x - conePairing (L2Filtration.ofLatticeElement K) x ≤
        c * (RealValuedLattice.val T - RealValuedLattice.val K))
    (hP2b : ∀ {T K : A.M.Sub Unit} {x : A.M.F} {c : ℝ}, K ≤ T → T ≤ x.step c →
      c * (RealValuedLattice.val T - RealValuedLattice.val K) ≤
        conePairing (L2Filtration.ofLatticeElement T) x - conePairing (L2Filtration.ofLatticeElement K) x)
    -- (P3) shift formula, first moment of a one-step filtration, and its equivariant form
    (hP3 : ∀ (T : A.M.Sub Unit) (x : A.M.F),
      conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment =
        conePairing (L2Filtration.ofLatticeElement T) x - RealValuedLattice.val T * x.firstMoment)
    (hP3g : ∀ (g : subgroupEquiv) (S : A.M.Sub Unit) (x : A.M.F),
      conePairing (L2Filtration.ofLatticeElement (PrimesStepTheory.subInProof_99 A g⁻¹ S)).shiftByNegFirstMoment
          x.shiftByNegFirstMoment =
        conePairing (L2Filtration.ofLatticeElement S) (g • x) - RealValuedLattice.val S * x.firstMoment)
    -- `|T̂| ≤ 1`
    (hrad : ∀ T : A.M.Sub Unit, radius (L2Filtration.ofLatticeElement T) ≤ 1)
    -- renaming preserves integral points and step generation
    (hint : ∀ (q : Nat.Primes) (g : subgroupEquiv) (n : A.X q),
      (A.pl q).integralIdentity (g • n) = (A.pl q).integralIdentity n)
    (hstep : ∀ (g : subgroupEquiv) (T : A.M.Sub Unit), A.IsStepGenerated T →
      A.IsStepGenerated (PrimesStepTheory.subInProof_99 A g T))
    -- the release statement
    {J c toFunFinsupp eL eg : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {g : subgroupEquiv} {x x' : A.M.F} {S K : A.M.Sub Unit} (hS : A.IsStepGenerated S)
    (hK : A.IsStepGenerated K)
    (hp : (A.pl q).integralIdentity p = 0) (hJImpl : 0 ≤ J) (hSK : (S ⊔ K) ⊓ x.step c ≤ K)
    (hSLeStep : S ≤ x'.step 0)
    (hU : ∀ T, T = S ⊔ K ∨ T = S ⊓ K → PrimesStepTheory.degLog d q p T ≤
        J * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment
        + toFunFinsupp)
    (hL : ∀ T, PrimesStepTheory.degLog d q Λ T +
        J * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment - eL ≤
        PrimesStepTheory.degLog d q p T)
    (hg : Real.log (q : ℕ) * dist (g • p) p ≤ eg) :
    PrimesStepTheory.logInProof_60 A q S K ≤ J * c * RealValuedLattice.rel S K -
        PrimesStepTheory.degLog d q (g • Λ) S - PrimesStepTheory.degLog d q Λ K + 4 + 2 * toFunFinsupp +
      2 * eL + eg + J * (dist (g • x) x + 2 * dist x x') := by
  have extInProof_4 := act_inv g S
  have hS' : A.IsStepGenerated (PrimesStepTheory.subInProof_99 A g⁻¹ S) := hstep g⁻¹ S hS
  -- step 1: (L1) at p
  have hsup := (hL1 A d q p S K hS hK).2
  -- step 4: (L3) twice
  have h3a := (hL3 A d q g p).2.1 _ hS'
  have h3b := (hL3 A d q g Λ).2.1 _ hS'
  rw [extInProof_4] at h3a h3b
  -- step 4: (L2) and (move)
  have hgp : (A.pl q).integralIdentity (g • p) = 0 := by rw [hint q g p]; exact hp
  have t2 := (abs_le.1 ((hL2 A d q (g • p) p hgp hp).1 S)).2
  -- step 5: the pairing lemma (L4) from (P1)–(P3)
  have hP2 := hP2a (le_sup_right : K ≤ S ⊔ K) hSK
  have hP2' := hP2b (inf_le_left : S ⊓ K ≤ S) hSLeStep
  have n1 := hP1 (L2Filtration.ofLatticeElement S) x' x
  have n2 := hP1 (L2Filtration.ofLatticeElement (S ⊓ K)) x x'
  have n3 := hP1 (L2Filtration.ofLatticeElement S) x (g • x)
  have d1 : radius (L2Filtration.ofLatticeElement S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg (hrad S)
  have d2 : radius (L2Filtration.ofLatticeElement (S ⊓ K)) * dist x x' ≤ dist x x' :=
    mul_le_of_le_one_left dist_nonneg (hrad (S ⊓ K))
  have d3 : radius (L2Filtration.ofLatticeElement S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg (hrad S)
  have hmod : RealValuedLattice.val (S ⊔ K) * x.firstMoment + RealValuedLattice.val (S ⊓ K) * x.firstMoment =
      RealValuedLattice.val S * x.firstMoment + RealValuedLattice.val K * x.firstMoment := by
    rw [← add_mul, ← add_mul, RealValuedLattice.val_sup_add_val_inf]
  have hB : conePairing (L2Filtration.ofLatticeElement (S ⊔ K)).shiftByNegFirstMoment x.shiftByNegFirstMoment +
      conePairing (L2Filtration.ofLatticeElement (S ⊓ K)).shiftByNegFirstMoment x.shiftByNegFirstMoment -
      conePairing (L2Filtration.ofLatticeElement K).shiftByNegFirstMoment x.shiftByNegFirstMoment -
      conePairing (L2Filtration.ofLatticeElement (PrimesStepTheory.subInProof_99 A g⁻¹ S)).shiftByNegFirstMoment
        x.shiftByNegFirstMoment ≤
      c * RealValuedLattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [hP3, hP3, hP3, hP3g, rel_eq_sub S K]
    linarith
  -- step 6: add
  linarith [mul_le_mul_of_nonneg_left hB hJImpl, hU (S ⊔ K) (Or.inl rfl), hU (S ⊓ K) (Or.inr rfl),
    hL K, hL (PrimesStepTheory.subInProof_99 A g⁻¹ S)]

/-- The release lemma, recovered from ours by feeding the release's inputs (a consistency check of the hypotheses:
every hypothesis of `logLeLevel_of` is discharged by a release theorem). -/
theorem logLeLevel_imported {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {J c toFunFinsupp eL eg : ℝ}
    {q : Nat.Primes}
    {Λ p : A.X q} {g : subgroupEquiv} {x x' : A.M.F} {S K : A.M.Sub Unit} (hS : A.IsStepGenerated S)
    (hK : A.IsStepGenerated K)
    (hp : (A.pl q).integralIdentity p = 0) (hJImpl : 0 ≤ J) (hSK : (S ⊔ K) ⊓ x.step c ≤ K)
    (hSLeStep : S ≤ x'.step 0)
    (hU : ∀ T, T = S ⊔ K ∨ T = S ⊓ K → PrimesStepTheory.degLog d q p T ≤
        J * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment
        + toFunFinsupp)
    (hL : ∀ T, PrimesStepTheory.degLog d q Λ T +
        J * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment - eL ≤
        PrimesStepTheory.degLog d q p T)
    (hg : Real.log (q : ℕ) * dist (g • p) p ≤ eg) :
    PrimesStepTheory.logInProof_60 A q S K ≤ J * c * RealValuedLattice.rel S K -
        PrimesStepTheory.degLog d q (g • Λ) S - PrimesStepTheory.degLog d q Λ K + 4 + 2 * toFunFinsupp +
      2 * eL + eg + J * (dist (g • x) x + 2 * dist x x') := by
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  refine logLeLevel_of d PrimesStepTheory.sumCongrMatrixBound.primesInProof_12
    PrimesStepTheory.sumCongrMatrixBound.lipschitz PrimesStepTheory.sumCongrMatrixBound.evalIdentity_25
    (fun x y y' => matrixLeDist x y y') (fun h hc => L2Filtration.matrixLeMul_2 h hc)
    (fun h hc => L2Filtration.mulLeMatrix_2 h hc)
    (fun T x => by rw [L2Filtration.matrixIdentity_23 hm, L2Filtration.matrixIdentityEq])
    (fun g S x => ?_)
    (fun T => ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory.oneBound_3 hm T)
    (fun q g n => (A.integralIdentityIdentity_3 q g n).1)
    (fun g T hT => hT.arithmeticActionImpl g)
    hS hK hp hJImpl hSK hSLeStep hU hL hg
  -- the equivariant shift formula, as in the release proof of `logLeLevel`
  have e1 : ∀ T : A.M.Sub Unit, A.toGaussianGeometry.actFiltration g (L2Filtration.ofLatticeElement T) =
      L2Filtration.ofLatticeElement (PrimesStepTheory.subInProof_99 A g T) := fun T => by
    refine L2Filtration.ext (funext fun a => ?_)
    rw [A.toGaussianGeometry.stepEqAct]
    simp only [L2Filtration.stepEqBot_2]
    split_ifs <;> simp [PrimesStepTheory.subInProof_99]
  have e2 : ∀ y : A.M.F, A.toGaussianGeometry.actFiltration g y.shiftByNegFirstMoment =
      (A.toGaussianGeometry.actFiltration g y).shiftByNegFirstMoment := fun y => by
    change A.toGaussianGeometry.actFiltration g (y.shift (-y.firstMoment)) =
      (A.toGaussianGeometry.actFiltration g y).shift (-(A.toGaussianGeometry.actFiltration g y).firstMoment)
    rw [A.toGaussianGeometry.natAbsIdentity_3, A.toGaussianGeometry.subgroupEquivMatrixEq]
  rw [← A.toGaussianGeometry.matrixIdentity_34 g, e2, e2, e1, act_inv, L2Filtration.matrixIdentity_23 hm,
    L2Filtration.matrixIdentityEq, A.toGaussianGeometry.subgroupEquivMatrixEq]
  rfl

end OwnAbc.S07R2Select

/-! ## Audit (same definitions as `OwnAbc/S07Degree`; `#audit_proof` = repository theorems beyond the statement's
vocabulary) -/

open Lean Meta Elab Command in
def OwnAbc.S07R2Select.Liou.repoThms (env : Environment) (c : Name) : NameSet := Id.run do
  let cl := OwnAbc.Audit.closure env c
  let mut out : NameSet := {}
  for n in cl do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
def OwnAbc.S07R2Select.Liou.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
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
  let mut out : NameSet := {}
  for n in seen do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
elab "#audit_proof_Liou " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R2Select.Liou.repoThms env c
    let sb := OwnAbc.S07R2Select.Liou.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 25}"

#audit_ours OwnAbc.S07R2Select.rel_eq_sub
#audit_proof_Liou OwnAbc.S07R2Select.act_inv OwnAbc.S07R2Select.logLeLevel_of OwnAbc.S07R2Select.logLeLevel_imported ExplicitBounds.PrimeLevels.logLeLevel ExplicitBounds.PrimesStepTheory.finSummableHSClosed ExplicitBounds.PrimesStepTheory.hnPolynomialLog ExplicitBounds.PrimesStepTheory.degLogAct L2Filtration.matrixLeMul_2 L2Filtration.mulLeMatrix_2 RadialMetricAction.matrixLeDist L2Filtration.matrixIdentity_23 ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory.oneBound_3
#print axioms OwnAbc.S07R2Select.logLeLevel_of
#print axioms OwnAbc.S07R2Select.logLeLevel_imported
