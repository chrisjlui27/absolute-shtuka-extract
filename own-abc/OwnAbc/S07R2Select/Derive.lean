import OwnAbc.Audit
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.ArithmeticDataShare2

/-!
# Step 7, round 2, piece 5: the derivation lemma `lowGam` (field `clsInProof`, threshold `8·C₁ + C₂`), ours

Release: `ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.lowGam`
(`LocalDegreesAtPrimes/PrimeWeightedDegrees/ArithmeticDataShare2.lean`). Its statement already takes the two base
estimates (LogSupp `C₁` = `LogCondition_6`, star `C₂` = `PrimesIsCoprimeCondition`) as hypotheses; the 233 release
theorems beyond its vocabulary are bookkeeping (private helpers). `lowGam_of` has the same statement and proof idea.

**Plain math.** For a binary-form datum `E` (total degree `R = sumR`, height `H`) and a coprime point `p`:
1. LogSupp at `e = 2R` with the trivial support `ν = triv`: `−Σ_v D(z_v) − 4C₁(R² log 2H + R² log 2R) ≤ deg(sections 2R)`
   (`gam_at`; `(2R)² log(2H·2R) = 4R²(log 2H + log 2R)`).
2. The star estimate (first clause) with empty prime sets: `deg(sections 2R) + ht p·(|y|² − R²) − C₂R² log 2R ≤ −D(y)`,
   `y` the fibre filtration at `p`.
3. `ht p·|y|² ≥ 0`; if `R = 0` everything is `0`; else `H, R ≥ 1` so `log 2H, log 2R ≤ log(2HR)`.
4. Add: `D(y) ≤ Σ_v D(z_v) + R² ht p + (8C₁ + C₂) R² log(2HR)`.
-/

open scoped NNReal BigOperators
noncomputable section

open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ArakelovDegree ArithmeticGaussianGeometry

namespace OwnAbc.S07R2Select.Derive

theorem logNonneg2 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

section
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k)

theorem entry_le (v : Fin k) (i j : Fin 2) : |E.existsIsUnitFactorial v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.existsIsUnitFactorial v q.1 q.2).natAbs)
      (Finset.mem_univ (i, j))).trans (E.bound v)

theorem one_le_H (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.existsIsUnitFactorial v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((entry_le E v i j).trans (by omega))
  simpa [zero] using E.one v

theorem sumR_cases : E.sumR = 0 ∨ (1 : ℝ) ≤ E.sumR ∧ (1 : ℝ) ≤ E.H := by
  refine E.sumR.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast one_le_H E v⟩

theorem triv_eq (y : A.M.F) : d.suppLog (CharZeroInjectiveCondition.triv A) y = d.D y := by
  simp [suppLog, CharZeroInjectiveCondition.triv]

theorem gam_at {C : ℝ} (h : d.LogCondition_6 C) (ν : CharZeroInjectiveCondition A) :
    -∑ v, d.suppLog ν (E.z v) - 4 * C * (E.sumR ^ 2 * Real.log (2 * E.H) + E.sumR ^ 2 * Real.log (2 * E.sumR)) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases sumR_cases E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

end

/-- **Field `clsInProof` (E4) from LogSupp and star, ours** (release `lowGam`). -/
theorem lowGam_of {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C₁ C₂ C : ℝ} (gam : d.LogCondition_6 C₁)
    (h₁ : 0 ≤ C₁) (star : d.PrimesIsCoprimeCondition C₂) (h₂ : 0 ≤ C₂) (hC : 8 * C₁ + C₂ ≤ C) :
    d.IsCoprimeLogCondition C := by
  intro k E p hc hp
  have low := gam_at d E gam (CharZeroInjectiveCondition.triv A)
  have main := (star E p (CharZeroInjectiveCondition.triv A) (fun _ => ∅) hc hp
      (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs))
      (sq_nonneg (radius (E.ringHomBound (atTopElim p))))
  simp only [padicValIntLog, Finset.sum_empty, mul_zero, Finset.sum_const_zero, triv_eq d] at low main
  rw [← ht] at height
  rcases sumR_cases E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have l1 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.sumR) := Real.log_le_log (by positivity) (by nlinarith)
  have l2 : Real.log (2 * E.sumR) ≤ Real.log (2 * E.H * E.sumR) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.sumR : ℝ)
  linarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left l2 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left l2 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((logNonneg2 E.sumR).trans l2))]

end OwnAbc.S07R2Select.Derive

/-! ## Audit (same definitions as `OwnAbc/S07Degree`; `#audit_proof` = repository theorems beyond the statement's
vocabulary) -/

open Lean Meta Elab Command in
def OwnAbc.S07R2Select.Derive.repoThms (env : Environment) (c : Name) : NameSet := Id.run do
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
def OwnAbc.S07R2Select.Derive.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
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
elab "#audit_proof_D " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R2Select.Derive.repoThms env c
    let sb := OwnAbc.S07R2Select.Derive.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 25}"

#audit_proof_D OwnAbc.S07R2Select.Derive.gam_at
#audit_proof_D OwnAbc.S07R2Select.Derive.lowGam_of
#print axioms OwnAbc.S07R2Select.Derive.lowGam_of
