import OwnAbc.Audit
import P.AbcPolynomialMethod.TowerConstants.ArithmeticPrimeCondition
import P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleRootAckCondition

/-!
# Step 7, round 2, piece 3 (d): the two inputs of the choice of `p`, one layer down

`ChoiceP.lean` proves the choice of `p` (Lemma 7.3.1) as ours from two hypotheses:
(I2) every atom is `(5/Q⁴, 3)`-good (release `IterateClass.levelInProof_8`, 1,986 beyond vocabulary), and
(I3) the frame has a uniform reduction at all window primes (release `LevelLevelData.levelInProof_3`, 1,618).
Both sizes are bundle inflation (`maxConditionCardCondition`, `submoduleConditionLocMeasure`,
`atomExpExpNonpos` are projected for one elementary field each). Here both are ours, one layer down:

* `atomClose_of` (I2): the q-adic lift atom `T_x = g_x · (rep_{s,t}).step(level)` is `(1/Q³², 3)`-good at the exact
  level and `(1/Q³² + 4/Q⁴, 3)`-good at the real level `β·l₅` (rounding error `≤ 2λ/Q⁴`, cost `2δ/λ`), from
  (G) the Gaussian step lemma (release `stepLevelLam`, the anti-concentration of the residue Gaussian) and
  (L) the level condition of the representative (release: `rep_spec` + `LevelCondition.smul/valEMembership/mono`).
* `frame_of` (I3): from (E) the equidistribution theorem `SubmoduleExpCondition_6` (release `oneLePowPos`) and the
  numerics `∑_α 2 exp(n log P_max − z_α) ≤ |σ|·2e^{n r − r₁₅} ≤ Q⁶⁰ e^{n r − r₁₅} ≤ π`.
-/

open scoped NNReal BigOperators
noncomputable section

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic ExplicitBounds
  ExplicitBounds.PrimeLevels
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace OwnAbc.S07R2Select.Atom

theorem mono : PrimesCondition_5 := by
  intro A d n S m m' q q' h hm hq
  obtain ⟨B, hB, hBq⟩ := h
  exact ⟨B, le_trans hB hm, fun P hP hPB => hq P hP (hBq P hP hPB)⟩

section Numerics
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n}

theorem Q100 (h : K.AddBoundPowBoundLevelLamLevelData) : (100 : ℝ) ≤ (K.Q : ℝ) := by
  exact_mod_cast h.hLe_4

theorem Qpow_pos (h : K.AddBoundPowBoundLevelLamLevelData) (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := by
  have := Q100 h; positivity

theorem Qpow_mono (h : K.AddBoundPowBoundLevelLamLevelData) {i j : ℕ} (hij : i ≤ j) :
    (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ (by linarith [Q100 h]) hij

theorem J_pos (h : K.AddBoundPowBoundLevelLamLevelData) : 0 < K.J :=
  lt_of_lt_of_le (Qpow_pos h 60) h.powBoundInProof_9

theorem D0_pos (h : K.AddBoundPowBoundLevelLamLevelData) : 0 < K.D₀ :=
  lt_of_lt_of_le (J_pos h) h.low.2.2.1

theorem mu_nonneg (h : K.AddBoundPowBoundLevelLamLevelData) : 0 ≤ K.μ :=
  le_trans h.lamBinEntropy_2.1 h.lamBinEntropy_2.2.1

theorem lam_pos (h : K.AddBoundPowBoundLevelLamLevelData) : 0 < K.levelLam :=
  lt_of_lt_of_le (Qpow_pos h 60) h.hPowLeLevelLam

/-- `1/Q³² + 2·(2λ/Q⁴)/λ ≤ 5/Q⁴`. -/
theorem atom_numerics (h : K.AddBoundPowBoundLevelLamLevelData) :
    1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.logFinrank_3 4) / K.levelLam ≤ 5 / (K.Q : ℝ) ^ 4 := by
  have hl := lam_pos h
  have h4 := Qpow_pos h 4
  have e : 2 * (2 * K.logFinrank_3 4) / K.levelLam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [show K.logFinrank_3 4 = K.levelLam / (K.Q : ℝ) ^ 4 from rfl]
    field_simp
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le h4 (Qpow_mono h (by norm_num))
  rw [e]
  linarith [show 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 by ring]

end Numerics

section Atom
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}

/-- Monotonicity of goodness (release `HasFDerivAtFderivCondition.mono`, which projects `maxConditionCardCondition`). -/
theorem monoH (h : K.AddBoundPowBoundLevelLamLevelData) {T : A.M.Sub Unit}
    {U : primesSubmodule A n (matrixInProof_2 dep)} {ϱ ϱ' : ℝ} {c c' : ℕ}
    (hT : a.HasFDerivAtFderivCondition T U ϱ c) (hle : ϱ ≤ ϱ') (hc : c ≤ c') :
    a.HasFDerivAtFderivCondition T U ϱ' c' := by
  obtain ⟨h1, h2, h3⟩ := hT
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hc' (D0_pos h).le),
    mono K.level _ _ _ _ h3 (mul_le_mul_of_nonneg_right hc' (mu_nonneg h))
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hle⟩⟩

/-- **(I2) atom closeness, ours** (release `IterateClass.levelInProof_8`). Inputs: (G) the Gaussian step lemma at the
atom's frame and weight (release `stepLevelLam` with `N = c = 1`), (L) the level condition of `g_x · rep_{s,t}`. -/
theorem atomClose_of (h : K.AddBoundPowBoundLevelLamLevelData) (V : a.IterateClass)
    (x : G.DepTightData dep (ι → ℤ))
    (hG : ∀ (y : A.M.F) (l : ℤ) (b δ : ℝ),
      K.LevelCondition (G.finrankIdentity dep x.y a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep x.s x.t) y
        ((1 : ℕ) * K.logFinrank_3 52) 90 1 → |(l : ℝ) / ((1 : ℕ) : ℝ) - b| ≤ δ →
      a.HasFDerivAtFderivCondition (y.step l) (a.primesSubmoduleMatrix x.y x.s x.t b)
        (1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.levelLam) (1 + 2))
    (hL : K.LevelCondition (G.finrankIdentity dep x.y a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep x.s x.t)
      (a.move x.y • V.rep x.s x.t) ((1 : ℕ) * K.logFinrank_3 52) 90 1) :
    a.HasFDerivAtFderivCondition (V.subInProof_29 x) (V.primesSubmoduleMatrix_2 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      a.HasFDerivAtFderivCondition (V.subInProof_29 x)
        (a.primesSubmoduleMatrix x.y x.s x.t (x.β * K.levelInProof_5)) (5 / (K.Q : ℝ) ^ 4) 3 := by
  have hb := V.hLevelBound x.s x.t x.β
  constructor
  · have h0 := hG _ (V.level x.s x.t x.β) (V.level x.s x.t x.β) 0 hL (by simp)
    exact monoH h h0 (by simp) le_rfl
  · have hl : |((V.level x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.levelInProof_5| ≤
        2 * K.logFinrank_3 4 := by
      rw [Nat.cast_one, div_one, abs_le]
      constructor <;> linarith [hb.1, hb.2]
    exact monoH h (hG _ _ _ _ hL hl) (atom_numerics h) le_rfl

/-- **(I3) the uniform frame, ours** (release `LevelLevelData.levelInProof_3`, first conjunct). Input (E): the
equidistribution theorem `SubmoduleExpCondition_6`. -/
theorem frame_of {σ : Type} [Fintype σ] [DecidableEq σ] (h : K.AddBoundPowBoundLevelLamLevelData)
    (hE : SubalgebraDifferentiableOnCondition.SubmoduleExpCondition_6)
    {Z : σ → submoduleInProof_63} {z : σ → ℝ} (hZ : LocMeasureCondition_4 Z z 0)
    (hz : ∀ α, K.realInProof_15 ≤ z α) (hcard : Fintype.card σ ≤ K.Q ^ 15) :
    SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn K.level Z K.π 0 := by
  set e := Real.exp (n * K.level.realInProof_18 - K.realInProof_15)
  have he : 0 < e := Real.exp_pos _
  have hsum : ∑ α, 2 * Real.exp (n * K.level.realInProof_18 - z α) ≤ K.π := calc
    _ ≤ ∑ _α : σ, 2 * e := Finset.sum_le_sum fun α _ =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hz α])) (by norm_num)
    _ = Fintype.card σ * (2 * e) := by simp
    _ ≤ (K.Q : ℝ) ^ 15 * (2 * e) := by
        have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
        gcongr
    _ ≤ (K.Q : ℝ) ^ 60 * e := by
        have h45 : (2 : ℝ) ≤ (K.Q : ℝ) ^ 45 := by
          have := Qpow_mono h (show 1 ≤ 45 by norm_num); rw [pow_one] at this; linarith [Q100 h]
        have : (K.Q : ℝ) ^ 60 = (K.Q : ℝ) ^ 15 * (K.Q : ℝ) ^ 45 := by ring
        rw [this, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h45 he.le) (Qpow_pos h 15).le
    _ ≤ K.π := h.arithmeticOrder.2.2
  obtain ⟨B, hB, hW⟩ := hE K.level Z z 0 hZ
  exact ⟨B, hB, fun P hP hPB => (hW P hP hPB).imp fun E hE' =>
    ⟨hE'.1, hE'.2.trans (by linarith)⟩⟩

end Atom

/-! ### Consistency: the release discharges the inputs -/

section Imported
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}

/-- (L) from the lift family: `rep_spec` (level 100 at the frame) moved by `g_x`, re-based to the atom frame. -/
theorem levelCond_imported (h : K.AddBoundPowBoundLevelLamLevelData) (V : a.IterateClass)
    (x : G.DepTightData dep (ι → ℤ)) (hx : a.DepConditionCondition_24 x) :
    K.LevelCondition (G.finrankIdentity dep x.y a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep x.s x.t)
      (a.move x.y • V.rep x.s x.t) ((1 : ℕ) * K.logFinrank_3 52) 90 1 := by
  have hoff := a.imageIdentity_2 x.y hx.1
  have := (((V.rep_spec x.s x.t hx.2.1).2.1.smul h (a.move x.y) a.hElimGt.1).valEMembership (i := 99) h hoff).mono h
    (h.logFinrankBound_2 (by norm_num : 52 ≤ 60)) (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

theorem atomClose_imported (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (V : a.IterateClass) (x : G.DepTightData dep (ι → ℤ)) (hx : a.DepConditionCondition_24 x) :
    a.HasFDerivAtFderivCondition (V.subInProof_29 x) (V.primesSubmoduleMatrix_2 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      a.HasFDerivAtFderivCondition (V.subInProof_29 x)
        (a.primesSubmoduleMatrix x.y x.s x.t (x.β * K.levelInProof_5)) (5 / (K.Q : ℝ) ^ 4) 3 :=
  atomClose_of h V x (fun y l b δ hy hl => a.stepLevelLam h hs 1 1 x.y x.s x.t y l b δ one_pos hx.2 hy hl)
    (levelCond_imported h V x hx)

theorem frame_imported (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) :
    SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn K.level a.frame K.π 0 :=
  frame_of h SubalgebraDifferentiableOnCondition.oneLePowPos a.hElimGt (fun α => (a.size α).2)
    (cardBound_13 h hs).2.2

end Imported

end OwnAbc.S07R2Select.Atom

/-! ## Audit (same definitions as `OwnAbc/S07Degree`; `#audit_proof` = repository theorems beyond the statement's
vocabulary) -/

open Lean Meta Elab Command in
def OwnAbc.S07R2Select.Atom.repoThms (env : Environment) (c : Name) : NameSet := Id.run do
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
def OwnAbc.S07R2Select.Atom.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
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
elab "#audit_proof_Atom " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R2Select.Atom.repoThms env c
    let sb := OwnAbc.S07R2Select.Atom.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 25}"

#audit_ours OwnAbc.S07R2Select.Atom.atom_numerics
#audit_proof_Atom OwnAbc.S07R2Select.Atom.monoH OwnAbc.S07R2Select.Atom.atomClose_of OwnAbc.S07R2Select.Atom.frame_of OwnAbc.S07R2Select.Atom.levelCond_imported OwnAbc.S07R2Select.Atom.atomClose_imported OwnAbc.S07R2Select.Atom.frame_imported ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.stepLevelLam ExplicitBounds.SubalgebraDifferentiableOnCondition.oneLePowPos ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.IterateClass.levelInProof_8 ExplicitBounds.PrimeLevels.LevelLevelData.levelInProof_3
#print axioms OwnAbc.S07R2Select.Atom.atomClose_of
#print axioms OwnAbc.S07R2Select.Atom.frame_of
#print axioms OwnAbc.S07R2Select.Atom.atomClose_imported
#print axioms OwnAbc.S07R2Select.Atom.frame_imported
