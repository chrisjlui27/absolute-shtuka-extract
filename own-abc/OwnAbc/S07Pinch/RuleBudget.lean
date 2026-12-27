import OwnAbc.Audit
import P.AbcPolynomialMethod.TowerConstants.Rules

/-!
# Step 7c→7d. From the digit-model pinch and a good-prime rule to a rule-system budget

Status: **ours** (`ruleBudget_of_pinch`), with the two step-7 inputs as explicit hypotheses:
the digit-model pinch `DepCardCondition logSqrtLog` and a good-prime selection rule `MaxIdentityOrderReductionCondition L`.
Release analogue: `Arithmetic.AbcPolynomialMethod.cardLeSelfPow` (= `AbsoluteShtuka.Proof.ruleBudget_of_goodPrimes`).

Plain math (memo §B.2).  Put `e = 1/E ≤ 1/4`, `F = logSqrtLog c n E` and `m = (k+1)F²`.
1. *Shrink.*  Every atom is moved inwards: `θ ↦ (1-e)θ - e` on vanishing atoms, `γ ↦ (1-e)γ + e` on height atoms,
   and the weights `g ↦ (1-e)g`.  The shrunk rule system is again well formed (`shrinkSystem_wf`), has the same
   formula sizes (`size_shrink`) and the same admissible data (`adm_shrink`).
2. *Good prime.*  The selection rule applied to the shrunk system at scale `m` gives `q`, then `p, σ` with
   `m ≤ σ`, `σ³ ≤ p` and the rules-sum inequality for `rel` with slack `1/m`.
3. *Pinch.*  With `N = (1-e)·s.N·σ` the pinch gives the length `len = F·rel(shrunk ·, shrunk ·)` with its
   nonnegativity, triangle, meet, upper and lower pinches (`PrimesSubNormFinrankData`).
4. *Transfer of the rules sum* (`rulesSum_transfer`).  Multiply the shrunk inequality by `F`; the shrunk excess is
   `(1-e)(A-γ) - e ≥ (1-e)(A-γ-2e)` since `e ≤ 1/2`, and `F/m = 1/((k+1)F) ≤ (1-e)/k` since `F ≥ 4`; divide by `1-e`.
5. *Sizes.* `k < p`, `k ≤ N` (from `F·s.N ≥ 1`, `(k+1)F² ≤ σ`, `F ≥ 4`) and `N³ ≤ σ³ ≤ p`.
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

open Arithmetic Arithmetic.AbcPolynomialMethod Arithmetic.E
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

section Formulas
variable {ι V : Type}

/-- Mapping atoms does not change the number of atoms of a formula. -/
theorem count_map {α β : Type} (f : α → β) (x : submoduleInProof_6 α) :
    subalgebraMvPolynomial_2 (x.map f) = subalgebraMvPolynomial_2 x := by
  induction x with
  | atom a => rfl
  | sup x y hx hy =>
    show subalgebraMvPolynomial_2 (x.map f) + subalgebraMvPolynomial_2 (y.map f) = _
    rw [hx, hy]; rfl
  | inf x y hx hy =>
    show subalgebraMvPolynomial_2 (x.map f) + subalgebraMvPolynomial_2 (y.map f) = _
    rw [hx, hy]; rfl

/-- A property of all atoms passes to the mapped formula if it passes atomwise. -/
theorem forAll_map {α β : Type} (f : α → β) {q : α → Prop} {q' : β → Prop} (h : ∀ a, q a → q' (f a))
    {x : submoduleInProof_6 α} (hx : x.ForAllDataInProof q) : (x.map f).ForAllDataInProof q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ihx ihy => exact ⟨ihx hx.1, ihy hx.2⟩
  | inf x y ihx ihy => exact ⟨ihx hx.1, ihy hx.2⟩

/-- Two properties of all atoms combine. -/
theorem forAll_and {α : Type} {q q' : α → Prop} {x : submoduleInProof_6 α} (h : x.ForAllDataInProof q)
    (h' : x.ForAllDataInProof q') : x.ForAllDataInProof fun a => q a ∧ q' a := by
  induction x with
  | atom a => exact ⟨h, h'⟩
  | sup x y ihx ihy => exact ⟨ihx h.1 h'.1, ihy h.2 h'.2⟩
  | inf x y ihx ihy => exact ⟨ihx h.1 h'.1, ihy h.2 h'.2⟩

/-- The shrunk rule: atoms moved inwards by `e`, weights scaled by `1 - e`. -/
def shrinkRule (e : ℝ) (r : SubmoduleAtomRulesData ι V) : SubmoduleAtomRulesData ι V :=
  { r with
    θ := (1 - e) * r.θ - e
    γ := (1 - e) * r.γ + e
    pl := r.pl.map fun f => ⟨f.ϖ, (1 - e) * f.g, f.P.map (maxIdentitySubmodule e)⟩ }

/-- The formula `K` of a shrunk rule is the shrunk formula `K`. -/
theorem K_shrink (e : ℝ) (o : V) (r : SubmoduleAtomRulesData ι V) :
    (shrinkRule e r).K o = (r.K o).map (maxIdentitySubmodule e) := by
  unfold SubmoduleAtomRulesData.K shrinkRule submoduleInProof_6.submoduleInProof_45
  simp only
  generalize r.pl = l
  induction l with
  | nil => rfl
  | cons f l ih =>
    simp only [List.map_cons, List.foldr_cons]
    show submoduleInProof_6.sup _ _ = submoduleInProof_6.sup _ _
    rw [ih]
    congr 2
    show _ = submoduleInProof_6.atom (IhCases.t o {f.ϖ} ((1 - e) * (f.g + r.θ) - e))
    rw [show (1 - e) * (f.g + r.θ) - e = (1 - e) * f.g + ((1 - e) * r.θ - e) by ring]
end Formulas

/-- The shrunk rule system. -/
@[reducible] def shrinkSystem (e : ℝ) (T : FinDecDepRulesData) : FinDecDepRulesData :=
  { T with rules := T.rules.map (shrinkRule e) }

section Shrink
variable {T : FinDecDepRulesData} {maxIdentity : T.V → ℝ} {e : ℝ}

theorem shrink_bounds {θ k : ℝ} (he : 0 ≤ e) (he4 : e ≤ 1 / 4) (h : 2 * e ≤ θ) (h' : θ ≤ k) :
    0 ≤ (1 - e) * θ - e ∧ (1 - e) * θ - e ≤ k := ⟨by nlinarith, by nlinarith⟩

/-- Step 1: the shrunk system is well formed. -/
theorem shrinkSystem_wf (wf : T.ArithmeticBoundConditionCondition) (he : 0 ≤ e) (he4 : e ≤ 1 / 4)
    (sp : RulesMaxIdentityCondition T maxIdentity e) : (shrinkSystem e T).ArithmeticBoundConditionCondition := by
  refine ⟨wf.card, wf.ne, wf.dep, wf.tau, wf.zero, ?_, ?_⟩
  · have : ((T.rules.map (shrinkRule e)).map fun r => subalgebraMvPolynomial_2 (r.K T.o)) =
        T.rules.map fun r => subalgebraMvPolynomial_2 (r.K T.o) := by
      rw [List.map_map]
      refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp, K_shrink, count_map]
    simpa only [shrinkSystem, this] using wf.size
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃⟩ := wf.rule r hr
    obtain ⟨-, -, s₁, s₂⟩ := sp r hr
    have hk1 : (1 : ℝ) ≤ T.k := by exact_mod_cast wf.card.2.2
    refine ⟨⟨h₁.1, shrink_bounds he he4 s₁ h₁.2.2⟩, ?_, ?_⟩
    · show ((shrinkRule e r).K T.o).ForAllDataInProof _
      rw [K_shrink]
      refine forAll_map _ (q := fun a => (a.SubringLamCondition T.k ∧ a.subalgebraInProof T.small) ∧
        maxIdentitySubmodule_2 (2 * e) a) (fun a ha => ?_) (forAll_and h₂ s₂)
      cases a with
      | t z S θ => exact ⟨⟨ha.1.1.1, shrink_bounds he he4 ha.2 ha.1.1.2.2⟩, ha.1.2⟩
      | c ω γ =>
        obtain ⟨⟨⟨c₁, c₂, c₃, c₄⟩, -⟩, -⟩ := ha
        exact ⟨⟨c₁, c₂, by nlinarith, by nlinarith⟩, trivial⟩
    · intro f' hf'
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
      exact ⟨(h₃ f hf).1, mul_nonneg (by linarith) (h₃ f hf).2⟩

/-- Step 1: admissible data for the system are admissible for the shrunk system. -/
theorem adm_shrink {Q q : ℕ} {J : ℝ} {y : T.V → T.ι → ℤ} {a : T.V → T.ι → ℕ} (h : AdmLogSmallRulesData T Q J q y a) :
    AdmLogSmallRulesData (shrinkSystem e T) Q J q y a := by
  refine ⟨h.zero, h.adm, h.small, ?_, ?_⟩
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact h.wt r hr
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨fun f' hf' => ?_, List.pairwise_map.2 (h.mvPolynomialIffValuation r hr).2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    exact (h.mvPolynomialIffValuation r hr).1 f hf

/-- Step 4: the rules-sum inequality of the shrunk system, measured by `len`, gives the rules-sum inequality of
the system measured by `F · len ∘ shrink`, with the excess lowered by `2e` and slack `η'` once `F η ≤ (1-e) η'`. -/
theorem rulesSum_transfer {len : submoduleInProof_6 (IhCases T.ι T.V) → submoduleInProof_6 (IhCases T.ι T.V) → ℝ}
    {dp : T.V → T.ι → ℝ} {F η η' : ℝ} (he : 0 ≤ e) (he4 : e ≤ 1 / 4) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x' : submoduleInProof_6 (IhCases T.ι T.V), 0 ≤ F * len (x.map (maxIdentitySubmodule e)) (x'.map (maxIdentitySubmodule e)))
    (h : RulesSumCondition_3 (shrinkSystem e T) (fun v => (1 - e) * maxIdentity v - e) len dp 0 η) :
    RulesSumCondition_3 T maxIdentity
      (fun x x' => F * len (x.map (maxIdentitySubmodule e)) (x'.map (maxIdentitySubmodule e))) dp (2 * e) η' := by
  intro r hr
  have h₀ := h (shrinkRule e r) (List.mem_map.2 ⟨r, hr, rfl⟩)
  -- the shrunk source atom and formula are the maps of the original ones
  have hS : srcStrictBound (fun v => (1 - e) * maxIdentity v - e) (shrinkRule e r) =
      (srcStrictBound maxIdentity r).map (maxIdentitySubmodule e) := rfl
  rw [hS, K_shrink] at h₀
  set S' := (srcStrictBound maxIdentity r).map (maxIdentitySubmodule e)
  set X := len S' ((r.K T.o).map (maxIdentitySubmodule e))
  set A := (r.pl.map fun f => dp r.z f.ϖ * f.g).sum
  set R := (r.pl.map fun f => dp r.z f.ϖ * f.g *
    (F * len S' (f.P.map (maxIdentitySubmodule e)) + F * len S' (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum
  have hA : ((shrinkRule e r).pl.map fun f => dp (shrinkRule e r).z f.ϖ * f.g).sum = (1 - e) * A := by
    simp only [shrinkRule, A, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp]; ring
  have hR : F * ((shrinkRule e r).pl.map fun f => dp (shrinkRule e r).z f.ϖ * f.g *
      (len S' f.P + len S' (.atom (.t (shrinkRule e r).z {f.ϖ} (shrinkRule e r).θ)))).sum = (1 - e) * R := by
    simp only [shrinkRule, R, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp]; ring
  have hX : 0 ≤ F * X := pos _ _
  have h₁ := mul_le_mul_of_nonneg_left h₀ hF
  simp only [hA] at h₁
  rw [mul_add, hR] at h₁
  -- `h₁ : F * (((1-e)A - ((1-e)γ+e) - 0) * X) ≤ (1-e) R + F η`
  have goal' : (1 - e) * ((A - r.γ - 2 * e) * (F * X)) ≤ (1 - e) * (R + η') := by
    have hγ : (shrinkRule e r).γ = (1 - e) * r.γ + e := rfl
    rw [hγ] at h₁
    have key : (1 - e) * (A - r.γ - 2 * e) ≤ (1 - e) * A - ((1 - e) * r.γ + e) - 0 := by nlinarith
    calc (1 - e) * ((A - r.γ - 2 * e) * (F * X)) = ((1 - e) * (A - r.γ - 2 * e)) * (F * X) := by ring
      _ ≤ ((1 - e) * A - ((1 - e) * r.γ + e) - 0) * (F * X) := mul_le_mul_of_nonneg_right key hX
      _ = F * (((1 - e) * A - ((1 - e) * r.γ + e) - 0) * X) := by ring
      _ ≤ (1 - e) * R + F * η := h₁
      _ ≤ (1 - e) * (R + η') := by linarith
  have h1e : 0 < 1 - e := by linarith
  have := le_of_mul_le_mul_left goal' h1e
  exact this
end Shrink

/-- **Rule-system budget from the pinch and a good-prime rule** (ours). -/
theorem ruleBudget_of_pinch (hD : DepCardCondition logSqrtLog) (L : ℕ → ℕ → ℕ)
    (hL : MaxIdentityOrderReductionCondition L) : CardCondition_10 (constantFamilyComparisonConstant_2 L) := by
  intro T maxIdentity c E wf hτ hc hE sp J hJ M hM hMJ
  obtain ⟨s, hsA, hsε, hsN, hFN, pinch⟩ := hD T.dep T.n c E wf.ne wf.dep hc hE
  unfold constantFamilyComparisonConstant_2 at hJ ⊢
  set F : ℕ := logSqrtLog c T.n E with hFdef
  set m : ℕ := (T.k + 1) * F ^ 2 with hm
  -- `F ≥ 4`: it is a positive multiple of 4
  have hF4 : 4 ≤ F := by
    have hpos : 0 < F := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.cast_zero, zero_mul] at hFN; norm_num at hFN
    exact Nat.le_of_dvd hpos (by rw [hFdef, logSqrtLog]; exact dvd_mul_of_dvd_left (dvd_mul_right 4 _) _)
  have hF4r : (4 : ℝ) ≤ F := by exact_mod_cast hF4
  have hE4 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he_def
  have he0 : 0 ≤ e := by positivity
  have he4 : e ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hE4
  have hk0 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have hmr : (m : ℝ) = (T.k + 1) * F * F := by rw [hm]; push_cast; ring
  have hk00 : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
  have hFm : (F : ℝ) ≤ m := by
    rw [hmr]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by nlinarith : (0 : ℝ) ≤ (T.k + 1) * F - 1)]
  have hkm : (T.k : ℝ) + 1 ≤ m := by
    rw [hmr]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T.k + 1) (by nlinarith : (0 : ℝ) ≤ F * F - 1)]
  have hJ0 : 0 ≤ J := (Nat.cast_nonneg _).trans hJ
  have hsN0 : 0 < s.N := div_pos s.ε_pos s.cartanMatrixPosDef
  -- Step 2: the good prime for the shrunk system at scale `m`
  have hord : AtomRulesTheory.OrderReductionHypotheses (shrinkSystem e T) s m :=
    ⟨shrinkSystem_wf wf he0 he4 sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans hkm),
      hsA.trans hFm, hsε, hsN, hFN.trans (mul_le_mul_of_nonneg_right hFm hsN0.le)⟩
  have hbd : ∀ r ∈ (shrinkSystem e T).rules, 0 ≤ (1 - e) * maxIdentity r.z - e ∧ (1 - e) * maxIdentity r.z - e ≤ (shrinkSystem e T).k := by
    intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact shrink_bounds he0 he4 (sp r hr).1 (sp r hr).2.1
  obtain ⟨q, hq, hqM, hq2, hy⟩ := hL (shrinkSystem e T) (fun v => (1 - e) * maxIdentity v - e) s m J hord hbd hJ M hM
    (hMJ.trans (mul_le_mul_of_nonneg_right (by linarith) hJ0))
  refine ⟨q, hq, hqM, hq2, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, hpqM, hval, hunif, hmσ, hσp, rules⟩ := hy y a (adm_shrink hV)
  have hσ1 : (1 : ℝ) ≤ σ := by linarith
  -- Step 5: sizes
  have hlow : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) hFN
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hmr ▸ hmσ) hsN0.le
  have hhigh : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) hsN
  have hY : (T.k : ℝ) ≤ (1 - e) * ((T.k + 1) * F) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T.k + 1) (by linarith : (0 : ℝ) ≤ (F : ℝ) - 4),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 4 - e) (by positivity : (0 : ℝ) ≤ (T.k + 1) * F)]
  refine ⟨p, hp, (1 - e) * (s.N * σ), hpqM, ?_, hY.trans (mul_le_mul_of_nonneg_left hlow (by linarith)), ?_, fun y' hy' => ?_⟩
  · have : (T.k : ℝ) < p := by
      have h1 : (T.k : ℝ) < m := by linarith
      have h2 : σ ≤ σ ^ 3 := le_self_pow₀ hσ1 (by norm_num)
      linarith
    exact_mod_cast this
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans hσp
  · -- Step 3: the pinch gives `len`; Step 4 transfers the rules sum
    have law := pinch p W ζ σ X y' T.k wf.card.2.2 hval hunif hmσ hσp
    refine ⟨_, law, rulesSum_transfer he0 he4 (by positivity) ?_ law.nonneg (rules y' hy')⟩
    -- `F / m ≤ (1 - e) / k`
    rw [hmr, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hk0]
    have : (T.k : ℝ) * F ≤ (1 - e) * ((T.k + 1) * F * F) := by
      nlinarith [mul_le_mul_of_nonneg_right hY (by linarith : (0 : ℝ) ≤ F)]
    linarith

end OwnAbc.S07Pinch

/-! ## Application to the release's inputs, and audit -/

namespace OwnAbc.S07Pinch.Check
open Arithmetic.AbcPolynomialMethod

/-- Our theorem applied to the imported pinch (statement only; the pinch enters as hypothesis). -/
theorem ruleBudget_of_goodPrimes_ours :
    DepCardCondition logSqrtLog → ∀ L, MaxIdentityOrderReductionCondition L →
      CardCondition_10 (constantFamilyComparisonConstant_2 L) :=
  OwnAbc.S07Pinch.ruleBudget_of_pinch

/-- It is the release's statement `AbcStatementRelativeInequalityAt_3` of `cardLeSelfPow`. -/
example : AbcStatementRelativeInequalityAt_3 := ruleBudget_of_goodPrimes_ours

end OwnAbc.S07Pinch.Check

#audit_ours OwnAbc.S07Pinch.ruleBudget_of_pinch
#audit_ours OwnAbc.S07Pinch.Check.ruleBudget_of_goodPrimes_ours
#audit_ours Arithmetic.AbcPolynomialMethod.cardLeSelfPow
#audit_proof OwnAbc.S07Pinch.ruleBudget_of_pinch
#audit_proof Arithmetic.AbcPolynomialMethod.cardLeSelfPow
#print axioms OwnAbc.S07Pinch.ruleBudget_of_pinch
