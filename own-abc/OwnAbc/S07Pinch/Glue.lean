import OwnAbc.Audit
import P.AbcPolynomialMethod.GradedOperatorSlices.HzeroDepDepHcont

/-!
# Step 7c, one layer down: the pinch glue

Status: **ours** (`glue`), proving the release's `ArithmeticCondition_53` (release: `hzeroDepDepHcont`, whose proof adds
2,276 release theorems to its statement's vocabulary). The imported leaves are explicit hypotheses (see the docstring
of `glue`); the big one is the Witt-vector action on the digit cells, `CardSubMembershipCondition.existsAtTop`.

Plain math (memo §B.6; pinches memo §2 "glue" and §3 "glue", which were [W]).
1. Sizes: `e = 1/E ≤ 1/4`, `s = (n·a, e/(2b))`, `N = s.N`; from `320 b³ n a E² ≤ F` get `5b ≤ F` and `2b·n·a ≤ F e`,
   whence `s.A ≤ F`, `s.ε ≤ 1`, `s.N ≤ 1`, `F·s.N ≥ 1`.
2. At a prime with `(k+1)F² ≤ σ`, `σ³ ≤ p`: `σ ≥ 5`, `p ≥ 125` (so `p ≠ 2`), and the size package holds.
3. The package exists: Witt cells `Y` (blocks), the Witt action with error `c/p^D` for all large `D`, the lift data at
   one `D` in both eventual sets (`c ≤ p^D` absorbed in the `-3` margin), the Artin–Hasse operators `Z`.
4. Bridge: the digit model's atoms are the Witt-cell atoms at the residues `y mod p^n`, which have the same first
   `dep` Witt coordinates as `y`.
5. Upper: the hypothesis of `.upper` gives that of the package's upper pinch after the shrink; `F·5b/σ ≤ F²/σ ≤ 1/k`.
6. Lower: the local inverse writes `G' = Q·H + (G' − Q·H)` with `G' − Q·H` vanishing at `ẑ` to order `2eN` and `Q·H`
   in the `K`-space (congruence transfer), which is `(H)`; then `F·rel ≥ F·m₀ − F(w+1)5b/σ ≥ 2 − 1`.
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
open Filter
open Arithmetic Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure IdealIndRenameBindData CardSubMembershipCondition fIff subalgebraMvPolynomial_2)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (elimInr idealMvPowerSeries submoduleDep_5 wittVector_2 submoduleDep submoduleDep_6 submoduleDep_4 valuationLtOne_2 ev)

section Formulas
variable {ι : Type}

theorem count_map' {α β : Type} (f : α → β) (x : submoduleInProof_6 α) :
    subalgebraMvPolynomial_2 (x.map f) = subalgebraMvPolynomial_2 x := by
  induction x with
  | atom a => rfl
  | sup x y hx hy => show subalgebraMvPolynomial_2 (x.map f) + subalgebraMvPolynomial_2 (y.map f) = _; rw [hx, hy]; rfl
  | inf x y hx hy => show subalgebraMvPolynomial_2 (x.map f) + subalgebraMvPolynomial_2 (y.map f) = _; rw [hx, hy]; rfl

theorem forAll_map' {α β : Type} (f : α → β) {q : α → Prop} {q' : β → Prop} (h : ∀ a, q a → q' (f a))
    {x : submoduleInProof_6 α} (hx : x.ForAllDataInProof q) : (x.map f).ForAllDataInProof q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ihx ihy => exact ⟨ihx hx.1, ihy hx.2⟩
  | inf x y ihx ihy => exact ⟨ihx hx.1, ihy hx.2⟩

/-- Evaluating a mapped formula is evaluating the formula on the composite. -/
theorem eval_map' {α β : Type} {L : Type*} [Lattice L] (f : α → β) (h : β → L) (x : submoduleInProof_6 α) :
    (x.map f).eval h = x.eval (h ∘ f) := by
  induction x with
  | atom a => rfl
  | sup x y hx hy => show (x.map f).eval h ⊔ (y.map f).eval h = _; rw [hx, hy]; rfl
  | inf x y hx hy => show (x.map f).eval h ⊓ (y.map f).eval h = _; rw [hx, hy]; rfl

theorem eval_accCard' {α β : Type} {L : Type*} [Lattice L] (g : α → submoduleInProof_6 β) (h : β → L) (x : submoduleInProof_6 α) :
    (x.accCard g).eval h = x.eval fun a => (g a).eval h := by
  induction x with
  | atom a => rfl
  | sup x y hx hy => show (x.accCard g).eval h ⊔ (y.accCard g).eval h = _; rw [hx, hy]; rfl
  | inf x y hx hy => show (x.accCard g).eval h ⊓ (y.accCard g).eval h = _; rw [hx, hy]; rfl

/-- The shrink commutes with re-pointing the join of vanishing atoms. -/
theorem shrink_join {V V' : Type} (e : ℝ) (g : V → V') (w : V) (ws : List V) (T : Finset ι) (c : ℝ) :
    ((zMod_41 w ws T c).map (maxIdentitySubmodule e)).map (G.pointInProof g) =
      zMod_41 (g w) (ws.map g) T ((1 - e) * c - e) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    simp only [zMod_41, submoduleInProof_6.submoduleInProof_45, List.map_cons, List.foldr_cons] at ih ⊢
    exact congrArg (submoduleInProof_6.sup _) ih
end Formulas

section Spaces
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

theorem le_lt_mono {ω : ι → ℝ} {γ γ' : ℝ} (h : γ < γ') :
    submoduleDep p dep (intermediateFieldAlgebraicClosure p) ω γ ≤ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) ω γ' :=
  fun Q hQ a ha => lt_of_le_of_lt (hQ ha) h

theorem lt_mono {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) ω γ ≤ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) ω γ' :=
  fun Q hQ a ha => lt_of_lt_of_le (hQ ha) h

theorem vanish_anti {y : PrimePowerModules.WittCoordinatePolynomials.Pt p ι (intermediateFieldAlgebraicClosure p)} {ω : ι → ℝ} {θ θ' : ℝ}
    (h : θ' ≤ θ) :
    submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) y ω θ ≤ submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) y ω θ' :=
  fun Q hQ a ha => lt_of_le_of_lt h (hQ ha)

theorem formulaSpace_le [DecidableEq ι] (N N' : ℝ) :
    ∀ x : submoduleInProof_6 (IhCases ι (ι → ℤ)), submoduleSubmodule_4 p dep N N' x ≤ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 N'
  | .atom (.t _ _ _) => inf_le_right
  | .atom (.c _ _) => inf_le_right
  | .sup x _ => inf_le_left.trans (formulaSpace_le N N' x)
  | .inf x y => sup_le (formulaSpace_le N N' x) (formulaSpace_le N N' y)
end Spaces

/-- **The pinch glue** (ours): from the pinches for an arbitrary package and the existence of the package at every
prime `p ≥ σ³`, the size arithmetic gives `F·rel ≤ 1/k` and `F·rel ≥ 1` for the digit model at the scale
`s = (n·a, e/(2b))`. The imported leaves are explicit hypotheses:
* `hAct` — the approximate Witt-vector action on the digit cells (`CardSubMembershipCondition.existsAtTop`): this is
  where the Frobenius identities and the step-function calculus enter (nodes 1–20 of the 21-node path);
* `hAtomT`, `hAtomC` — the digit model's atoms evaluate to the Witt-cell atoms (`depIdentity_7`, `valAlgebraMap`);
* `hModEq`, `hEvTrunc`, `hWittTrunc`, `hVanishTrunc` — integer points and their residues mod `p^n` have the same first
  `dep` Witt coordinates (`zModZMOD`, `evalIdentity_5`, `wittVectorIdentity_5`, `depIdentity_15`);
* `hRel0`, `hRelTri`, `hRelInf` — nonnegativity, triangle and meet inequalities of relative rank. -/
theorem glue
    (hAct : type_of% @PrimePowerModules.WittCellGeometry.CardSubMembershipCondition.existsAtTop)
    (hAtomT : type_of% @G.AtomsMeasurableSetBiInterTheory.depIdentity_7)
    (hAtomC : type_of% @G.AtomsMeasurableSetBiInterTheory.valAlgebraMap)
    (hModEq : type_of% @G.AtomsMeasurableSetBiInterTheory.zModZMOD)
    (hEvTrunc : type_of% @PrimePowerModules.WittCoordinatePolynomials.evalIdentity_5)
    (hWittTrunc : type_of% @PrimePowerModules.WittCoordinatePolynomials.wittVectorIdentity_5)
    (hVanishTrunc : type_of% @G.AtomsMeasurableSetBiInterTheory.depIdentity_15)
    (hRel0 : ∀ {L : Type} [Lattice L] [RealValuedLattice L] (a b : L), 0 ≤ RealValuedLattice.rel a b)
    (hRelTri : ∀ {L : Type} [Lattice L] [RealValuedLattice L] (a b c : L),
      RealValuedLattice.rel a c ≤ RealValuedLattice.rel a b + RealValuedLattice.rel b c)
    (hRelInf : ∀ {L : Type} [Lattice L] [RealValuedLattice L] (a b b' : L),
      RealValuedLattice.rel a (b ⊓ b') ≤ RealValuedLattice.rel a b + RealValuedLattice.rel a b') :
    ArithmeticCondition_53 := by
  intro scale blocksExist packageAtTop cells upper lower unit congruence bound ι _ _ dep n c E hne hdep hc hE
  -- the size constants
  obtain ⟨ha3, hexp, hFm0, hF320⟩ := bound ι dep n c E (sqrtLog (c * n))
    (Fintype.card (elimInr dep)) (logSqrtLog c n E) hne hdep hc hE rfl rfl rfl
  set b : ℝ := (Fintype.card (elimInr dep) : ℝ) with hb
  set a : ℝ := (sqrtLog (c * n) : ℝ) with ha
  set F : ℝ := (logSqrtLog c n E : ℝ) with hF
  have hBne : Nonempty (G.FamElimInrDepNilData dep) := ⟨⟨(hne.some, 0), (hdep hne.some).1⟩⟩
  have hb1 : 1 ≤ Fintype.card (elimInr dep) := Fintype.card_pos_iff.2 hBne
  have hb1r : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hdep hne.some).1.trans_le (hdep hne.some).2
  have hE4 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he
  have he0 : 0 < e := by positivity
  have he4 : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) hE4
  have hna : 0 < (n : ℝ) * a := by positivity
  let s : UltrafilterTendstoAtTopRepData := ⟨n * a, e / (2 * b), hna, by positivity⟩
  have hb3 : b ≤ b ^ 3 := le_self_pow₀ hb1r (by norm_num)
  have hna3 : 3 ≤ (n : ℝ) * a := by nlinarith only [hn1, ha3]
  have hEE : (E : ℝ) ≤ (E : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  -- `5b ≤ F` and `2b·n·a ≤ F·e`, from `320 b³ n a E² ≤ F`
  have h5b : 5 * b ≤ F := by
    have h16 : (16 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith only [hE4]
    have h1 := mul_le_mul hna3 h16 (by norm_num) hna.le
    have hx := mul_le_mul hb3 h1 (by norm_num) (by positivity)
    linarith only [hx, hF320, hb1r]
  have hF1 : 1 ≤ F := by linarith
  have h2bna : 2 * b * (n * a) ≤ F * e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hb3 hEE (by positivity) (by positivity)) hna.le
    have h0 : 0 ≤ (n : ℝ) * a * (b * E) := by positivity
    linarith only [h, h0, hF320]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · show (n : ℝ) * a ≤ F
    linarith only [h2bna, mul_nonneg hna.le (by linarith : 0 ≤ 2 * b - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by linarith : 0 ≤ 1 - e)]
  · show e / (2 * b) ≤ 1
    rw [div_le_one (by positivity)]; linarith
  · show e / (2 * b) / (n * a) ≤ 1
    rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul hna3 hb1r zero_le_one hna.le, he4]
  · show 1 ≤ F * (e / (2 * b) / (n * a))
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith
  intro p _ _ W ζ σ X V y k hk ex hunif hσ hp
  -- the prime is large: `(k+1)F² ≤ σ`, `σ³ ≤ p`
  have hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkFF : (k : ℝ) * F * F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have hFkFF : F ≤ k * F * F := by
    have := mul_le_mul hk1 (le_mul_of_one_le_left (by linarith) hF1 : F ≤ F * F) (by linarith) (by linarith)
    linarith only [this]
  have hσ5 : 5 ≤ σ := by linarith only [hFkFF, hkFF, h5b, hb1r]
  have hσ0 : 0 < σ := by linarith
  have hσbig : 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
    have he2 : e ^ 2 = 1 / (E : ℝ) ^ 2 := by rw [he, div_pow, one_pow]
    rw [he2, div_div_eq_mul_div, div_one]
    linarith only [hF320, hFkFF, hkFF]
  have sizes : PairFilterLogUpdateCommData (Fintype.card (elimInr dep)) n a e σ :=
    ⟨hb1, (hdep hne.some).1.trans_le (hdep hne.some).2, ⟨he0, he4⟩, ⟨ha3, hexp⟩, hσbig⟩
  set P := distBound_6 (Fintype.card (elimInr dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, hcut⟩ := scale _ n a e σ P sizes rfl
  have hp125 : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hσ5 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp125
  have hdn : ∀ l, dep l ≤ n := fun l => (hdep l).2
  have hlt : ∀ β : elimInr dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hdep β.1.1).2
  -- the package: Witt cells, the Witt action at one large digit depth `D`, the lift data, the Artin–Hasse operators
  obtain ⟨blk⟩ := ex.blocks (fIff dep) X hlt hunif
  let d : CardSubMembershipCondition ζ (σ ^ 2) (fIff dep) X := ⟨ex, hlt, hunif, blk⟩
  obtain ⟨Y, hY⟩ := blocksExist p W n ζ (σ ^ 2) (elimInr dep) (fIff dep) X d
  obtain ⟨cAct, hcAct⟩ := hAct d hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (hcAct.and (packageAtTop p (elimInr dep) (fIff dep) W.M (σ ^ 2) Y.toMatrixMvPolynomialMatrixZeroLocus P cAct
      (1 / (4 * σ)) (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, eAH, hdist, hcell⟩ := cells p ι dep
  have hRΔ : 0 ≤ P.R + P.Δ := by
    have hR : P.R = σ ^ 2 := rfl
    rw [hR]; linarith only [sq_nonneg σ, h80, hb1r]
  obtain ⟨Z⟩ := hcell W.M (σ ^ 2) Y.toMatrixMvPolynomialMatrixZeroLocus P D (1 / (4 * σ)) hRΔ (hcut.trans_le hp) M
  let S : PrimeDepDepthDepData p dep n a e σ := ⟨hdep, sizes, hp, W.M, Y, eAH, ⟨π, hdist⟩, Z⟩
  have hPA : P.A = s.A * σ := rfl
  have hPN : P.N = s.N * σ := rfl
  have hPΔ : P.Δ = s.ε * P.N := rfl
  have hN0 : 0 < P.N := by rw [hPN]; exact mul_pos (div_pos s.ε_pos s.cartanMatrixPosDef) hσ0
  -- the digit model's lengths are relative ranks of Witt-cell formulas at the residues of `y` mod `p^n`
  set r : V → ι → ℤ := fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)
  have hbridge : ∀ x : submoduleInProof_6 (IhCases ι V),
      G.subInProof_4 s ζ X σ y x = (x.map (G.pointInProof r)).eval (sizeZMod Y.toMatrixMvPolynomialMatrixZeroLocus P) := by
    intro x
    unfold G.subInProof_4
    rw [eval_accCard', eval_map', hY]
    congr 1
    funext atm
    cases atm with
    | t z T θ => exact hAtomT d hBne hPA hPN hPΔ _ T θ
    | c ω γ => exact hAtomC d hBne hPA hPN hPΔ ω γ
  have hevr : ∀ z : ι → ℤ, ev (intermediateFieldAlgebraicClosure p) dep
      (wittVector_2 p (intermediateFieldAlgebraicClosure p) fun l => (((z l : ZMod (p ^ n))).val : ℤ)) =
      ev (intermediateFieldAlgebraicClosure p) dep (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) := fun z =>
    hEvTrunc fun l => hWittTrunc (hModEq (hdn l) _)
  have hF0 : 0 ≤ F := by linarith
  refine ⟨fun _ _ => mul_nonneg hF0 (hRel0 _ _), fun _ _ _ => ?_, fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hRelTri _ _ _) hF0
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hRelInf _ _ _) hF0
  · -- upper pinch: `F · rel ≤ F · 5b/σ ≤ 1/k`
    intro z w ws T T' a' c' hT hTT' hyp
    rw [hbridge, hbridge, shrink_join]
    have key := upper p ι dep n a e σ S (r z) (r w) (ws.map r) T T' ((1 - e) * (c' - a') - e) ((1 - e) * a' - e)
      hT hTT' (fun Q hQ hv => ?_)
    · rw [show (1 - e) * (c' - a') - e + ((1 - e) * a' - e) + e = (1 - e) * c' - e by ring] at key
      calc F * RealValuedLattice.rel _ _ ≤ F * (5 * b / σ) := mul_le_mul_of_nonneg_left key hF0
        _ ≤ 1 / k := by
          rw [mul_div_assoc', div_le_div_iff₀ hσ0 (by positivity)]
          have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5b hF0) (by linarith : (0 : ℝ) ≤ k)
          linarith only [h5, hkFF]
    · have hQ' : Q ∈ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 ((1 + 3 * e) * ((1 - e) * (s.N * σ))) := by
        refine lt_mono ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le hN0.le) (by linarith : 0 ≤ 1 - 3 * e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine vanish_anti (θ := ((1 - e) * (c' - a') - e) * P.N) ?_ ?_
        · rw [← hPN]
          linarith only [mul_nonneg (mul_nonneg he0.le hN0.le) (by linarith : 0 ≤ 1 - 2 * e)]
        · rw [hVanishTrunc hdn]
          refine hv _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← hevr] at h0
      exact h0
  · -- lower pinch: `F · rel ≥ F·m₀ − F·(w+1)·5b/σ ≥ 2 − 1`
    intro z T a' K Q hT ha' hK hwK hQ hA
    rw [hbridge, hbridge]
    have hx : e ≤ (1 - e) * a' - e := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (by linarith : 0 ≤ a' - 3 * e),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 3 * e)]
    set K' := (K.map (maxIdentitySubmodule e)).map (G.pointInProof r) with hK'
    have hK'ok : K'.ForAllDataInProof NatAbsMinCondition :=
      forAll_map' _ (q := fun a => NatAbsMinCondition (G.pointInProof r a))
        (fun _ h => h) (forAll_map' _ (fun a ha => by
          cases a with
          | t z T θ => exact ha.1
          | c ω γ => exact ha.1) hK)
    have key := lower p ι dep n a e σ S (r z) T ((1 - e) * a' - e) K' hT hx hK'ok (fun G' hG' => ?_)
    · have hw : (subalgebraMvPolynomial_2 K' : ℝ) ≤ k := by
        rw [hK', count_map', count_map']; exact_mod_cast hwK
      have hErr : F * ((subalgebraMvPolynomial_2 K' + 1) * (5 * b / σ)) ≤ 1 := by
        rw [← mul_div_assoc, mul_div_assoc', div_le_one hσ0]
        have h1 : ((subalgebraMvPolynomial_2 K' : ℝ) + 1) * (5 * b) ≤ ((k : ℝ) + 1) * F :=
          mul_le_mul (by linarith) h5b (by positivity) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 hF0, hσ']
      calc (1 : ℝ) ≤ F * elimInrDep_9 dep n a e - F * ((subalgebraMvPolynomial_2 K' + 1) * (5 * b / σ)) := by linarith
        _ = F * (elimInrDep_9 dep n a e - (subalgebraMvPolynomial_2 K' + 1) * (5 * b / σ)) := by ring
        _ ≤ F * RealValuedLattice.rel _ _ := mul_le_mul_of_nonneg_left key hF0
    · -- `(H)` from the local inverse and the congruence transfer
      have hQ' : ev (intermediateFieldAlgebraicClosure p) dep (wittVector_2 p (intermediateFieldAlgebraicClosure p) (r z)) Q ≠ 0 := by
        rw [hevr]; exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (2 * e * P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (le_lt_mono (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 hN0) (show 0 < 1 - 3 * e by linarith)]) hH)
      have hFH := congruence p ι V dep (s.N * σ) e y r K
        (fun v l => (hModEq (hdep l).2 _).symm) ⟨Q * H, h⟩ hmem
      rw [show G' = Q * H + (G' - Q * H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (formulaSpace_le _ _ _ hFH)⟩

end OwnAbc.S07Pinch

namespace OwnAbc.S07Pinch.Check
open ArithmeticProofFramework

theorem glue_imported : Arithmetic.AbcPolynomialMethod.ArithmeticCondition_53 :=
  OwnAbc.S07Pinch.glue
    @PrimePowerModules.WittCellGeometry.CardSubMembershipCondition.existsAtTop
    @Arithmetic.G.AtomsMeasurableSetBiInterTheory.depIdentity_7
    @Arithmetic.G.AtomsMeasurableSetBiInterTheory.valAlgebraMap
    @Arithmetic.G.AtomsMeasurableSetBiInterTheory.zModZMOD
    @PrimePowerModules.WittCoordinatePolynomials.evalIdentity_5
    @PrimePowerModules.WittCoordinatePolynomials.wittVectorIdentity_5
    @Arithmetic.G.AtomsMeasurableSetBiInterTheory.depIdentity_15
    (fun a b => RealValuedLattice.relNonneg a b) (fun a b c => RealValuedLattice.relBound_2 a b c)
    (fun a b b' => RealValuedLattice.relBound_14 a b b')

end OwnAbc.S07Pinch.Check

#audit_proof OwnAbc.S07Pinch.glue
#audit_proof OwnAbc.S07Pinch.Check.glue_imported
#print axioms OwnAbc.S07Pinch.glue
