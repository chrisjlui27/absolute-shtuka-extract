import OwnAbc.Audit
import P.AbcPolynomialMethod.GradedOperatorSlices.HdistLog

/-!
# Step 7c, one layer down: the upper pinch for an arbitrary package

Status: **ours** (`upperPinch`), proving the release's `DepConditionHeightTransferCondition` (release: `hdistLog`), with
the package facts (Sh, Len, SL, CL, Wd, Π) as the hypotheses of the statement and the generic box/image calculus of the
release's subspace systems as explicit leaves (`type_of%` of the release lemmas: the leaves' statements, not proofs).

Plain math (pinches memo §2, Lemma U, [W]; memo §B.7 here).
1. `J_m = ⋁_v C(v, T, x+x'+e)` contains `L(I_P)`.
2. Π: `E_z = Σ_v E_v φ_v + χ`, `φ_v` of `T`-weight `≤ xN`, `χ` of weight `≥ (1+e)N`.
3. Shift rule: `ϱ(E_v φ_v)` maps the box `H'` of `C(z,T',x')` into the box of `C(v,T,x+x'+e)` (uses `|T'|Δ ≤ eN/2`).
4. `ϱ(χ)` maps it into weight `≥ (1+e)N`, inside `L(I_P)` (SL).
5. So `C(z,T',x') ≤ J_m ≤ L(J)` (Wd); 6. chain with (Len), (CL): `rel ≤ (18b/5+3/4)/σ + 1/(4σ) ≤ 5b/σ`.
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
open Arithmetic Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure SubalgebraEndIdemSupportIdentityData aevalEqZero_3 fIff)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (ProjectiveVarietiesCondition elimInr idealMvPowerSeries finsuppWeight submoduleDep_10 submoduleDep_9 valuationLtOne_2)

section Formulas
variable {ι V : Type} {L : Type*} [Lattice L]

theorem atom_le_join (f : IhCases ι V → L) (w : V) (ws : List V) (T : Finset ι) (θ : ℝ) :
    ∀ v ∈ w :: ws, f (.t v T θ) ≤ (zMod_41 w ws T θ).eval f := by
  intro v hv
  unfold zMod_41 submoduleInProof_6.submoduleInProof_45
  induction ws with
  | nil => rw [List.mem_singleton] at hv; subst hv; exact le_rfl
  | cons u us ih =>
    show _ ≤ f (.t u T θ) ⊔ (List.foldr submoduleInProof_6.sup _ (us.map fun v => submoduleInProof_6.atom (.t v T θ))).eval f
    rcases List.mem_cons.1 hv with rfl | hv'
    · exact (ih List.mem_cons_self).trans le_sup_right
    · rcases List.mem_cons.1 hv' with rfl | hv''
      · exact le_sup_left
      · exact (ih (List.mem_cons_of_mem _ hv'')).trans le_sup_right

theorem join_forAll (q : IhCases ι V → Prop) (w : V) (ws : List V) (T : Finset ι) (θ : ℝ)
    (h : ∀ v, q (.t v T θ)) : (zMod_41 w ws T θ).ForAllDataInProof q := by
  unfold zMod_41 submoduleInProof_6.submoduleInProof_45
  induction ws with
  | nil => exact h w
  | cons u us ih => exact ⟨h u, ih⟩
end Formulas

/-- The imported leaves of the upper pinch: the box/image calculus of the release's subspace systems. -/
structure BoxLeaves : Prop where
  boxLe : type_of% @PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.sBound_3
  unionAdd : type_of% @PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.unionEqAdd
  univOne : type_of% @PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.univEqOne_2
  singleEq : type_of% @PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.inlIdentitySumEqSingleEq
  imgMul : type_of% @SubmoduleSystem.Sub.mulIdentity_15.{0}
  imgMono : type_of% @SubmoduleSystem.Sub.monotoneLLe.{0}
  imgZero : type_of% @SubmoduleSystem.Sub.botIdentity.{0}
  imgAdd : type_of% @SubmoduleSystem.Sub.addBound_11.{0}

/-- **The upper pinch for any package** (ours, given `BoxLeaves`). -/
theorem upperPinch (hB : BoxLeaves) : DepConditionHeightTransferCondition := by
  intro scale shift len sandwich atomLift formulaLift interp p _ ι _ _ dep n a e σ S z w ws T T' x x' hT hTT' hz
  set P := distBound_6 (Fintype.card (elimInr dep)) n a e σ
  obtain ⟨hΔ, hN8, heN, hσN, -, -, hσb, -⟩ := scale _ n a e σ P S.sizes rfl
  set b : ℝ := (Fintype.card (elimInr dep) : ℝ) with hb
  have hb1 : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast S.sizes.blocks
  have he := S.sizes.completionIdentity
  have hσ1 : 1 ≤ σ := by nlinarith
  have hσp : σ ≤ p := (le_self_pow₀ hσ1 (by norm_num : (3 : ℕ) ≠ 0)).trans S.prime
  have hN0 : 0 < P.N := by linarith
  have hNp : (1 + e) * P.N ≤ p := by nlinarith
  -- 2. Π
  obtain ⟨π, hπ⟩ := S.dist
  have hE := interp p ι dep π S.E hπ ((1 + e) * P.N) (x * P.N) z (w :: ws) T (mul_pos (by linarith) hN0) hNp hz
  have hT' : T'.Nonempty := hT.mono hTT'
  have hSL := sandwich p ι dep n a e σ S
  have hW := formulaLift p ι dep n a e σ S (zMod_41 w ws T (x + x' + e)) (join_forAll _ w ws T _ fun _ => hT)
  have hCL := atomLift p ι dep n a e σ S z T' x' hT'
  -- 1. the join of polynomial-side atoms
  set Jm := (zMod_41 w ws T (x + x' + e)).eval S.Z.cardIdentity
  have hatoms : ∀ v ∈ w :: ws, S.Z.cardIdentity (.t v T (x + x' + e)) ≤ Jm := atom_le_join S.Z.cardIdentity w ws T _
  have hIP : S.Z.L.lift (S.X.idealMvPowerSeries P) ≤ Jm := le_sup_right.trans (hatoms w List.mem_cons_self)
  -- the box of `C(z, T', x')`
  set sz : Set (elimInr dep → ℕ) := {t | ∑ β ∈ aevalEqZero_3 dep T', (elimInrDep_5 p t β - P.Δ + 6) ≤ x' * P.N} with hsz
  -- an operator moving box `s` only into box `s'` maps `G_s` into `G_{s'}`
  have himgBox : ∀ (g : S.Z.N.toSubmoduleSystem.subalgebraEnd) {s s' : Set (elimInr dep → ℕ)},
      (∀ u t, t ∈ s → S.Z.G.π u * g * S.Z.G.π t ≠ 0 → u ∈ s') →
      Sub.subInProof_3 g (S.Z.G.intermediateFieldGt s) ≤ S.Z.G.intermediateFieldGt s' := by
    classical
    intro g s s' h
    refine hB.boxLe S.Z.G fun t ht => ?_
    have h0 : S.Z.G.degreeOfEqMinpoly s'ᶜ * g * S.Z.G.π t = 0 := by
      simp only [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun u _ => ?_
      split_ifs with hu
      · by_contra hne; exact hu (h u t ht hne)
      · simp
    have h1 : S.Z.G.degreeOfEqMinpoly s' + S.Z.G.degreeOfEqMinpoly s'ᶜ = 1 := by
      rw [← hB.unionAdd S.Z.G disjoint_compl_right, Set.union_compl_self, hB.univOne S.Z.G]
    have hsplit : g * S.Z.G.π t = S.Z.G.degreeOfEqMinpoly s' * (g * S.Z.G.π t) := by
      calc g * S.Z.G.π t = (S.Z.G.degreeOfEqMinpoly s' + S.Z.G.degreeOfEqMinpoly s'ᶜ) * (g * S.Z.G.π t) := by rw [h1, one_mul]
        _ = S.Z.G.degreeOfEqMinpoly s' * (g * S.Z.G.π t) := by rw [add_mul, ← mul_assoc (S.Z.G.degreeOfEqMinpoly s'ᶜ), h0, add_zero]
    show Sub.subInProof_3 g (Sub.subInProof_3 (S.Z.G.degreeOfEqMinpoly {t}) ⊤) ≤ Sub.subInProof_3 (S.Z.G.degreeOfEqMinpoly s') ⊤
    rw [← hB.imgMul, hB.singleEq S.Z.G, hsplit, hB.imgMul]
    exact hB.imgMono _ le_top
  -- 3. the shift rule for a polynomial
  have hshift : ∀ (ω : ι → ℝ) (φ : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep) {s s' : Set (elimInr dep → ℕ)},
      (∀ c ∈ φ.support, ∀ u t, t ∈ s → depInProof_31 p ω u = depInProof_31 p ω t + finsuppWeight p ω c → u ∈ s') →
      Sub.subInProof_3 (S.Z.ϱ φ) (S.Z.G.intermediateFieldGt s) ≤ S.Z.G.intermediateFieldGt s' := by
    intro ω φ s s' h
    refine himgBox _ fun u t ht hne => ?_
    obtain ⟨c, hc, hne'⟩ : ∃ c ∈ φ.support, S.Z.G.π u * S.Z.ϱ (MvPolynomial.monomial c 1) * S.Z.G.π t ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_and, ne_eq, not_not] at hall
      apply hne
      conv_lhs => rw [φ.as_sum]
      simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hm : MvPolynomial.monomial c (φ.coeff c) = φ.coeff c • MvPolynomial.monomial c (1 : intermediateFieldAlgebraicClosure p) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, mul_smul_comm, smul_mul_assoc, hall c hc, smul_zero]
    exact h c hc u t ht ((shift p ι dep S.Z.toPrimeDepElimInrDepData).1 c t u hne' ω)
  have hwT : ∀ (t : elimInr dep → ℕ) (U : Finset ι), depInProof_31 p (valuationLtOne_2 U) t = ∑ β ∈ aevalEqZero_3 dep U, elimInrDep_5 p t β := by
    intro t U
    simp only [depInProof_31, valuationLtOne_2, aevalEqZero_3, Finset.sum_filter, ite_mul, one_mul, zero_mul]
  have hnn : ∀ (t : elimInr dep → ℕ) (β : elimInr dep), 0 ≤ elimInrDep_5 p t β := fun t β => by unfold elimInrDep_5; positivity
  have hsub : aevalEqZero_3 dep T ⊆ aevalEqZero_3 dep T' := fun β hβ => by
    simp only [aevalEqZero_3, Finset.mem_filter] at hβ ⊢; exact ⟨hβ.1, hTT' hβ.2⟩
  have hcard : ((aevalEqZero_3 dep T').card : ℝ) ≤ b := by rw [hb]; exact_mod_cast Finset.card_le_univ _
  have hzero : Sub.subInProof_3 (S.Z.ϱ 0) (S.Z.G.intermediateFieldGt sz) ≤ Jm := by rw [map_zero, hB.imgZero]; exact bot_le
  have hadd : ∀ f g, Sub.subInProof_3 (S.Z.ϱ f) (S.Z.G.intermediateFieldGt sz) ≤ Jm →
      Sub.subInProof_3 (S.Z.ϱ g) (S.Z.G.intermediateFieldGt sz) ≤ Jm → Sub.subInProof_3 (S.Z.ϱ (f + g)) (S.Z.G.intermediateFieldGt sz) ≤ Jm :=
    fun f g hf hg => by rw [map_add]; exact (hB.imgAdd _ _ _).trans (sup_le hf hg)
  have hlow : ∀ v ∈ w :: ws, ∀ φ ∈ submoduleDep_10 p dep (intermediateFieldAlgebraicClosure p) (valuationLtOne_2 T) (x * P.N),
      Sub.subInProof_3 (S.Z.ϱ (S.E v * φ)) (S.Z.G.intermediateFieldGt sz) ≤ Jm := by
    intro v hv φ hφ
    rw [map_mul, hB.imgMul]
    refine (hB.imgMono _ (hshift (valuationLtOne_2 T) φ
      (s' := {t | ∑ β ∈ aevalEqZero_3 dep T, (elimInrDep_5 p t β - P.Δ + 6) ≤ (x + x' + e) * P.N}) ?_)).trans
      (le_sup_left.trans (hatoms v hv))
    intro c hc u t ht hut
    have hc' : finsuppWeight p (valuationLtOne_2 T) c ≤ x * P.N := ((MvPolynomial.mem_restrictSupport_iff _).1 hφ) hc
    rw [hwT, hwT] at hut
    have hmono : ∑ β ∈ aevalEqZero_3 dep T, elimInrDep_5 p t β ≤ ∑ β ∈ aevalEqZero_3 dep T', elimInrDep_5 p t β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ => hnn t β
    rw [hsz] at ht
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at ht ⊢
    have h1 : ((aevalEqZero_3 dep T').card : ℝ) * P.Δ ≤ b * P.Δ := mul_le_mul_of_nonneg_right hcard (by linarith)
    have h2 : 0 ≤ ((aevalEqZero_3 dep T).card : ℝ) * (P.Δ - 6) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  -- 4. the high part
  have hhigh : ∀ χ ∈ submoduleDep_9 p dep (intermediateFieldAlgebraicClosure p) 1 ((1 + e) * P.N),
      Sub.subInProof_3 (S.Z.ϱ χ) (S.Z.G.intermediateFieldGt sz) ≤ Jm := by
    intro χ hχ
    refine (hshift 1 χ ?_).trans (hSL.2.2.1.trans hIP)
    intro c hc u t _ hut
    have hc' : (1 + e) * P.N ≤ finsuppWeight p 1 c := ((MvPolynomial.mem_restrictSupport_iff _).1 hχ) hc
    have : 0 ≤ depInProof_31 p (1 : ι → ℝ) t := Finset.sum_nonneg fun β _ => by rw [Pi.one_apply, one_mul]; exact hnn t β
    simp only [Set.mem_ofPred_eq]
    linarith
  -- 5. `C(z, T', x') ≤ J_m`
  have hzm : S.Z.cardIdentity (.t z T' x') ≤ Jm := by
    refine sup_le ?_ hIP
    obtain ⟨y, hy, χ, hχ, hyχ⟩ := Submodule.mem_sup.1 hE
    rw [← hyχ]
    refine hadd y χ ?_ (hhigh χ hχ)
    refine Submodule.iSup_induction _ (motive := fun f => Sub.subInProof_3 (S.Z.ϱ f) (S.Z.G.intermediateFieldGt sz) ≤ Jm) hy
      (fun v f hf => ?_) hzero hadd
    refine Submodule.iSup_induction _ (motive := fun f => Sub.subInProof_3 (S.Z.ϱ f) (S.Z.G.intermediateFieldGt sz) ≤ Jm) hf
      (fun hv g hg => ?_) hzero hadd
    obtain ⟨φ, hφ, rfl⟩ := hg
    exact hlow v hv φ hφ
  -- 6. the chain
  set A := sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T' x')
  set J := (zMod_41 w ws T (x + x' + e)).eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)
  have hAM : A ≤ S.X.M P := sup_le inf_le_left hSL.2.1
  have hOA : S.X.submoduleMatrix_5 P ≤ A := hSL.1.trans le_sup_right
  have hlen := ((len p (elimInr dep) (fIff dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toMatrixMvPolynomialMatrixZeroLocus P S.Z.G
    (elimInrDep_5 p) S.Z.L A J hAM).1 hOA (hSL.1.trans hW.1.1) hW.1.2).1
  have hrel : RealValuedLattice.rel (S.Z.L.lift A) (S.Z.L.lift J) ≤ RealValuedLattice.rel (S.Z.L.lift A) (S.Z.cardIdentity (.t z T' x')) :=
    sub_le_sub_left (RealValuedLattice.strict.monotone (inf_le_inf_left _ (hzm.trans hW.2.1))) _
  have hσ0 : 0 < σ := by linarith
  have hsum : (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) = (18 / 5 * b + 1) / σ := by field_simp; ring
  calc RealValuedLattice.rel A J ≤ RealValuedLattice.rel (S.Z.L.lift A) (S.Z.L.lift J) + 1 / (4 * σ) := by
        linarith [(abs_le.1 hlen).2]
    _ ≤ (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) := by linarith [hCL.2]
    _ = (18 / 5 * b + 1) / σ := hsum
    _ ≤ 5 * b / σ := div_le_div_of_nonneg_right (by linarith) hσ0.le

end OwnAbc.S07Pinch

namespace OwnAbc.S07Pinch.Check
open ArithmeticProofFramework

theorem upperPinch_imported : Arithmetic.AbcPolynomialMethod.DepConditionHeightTransferCondition :=
  OwnAbc.S07Pinch.upperPinch
    ⟨@PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.sBound_3,
     @PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.unionEqAdd,
     @PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.univEqOne_2,
     @PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.inlIdentitySumEqSingleEq,
     @SubmoduleSystem.Sub.mulIdentity_15.{0}, @SubmoduleSystem.Sub.monotoneLLe.{0}, @SubmoduleSystem.Sub.botIdentity.{0},
     @SubmoduleSystem.Sub.addBound_11.{0}⟩

end OwnAbc.S07Pinch.Check

#audit_proof OwnAbc.S07Pinch.upperPinch
#audit_proof OwnAbc.S07Pinch.Check.upperPinch_imported
#audit_proof Arithmetic.AbcPolynomialMethod.hdistLog
#print axioms OwnAbc.S07Pinch.upperPinch
