import OwnAbc.Audit
import P.AbcPolynomialMethod.GradedOperatorSlices.ScaleLen2

/-!
# Step 7c, one layer down: the lower pinch for an arbitrary package

Status: **ours** (`lowerPinch`), proving the release's `ArithmeticCondition_35` (release: `scaleLen_2`), with the
package facts (Res, Box, Kill, CL, Wd, Len, SL, sizes) as the hypotheses of the statement and five generic
linear-algebra leaves of the release's subspace calculus as explicit hypotheses (`SubLeaves`).

Plain math (memo §B.5). Package `S`, point `z`, `T ≠ ∅`, `x ≥ e`, formula `K` with `(H)`: `R_{<(1-e)N}` lies in the
space cut out by `K` and vanishing at `ẑ` to order `2eN`. Put `H = {t : Δ+3 ≤ t_β/p^j < 2Δ+3 ∀β}`, `f = ϱ(E_z)`,
`C = K(C)` and `U = G_H ∩ f⁻¹C`.
1. Every `t ∈ H` has total weight `≤ b(2Δ+3) ≤ 2eN` (`2bΔ = eN`, `80b ≤ Δ`), so `U` lies in the low box.
2. (Kill) with `(H)`: `ρ.π(a)(U) = 0` for every `a` of weight `< (1-e)N`; in particular for the digit vectors `t ∈ H`.
3. (Res).short: `rank U ≤ rank(G_H ∩ ker)`.
4. (Box): `rank G_H − rank(G_H ∩ ker) ≥ m₀ − (3/2)b/σ`.
5. Rank–nullity for `f` on `G_H`: `rank G_H − rank(G_H ∩ f⁻¹C) ≤ rel(f G_H, C)`.
6. `f(G_H) ≤ L(A(z,T,x))` (CL and the box computation, uses `x ≥ e`).
7. Triangle and (Wd): `rel(LA, C) ≤ rel(LA, L K(A)) + w·5b/σ`; (Len): `rel(A, K(A)) ≥ rel(LA, L K(A)) − 1/(4σ)`.
8. Sum: `rel(A, K(A)) ≥ m₀ − (3/2)b/σ − 1/(4σ) − w·5b/σ ≥ m₀ − (w+1)·5b/σ`.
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
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (ProjectiveVarietiesCondition elimInr finsuppWeight)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2 aevalEqZero_3 SubalgebraEndIdemSupportIdentityData)

/-- The imported leaves: generic facts of the release's subspace calculus on a finite-mass system.
* rank–nullity for an endomorphism on a subspace (`subIdentity_6`);
* rank is monotone (`strictMono_rank`), and the lattice value is the rank (`subCardEq`);
* image ⊣ preimage (`Sub.galoisConnectionSub`), image is monotone (`monotoneLLe`);
* a box is contained in a larger box (`SubalgebraEndIdemSupportIdentityData.sBoundSubLe`). -/
structure SubLeaves : Prop where
  rankNullity : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (f : M.toSubmoduleSystem.subalgebraEnd)
    (A : M.Sub Unit), rank A = rank (Sub.subInProof_3 f A) + rank (A ⊓ Sub.subInProof_18 f ⊥)
  rankMono : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {A B : M.Sub Unit}, A ≤ B → rank A ≤ rank B
  valRank : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (A : M.Sub Unit),
    RealValuedLattice.val A = rank A
  galois : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (f : M.toSubmoduleSystem.subalgebraEnd),
    GaloisConnection (Sub.subInProof_3 (ι := Unit) f) (Sub.subInProof_18 f)
  boxMono : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {κ : Type} (G : SubalgebraEndIdemSupportIdentityData M κ)
    {s s' : Set κ}, (∀ i ∈ s, G.π i ≠ 0 → i ∈ s') → G.intermediateFieldGt s ≤ G.intermediateFieldGt s'

section Images
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

/-- Rank–nullity in the form used by the pinch: what `f` loses on `B` is at most `rel(f B, C)`. -/
theorem rank_loss_le_rel (hS : SubLeaves) (f : M.toSubmoduleSystem.subalgebraEnd) (B C : M.Sub Unit) :
    rank B - rank (B ⊓ Sub.subInProof_18 f C) ≤ RealValuedLattice.rel (Sub.subInProof_3 f B) C := by
  have himg : Sub.subInProof_3 f B ⊓ C ≤ Sub.subInProof_3 f (B ⊓ Sub.subInProof_18 f C) := by
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hker : B ⊓ Sub.subInProof_18 f C ⊓ Sub.subInProof_18 f ⊥ = B ⊓ Sub.subInProof_18 f ⊥ := by
    rw [inf_assoc, inf_eq_right.2 ((hS.galois f).monotone_u bot_le)]
  have hB := hS.rankNullity f B
  have hU := hS.rankNullity f (B ⊓ Sub.subInProof_18 f C)
  rw [hker] at hU
  have hm := hS.rankMono himg
  rw [RealValuedLattice.rel, hS.valRank, hS.valRank]
  linarith
end Images

/-- **The lower pinch for any package** (ours, given `SubLeaves` and the relative-rank calculus `RelLeaves`). -/
theorem lowerPinch (hS : SubLeaves)
    (relMono : ∀ {L : Type} [Lattice L] [RealValuedLattice L] {a a' : L}, a ≤ a' → ∀ b : L,
      RealValuedLattice.rel a b ≤ RealValuedLattice.rel a' b)
    (relTri : ∀ {L : Type} [Lattice L] [RealValuedLattice L] (a b c : L),
      RealValuedLattice.rel a c ≤ RealValuedLattice.rel a b + RealValuedLattice.rel b c) :
    ArithmeticCondition_35 := by
  intro scale _ len sandwich res atomLift formulaLift boxKernel kill p _ ι _ _ dep n a e σ S z T x K hT hx hK hH
  set P := distBound_6 (Fintype.card (elimInr dep)) n a e σ
  obtain ⟨hΔ, hN8, heN, hσN, -⟩ := scale _ n a e σ P S.sizes rfl
  set b : ℝ := (Fintype.card (elimInr dep) : ℝ) with hbdef
  have hb : (1 : ℝ) ≤ b := by
    have := S.sizes.blocks
    simp only [b]; exact_mod_cast this
  have he := S.sizes.completionIdentity
  have hN0 : 0 < P.N := by linarith
  have hσ : 0 < σ := by linarith
  set Z := S.Z
  -- the middle box `H`
  set H : Set (elimInr dep → ℕ) := {t | ∀ β, P.Δ + 3 ≤ elimInrDep_5 p t β ∧ elimInrDep_5 p t β < 2 * P.Δ + 3}
  set f := Z.ϱ (S.E z)
  set C := K.eval Z.cardIdentity
  set U := Z.G.intermediateFieldGt H ⊓ Sub.subInProof_18 f C
  have hsum : ∀ t ∈ H, ∑ β, elimInrDep_5 p t β ≤ b * (2 * P.Δ + 3) := fun t ht => by
    have := Finset.sum_le_card_nsmul Finset.univ (elimInrDep_5 p t) (2 * P.Δ + 3) fun β _ => (ht β).2.le
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  have h3b : 3 * b ≤ 2 * b * P.Δ := by nlinarith
  -- 1. the box `H` has total weight `≤ 2eN`
  have hlow : U ≤ Z.G.intermediateFieldGt {t | depInProof_31 p 1 t ≤ 2 * e * P.N} :=
    inf_le_left.trans (hS.boxMono Z.G fun t ht _ => by
      have := hsum t ht
      show ∑ β, (1 : ι → ℝ) β.1.1 * elimInrDep_5 p t β ≤ 2 * e * P.N
      simp only [Pi.one_apply, one_mul]
      linarith)
  -- 2. (Kill) and 3. (Res).short
  obtain ⟨ρ⟩ := res p ι dep Z.toPrimeDepElimInrDepData ⌈P.N⌉₊
  have hkill := kill p ι dep n a e σ S ρ z K U hK hH hlow ((hS.galois f _ _).2 inf_le_right)
  have hwt : ∀ t ∈ H, finsuppWeight p 1 (Finsupp.equivFunOnFinite.symm t) < (1 - e) * P.N := fun t ht => by
    have hw : finsuppWeight p 1 (Finsupp.equivFunOnFinite.symm t) = ∑ β, elimInrDep_5 p t β := by
      simp [finsuppWeight, Finsupp.weight_apply, Finsupp.sum_fintype, elimInrDep_5, div_eq_mul_inv]
    rw [hw]
    have := hsum t ht
    have h4 := mul_le_mul_of_nonneg_right he.2 hN0.le
    nlinarith
  have hshort := ρ.short H U (fun t ht β => by have := Nat.le_ceil P.N; linarith [(ht β).2]) inf_le_left
    fun t ht => hkill _ (hwt t ht)
  -- 4. (Box)
  have hbox : elimInrDep_9 dep n a e - 3 / 2 * b / σ ≤
      rank (Z.G.intermediateFieldGt H) - rank (Z.G.intermediateFieldGt H ⊓ Z.kernel ⌈P.N⌉₊) := boxKernel p ι dep n a e σ S
  -- 5. rank–nullity
  have hrel := rank_loss_le_rel hS f (Z.G.intermediateFieldGt H) C
  -- 6. the image of the box lies in the lifted atom
  have himg : Sub.subInProof_3 f (Z.G.intermediateFieldGt H) ≤ Z.L.lift (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T x)) := by
    refine le_trans ?_ (atomLift p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left ((hS.galois f).monotone_l (hS.boxMono Z.G fun t ht _ => ?_))
    have hcard : ((aevalEqZero_3 dep T).card : ℝ) ≤ b := by
      rw [hbdef]; exact_mod_cast Finset.card_le_univ _
    have hle := Finset.sum_le_card_nsmul (aevalEqZero_3 dep T)
      (fun β => elimInrDep_5 p t β - P.Δ + 6) (P.Δ + 9) fun β _ => by linarith [(ht β).2]
    rw [nsmul_eq_mul] at hle
    have hxN : e * P.N ≤ x * P.N := mul_le_mul_of_nonneg_right hx hN0.le
    have : ((aevalEqZero_3 dep T).card : ℝ) * (P.Δ + 9) ≤ b * (P.Δ + 9) := mul_le_mul_of_nonneg_right hcard (by linarith)
    show ∑ β ∈ aevalEqZero_3 dep T, (elimInrDep_5 p t β - P.Δ + 6) ≤ x * P.N
    nlinarith
  -- 7. triangle, (Wd), (Len)
  obtain ⟨hO, hAM, -⟩ := sandwich p ι dep n a e σ S
  obtain ⟨⟨hOK, hKM⟩, -, hWd⟩ := formulaLift p ι dep n a e σ S K hK
  have hAM' : sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T x) ≤ S.X.M P := sup_le inf_le_left hAM
  have hlift := (len p (elimInr dep) _ S.Ω Z.N _ _ _ S.X.toMatrixMvPolynomialMatrixZeroLocus P Z.G _ Z.L _ _ hAM').1
    (hO.trans le_sup_right) (hO.trans hOK) hKM
  have hmono := relMono himg C
  have htri := relTri (Z.L.lift (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T x)))
    (Z.L.lift (K.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))) C
  have habs := (abs_le.1 hlift.1).1
  -- 8. add up
  have hErr : 3 / 2 * b / σ + 1 / (4 * σ) ≤ 5 * b / σ := by
    rw [div_add_div _ _ hσ.ne' (by positivity), div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  have hsplit : ((subalgebraMvPolynomial_2 K : ℝ) + 1) * (5 * b / σ) =
      (subalgebraMvPolynomial_2 K : ℝ) * (5 * b / σ) + 5 * b / σ := by ring
  have hWd' : RealValuedLattice.rel (Z.L.lift (K.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))) C ≤
      (subalgebraMvPolynomial_2 K : ℝ) * (5 * b / σ) := hWd
  have hU : rank U ≤ rank (Z.G.intermediateFieldGt H ⊓ Z.kernel ⌈P.N⌉₊) := hshort
  linarith

end OwnAbc.S07Pinch

namespace OwnAbc.S07Pinch.Check
open ArithmeticProofFramework

theorem lowerPinch_imported : Arithmetic.AbcPolynomialMethod.ArithmeticCondition_35 :=
  OwnAbc.S07Pinch.lowerPinch
    ⟨fun f A => FiniteMassSubmoduleSystem.subIdentity_6 f A,
     fun h => FiniteMassSubmoduleSystem.strictMono_rank.monotone h,
     fun A => FiniteMassSubmoduleSystem.subCardEq A,
     fun f => SubmoduleSystem.Sub.galoisConnectionSub f,
     fun G _ _ h => G.sBoundSubLe h⟩
    (fun h b => RealValuedLattice.relBound_3 h b) (fun a b c => RealValuedLattice.relBound_2 a b c)

end OwnAbc.S07Pinch.Check

#audit_proof OwnAbc.S07Pinch.rank_loss_le_rel
#audit_proof OwnAbc.S07Pinch.lowerPinch
#audit_proof OwnAbc.S07Pinch.Check.lowerPinch_imported
#audit_proof Arithmetic.AbcPolynomialMethod.scaleLen_2
#audit_proof ArithmeticProofFramework.FiniteMassSubmoduleSystem.subIdentity_6
#audit_proof ArithmeticProofFramework.FiniteMassSubmoduleSystem.strictMono_rank
#audit_proof ArithmeticProofFramework.FiniteMassSubmoduleSystem.subCardEq
#audit_proof ArithmeticProofFramework.SubmoduleSystem.Sub.galoisConnectionSub
#audit_proof ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.sBoundSubLe
#audit_proof ArithmeticProofFramework.RealValuedLattice.relBound_2
#audit_proof ArithmeticProofFramework.RealValuedLattice.relBound_3
#print axioms OwnAbc.S07Pinch.lowerPinch
