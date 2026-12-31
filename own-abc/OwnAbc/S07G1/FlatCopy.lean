import OwnAbc.S07G1.Lift
import OwnAbc.S07G1.BoxCopy

/-!
# Copy of the release flat construction (`matrixConditionMembership` and its private lemmas) with its two
orthogonality inputs taken from an `OrthFacts` instance (measurement only: the copy is release text; what changes
is that `matrixEqZero_8` and `matrixEqZero_10` come from our `Orth.orth_block` and `Weight.pairing_invariant`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
theorem IsRenamingInvariant.renamingZIdentity {K : Type} [Field K] {W : GaussianGeometry K} {p : W.M.F}
    (hp : IsRenamingInvariant p) : RenamingDisjointCondition ∅ p := fun g _ _ _ => hp g
theorem IsRenamingInvariant.existsMvPolynomialAeval {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]
    {p : W.M.F} (hp : IsRenamingInvariant p) (B : FamElimInrDepNilData) : B.subalgebraMvPolynomial W p := by
  rw [FamElimInrDepNilData.subalgebraMvPolynomial, hp]
  exact hp.renamingZIdentity.existsMvPolynomialAeval (Finset.disjoint_empty_right _)
end ArithmeticProofFramework.ResidueGeometry

namespace ArithmeticProofFramework.ResidueGeometry.G1Copy
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

/-- The two orthogonality facts the flat construction reads. -/
class OrthFacts {K : Type} [Field K] (W : GaussianGeometry K) : Prop where
  ob : ∀ {B : FamElimInrDepNilData} {x y : W.M.F}, IsPolarToInvariants x → B.subringInProof_3 x →
    B.subalgebraMvPolynomial W y → conePairing x y = 0
  oi : ∀ {x p : W.M.F}, IsPolarToInvariants x → SubmoduleMatrixSubmoduleSize_2 x → IsRenamingInvariant p →
    conePairing x p = 0
  ir : OwnAbc.S07G1.Pair.IndepRenaming
  ur : OwnAbc.S07G1.Orth.UniRange
  pt : OwnAbc.S07G1.Orth.Partner
  pg : OwnAbc.S07G1.Orth.PairDisj

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ Θ : Type} [W.IsDense] [OrthFacts W]

omit [W.IsDense] in
theorem rangeGe (x : W.M.F) : SmulBoxSpanDisjointUnionRightData (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, RadialMetricAction.valueEqZero_3 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (addIdentity_5 a b x).symm⟩
theorem distIdentity_51 {B : FamElimInrDepNilData} {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) (hy' : B.subalgebraMvPolynomial W y')
    (a b : ℝ≥0) : dist (a • x ⊞₂ y) (b • x ⊞₂ y') ^ 2 = dist (a • x) (b • x) ^ 2 + dist y y' ^ 2 ∧
    conePairing (a • x ⊞₂ y) (b • x ⊞₂ y') = conePairing (a • x) (b • x) + conePairing y y' ∧
    (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a • x ⊞₂ b • x) ⊞₂ (y ⊞₂ y') :=
  OwnAbc.S07G1.BoxCopy.prodC (rangeGe x) B.isClosedInProof_4.1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [matrixIdentity_4, OrthFacts.ob hN hx hz, mul_zero]) ⟨a, rfl⟩ ⟨b, rfl⟩ hy hy'
theorem matrixIdentity_362 {B : FamElimInrDepNilData} {x y u : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) (hu : B.subalgebraMvPolynomial W u) :
    conePairing (x ⊞₂ y) u = conePairing y u := by simpa using (distIdentity_51 hN hx hy hu 1 0).2.1
theorem distIdentity_21 {B : FamElimInrDepNilData} {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) (hy' : B.subalgebraMvPolynomial W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simpa using (distIdentity_51 hN hx hy hy' 1 1).1),
    by simpa using (distIdentity_51 hN hx hy hy' 1 0).2.2.symm⟩
theorem distIdentity_3 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x)
    (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, hB, hB'⟩ := OrthFacts.ir (W := W) h
  distIdentity_21 hN (hx.on hB) (hy.existsMvPolynomialAeval hB') (hy'.existsMvPolynomialAeval hB')
theorem matrixCondition_30 {B : FamElimInrDepNilData} {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) (hN' : IsPolarToInvariants y) :
    IsPolarToInvariants (x ⊞₂ y) := fun p hp => (matrixIdentity_362 hN hx hy (hp.existsMvPolynomialAeval B)).trans_le (hN' p hp)
theorem polynomialIffMatrixCondition {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x)
    (hy : IsFixedByStabilizer Z' y) : polynomialIff (x ⊞₂ y) = polynomialIff y ∧ (IsPolarToInvariants y → IsPolarToInvariants (x ⊞₂ y)) :=
  let ⟨B, hB, hB'⟩ := OrthFacts.ir (W := W) h
  ⟨projectionToBase_congr isClosedInProof_2.1 isClosedInProof_2.2 fun _ hp => matrixIdentity_362 hN (hx.on hB) (hy.existsMvPolynomialAeval hB') (IsRenamingInvariant.existsMvPolynomialAeval hp B),
    matrixCondition_30 hN (hx.on hB) (hy.existsMvPolynomialAeval hB')⟩
theorem distIdentity_23 {B : FamElimInrDepNilData} {𝒦 : Set W.M.F} (spanInProof_19 : SmulBoxSpanDisjointUnionRightData 𝒦) (hN : ∀ x ∈ 𝒦, IsPolarToInvariants x ∧ B.subringInProof_3 x) {x x' y y' : W.M.F}
    (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.subalgebraMvPolynomial W y) (hy' : B.subalgebraMvPolynomial W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  OwnAbc.S07G1.BoxCopy.prodC spanInProof_19 B.isClosedInProof_4.1 (fun x hx _ hy => OrthFacts.ob (hN x hx).1 (hN x hx).2 hy) hx hx' hy hy'
theorem distIdentity_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : IsPolarToInvariants x) (hN' : IsPolarToInvariants x')
    (hNLeM : IsPolarToInvariants (x ⊞₂ x')) (hx : IsFixedByStabilizer Z x) (hx' : IsFixedByStabilizer Z x') (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  obtain ⟨B, hB, hB'⟩ := OrthFacts.ir (W := W) h
  have flat := smulBoxIdentityGe x x'
  refine distIdentity_23 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ (hy.existsMvPolynomialAeval hB')
    (hy'.existsMvPolynomialAeval hB')
  rintro _ ⟨a, b, rfl⟩
  exact ⟨isClosedMatrixCondition hN hN' hNLeM (fun p hp => ⟨OrthFacts.oi hN (hx.monoSubsetUnionLeft h.1) hp, OrthFacts.oi hN' (hx'.monoSubsetUnionLeft h.1) hp⟩) a b,
    (subringIsClosed B).1.box _ ((subringIsClosed B).1.smul a _ (hx.on hB)) _ ((subringIsClosed B).1.smul b _ (hx'.on hB))⟩

omit [W.IsDense] in
theorem existsSubmoduleMatrixSubring {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z) :
    ∃ B : σ → FamElimInrDepNilData, ∀ α, (∀ x : W.M.F, IsFixedByStabilizer (Z α) x → (B α).subringInProof_3 x) ∧
      ∀ β ≠ α, ∀ x : W.M.F, IsFixedByStabilizer (Z β) x → ∃ J, Disjoint (B α).I J ∧ RenamingDisjointCondition J ((B α).g⁻¹ • x) := by
  obtain ⟨g, I, hI, dep⟩ := OrthFacts.pg (W := W) h
  have on : ∀ α (x : W.M.F), IsFixedByStabilizer (Z α) x → RenamingDisjointCondition (I α) (g⁻¹⁻¹ • x) := fun α x hx => by
    rw [inv_inv]; exact (hx.smul g).renamingZIdentity (dep α)
  exact ⟨fun α => ⟨g⁻¹, I α⟩, fun α => ⟨on α, fun β hβ x hx => ⟨I β, hI hβ.symm, on β x hx⟩⟩⟩

private def foldrInProof_5 {σ : Type} (l : List σ) (u : σ → W.M.F) : W.M.F := (l.map u).foldr (· ⊞₂ ·) 0

omit [W.IsDense] in
theorem foldrIdentity_22 {σ : Type} (l : List σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • foldrInProof_5 l u = foldrInProof_5 l fun α => c • u α := by
  induction l with
  | nil => exact RadialMetricAction.valueEqZero_10 c
  | cons a l ih => exact (boxIdentity c (u a) (foldrInProof_5 l u)).trans (congrArg _ ih)

omit [W.IsDense] in
theorem foldrMembership_2 {σ : Type} {𝒦 : Set W.M.F} (h : SmulBoxSpanDisjointUnionRightData 𝒦) {l : List σ} {u : σ → W.M.F}
    (hu : ∀ α ∈ l, u α ∈ 𝒦) : foldrInProof_5 l u ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact h.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

omit [W.IsDense] in
theorem foldrIdentity_18 {σ : Type} {l : List σ} (hl : l.Nodup) {u : σ → W.M.F} {a : σ}
    (hu : ∀ β ≠ a, u β = 0) : (a ∈ l → foldrInProof_5 l u = u a) ∧ (a ∉ l → foldrInProof_5 l u = 0) := by
  induction l with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have e : foldrInProof_5 (b :: l) u = u b ⊞₂ foldrInProof_5 l u := rfl
    rcases eq_or_ne b a with rfl | hNeInProof
    · exact ⟨fun _ => by rw [e, (ih hl).2 hb, boxEqTop], by simp⟩
    · simpa [e, hu b hNeInProof, hNeInProof.symm] using ih hl

theorem nodupEqDist {σ : Type} {B : σ → FamElimInrDepNilData} {𝒦 : σ → Set W.M.F} (spanInProof_19 : ∀ α, SmulBoxSpanDisjointUnionRightData (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, IsPolarToInvariants x ∧ (B α).subringInProof_3 x) (off : ∀ α β, β ≠ α → ∀ x ∈ 𝒦 β, (B α).subalgebraMvPolynomial W x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) {l : List σ} (hl : l.Nodup) :
    IsPolarToInvariants (foldrInProof_5 l x) ∧ dist (foldrInProof_5 l x) (foldrInProof_5 l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      conePairing (foldrInProof_5 l x) (foldrInProof_5 l x') = (l.map fun α => conePairing (x α) (x' α)).sum ∧
      foldrInProof_5 l x ⊞₂ foldrInProof_5 l x' = foldrInProof_5 l fun α => x α ⊞₂ x' α := by
  induction l with
  | nil => exact ⟨fun p _ => (matrixEqZero_2 p).le, by simp [foldrInProof_5], matrixEqZero_2 _, boxEqTop _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih hl
    have sumMemSubmodule_2 : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → (B a).subalgebraMvPolynomial W (foldrInProof_5 l u) := fun u hu =>
      foldrMembership_2 (B a).isClosedInProof_4.1 fun β hβ => off a β (fun e => ha (e ▸ hβ)) _ (hu β)
    obtain ⟨p₁, p₂, p₃⟩ := distIdentity_23 (spanInProof_19 a) (hN a) (hx a) (hx' a) (sumMemSubmodule_2 x hx) (sumMemSubmodule_2 x' hx')
    rw [i₂] at p₁
    rw [i₃] at p₂
    rw [i₄] at p₃
    exact ⟨matrixCondition_30 (hN a _ (hx a)).1 (hN a _ (hx a)).2 (sumMemSubmodule_2 x hx) i₁, p₁, p₂, p₃⟩

theorem matrixConditionEqDist_2 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z)
    {𝒦 : σ → Set W.M.F} (spanInProof_19 : ∀ α, SmulBoxSpanDisjointUnionRightData (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, IsPolarToInvariants x ∧ IsFixedByStabilizer (Z α) x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    IsPolarToInvariants (boxSum Finset.univ x) ∧ dist (boxSum Finset.univ x) (boxSum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      conePairing (boxSum Finset.univ x) (boxSum Finset.univ x') = ∑ α, conePairing (x α) (x' α) ∧
      boxSum Finset.univ x ⊞₂ boxSum Finset.univ x' = boxSum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB⟩ := existsSubmoduleMatrixSubring (W := W) h
  simp only [← Finset.sum_map_toList]
  exact nodupEqDist spanInProof_19 (fun α y hy => ⟨(hN α y hy).1, (hB α).1 y (hN α y hy).2⟩)
    (fun α β hβ y hy => let ⟨_, hd, hJImpl⟩ := (hB α).2 β hβ y (hN β y hy).2; hJImpl.existsMvPolynomialAeval hd) hx hx'
    (Finset.nodup_toList _)

theorem spanIdentity_152 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z)
    {𝒦 : σ → Set W.M.F} (spanInProof_19 : ∀ α, SmulBoxSpanDisjointUnionRightData (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, IsPolarToInvariants x ∧ IsFixedByStabilizer (Z α) x) :
    SmulBoxSpanDisjointUnionRightData {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = boxSum Finset.univ x} := by
  have smul : ∀ (c : ℝ≥0) (x : σ → W.M.F), c • boxSum Finset.univ x = boxSum Finset.univ fun α => c • x α :=
    fun c x => foldrIdentity_22 _ x c
  refine ⟨⟨fun _ => 0, fun α => (spanInProof_19 α).zero, by simpa using smul 0 fun _ => 0⟩, ?_, ?_⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (spanInProof_19 α).smul c _ (hx α), smul c x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (spanInProof_19 α).box _ (hx α) _ (hx' α), (matrixConditionEqDist_2 h spanInProof_19 hN hx hx').2.2.2⟩

theorem matrixConditionEqDist {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} {Z' : MixedSampleSpace → Δ} (h : MutuallyIndependent Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (spanInProof_19 : ∀ α, SmulBoxSpanDisjointUnionRightData (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, IsPolarToInvariants x ∧ IsFixedByStabilizer (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    IsPolarToInvariants (boxSum Finset.univ x) ∧
    dist (boxSum Finset.univ x ⊞₂ y) (boxSum Finset.univ x' ⊞₂ y') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    conePairing (boxSum Finset.univ x ⊞₂ y) (boxSum Finset.univ x' ⊞₂ y') = ∑ α, conePairing (x α) (x' α) + conePairing y y' ∧
    boxSum Finset.univ x ⊞₂ boxSum Finset.univ x' = boxSum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB, hB'⟩ := OrthFacts.ir (W := W) h'
  obtain ⟨i₁, i₂, i₃, i₄⟩ := matrixConditionEqDist_2 h spanInProof_19 hN hx hx'
  have on : ∀ z ∈ {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = boxSum Finset.univ x}, IsPolarToInvariants z ∧ B.subringInProof_3 z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(matrixConditionEqDist_2 h spanInProof_19 hN hu hu).1, (subringIsClosed B).1.spanInProof fun α _ =>
      ((hN α _ (hu α)).2.mono (Z' := fun ω α => Z α ω) fun _ _ e => congrFun e α).on hB⟩
  obtain ⟨p₁, p₂, -⟩ := distIdentity_23 (spanIdentity_152 h spanInProof_19 hN) on ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ (hy.existsMvPolynomialAeval hB') (hy'.existsMvPolynomialAeval hB')
  exact ⟨i₁, i₂ ▸ p₁, i₃ ▸ p₂, i₄⟩
theorem matrixConditionMembership {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z) {x : σ → W.M.F}
    (hx : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (Z α) (x α)) : ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsPolarToInvariants y := by
  classical
  have hN : ∀ α, ∀ y ∈ Set.range fun c : ℝ≥0 => c • x α, IsPolarToInvariants y ∧ IsFixedByStabilizer (Z α) y := by
    rintro α _ ⟨c, rfl⟩
    exact ⟨(hx α).1.smul c, (submoduleMatrixIsClosed (Z α)).1.smul c _ (hx α).2⟩
  have mvPolynomialEqLam := fun α => rangeGe (x α)
  have cone := spanIdentity_152 h mvPolynomialEqLam hN
  refine ⟨_, ⟨cone.zero, cone.smul, cone.box, ?_⟩, fun α => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hvImpl, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [(matrixConditionEqDist_2 h mvPolynomialEqLam hN hu hvImpl).2.2.2, (matrixConditionEqDist_2 h mvPolynomialEqLam hN hw fun α => (mvPolynomialEqLam α).box _ (hu α) _ (hvImpl α)).2.2.1,
      (matrixConditionEqDist_2 h mvPolynomialEqLam hN hw hu).2.2.1, (matrixConditionEqDist_2 h mvPolynomialEqLam hN hw hvImpl).2.2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨a, ha⟩ := hu α
    obtain ⟨b, hb⟩ := hvImpl α
    rw [← ha, ← hb, addIdentity_5, matrixIdentity_2, matrixIdentity_2, matrixIdentity_2, NNReal.coe_add, add_mul]
  · refine ⟨fun β => if β = α then x β else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [⟨1, one_smul _ _⟩, (mvPolynomialEqLam β).zero]
    · exact (((foldrIdentity_18 (Finset.nodup_toList _) fun β hβ => ite_eq_right hβ).1 (by simp)).trans
        (ite_eq_left rfl)).symm
  · rintro _ ⟨u, hu, rfl⟩
    exact (matrixConditionEqDist_2 h mvPolynomialEqLam hN hu hu).1

end ArithmeticProofFramework.ResidueGeometry.G1Copy


namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 DupNamespaceIsDenseTheory
variable {p : ℕ} [Fact p.Prime]
theorem locIdentity_32G1 {Γ : Type} [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') :
    ∃ g : mixedRenamingGroup, moveVar g E = E' := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem algebraMapNeZero_2G1 (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

/-- The polarity of weighted digit filtrations (release `PrimeDigitModel.eqvRefl`), as an instance. -/
class G1Copy.DigitFacts (W : ResidueGaussianGeometry p) : Prop where
  ev : ∀ (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0}, IsBoundedWeight p γ → IsCenteredEquivariant (D.weightedFiltration γ)
open G1Copy

variable {W : ResidueGaussianGeometry p}
namespace PrimeDigitModel
variable [W.IsDense] (D : PrimeDigitModel W) {γ γ' : ℝ → ℝ≥0} {e e' : MixedSampleSpace → ZMod p}
omit [W.IsDense] in
theorem moveEqIndicatorIdentityG1 (ι : ℕ ↪ ℕ) (g : mixedRenamingGroup) (hγ : IsBoundedWeight p γ) {d : FpSpace p} (hd : d ≠ 0) :
    ((D.B ι).move g).F γ d = D.weightedFiltration γ (moveVar g (linearForm p ι d)) := by
  rw [WeightedProjectiveModel.moveIdentity_6, D.link ι γ d hγ hd, D.eqv γ hγ g _ (linearIndependentUniqueIffLinear hd)]
omit [W.IsDense] in
theorem natDegreeEqAlgebraMapG1 (he : IsUniformLocal e) : ∃ B : WeightedProjectiveModel p W.M, B.m = D.m ∧ ∀ {γ}, IsBoundedWeight p γ →
    D.weightedFiltration γ e = B.F γ (ArithmeticProofFramework.ResidueGeometry.e p 0) := by
  obtain ⟨g, rfl⟩ := locIdentity_32G1 (linearIndependentUniqueIffLinear (ι := .refl ℕ) (algebraMapNeZero_2G1 0)) he
  exact ⟨(D.B _).move g, D.m_B _, fun hγ => (D.moveEqIndicatorIdentityG1 _ g hγ (algebraMapNeZero_2G1 0)).symm⟩
variable [G1Copy.OrthFacts W]
theorem spanIdentity_3G1 {σ : Type} (s : Finset σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • boxSum s u = boxSum s fun α => c • u α := by
  unfold boxSum
  induction s.toList with
  | nil => exact RadialMetricAction.valueEqZero_10 c
  | cons a l ih => exact (boxIdentity c (u a) _).trans (congrArg _ ih)
theorem spanEqZero_3G1 {σ : Type} {s : Finset σ} {u : σ → W.M.F} (h : ∀ α ∈ s, u α = 0) : boxSum s u = 0 := by
  rw [← RadialMetricAction.valueEqZero_3 (boxSum s u), spanIdentity_3G1, boxSum, boxSum]
  exact congrArg _ (List.map_congr_left fun α hα => by rw [h α (Finset.mem_toList.1 hα), RadialMetricAction.valueEqZero_10])
theorem spanIdentity_9G1 {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → W.M.F} {α : σ} (h : ∀ β ≠ α, u β = 0) :
    boxSum Finset.univ u = u α := by
  rw [← Finset.insert_erase (Finset.mem_univ α), spanIdentity_4 (smulBoxIdentityGe (u α) 0) (Finset.notMem_erase α _),
    spanEqZero_3G1 fun β hβ => h β (Finset.ne_of_mem_erase hβ), boxEqTop]
  intro β _
  by_cases hβ : β = α
  · exact ⟨1, 0, by simp [hβ]⟩
  · exact ⟨0, 0, by simp [h β hβ]⟩

theorem constMeasureSmulEqG1 (he : IsUniformLocal e) : SmulBoxSpanDisjointUnionRightData {x | ∃ γ, IsBoundedWeight p γ ∧ x = D.weightedFiltration γ e} where
  zero := ⟨0, .const 0, (D.aevalIff he).symm⟩
  smul := by
    rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.smul c, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.add hγ', (D.add hγ hγ' he).symm⟩
theorem matrixIdentity_173G1 (he : IsUniformLocal e) {γ₀ γ γ'} (linkInProof_2 : IsBoundedWeight p γ₀) (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    conePairing (D.weightedFiltration γ₀ e) (D.weightedFiltration (γ + γ') e) = conePairing (D.weightedFiltration γ₀ e) (D.weightedFiltration γ e) + conePairing (D.weightedFiltration γ₀ e) (D.weightedFiltration γ' e) := by
  obtain ⟨B, -, hB⟩ := D.natDegreeEqAlgebraMapG1 he
  obtain ⟨𝒦, flat, mem, -⟩ := B.flatIdentity (fun _ : Unit => ArithmeticProofFramework.ResidueGeometry.e p 0) (fun _ => coordFunctional p 0)
    (fun _ => (finsuppSingleEqOfNe 0).cofiniteEqAtTopEventuallyCofinite fun h => by simpa [coordFunctional] using LinearMap.congr_fun h (Finsupp.single 0 1))
    fun _ _ => by simp [ArithmeticProofFramework.ResidueGeometry.e, coordFunctional]
  rw [D.add hγ hγ' he, hB linkInProof_2, hB hγ, hB hγ']
  exact flat.add _ (mem _ () hγ).1 _ (mem _ () hγ').1 _ (mem _ () linkInProof_2).1

theorem flatG1 [DigitFacts W] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ γ α, IsBoundedWeight p γ → D.weightedFiltration γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, IsPolarToInvariants x ∧ IsFixedByStabilizer (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, IsBoundedWeight p (γ α)) ∧ x = boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α) := by
  obtain ⟨valuationIdentity_2, indep⟩ := iffCardSubmoduleIndep.1 hE
  obtain ⟨Z, -, hZImpl⟩ := OrthFacts.pt (W := W) Unit hE.1
  have prod := fun (γ γ' : σ → ℝ → ℝ≥0) (hγ : ∀ α, IsBoundedWeight p (γ α)) (hγ' : ∀ α, IsBoundedWeight p (γ' α)) =>
    G1Copy.matrixConditionEqDist indep hZImpl.symm (fun α => D.constMeasureSmulEqG1 (valuationIdentity_2 α))
      (by rintro α _ ⟨γ, hγ, rfl⟩; exact ⟨(DigitFacts.ev D hγ).isCentered _ (valuationIdentity_2 α), (D.eqv γ hγ).aevalEqU (valuationIdentity_2 α)⟩)
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) (submoduleMatrixIsClosed Z).1.zero (submoduleMatrixIsClosed Z).1.zero
  simp only [boxEqTop, matrixEqZero_2, add_zero] at prod
  have box : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, IsBoundedWeight p (γ α)) → (∀ α, IsBoundedWeight p (γ' α)) →
      (boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α)) ⊞₂ (boxSum Finset.univ fun α => D.weightedFiltration (γ' α) (E α)) =
        boxSum Finset.univ fun α => D.weightedFiltration (γ α + γ' α) (E α) := fun γ γ' hγ hγ' => by
    simp only [(prod γ γ' hγ hγ').2.2.2, D.add (hγ _) (hγ' _) (valuationIdentity_2 _)]
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun γ α hγ => ?_, ?_, fun _ hx => hx⟩
  · exact ⟨0, fun _ => .const 0, (spanEqZero_3G1 fun α _ => D.aevalIff (valuationIdentity_2 α)).symm⟩
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, fun α => (hγ α).smul c, by simp only [spanIdentity_3G1, D.smul (hγ _) (valuationIdentity_2 _)]⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, fun α => (hγ α).add (hγ' α), box γ γ' hγ hγ'⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨γ₀, linkInProof_2, rfl⟩
    rw [box γ γ' hγ hγ', (prod γ₀ _ linkInProof_2 fun α => (hγ α).add (hγ' α)).2.2.1, (prod γ₀ γ linkInProof_2 hγ).2.2.1,
      (prod γ₀ γ' linkInProof_2 hγ').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => D.matrixIdentity_173G1 (valuationIdentity_2 α) (linkInProof_2 α) (hγ α) (hγ' α)
  · refine ⟨Pi.single α γ, fun β => ?_, ?_⟩
    · by_cases hβ : β = α
      · rwa [hβ, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hβ]
        exact .const 0
    · rw [spanIdentity_9G1 (α := α) fun β hβ => by rw [Pi.single_eq_of_ne hβ, D.aevalIff (valuationIdentity_2 β)], Pi.single_eq_same]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, (submoduleMatrixIsClosed _).1.spanInProof fun α _ =>
      ((D.eqv _ (hγ α)).aevalEqU (valuationIdentity_2 α)).mono fun _ _ h => congrFun h α⟩
end PrimeDigitModel
end ArithmeticProofFramework.ResidueGeometry
