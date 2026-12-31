import OwnAbc.S07G1.SubCopy

/-!
# Gaussian groundwork G11b: weight extension by disjoint blocks (copied from release, owned as a unit)

Release `spanIdentity_40` (leaf `span40` of `EmbOwn.EL`): from a weighted projective model `B`, pairwise disjoint
coordinate embeddings `t l` and a scale `c`, build a model `B'` whose functionals are the box sums over `l` of `B`'s
functionals pulled back along `t l` and rescaled by `c`. Ingredients (release `OrderDualCondition`, `MeasureFin`,
`ToFunInvFun`, transcribed): the block homomorphism `δ` that moves `GL` into the blocks (`tendstoBound_2C`), the
block models (`elimEqMatrixC`), their pairing (orthogonal across blocks), box sums of compatible models
(`existsSpanUnivC`), and a spectral representation from a weight family (`measureFinC`).
Release definitions in the statement (`boxSum`, `aevalIdentity_12`, `finsuppLcomapDomain`) are unfolded only
through our `rfl` lemmas `bsD`, `aeD`, `flD`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace OwnAbc.S07G1.SpanCopy
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
open RadialMetricAction PointHyperplaneModel

theorem bsD {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (s : Finset σ)
    (u : σ → X) : boxSum s u = (s.toList.map u).foldr (· ⊞₂ ·) 0 := rfl
theorem aeD (p : ℕ) (c μ : ℝ) : aevalIdentity_12 p c μ = c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := rfl
theorem flD {p : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) (φ : FpDual p) :
    finsuppLcomapDomain ι φ = φ ∘ₗ Finsupp.lcomapDomain ι ι.injective := rfl

-- copied from release OrderDualCondition.lean
section
variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem inlIdentityEqZeroC {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : FpSpace p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

theorem valueEqZero_183C (φ : FpDual p) {n : ℕ} (h : n ∉ Set.range ι) : finsuppLcomapDomain ι φ (e p n) = 0 := by
  have : Finsupp.lcomapDomain (M := ZMod p) (R := ZMod p) ι ι.injective (e p n) = 0 := by
    ext m
    exact Finsupp.single_eq_of_ne fun e => h ⟨m, e⟩
  rw [flD, LinearMap.comp_apply, this, map_zero]

theorem zModEqZero_20C (h : Disjoint (Set.range ι) (Set.range ι')) (φ : FpDual p) (v : FpSpace p) :
    finsuppLcomapDomain ι φ (zMod_14 ι' v) = 0 :=
  LinearMap.congr_fun (f := finsuppLcomapDomain ι φ ∘ₗ zMod_14 ι') (g := 0) (inlIdentityEqZeroC fun n => by
    rw [LinearMap.comp_apply, zModIdentity_10]
    exact valueEqZero_183C φ (Set.disjoint_right.1 h ⟨n, rfl⟩)) v

theorem zModNeZero_5C {v : FpSpace p} (h : v ≠ 0) : zMod_14 ι v ≠ 0 := fun e => h (injectiveInProof_8 ι (e.trans (map_zero _).symm))

theorem zModIdentity_152C {g : eventuallyFixingGL p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n)) (v : FpSpace p) : g.1 (zMod_14 ι v) = zMod_14 ι v :=
  LinearMap.congr_fun (f := g.1.toLinearMap ∘ₗ zMod_14 ι) (g := zMod_14 ι) (inlIdentityEqZeroC fun n => by simpa using h n) v

def ZModRangeConditionC (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : eventuallyFixingGL p →* eventuallyFixingGL p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (zMod_14 (t l) v) = zMod_14 (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev OrderDualCondition (t : L → ℕ ↪ ℕ) : Prop := Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem tendstoBound_2C {t : L → ℕ ↪ ℕ} (ht : OrderDualCondition t) (s : Finset L) : ∃ δ : eventuallyFixingGL p →* eventuallyFixingGL p, ZModRangeConditionC t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun _ _ => rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    have ne : ∀ l ∈ s, a ≠ l := fun l hl e => ha (e ▸ hl)
    have new : ∀ g v, (δ g).1 (zMod_14 (t a) v) = zMod_14 (t a) v := fun g => zModIdentity_152C fun n =>
      (hδ g).2 _ fun l hl => Set.disjoint_left.1 (ht (ne l hl)) ⟨n, rfl⟩
    have toLexIdentity : ∀ g, ∀ l ∈ s, ∀ v, (valuationEqOne_7 p (t a) g).1 (zMod_14 (t l) v) = zMod_14 (t l) v := fun g l hl => zModIdentity_152C fun n =>
      subgroupZModRangeEq _ g (Set.disjoint_right.1 (ht (ne l hl)) ⟨n, rfl⟩)
    have comm : ∀ g h, Commute (valuationEqOne_7 p (t a) g) (δ h) := fun g h =>
      Subtype.ext (LinearEquiv.toLinearMap_injective (inlIdentityEqZeroC fun n => by
        change (valuationEqOne_7 p (t a) g).1 ((δ h).1 _) = (δ h).1 ((valuationEqOne_7 p (t a) g).1 _)
        by_cases h₁ : n ∈ Set.range (t a)
        · obtain ⟨m, rfl⟩ := h₁
          rw [← zModIdentity_10, new, zModIdentity_22, new]
        by_cases h₂ : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := h₂
          rw [← zModIdentity_10, (hδ h).1 l hl, toLexIdentity g l hl, toLexIdentity g l hl, (hδ h).1 l hl]
        · have := (hδ h).2 n (by simpa using h₂)
          rw [this, subgroupZModRangeEq _ g h₁, this]))
    refine ⟨MonoidHom.mk' (fun g => valuationEqOne_7 p (t a) g * δ g) fun g h => ?_, fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · rw [map_mul, map_mul, (comm h g).mul_mul_mul_comm]
    · change (valuationEqOne_7 p (t a) g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [new, zModIdentity_22]
      · rw [(hδ g).1 l hl, toLexIdentity g l hl]
    · change (valuationEqOne_7 p (t a) g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl), subgroupZModRangeEq _ g (hn a (Finset.mem_insert_self a s))]

theorem ZModRangeConditionC.toLinearMapOnePoint [Fintype L] {t : L → ℕ ↪ ℕ} (ht : OrderDualCondition t) {δ : eventuallyFixingGL p →* eventuallyFixingGL p} (h : ZModRangeConditionC t Finset.univ δ)
    (g : eventuallyFixingGL p) (l : L) (φ : FpDual p) : toLinearMapOnePoint (δ g) (finsuppLcomapDomain (t l) φ) = finsuppLcomapDomain (t l) (toLinearMapOnePoint g φ) := inlIdentityEqZeroC fun n => by
  have inv : ∀ v, (δ g).1.symm v = (δ g⁻¹).1 v := fun v => by rw [map_inv]; rfl
  change finsuppLcomapDomain (t l) φ ((δ g).1.symm _) = _
  rw [inv]
  by_cases h₁ : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := h₁
    rw [← zModIdentity_10, (h g⁻¹).1 l' (Finset.mem_univ _)]
    rcases eq_or_ne l l' with rfl | ne
    · rw [zModIdentity_18, zModIdentity_18]; rfl
    · rw [zModEqZero_20C (ht ne), zModEqZero_20C (ht ne)]
  · rw [(h g⁻¹).2 n fun l' _ h' => h₁ ⟨l', h'⟩, valueEqZero_183C _ fun h' => h₁ ⟨l, h'⟩,
      valueEqZero_183C _ fun h' => h₁ ⟨l, h'⟩]

end

-- copied from release MeasureFin.lean
section
open RadialMetricAction PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {L : Type}

theorem linearIndependentZMod_3C {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [h] using congrArg (coordFunctional p i) hst, by simpa [h.symm] using congrArg (coordFunctional p j) hst⟩

theorem genInProof_6C {X Y : PointHyperplaneModel a} (h : Compatible X Y) (i j : ℕ) : Y.IsBalancedAt i (X.f j) ∧ Y.IsBalancedAt i (X.h j) := by
  rcases eq_or_ne i j with rfl | ne
  · exact ⟨h.impTopSmulEq (eventuallyGtAtTopMono i) (by simp) (valueNeZero_3 i) (.inr ⟨1, (one_smul _ _).symm⟩),
      h.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono i) (by simp) (eventuallyGtAtTopMono i) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
  · exact ⟨h.impTopSmulEq (eventuallyGtAtTopMono i) (by simp) (valueNeZero_3 j) (.inl (by simp [ne])),
      h.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono i) (by simp) (eventuallyGtAtTopMono j) (.inl (by simp [ne.symm]))⟩

section Block
variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : OrderDualCondition t) {δ : eventuallyFixingGL p →* eventuallyFixingGL p} (hδ : ZModRangeConditionC t Finset.univ δ)
include ht hδ
theorem memUnivRootIffGtC (X : PointHyperplaneModel a) (l : L) :
    IsPointHyperplaneModel (a.comp δ) (fun d => X.F (zMod_14 (t l) d)) fun φ => X.H (finsuppLcomapDomain (t l) φ) :=
  { zModGt_40 X (t l) with
    smul_F g d hd := by rw [Action.subAppEq, X.smul_F _ _ (zModNeZero_5C hd), (hδ g).1 l (Finset.mem_univ l)]
    smul_H g φ hφ := (X.smul_H _ _ (hφ.finsuppLcomapDomain _)).trans (congrArg X.H (hδ.toLinearMapOnePoint ht g l φ)) }
def elimEqMatrixC (X : PointHyperplaneModel a) (l : L) : PointHyperplaneModel (a.comp δ) := (memUnivRootIffGtC ht hδ X l).toModel
theorem coeffIdentityGenEqC (X : PointHyperplaneModel a) (l : L) (i : ℕ) : (elimEqMatrixC ht hδ X l).f i = X.f (t l i) := coeffIdentity_10 X (t l) i
theorem genEqC (X : PointHyperplaneModel a) (l : L) (i : ℕ) : (elimEqMatrixC ht hδ X l).h i = X.h (t l i) := finrankBoundIdentity_2 X (t l) i
theorem genEqGenC {X Y : PointHyperplaneModel a} (h : Compatible X Y) (l l' : L) : Compatible (elimEqMatrixC ht hδ X l) (elimEqMatrixC ht hδ Y l') := by
  simp only [Compatible, IsBalancedAt, coeffIdentityGenEqC, genEqC]
  exact ⟨(genInProof_6C h _ _).1, (genInProof_6C h _ _).2, (genInProof_6C h _ _).1, (genInProof_6C h _ _).2⟩
theorem disjointLeftBlockEqC [DecidableEq L] {X Y : PointHyperplaneModel a} (h : Compatible X Y) (l l' : L) :
    pairing (elimEqMatrixC ht hδ X l) (elimEqMatrixC ht hδ Y l') = if l = l' then pairing X Y else 0 := by
  rw [pairing, coeffIdentityGenEqC, coeffIdentityGenEqC]
  split_ifs with e
  · exact e ▸ h.matrixEqIntegral (valueNeZero_3 _)
  · exact h.matrixEqZero_26 (linearIndependentZMod_3C fun e' => Set.disjoint_left.1 (ht e) ⟨0, rfl⟩ ⟨0, e'.symm⟩)
end Block

section Products
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : BoundedWeight (p := p) → X}
  (hf : ∀ γ γ', conePairing (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
include supp hf
theorem matrixIntegralAddEqC {γ γ' bsInProof_2 : BoundedWeight} (h : ∀ μ, bsInProof_2.1 μ = γ.1 μ + γ'.1 μ) : f bsInProof_2 = f γ ⊞₂ f γ' := by
  have add : ∀ η, conePairing (f η) (f bsInProof_2) = conePairing (f η) (f γ) + conePairing (f η) (f γ') := fun η => by
    rw [hf, hf, hf, ← integral_add (integrableGtGaussianReal supp η.2 γ.2) (integrableGtGaussianReal supp η.2 γ'.2)]
    simp only [h, NNReal.coe_add, mul_add]
  have sq : radius (f γ ⊞₂ f γ') ^ 2 = radius (f bsInProof_2) ^ 2 := by
    rw [powEqMatrix, ← matrixEqPow, ← matrixEqPow, ← matrixEqPow, add, matrixIdentity (f bsInProof_2), matrixIdentity (f bsInProof_2), add, add,
      matrixIdentity (f γ') (f γ)]
    ring
  exact wIdentity ((sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 sq.ge) (by rw [sq, ← matrixEqPow, add])
omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem matrixIntegralConstMulEqC {c : ℝ≥0} {γ γ' : BoundedWeight} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have mul : ∀ η, conePairing (f η) (f γ') = c * conePairing (f η) (f γ) := fun η => by
    rw [hf, hf, ← integral_const_mul]
    simp only [h, NNReal.coe_mul, mul_left_comm]
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, matrixIdentity_9, matrixIdentity_2, mul, matrixIdentity (f γ'), mul]
  ring
end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def measureFinC (P : BoundedWeight (p := p) → PointHyperplaneModel a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', Compatible (P γ) (P γ'))
    (hip : ∀ γ γ', pairing (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (placeInProof : ∀ (I : Set ℝ) (γ : BoundedWeight), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).IsStarExtremal) :
    SpectralRepresentation (P (.const 1)) :=
  have hMatrixIdentity_9 := fun γ γ' => ((hc γ γ').matrixEqIntegral_3 (eventuallyGtAtTopMono 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, ofWeight := P, pairing_ofWeight_eq_integral := hip, one := ⟨rfl, rfl⟩, isStarExtremal_indicator := placeInProof
    add γ γ' _ h := ⟨hc γ γ', matrixIntegralAddEqC supp hip h, matrixIntegralAddEqC supp hMatrixIdentity_9 h⟩
    smul _ _ _ h := ⟨matrixIntegralConstMulEqC hip h, matrixIntegralConstMulEqC hMatrixIdentity_9 h⟩ }

variable [IsAlgClosed K]
theorem existsFoldrBoxC (hM : M.mass = 1) (X₀ : PointHyperplaneModel a) (Y : L → PointHyperplaneModel a) (hc : ∀ i j, Compatible (Y i) (Y j))
    {s : List L} (hs : s.Nodup) : ∃ Z : PointHyperplaneModel a, (∀ d, Z.F d = (s.map fun i => (Y i).F d).foldr (· ⊞₂ ·) 0) ∧
      (∀ φ, Z.H φ = (s.map fun i => (Y i).H φ).foldr (· ⊞₂ ·) 0) ∧
      (∀ V, (∀ i, Compatible (Y i) V) → Compatible Z V ∧ pairing Z V = (s.map fun i => pairing (Y i) V).sum) ∧
      ((∀ i j, i ≠ j → pairing (Y i) (Y j) = 0) → (∀ i, (Y i).IsStarExtremal) → Z.IsStarExtremal) := by
  induction s with
  | nil =>
    refine ⟨(0 : ℝ≥0) • X₀, by simp, by simp, fun V _ => ⟨?_, by simp [pairing, PointHyperplaneModel.f]⟩, fun _ _ => mulZeroValueNonnegGe hM X₀⟩
    have : V.IsBalancedAt 0 0 := (V.antipodal.sEqStep 0).2 (by simp)
    simp only [Compatible, nullConditionEq, smulEqEq, RadialMetricAction.valueEqZero_3, this, and_self]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.1 hs
    obtain ⟨Z, hF, hH, hV, hU⟩ := ih hs
    obtain ⟨matrixInProof_81, hMatrix_43⟩ := hV (Y i) fun j => hc j i
    have sum := boxConditionBox matrixInProof_81.symm
    refine ⟨(Y i).box Z matrixInProof_81.symm, fun d => congrArg ((Y i).F d ⊞₂ ·) (hF d), fun φ => congrArg ((Y i).H φ ⊞₂ ·) (hH φ),
      fun V h => ⟨sum.topBoxCondition (h i) (hV V h).1, ?_⟩, fun supportIdentity placeInProof => IsStarExtremal.mprInProof hM sum ?_ (placeInProof i) (hU supportIdentity placeInProof)⟩
    · rw [sum.tendstoGtAtTop_4 (h i) (hV V h).1, (hV V h).2, List.map_cons, List.sum_cons]
    · rw [pairing, matrixIdentity]
      refine hMatrix_43.trans (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact supportIdentity j i fun e => hi (e ▸ hj)

theorem existsSpanUnivC [Fintype L] (hM : M.mass = 1) (X₀ : PointHyperplaneModel a) (Y : L → PointHyperplaneModel a)
    (hc : ∀ i j, Compatible (Y i) (Y j)) : ∃ Z : PointHyperplaneModel a, (∀ d, Z.F d = boxSum Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = boxSum Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, Compatible (Y i) V) → Compatible Z V ∧ pairing Z V = ∑ i, pairing (Y i) V) ∧
      ((∀ i j, i ≠ j → pairing (Y i) (Y j) = 0) → (∀ i, (Y i).IsStarExtremal) → Z.IsStarExtremal) := by
  simpa only [Finset.sum_map_toList, bsD] using existsFoldrBoxC hM X₀ Y hc (Finset.nodup_toList Finset.univ)

end

-- copied from release ToFunInvFun.lean
section
open RadialMetricAction PointHyperplaneModel
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {L : Type}

theorem spanIdentity_16C {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (h) (s : Finset L) (u : L → M.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ h (boxSum s u) = boxSum s fun l => FiniteMassSubmoduleSystem.mapFiltration φ h (u l) := by
  rw [bsD, bsD]
  induction s.toList with
  | nil => exact coneEqZero φ h
  | cons a l ih => rw [List.map_cons, List.foldr_cons, coneIdentity, ih, List.map_cons, List.foldr_cons]

theorem diteEqLeftEq_7C (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (d : FpSpace p) :
    B.F γ d = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem diteEqLeftEq_5C (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (φ : FpDual p) :
    B.H γ φ = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight ⟨γ, hγ⟩).H φ) := dite_eq_left hγ

theorem subgroupEquivEqAppC (B : WeightedProjectiveModel p M) (ι : ℕ ↪ ℕ) : ∃ B' : WeightedProjectiveModel p M, ∀ γ, IsBoundedWeight p γ →
    (∀ d, B'.F γ d = B.F γ (zMod_14 ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (finsuppLcomapDomain ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, _, B.B.finrankBound B.mass ι, B.φ, B.rank_app⟩, fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩
  · rw [diteEqLeftEq_7C _ hγ, diteEqLeftEq_7C _ hγ]
    exact congrArg (fun X : PointHyperplaneModel _ => FiniteMassSubmoduleSystem.mapFiltration B.φ _ (X.F d)) (B.B.finrankBoundIdentity_3 B.mass ι ⟨γ, hγ⟩)
  · rw [diteEqLeftEq_5C _ hγ, diteEqLeftEq_5C _ hγ]
    exact congrArg (fun X : PointHyperplaneModel _ => FiniteMassSubmoduleSystem.mapFiltration B.φ _ (X.H φ)) (B.B.finrankBoundIdentity_3 B.mass ι ⟨γ, hγ⟩)

def toFunInvFunC {c : ℝ≥0} (hc : 0 < c) (γ : BoundedWeight (p := p)) : BoundedWeight (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ aevalIdentity_12 p c), (aevalIdentity_72 (p := p) γ.2 hc).smul _⟩

theorem indicatorToNNReal_4C {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : BoundedWeight (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (toFunInvFunC hc γ).1 μ = 0 ∨ ∃ n : ℤ, (toFunInvFunC hc γ).1 μ = μ * (p : ℝ) ^ n := by
  have e : (toFunInvFunC hc γ).1 μ = c⁻¹ * I.indicator Real.toNNReal (aevalIdentity_12 p c μ) := congrArg (c⁻¹ * ·) (h _)
  by_cases hI : aevalIdentity_12 p c μ ∈ I
  · refine .inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
    rw [e, Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ (zero_le_one.trans (aevalIdentityMemIco_2 (NNReal.coe_pos.2 hc) hμ).1), aeD, zpow_neg]
    field_simp
  · exact .inl (by rw [e, Set.indicator_of_notMem hI, mul_zero])

theorem measureAevalIdentityC {c : ℝ≥0} (hc : 0 < c) (γ γ' : BoundedWeight (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (aevalIdentity_12 p c) =
      n * ∫ μ, ((toFunInvFunC hc γ).1 μ * (toFunInvFunC hc γ').1 μ : ℝ) ∂m := by
  have measurableGtENNReal : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [integral_smul_nnreal_measure, integral_map (DisjointLeftFactTheory.measurableAevalIdentity _).aemeasurable measurableGtENNReal.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_assoc, ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun μ => ?_))
  simp only [toFunInvFunC, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_pow, Function.comp_apply]
  ring

theorem spanIdentity_40C (B : WeightedProjectiveModel p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : OrderDualCondition t) {c : ℝ≥0}
    (hc : 0 < c) :
    ∃ B' : WeightedProjectiveModel p M, ∀ γ, IsBoundedWeight p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • boxSum Finset.univ fun l => B.F (γ ∘ aevalIdentity_12 p c) (zMod_14 (t l) d)) ∧
      ∀ φ, IsNonzeroFinitelySupported p φ → B'.H γ φ = c⁻¹ • boxSum Finset.univ fun l => B.H (γ ∘ aevalIdentity_12 p c) (finsuppLcomapDomain (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := tendstoBound_2C (p := p) ht Finset.univ
  let Y : BoundedWeight → L → PointHyperplaneModel (B.a.comp δ) := fun γ => elimEqMatrixC ht hδ (B.B.ofWeight (toFunInvFunC hc γ))
  have compat : ∀ γ γ' l l', Compatible (Y γ l) (Y γ' l') := fun γ γ' => genEqGenC ht hδ (B.B.topBoxCondition _ _)
  have prod : ∀ γ γ' l l', pairing (Y γ l) (Y γ' l') =
      if l = l' then ∫ μ, ((toFunInvFunC hc γ).1 μ * (toFunInvFunC hc γ').1 μ : ℝ) ∂B.B.m else 0 := fun γ γ' l l' => by
    rw [disjointLeftBlockEqC ht hδ (B.B.topBoxCondition _ _), B.B.pairing_ofWeight_eq_integral]
  choose Z hF hH hV hU using fun γ => existsSpanUnivC B.mass (Y γ (Classical.arbitrary L)) (Y γ) (compat γ γ)
  have mulMemOfReal : ∀ γ γ' l, Compatible (Y γ l) (Z γ') := fun γ γ' l => (hV γ' _ fun l' => compat γ' γ l' l).1.symm
  have := B.B.fin
  let S := measureFinC Z (((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • B.B.m.map (aevalIdentity_12 p c))
    (by rw [Measure.smul_apply, aevalIdentityEqZero_5 B.B.supp (NNReal.coe_pos.2 hc), _root_.smul_zero])
    (fun γ γ' => (hV γ _ (mulMemOfReal γ γ')).1) (fun γ γ' => ?_)
    fun I γ hγ => hU γ (fun l l' ne => by rw [prod, ite_eq_right ne]) fun l => ?_
  · refine ⟨⟨B.M₀, B.mass, _, _, S, B.φ, B.rank_app⟩, fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩
    · rw [diteEqLeftEq_7C _ hγ, spanIdentity_3]
      refine (congrArg _ (hF ⟨γ, hγ⟩ d)).trans ((spanIdentity_16C _ _ _ _).trans (spanIdentity fun l _ => ?_))
      exact (diteEqLeftEq_7C B (toFunInvFunC hc ⟨γ, hγ⟩).2 _).symm.trans (B.smulEq (aevalIdentity_72 hγ hc) _ (zModNeZero_5C hd))
    · rw [diteEqLeftEq_5C _ hγ, spanIdentity_3]
      refine (congrArg _ (hH ⟨γ, hγ⟩ φ)).trans ((spanIdentity_16C _ _ _ _).trans (spanIdentity fun l _ => ?_))
      exact (diteEqLeftEq_5C B (toFunInvFunC hc ⟨γ, hγ⟩).2 _).symm.trans (B.smulTopEq (aevalIdentity_72 hγ hc) _ (hφ.finsuppLcomapDomain _))
  · have one : ∀ l, pairing (Y γ l) (Z γ') = ∫ μ, ((toFunInvFunC hc γ).1 μ * (toFunInvFunC hc γ').1 μ : ℝ) ∂B.B.m := fun l => by
      rw [pairing, matrixIdentity]
      refine (hV γ' _ fun l' => compat γ' γ l' l).2.trans ?_
      simp only [prod, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
    rw [(hV γ _ (mulMemOfReal γ γ')).2, measureAevalIdentityC hc]
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_natCast]
  · exact (B.B.limIcc B.mass _ fun μ => indicatorToNNReal_4C hc hγ).finrankBound B.mass (t l)

end

end OwnAbc.S07G1.SpanCopy

section Audit
open OwnAbc.S07G1.SpanCopy
#g1_direct spanIdentity_40C
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; spanIdentity_40C ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.spanIdentity_40
end Audit
