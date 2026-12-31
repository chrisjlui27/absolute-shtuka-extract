import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.BoxHxEq
import OwnAbc.S07G1.Cmds

/-!
# Gaussian groundwork G12b: orthogonal cones add like a product (copied from release `BoxHxEq`, owned)

For two cones `𝒦`, `𝒮` (closed under `0`, scaling, `⊞`, with additive pairing) that are orthogonal, the map
`(x, y) ↦ x ⊞ y` is an isometric embedding of the product: `d(x⊞y, x'⊞y')² = d(x,x')² + d(y,y')²`, pairings add,
and `⊞` regroups. Proof: CN-inequality bound one way (`distBound_191C`), and the other way the midpoint
parallelogram lemma (`distBound_161C`) on the quadrilateral `x⊞y, x'⊞y, x'⊞y', x⊞y'` whose opposite sides are
translates (`distIdentity_138C`). Release `distIdentity_39` (used by the copied flat proofs) is `prodC`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace OwnAbc.S07G1.BoxCopy
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0
open ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
open RadialMetricAction IsCompleteCAT0
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem mulMemOfRealC : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

theorem midIdentity_9C {V u u' : X} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  refine (pIdentity mulMemOfRealC ?_ ?_).symm
  · rw [distIdentity_54 h, ← distIdentity_13 u u' mulMemOfRealC]
    exact (distBound u V (mid u u') V).trans_eq (by rw [dist_self, add_zero, mid])
  · rw [distIdentity_54 h, ← distIdentity_16 u u' mulMemOfRealC]
    exact (distBound (mid u u') V u' V).trans_eq (by rw [dist_self, add_zero, mid])

omit [RadialMetricAction X] in
theorem midIdentity_12C {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  refine pIdentity mulMemOfRealC ?_ ?_
  · have := dist_geodesicPoint_le a b a c mulMemOfRealC
    rw [dist_self, dist_comm b c] at this
    change dist (geodesicPoint a b (1 / 2)) (geodesicPoint a c (1 / 2)) ≤ _
    generalize geodesicPoint a b (1 / 2) = P at this ⊢
    generalize geodesicPoint a c (1 / 2) = Q at this ⊢
    linarith
  · have := dist_geodesicPoint_le a c d c mulMemOfRealC
    rw [dist_self] at this
    change dist (geodesicPoint a c (1 / 2)) (geodesicPoint d c (1 / 2)) ≤ _
    generalize geodesicPoint a c (1 / 2) = P at this ⊢
    generalize geodesicPoint d c (1 / 2) = Q at this ⊢
    linarith

omit [RadialMetricAction X] in
theorem distBound_161C {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have ac : mid a c = mid (mid a b) (mid d c) := midIdentity_12C (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have valuationLePow : mid b d = mid (mid a b) (mid d c) := by
    rw [midIdentity_2 a b, midIdentity_2 d c] at h₀ ⊢
    exact midIdentity_12C ((dist_comm _ _).trans (h₂.trans h₀.symm)).le ((dist_comm _ _).trans (h₁.trans h₀.symm)).le
  have cn := distBound_20 a b (mid (mid a b) (mid d c))
  have e₀ : dist (mid (mid a b) (mid d c)) (mid a b) = 1 / 2 * β := by
    rw [dist_comm, ← h₀]; exact distIdentity_13 _ _ mulMemOfRealC
  have e₁ : dist (mid (mid a b) (mid d c)) a = 1 / 2 * dist a c := by
    rw [dist_comm, ← ac]; exact distIdentity_13 _ _ mulMemOfRealC
  have e₂ : dist (mid (mid a b) (mid d c)) b = 1 / 2 * dist b d := by
    rw [dist_comm, ← valuationLePow]; exact distIdentity_13 _ _ mulMemOfRealC
  rw [e₀, e₁, e₂] at cn
  linarith

theorem matrixBound_24C (x y x' y' : X) : conePairing x x' + conePairing x y' + (conePairing y x' + conePairing y y') ≤ conePairing (x ⊞₂ y) (x' ⊞₂ y') := by
  have h := matrixBound (x' ⊞₂ y') x y
  rw [matrixIdentity _ x, matrixIdentity _ y, matrixIdentity _ (x ⊞₂ y)] at h
  linarith [matrixBound x x' y', matrixBound y x' y']

section Prod
variable {𝒦 setInProof_5 : Set X} (spanInProof_19 : SmulBoxSpanDisjointUnionRightData 𝒦) (midInProof_3 : SmulBoxSpanDisjointUnionRightData setInProof_5) (h : ∀ x ∈ 𝒦, ∀ y ∈ setInProof_5, conePairing x y = 0)

include h in
theorem powIdentity_122C {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ setInProof_5) : radius (x ⊞₂ y) ^ 2 = radius x ^ 2 + radius y ^ 2 := by
  rw [powEqMatrix, h x hx y hy, mul_zero, add_zero]

include h in
theorem distBound_191C {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  have := matrixBound_24C x y x' y'
  rw [h x hx y' hy', matrixIdentity y x', h x' hx' y hy] at this
  rw [integrableOnEqIoi, integrableOnEqIoi x, integrableOnEqIoi y, powIdentity_122C h hx hy, powIdentity_122C h hx' hy']
  linarith

include midInProof_3 h in
theorem distIdentity_138C {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [boxMidIdentityEq x, boxMidIdentityEq x]
  exact distIdentity_54 (by rw [h x hx _ (midInProof_3.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero])

include spanInProof_19 midInProof_3 h
theorem distIdentity_69C {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have add : ∀ z ∈ setInProof_5, conePairing z (x ⊞₂ x') = conePairing z x + conePairing z x' := fun z hz => by
    rw [matrixIdentity z, matrixIdentity z, matrixIdentity z, h _ (spanInProof_19.box x hx x' hx') z hz, h x hx z hz, h x' hx' z hz, add_zero]
  have mem : mid x x' ∈ 𝒦 := by rw [midIdentity]; exact spanInProof_19.smul _ _ (spanInProof_19.box x hx x' hx')
  have low := distBound_161C (a := x ⊞₂ y) (b := x' ⊞₂ y) (c := x' ⊞₂ y') (d := x ⊞₂ y') (β := dist y y')
    (by rw [midIdentity_9C (add y hy), midIdentity_9C (add y' hy'), distIdentity_138C midInProof_3 h mem hy hy'])
    (by rw [distIdentity_138C midInProof_3 h hx' hy' hy, dist_comm]) (distIdentity_138C midInProof_3 h hx hy hy')
  rw [distIdentity_54 (add y hy)] at low
  have up := distBound_191C h hx' hx hy hy'
  rw [dist_comm x' x] at up
  linarith [distBound_191C h hx hx' hy hy']

theorem matrixIdentity_301C {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' := by
  rw [conePairing, distIdentity_69C spanInProof_19 midInProof_3 h hx hx' hy hy', powIdentity_122C h hx hy, powIdentity_122C h hx' hy', conePairing, conePairing]
  ring

theorem boxHxEqC {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hxx := spanInProof_19.box x hx x' hx'
  have hyyImpl := midInProof_3.box y hy y' hy'
  have sq : radius ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = radius ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')) ^ 2 := by
    rw [powIdentity_122C h hxx hyyImpl, powEqMatrix, powEqMatrix x x', powEqMatrix y y', powIdentity_122C h hx hy,
      powIdentity_122C h hx' hy', matrixIdentity_301C spanInProof_19 midInProof_3 h hx hx' hy hy']
    ring
  refine (wIdentity ((sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 sq).ge ?_).symm
  rw [sq, matrixIdentity_301C spanInProof_19 midInProof_3 h hxx hx hyyImpl hy, matrixIdentity_301C spanInProof_19 midInProof_3 h hxx hx' hyyImpl hy', powIdentity_122C h hxx hyyImpl,
    powEqMatrix x x', powEqMatrix y y']
  have h₁ := matrixBound x x x'
  have h₂ := matrixBound x' x x'
  have h₃ := matrixBound y y y'
  have h₄ := matrixBound y' y y'
  rw [matrixEqPow, matrixIdentity _ (_ ⊞₂ _)] at h₁ h₂ h₃ h₄
  linarith [matrixIdentity x x', matrixIdentity y y']

end Prod


/-- **Orthogonal cones add like a product** (ours; release `distIdentity_39`). -/
theorem prodC {𝒦 𝒮 : Set X} (h𝒦 : SmulBoxSpanDisjointUnionRightData 𝒦) (h𝒮 : SmulBoxSpanDisjointUnionRightData 𝒮)
    (h : ∀ x ∈ 𝒦, ∀ y ∈ 𝒮, conePairing x y = 0) {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ 𝒮)
    (hy' : y' ∈ 𝒮) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨distIdentity_69C h𝒦 h𝒮 h hx hx' hy hy', matrixIdentity_301C h𝒦 h𝒮 h hx hx' hy hy', boxHxEqC h𝒦 h𝒮 h hx hx' hy hy'⟩

end OwnAbc.S07G1.BoxCopy

section Audit
open OwnAbc.S07G1.BoxCopy
#g1_direct prodC
end Audit
