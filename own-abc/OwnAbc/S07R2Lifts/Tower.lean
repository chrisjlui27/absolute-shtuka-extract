import P.ResidueGeometry.ResidueBoundAssembly.Arithmetic
import OwnAbc.Audit

/-!
# Step 7 round 2, lifts: the tower facts (`cons`, release `submoduleHj`), one layer down

See `research/step7-core/round2/lifts-memo.md` §2 for the plain math. Release: `submoduleHj` (8,698), whose proof is
`PrimeNeZeroCondition_48.polynomialIdentity_2` (= `GoodRuleTower.step` + `LiftingModel.Lift.box` + `Lift.mono` +
`liftInProof_2`) and three digit-truncation transport lemmas.

Ours: `cons_of`. It does **not** use `Lift.box` (the box of two lifts is a lift): only the *polarity* of the box,
`LiftBoxPolar`. The Le-stability of the box, which the release gets from `Lift.mono` applied to the box lift, is
derived here from the self-Le of each factor and the independence exchange `Exchange` (two applications).
-/

set_option autoImplicit false

noncomputable section

namespace OwnAbc.S07R2Lifts
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open scoped NNReal

/-! ## The imported inputs, each as a named statement -/

/-- (M) **Monotonicity of lifts** (release `LiftingModel.Lift.mono`): two lifts in one lifting model, with
`ϱ ≤ ϱ'` and `γ ≤ γ'` on `[1, p)`, satisfy the carry identity `Le q q'`. -/
def LiftMono : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (O : LiftingModel D η l G), IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {ϱ ϱ' : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltrationRule W (j + 1)},
      O.Lift ϱ γ q → O.Lift ϱ' γ' q' → ϱ ≤ ϱ' → (∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) → Le q q'

/-- (P) **Polarity of the box of two lifts** (inside release `Lift.box`: `IsAsymptotic.zMod_3` applied to the
asymptotic digit filtration of the box, `Lift.matrixInProof_149`). -/
def LiftBoxPolar : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (O : LiftingModel D η l G), IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {ϱ ϱ' : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltrationRule W (j + 1)},
      O.Lift ϱ γ q → O.Lift ϱ' γ' q' → ∀ L, IsUniformLocal L → IsPolarToInvariants (q L ⊞₂ q' L)

/-- (U₀) **The pulled-back rule is a lift** (release `LiftingModel.liftInProof_2`): `G.up (j+1)` is a lift with
`ϱ = 1`, `γ = 0`. -/
def LiftUp : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (O : LiftingModel D η l G), IsAdmissibleWindow p η l → IsGoodRule D η l j G →
      O.Lift 1 0 (G.up (j + 1))

/-- (X) **Independence exchange** (release `distIdentity_2`, third component): for `x, x'` fixed by the stabiliser
of `Z`, `y, y'` fixed by that of an independent `Z'`, with `x`, `x'`, `x ⊞ x'` polar,
`(x ⊞ y) ⊞ (x' ⊞ y') = (x ⊞ x') ⊞ (y ⊞ y')`. -/
def Exchange : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
    {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}, Indep Z Z' → ∀ {x x' y y' : W.M.F},
    IsPolarToInvariants x → IsPolarToInvariants x' → IsPolarToInvariants (x ⊞₂ x') → IsFixedByStabilizer Z x →
    IsFixedByStabilizer Z x' → IsFixedByStabilizer Z' y → IsFixedByStabilizer Z' y' →
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y')

/-- (F) An equivariant rule's value at `E` is fixed by the stabiliser of `E` (release `Eqv.aevalEqU`). -/
def FixedOfEqv : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} [Fintype Γ]
    {x : (MixedSampleSpace → Γ) → W.M.F}, Eqv x → ∀ {E : MixedSampleSpace → Γ}, IsUniformLocal E →
      IsFixedByStabilizer E (x E)

/-- (E) The box of two equivariant rules is equivariant (release `Eqv.box`: the renaming action commutes with ⊞). -/
def EqvBox : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} [Fintype Γ]
    {x y : (MixedSampleSpace → Γ) → W.M.F}, Eqv x → Eqv y → Eqv fun E => x E ⊞₂ y E

/-- (Pr) A uniform pair has uniform, independent components, and so does the sheared pair `(E + E', E')`
(release `indepIff`, `IsUniformLocal.addGt`). -/
def UniformPair : Prop :=
  ∀ {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : MixedSampleSpace → Γ}, IsUniformLocal (pairVariables E E') →
    IsUniformLocal E ∧ IsUniformLocal E' ∧ Indep E E' ∧ IsUniformLocal (pairVariables (fun ω => E ω + E' ω) E')

/-- (D) Digit truncation: composing truncations, and transporting `Le` and centred equivariance from level `i` to
level `n ≥ i` (release `addIdentity_22`, `xLePow_3`, `eqvTop`). -/
def UpTransport : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {i j n : ℕ}, i ≤ j → j ≤ n →
    (∀ x : PrimePowerFiltrationRule W i, (x.up j).up n = x.up n) ∧
    (∀ x y : PrimePowerFiltrationRule W j, Le x y → Le (x.up n) (y.up n)) ∧
    (∀ x : PrimePowerFiltrationRule W j, IsCenteredEquivariant x → IsCenteredEquivariant (x.up n))

/-! ## The layer: one tower step -/

/-- **Self-Le of a box from self-Le of its factors** (ours). If `Le q q`, `Le q' q'`, both are centred equivariant
and their box is polar at every uniform variable, then `Le (q ⊞ q') (q ⊞ q')`:
`B(E+E') ⊞ B(E') = (q(E+E') ⊞ q(E')) ⊞ (q'(E+E') ⊞ q'(E'))` (exchange, `E+E' ⊥ E'`)
`= (q E ⊞ q E') ⊞ (q' E ⊞ q' E')` (the two self-Le's) `= B(E) ⊞ B(E')` (exchange, `E ⊥ E'`). -/
theorem box_selfLe (ex : Exchange) (fix : FixedOfEqv) (pr : UniformPair)
    {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {m : ℕ}
    {q q' : PrimePowerFiltrationRule W m} (hq : IsCenteredEquivariant q) (hq' : IsCenteredEquivariant q')
    (lq : Le q q) (lq' : Le q' q') (pol : ∀ L, IsUniformLocal L → IsPolarToInvariants (q L ⊞₂ q' L)) :
    Le (fun E => q E ⊞₂ q' E) (fun E => q E ⊞₂ q' E) := by
  intro E E' hE
  obtain ⟨u, u', ind, hS⟩ := pr hE
  obtain ⟨uS, -, indS, -⟩ := pr hS
  have exS := ex indS (hq.isCentered _ uS) (hq'.isCentered _ uS) (pol _ uS) (fix hq.eqv uS) (fix hq'.eqv uS)
    (fix hq.eqv u') (fix hq'.eqv u')
  have exE := ex ind (hq.isCentered _ u) (hq'.isCentered _ u) (pol _ u) (fix hq.eqv u) (fix hq'.eqv u)
    (fix hq.eqv u') (fix hq'.eqv u')
  show (q (fun ω => E ω + E' ω) ⊞₂ q' (fun ω => E ω + E' ω)) ⊞₂ (q E' ⊞₂ q' E') = (q E ⊞₂ q' E) ⊞₂ (q E' ⊞₂ q' E')
  rw [← exS, lq E E' hE, lq' E E' hE, exE]

/-- **One tower step** (ours): in a good rule tower, with `g = G_j.up (j+1)` and `q = G_{j+1}`,
`Le g q`, `q ⊞ g` is centred equivariant, and `Le (q ⊞ g) (q ⊞ g)`. Release:
`PrimeNeZeroCondition_48.polynomialIdentity_2`. -/
theorem towerStep (mono : LiftMono) (pol : LiftBoxPolar) (up : LiftUp) (ex : Exchange) (fix : FixedOfEqv)
    (eb : EqvBox) (pr : UniformPair)
    {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ}
    (h : IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ IsCenteredEquivariant (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := up O h hG
  have polar := pol O h hG hG' hb
  refine ⟨mono O h hG hb hG' le_rfl (fun _ _ => zero_le), ⟨eb hG'.isCenteredEquivariant.eqv hb.isCenteredEquivariant.eqv,
    polar⟩, ?_⟩
  exact box_selfLe ex fix pr hG'.isCenteredEquivariant hb.isCenteredEquivariant
    (mono O h hG hG' hG' le_rfl fun _ _ => le_rfl) (mono O h hG hb hb le_rfl fun _ _ => le_rfl) polar

set_option maxHeartbeats 2000000 in
open Arithmetic.E.WidthExponentTheory Arithmetic.E.DenseGeometryEstimates in
/-- **`cons` from the tower step** (ours; release `submoduleHj`, statement `PrimeNeZeroCondition_48`). -/
theorem cons_of (mono : LiftMono) (pol : LiftBoxPolar) (up : LiftUp) (ex : Exchange) (fix : FixedOfEqv)
    (eb : EqvBox) (pr : UniformPair) (ut : UpTransport) : PrimeNeZeroCondition_48 := by
  intro p _ _ W₀ n j η l S h hS hj
  obtain ⟨D, L, hL⟩ := hS
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, eqvRefl, flat⟩ := towerStep mono pol up ex fix eb pr h L j
  have T := ut (W := S.W) (i := j) (j := j + 1) (n := n) j.le_succ hj'
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (T.1 (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨T.2.1 _ _ le, ?_, ?_⟩
  · exact T.2.2 (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) eqvRefl
  · exact T.2.1 (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) flat

/-! ## One layer further: the polarity of the box (P = A + Pa) -/

/-- (A) **The box of two lifts is asymptotic to a digit filtration** with bounded weights (release: the private
`Lift.matrixInProof_149`, re-run below as `asymBox_imported`; the weights are `liftDigitWeight (ϱ+ϱ') (γ+γ')`). -/
def AsymBox : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (O : LiftingModel D η l G), IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {ϱ ϱ' : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltrationRule W (j + 1)},
      O.Lift ϱ γ q → O.Lift ϱ' γ' q' → ∀ L, IsUniformLocal L →
        ∃ c : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (c i)) ∧
          IsAsymptotic (truncEntropySum W (j + 1) L) (q L ⊞₂ q' L) (digitFiltration D (j + 1) c L)

/-- (Pa) **Polarity transfers along asymptotic equality to a digit filtration** (release `IsAsymptotic.zMod_3`,
first component at `t = 0`). -/
def PolarOfAsym : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {m : ℕ}
    {E : MixedSampleSpace → ZMod (p ^ m)}, IsUniformLocal E → 3 ≤ p → ∀ {c : ℕ → ℝ → ℝ≥0},
    (∀ i, IsBoundedWeight p (c i)) → ∀ {x : W.M.F}, IsAsymptotic (truncEntropySum W m E) x (digitFiltration D m c E) →
      IsPolarToInvariants x

/-- `LiftBoxPolar` from (A) and (Pa) (ours). -/
theorem liftBoxPolar_of (asym : AsymBox) (pa : PolarOfAsym) : LiftBoxPolar := by
  intro p _ W _ D η l j G O h hG ϱ ϱ' γ γ' q q' hq hq' L hL
  obtain ⟨c, hc, ha⟩ := asym O h hG hq hq' L hL
  exact pa hL (by have := h.seven_le; omega) hc ha

/-! ## The shared core: existence of the good rule tower (release `strictMonoEqUniv`, via `finrankEqSpan`) -/

/-- (T1) **A lifting model exists over every good rule** (release `massSubgroupZMod`: an ultralimit of the stable
GL action plus a weighted projective model). -/
def ModelExists : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j}, IsAdmissibleWindow p η l → IsGoodRule D η l j G → Nonempty (LiftingModel D η l G)

/-- (T2) **The scaled low-digit extension is a lift** with constant weight `l` (release `liftInProof_5` scaled by
`Lift.smul`). -/
def LowLift : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (O : LiftingModel D η l G), IsAdmissibleWindow p η l → IsGoodRule D η l j G →
      O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal) fun E => l.toNNReal • lowDigitExtension G E

/-- (T3) **From a constant-weight lift to a tent-weight lift** (release `LiftingModel.liftEqLab` at `S = univ`, the
projective-line (`lab`) construction at the point 6; its identity for `lab` is not used here). -/
def TentLift : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (O : LiftingModel D η l G), IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {x : PrimePowerFiltrationRule W (j + 1)}, O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal) x →
      ∃ q, O.Lift (hiEndNNReal η l) (windowTent η l) q

/-- (T4) **Rounding the tent to the window indicator** (release `LiftingModel.distLePow_6`: a limit of lifts). -/
def Rounding : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (O : LiftingModel D η l G), IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {q : PrimePowerFiltrationRule W (j + 1)}, O.Lift (hiEndNNReal η l) (windowTent η l) q →
      ∃ G', O.Lift 1 (windowIndicator η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, IsUniformLocal L →
        dist (shiftProj W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

/-- (T5) **A window-indicator lift is a good rule one level up** (release `LiftingModel.Lift.algebIdentity`). -/
def GoodOfLift : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {j : ℕ}
    {G : PrimePowerFiltrationRule W j} (O : LiftingModel D η l G), IsAdmissibleWindow p η l → IsGoodRule D η l j G →
    ∀ {G' : PrimePowerFiltrationRule W (j + 1)}, O.Lift 1 (windowIndicator η l) G' → IsGoodRule D η l (j + 1) G'

/-- (T0) **The zero rule is good at level 0** (release `algebIdentity_2`). -/
def ZeroGood : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ},
    IsAdmissibleWindow p η l → IsGoodRule D η l 0 fun _ => 0

/-- **One step of the tower exists** (ours; release `finrankEqSpan`): over a good rule `G` at level `j` there are a
good `G'` at level `j+1` and a tent lift `q` with `IsGoodStep G G' q`. Plain math: model `O` (T1); the scaled
low-digit extension is a constant-weight lift (T2); turn it into a tent lift `q` (T3); round `q` to a
window-indicator lift `G'` with the `ρ`-estimate (T4); `G'` is good (T5). -/
theorem towerStepExists (T1 : ModelExists) (T2 : LowLift) (T3 : TentLift) (T4 : Rounding) (T5 : GoodOfLift)
    {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ}
    (h : IsAdmissibleWindow p η l) {j : ℕ} {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G) :
    ∃ G' q, IsGoodRule D η l (j + 1) G' ∧ IsGoodStep D η l G G' q := by
  obtain ⟨O⟩ := T1 h hG
  obtain ⟨q, hq⟩ := T3 O h hG (T2 O h hG)
  obtain ⟨G', hG', hρ⟩ := T4 O h hG hq
  exact ⟨G', q, T5 O h hG hG', O, hG', hq, hρ⟩

/-- **The good rule tower exists** (ours; release `strictMonoEqUniv`): start at the zero rule (T0) and choose
one step at a time (`towerStepExists`). -/
theorem towerExists_of (T0 : ZeroGood) (T1 : ModelExists) (T2 : LowLift) (T3 : TentLift) (T4 : Rounding)
    (T5 : GoodOfLift) {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} (h : IsAdmissibleWindow p η l) : Nonempty (GoodRuleTower D η l) := by
  choose G' q hg hs using fun (j : ℕ) (G : {G : PrimePowerFiltrationRule W j // IsGoodRule D η l j G}) =>
    towerStepExists T1 T2 T3 T4 T5 h G.2
  let S : ∀ j, {G : PrimePowerFiltrationRule W j // IsGoodRule D η l j G} := fun j =>
    Nat.rec ⟨fun _ => 0, T0 h⟩ (fun j G => ⟨G' j G, hg j G⟩) j
  exact ⟨⟨fun j => (S j).1, fun j => q j (S j), rfl, fun j => (S j).2, fun j => hs j (S j)⟩⟩

/-! ## The release's inputs plugged in -/

theorem liftMono_imported : LiftMono := by
  intro p _ W _ D η l j G O h hG ϱ ϱ' γ γ' q q' hq hq' hϱ hγ
  exact LiftingModel.Lift.mono h hG hq hq' hϱ hγ

theorem liftUp_imported : LiftUp := fun O h hG => O.liftInProof_2 h hG

theorem exchange_imported : Exchange := by
  intro p _ W _ Γ Δ _ _ Z Z' ind x x' y y' hN hN' hNN hx hx' hy hy'
  exact (distIdentity_2 ind hN hN' hNN hx hx' hy hy').2.2

theorem fixedOfEqv_imported : FixedOfEqv := by
  intro p _ W Γ _ x hx E hE
  exact hx.aevalEqU hE

theorem eqvBox_imported : EqvBox := fun hx hy => hx.box hy

theorem uniformPair_imported : UniformPair := fun hE =>
  ⟨hE.computableGt, hE.snd, hE.pEqZero, hE.addGt id⟩

theorem upTransport_imported : UpTransport := fun hij hjn =>
  ⟨fun x => PrimeCharPCondition_3.addIdentity_22 hij hjn x, fun _ _ le => PrimeCharPCondition_3.xLePow_3 hjn le,
    fun _ hx => PrimeCharPCondition_3.eqvTop hjn hx⟩

/-- The box polarity, extracted from the release's `Lift.box` (the narrowest release statement that contains it). -/
theorem liftBoxPolar_imported : LiftBoxPolar := by
  intro p _ W _ D η l j G O h hG ϱ ϱ' γ γ' q q' hq hq' L hL
  exact (LiftingModel.Lift.box h hG hq hq').isCenteredEquivariant.isCentered L hL

theorem cons_imported : Arithmetic.E.WidthExponentTheory.PrimeNeZeroCondition_48 :=
  cons_of liftMono_imported liftBoxPolar_imported liftUp_imported exchange_imported fixedOfEqv_imported
    eqvBox_imported uniformPair_imported upTransport_imported


theorem polarOfAsym_imported : PolarOfAsym := by
  intro p _ W _ D m E hE hp c hc x ha
  simpa using (IsAsymptotic.zMod_3 hE hp hc ha).1 0

section AsymBox
open LiftingModel IsDenseAtTopTheory ConjMetricSpaceTheory
/-- The release's private `Lift.matrixInProof_149`, re-run verbatim (imported application). -/
theorem asymBox_imported : AsymBox := by
  intro p _ W _ D η l j G O h hG ϱ ϱ' γ γ' q q' hq hq' L hL
  refine ⟨liftDigitWeight η l j (ϱ + ϱ') (γ + γ'), exactsConst (hq.isBoundedWeight.add hq'.isBoundedWeight), ?_⟩
  obtain ⟨B, hB⟩ := hL.existsIndRangeIdentity
  obtain ⟨topInProof, -, -, comapBoundZeroLeOneLe, -⟩ := matrixSpanRange (D := D) hL hB
  change IsAsymptotic _ _ (liftDigitFiltration D η l j (ϱ + ϱ') (γ + γ') L)
  rw [totalDegreeLeA hq.isBoundedWeight hq'.isBoundedWeight hL]
  exact (matrixInProof_107 topInProof (comapBoundZeroLeOneLe _ (exactsConst hq.isBoundedWeight))
    (comapBoundZeroLeOneLe _ (exactsConst hq'.isBoundedWeight)) (hq.isAsymptotic_digitFiltration L hL)
    (hq'.isAsymptotic_digitFiltration L hL)).2 (by rw [hq.lowIdentity h hG hq' hL, ← liftDigitFiltration,
      ← liftDigitFiltration, matrixEqMeasure h hq.isBoundedWeight hq'.isBoundedWeight hL])
end AsymBox

theorem cons_imported₂ : Arithmetic.E.WidthExponentTheory.PrimeNeZeroCondition_48 :=
  cons_of liftMono_imported (liftBoxPolar_of asymBox_imported polarOfAsym_imported) liftUp_imported exchange_imported
    fixedOfEqv_imported eqvBox_imported uniformPair_imported upTransport_imported

theorem modelExists_imported : ModelExists := fun h hG => massSubgroupZMod h hG

theorem lowLift_imported : LowLift := by
  intro p _ W _ D η l j G O h hG
  have := (O.liftInProof_5 h hG).smul h hG l.toNNReal
  convert this using 1
  · simp
  · funext μ; simp

theorem tentLift_imported : TentLift := by
  intro p _ W _ D η l j G O h hG x hx
  obtain ⟨q, hq, -⟩ := O.liftEqLab h hG MeasurableSet.univ (Set.subset_univ _) hx
  exact ⟨q, hq⟩

theorem rounding_imported : Rounding := by
  intro p _ W _ D η l j G O h hG q hq
  exact O.distLePow_6 h hG hq

theorem goodOfLift_imported : GoodOfLift := by
  intro p _ W _ D η l j G O h hG G' hG'
  exact hG'.algebIdentity h hG

theorem zeroGood_imported : ZeroGood := fun h => algebIdentity_2 h

theorem towerExists_imported {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]
    {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) : Nonempty (GoodRuleTower D η l) :=
  towerExists_of zeroGood_imported modelExists_imported lowLift_imported tentLift_imported rounding_imported
    goodOfLift_imported h

end OwnAbc.S07R2Lifts
/-! ## Audit commands (copied from `S07Degree/Selection.lean`, renamed; `#audit_direct` from `S07Lifts/LiftFamily.lean`) -/

open Lean Meta Elab Command in
/-- Repository-or-local test: constants of the release (`P`, `Q`, …) or of the current file. -/
def OwnAbc.S07R2Lifts.walkable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]!
  | none => true

open Lean Meta Elab Command in
/-- The closure of `c`, pruned at non-repository modules (Mathlib and core never mention release constants, so
the repository theorems reached are the same as in `OwnAbc.Audit.closure`). -/
def OwnAbc.S07R2Lifts.closureFrom (env : Environment) (start : Array Name) (ctors : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless OwnAbc.S07R2Lifts.walkable env n do continue
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
      if ctors then
        if let .inductInfo iv := ci then
          for d in iv.ctors do
            unless seen.contains d do stack := stack.push d
  return seen

open Lean Meta Elab Command in
def OwnAbc.S07R2Lifts.repoThmsOf (env : Environment) (cl : NameSet) (withProj : Bool := false) : NameSet := Id.run do
  let mut out : NameSet := {}
  for n in cl do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          (!withProj && env.isProjectionFn n) do
        out := out.insert n
  return out

open Lean Meta Elab Command in
def OwnAbc.S07R2Lifts.repoThms (env : Environment) (c : Name) : NameSet :=
  OwnAbc.S07R2Lifts.repoThmsOf env (OwnAbc.S07R2Lifts.closureFrom env #[c] false)

open Lean Meta Elab Command in
def OwnAbc.S07R2Lifts.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  OwnAbc.S07R2Lifts.repoThmsOf env (OwnAbc.S07R2Lifts.closureFrom env ci.type.getUsedConstants true)

open Lean Meta Elab Command in
/-- `#r2_count c₁ c₂ …`: repository theorems in the full closure of each (projections excluded). -/
elab "#r2_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{c}: {(OwnAbc.S07R2Lifts.repoThms env c).size} repository theorems"

open Lean Meta Elab Command in
/-- `#r2_proof c`: repository theorems in the closure of `c` beyond those its statement's vocabulary reaches.
"Ours" = 0 here. -/
elab "#r2_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R2Lifts.repoThms env c
    let sb := OwnAbc.S07R2Lifts.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 40}"

open Lean Meta Elab Command in
/-- `#r2_union c₁ c₂ …`: size of the union of the closures (overlap-aware total). -/
elab "#r2_union " ids:ident* : command => do
  let env ← getEnv
  let mut s : NameSet := {}
  let mut names : Array Name := #[]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    names := names.push c
    for n in OwnAbc.S07R2Lifts.repoThms env c do s := s.insert n
  logInfo m!"union of {names.toList}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- `#r2_minus a b`: repository theorems in closure(a) not in closure(b). -/
elab "#r2_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07R2Lifts.repoThms env ca
  let sb := OwnAbc.S07R2Lifts.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- `#r2_direct c`: the repository theorems that `c` (or one of this file's own lemmas it uses) cites directly;
release definitions, instances and projections are vocabulary leaves. Ours = the empty list. -/
elab "#r2_direct " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let mut seen : NameSet := {}
    let mut stack : Array Name := #[c]
    let mut thms : Array Name := #[]
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      if seen.contains n then continue
      seen := seen.insert n
      match env.getModuleIdxFor? n with
      | some idx =>
        if OwnAbc.Audit.isRepoModule env.header.moduleNames[idx.toNat]! then
          if let some (.thmInfo _) := env.find? n then
            let last := match n with | .str _ s => s | _ => ""
            unless env.isProjectionFn n || n.isInternal || (n.toString.splitOn "_eq_").length > 1 ||
                n.toString.endsWith ".eq_def" || last.startsWith "eq_" || Lean.Meta.isInstanceCore env n do
              thms := thms.push n
        continue
      | none =>
        if let some ci := env.find? n then
          for d in ci.type.getUsedConstants do
            unless seen.contains d do stack := stack.push d
          if let some v := ci.value? (allowOpaque := true) then
            for d in v.getUsedConstants do
              unless seen.contains d do stack := stack.push d
    logInfo m!"{c}: release theorems cited directly {thms.size}: {(thms.qsort (·.toString < ·.toString)).toList}"

open Lean Meta Elab Command in
/-- `#r2_size c₁ c₂ …`: closure size in the convention of `#audit_ours` (projections counted), then without
projections. -/
elab "#r2_size " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let cl := OwnAbc.S07R2Lifts.closureFrom env #[c] false
    logInfo m!"{c}: {(OwnAbc.S07R2Lifts.repoThmsOf env cl true).size} repository theorems ({(OwnAbc.S07R2Lifts.repoThmsOf env cl).size} without projections)"

open Lean Meta Elab Command in
/-- `#r2_minusU a b₁ b₂ …`: repository theorems in closure(a) outside the union of the closures of the b's. -/
elab "#r2_minusU " a:ident bs:ident* : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let sa := OwnAbc.S07R2Lifts.repoThms env ca
  let mut sb : NameSet := {}
  let mut names : Array Name := #[]
  for b in bs do
    let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    names := names.push cb
    for n in OwnAbc.S07R2Lifts.repoThms env cb do sb := sb.insert n
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus ∪{names.toList}: {k} repository theorems"

/-! ## Check -/

section Check
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry Arithmetic.E.WidthExponentTheory
open Arithmetic.E.DenseGeometryEstimates

-- ours: no release theorem cited, nothing beyond the statement's vocabulary
#r2_direct OwnAbc.S07R2Lifts.box_selfLe OwnAbc.S07R2Lifts.towerStep OwnAbc.S07R2Lifts.cons_of
  OwnAbc.S07R2Lifts.liftBoxPolar_of OwnAbc.S07R2Lifts.towerStepExists OwnAbc.S07R2Lifts.towerExists_of
#r2_proof OwnAbc.S07R2Lifts.cons_of OwnAbc.S07R2Lifts.liftBoxPolar_of OwnAbc.S07R2Lifts.towerExists_of
-- imported applications vs the release
#r2_size OwnAbc.S07R2Lifts.cons_imported₂ submoduleHj OwnAbc.S07R2Lifts.towerExists_imported strictMonoEqUniv
-- the leaves of `cons_of`
#r2_size OwnAbc.S07R2Lifts.liftMono_imported OwnAbc.S07R2Lifts.asymBox_imported OwnAbc.S07R2Lifts.polarOfAsym_imported
  OwnAbc.S07R2Lifts.liftUp_imported OwnAbc.S07R2Lifts.exchange_imported OwnAbc.S07R2Lifts.fixedOfEqv_imported
  OwnAbc.S07R2Lifts.eqvBox_imported OwnAbc.S07R2Lifts.uniformPair_imported OwnAbc.S07R2Lifts.upTransport_imported
#r2_minusU OwnAbc.S07R2Lifts.asymBox_imported OwnAbc.S07R2Lifts.liftMono_imported
#r2_minusU OwnAbc.S07R2Lifts.liftMono_imported OwnAbc.S07R2Lifts.asymBox_imported
#r2_minusU OwnAbc.S07R2Lifts.liftMono_imported OwnAbc.S07R2Lifts.liftUp_imported
#r2_minusU OwnAbc.S07R2Lifts.cons_imported₂ OwnAbc.S07R2Lifts.liftMono_imported OwnAbc.S07R2Lifts.liftUp_imported
-- the leaves of `towerExists_of`
#r2_size OwnAbc.S07R2Lifts.zeroGood_imported OwnAbc.S07R2Lifts.modelExists_imported OwnAbc.S07R2Lifts.lowLift_imported
  OwnAbc.S07R2Lifts.tentLift_imported OwnAbc.S07R2Lifts.rounding_imported OwnAbc.S07R2Lifts.goodOfLift_imported
#r2_minusU OwnAbc.S07R2Lifts.tentLift_imported OwnAbc.S07R2Lifts.modelExists_imported OwnAbc.S07R2Lifts.rounding_imported OwnAbc.S07R2Lifts.goodOfLift_imported
#r2_minusU OwnAbc.S07R2Lifts.rounding_imported OwnAbc.S07R2Lifts.modelExists_imported OwnAbc.S07R2Lifts.tentLift_imported OwnAbc.S07R2Lifts.goodOfLift_imported
#r2_minusU OwnAbc.S07R2Lifts.goodOfLift_imported OwnAbc.S07R2Lifts.modelExists_imported OwnAbc.S07R2Lifts.tentLift_imported OwnAbc.S07R2Lifts.rounding_imported
#r2_minusU OwnAbc.S07R2Lifts.modelExists_imported OwnAbc.S07R2Lifts.tentLift_imported OwnAbc.S07R2Lifts.rounding_imported OwnAbc.S07R2Lifts.goodOfLift_imported
-- how much of the other piece-1 leaves is the tower core and the tower facts
#r2_size sizesResPrimes combEqAdd_2 numSucc OwnAbc.S07R2Lifts.liftMono_imported
#r2_minusU combEqAdd_2 strictMonoEqUniv
#r2_minusU numSucc strictMonoEqUniv
#r2_minusU sizesResPrimes strictMonoEqUniv submoduleHj
#r2_minusU submoduleHj strictMonoEqUniv
#r2_minusU strictMonoEqUniv submoduleHj
#r2_union strictMonoEqUniv submoduleHj
#r2_union strictMonoEqUniv submoduleHj combEqAdd_2 numSucc sizesResPrimes

#print axioms OwnAbc.S07R2Lifts.cons_of
#print axioms OwnAbc.S07R2Lifts.towerExists_of
#print axioms OwnAbc.S07R2Lifts.cons_imported₂
#print axioms OwnAbc.S07R2Lifts.towerExists_imported
end Check
