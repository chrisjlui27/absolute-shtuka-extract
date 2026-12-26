import AbsoluteShtuka.Chain
import P.SzpiroConjecture.ModularParametrization.IcoIciOneBound
import P.SzpiroConjecture.LSeriesBounds.HCoeffIcoIci
import P.SzpiroConjecture.NewformLevels.HType

/-!
# abc through L-functions and motives: the modular degree

The release's project 10 (Szpiro over ℚ) ships 205 files that no published statement reaches.
Among them are theorems that take abc as a hypothesis and conclude statements about the
newform attached to an elliptic curve (modularity is a hypothesis: Mathlib lacks Wiles–BCDT).
Here we discharge the abc hypothesis with our unconditional `AbsoluteShtuka.Chain.abc`.

What comes out (all for a globally minimal `W : WeierstrassCurve ℤ` with a weight-2 cusp form
`f` on `Γ₀(M)` whose q-expansion is `E`'s `aₙ`):

* `modularDegree_le` — **Frey's degree conjecture**: the degree `D` of the modular
  parametrisation `X₀(M) → E` is `≤ C(δ)·M^(2+δ)`. Classically abc ⇔ this (Frey, Murty), the
  converse needing the lower bound `L(Sym² E, 1) ≫ 1/log N` of Goldfeld–Hoffstein–Lieman,
  which is not in either edition.
* `lValue_bounds` — Goldfeld–Szpiro shape: `‖L^{(r)}(E,1)‖·|E(ℚ)_tors|² ≤ C·N′^(1/2+θ+δ)·Ω·(heights)`,
  and the numerator of `L(E,1)/Ω` is `≤ C·N′^(1/2+θ+δ)`, with `θ = 1/4` from the Fricke
  functional equation (convexity); plus small Mordell–Weil generators.
* `modularDegree_le_conductor` — the same degree bound with the level pinned between the
  conductor-type product `N′ = ∏_{p | Δ} (p² if p | c₄ else p)` and `2¹²·3³·N′`, given
  modularity in Atkin–Lehner form and one newform fact (`CuspFormPrimeCondition`: a cusp form
  whose coefficients are multiplicative in `p` has `p ∣ M`) that the release also leaves open.

Nothing here is new mathematics: it is the classical Frey triangle abc ⇒ Szpiro ⇒ degree
conjecture, now machine-checked from a compiled abc. The point for the project: the only place
where abc meets an automorphic L-function in either edition is the *integral* side of
reciprocity (the degree of `X₀(N) → E`, i.e. the index of the comparison between the motive
`h¹(E)` and the form `f`), not the zeros side.
-/

namespace AbsoluteShtuka.LFunctions
open AbcStatement Corollaries

/-- Qualitative abc in the release's form, from our compiled effective abc. -/
theorem qualitativeNaturalAbc : QualitativeNaturalAbc := fun ε hε =>
  ⟨_, AbsoluteShtuka.Chain.abc_every_eps ε hε⟩

/-- **Degree conjecture, given modularity.** For every `δ > 0` there is `C` such that for every
globally minimal `W` and weight-2 cusp form `f` on `Γ₀(M)` with `E`'s coefficients, the modular
parametrisation (Manin-scaled by `c ≥ 1`) has degree `D ≤ C·M^(2+δ)`. -/
theorem modularDegree_le : WeierstrassCurvePeriodPairCondition_10 :=
  icoIciOneBound qualitativeNaturalAbc

/-- **Goldfeld–Szpiro-type bounds on `L(E,1)` and its derivatives, and small Mordell–Weil
generators**, given modularity. -/
theorem lValue_bounds : WeierstrassCurvePeriodPairCondition_30 ∧ WeierstrassCurveIsGloballyMinimal_20 :=
  hCoeffIcoIci qualitativeNaturalAbc

/-- Unconditional companion (no abc): `D ≤ C·M^(1+δ)·max(|c₄|³, c₆²)^(1/6)`. Together with
`modularDegree_le` this is the Frey triangle; the gap between them is exactly Szpiro. -/
theorem modularDegree_le_height : WeierstrassCurvePeriodPairCondition_25 := icoIci_3

/-- Petersson identity `D·area(L) = 4π²c²‖f‖²` (the degree formula). -/
theorem degree_formula : CuspFormPeriodPairCondition_2 := icoIci_6

/-- **Degree conjecture with the level pinned to the conductor**, given modularity in
Atkin–Lehner form and the newform fact `CuspFormPrimeCondition`. -/
theorem modularDegree_le_conductor (hNew : CuspFormPrimeCondition)
    (hMod : WeierstrassCurveCuspFormCondition_4) :
    WeierstrassCurveIsGloballyMinimal_25 ∧ WeierstrassCurveIsGloballyMinimal_27 :=
  hTypeInProof_2 corollariesPrime_2 neZeroPowNeZero_4 hNew keySlashAction
    cRelationLinearCombination baseChangeLFunction corollariesPrime hcontContinuous_2
    icoIciOneBound icoIciSumIdentity qualitativeNaturalAbc hMod

end AbsoluteShtuka.LFunctions
