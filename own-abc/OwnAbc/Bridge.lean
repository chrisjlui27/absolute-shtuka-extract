import OwnAbc.S01Reduce
import OwnAbc.S02Encoding
import OwnAbc.S05Admissible
import OwnAbc.S05Parameters
import OwnAbc.S05Count
import OwnAbc.S05Cutoff
import P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition
import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb
import P.AbcPolynomialMethod.TowerConstants.AbcInequality

/-!
# Bridge: our words are the release's words

Status: **ours** (checks only). Every statement our modules prove is stated in `OwnAbc` words, written without
importing the release. This file checks, by `rfl` / `Iff.rfl`, that each is *literally* the release's
definition (same body after unfolding). So nothing is lost or reinterpreted at the seam: our theorems are proofs of
the release's own propositions.
-/

namespace OwnAbc.Bridge

theorem rad_eq : rad = AbcStatement.naturalRadical := rfl
theorem tower_eq : tower = AbcStatement.tower := by
  funext h x
  induction h with
  | zero => rfl
  | succ h ih => simp only [tower, AbcStatement.tower, ih]
theorem intLogHeight_eq : intLogHeight = Arithmetic.intLogHeight := rfl

theorem abcInequality_iff : OwnAbc.AbcInequality ↔ AbcStatement.AbcInequality := by
  unfold OwnAbc.AbcInequality AbcStatement.AbcInequality
  rw [tower_eq]; rfl
theorem radicalBoundAbove_iff (j B : ℕ) :
    OwnAbc.RadicalBoundAbove j B ↔ Arithmetic.RationalAbc.LogRadicalBoundAbove j B := Iff.rfl
theorem grouping_iff : OwnAbc.PrimePowerGroupingBound ↔ Arithmetic.RationalAbc.PrimePowerGroupingBound := Iff.rfl
theorem encoding_iff : OwnAbc.SmallRadicalEncoding ↔ Arithmetic.RationalAbc.SmallRadicalEncoding := Iff.rfl

/-- Step 1 as the release states it (`NaturalInequalityAtOfLogRadicalBound`), proved by our `abc_of_radicalBound`. -/
theorem radicalBounds_give_abc : Arithmetic.RationalAbc.NaturalInequalityAtOfLogRadicalBound :=
  fun n B x hB hR => by
    have h := abc_of_radicalBound n B x (by rw [tower_eq]; exact hB) hR
    rw [tower_eq] at h
    exact h

/-- Step 2a as the release states it, proved by our `primePowerGrouping`. -/
theorem primePowerGrouping : Arithmetic.RationalAbc.PrimePowerGroupingBound := OwnAbc.primePowerGrouping

/-- Step 2b as the release states it, proved by our `smallRadicalEncoding`. -/
theorem smallRadicalEncoding : Arithmetic.RationalAbc.SmallRadicalEncoding := OwnAbc.smallRadicalEncoding

theorem admissible_iff : OwnAbc.EncodingPolynomialsAdmissible ↔ Arithmetic.RationalAbc.ArithmeticCondition_62 :=
  Iff.rfl

/-- Step 5c as the release states it, proved by our `encodingPolynomialsAdmissible`. -/
theorem encodingPolynomialsAdmissible : Arithmetic.RationalAbc.ArithmeticCondition_62 :=
  OwnAbc.encodingPolynomialsAdmissible

theorem parameters_iff : OwnAbc.Params.ParametersAdmissible Arithmetic.WittCoordinateVanishing.factorialInProof_5 ↔
    Arithmetic.RationalAbc.DepthSizeDepthCondition := Iff.rfl

/-- The level-`j` parameter facts as the release states them, proved by our `Params.parametersAdmissible`. -/
theorem parametersAdmissible : Arithmetic.RationalAbc.DepthSizeDepthCondition :=
  OwnAbc.Params.parametersAdmissible _

theorem count_iff : OwnAbc.Count.CountClosesAtLevel ↔ Arithmetic.RationalAbc.CardConditionLogCondition_2 := Iff.rfl

/-- The Siegel count closes at the level parameters, as the release states it, proved by our
`Count.countClosesAtLevel`. -/
theorem countingFits : Arithmetic.RationalAbc.CardConditionLogCondition_2 := OwnAbc.Count.countClosesAtLevel

/-- The cutoffs sit below the tower, as the release states it, proved by our `Cutoff.cutoff_le_tower`. -/
theorem cutoff_le_tower : Arithmetic.AbcPolynomialMethod.LamIdentityAbcStatementCondition := fun j hj => by
  rw [← tower_eq]; exact OwnAbc.Cutoff.cutoff_le_tower j hj

end OwnAbc.Bridge
