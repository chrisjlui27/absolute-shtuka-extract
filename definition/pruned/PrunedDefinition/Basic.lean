import ShtukaThreadedQ.Working
import WorkingDefinition.Basic

/-!
# The Definition, pruned to what the Lean derivation of abc reads (Dec 25)

The Dec 25 Lean derivation (`WorkingDefinition`, `ShtukaThreadedQ.Working`, PR 64) showed that abc
reads clauses 1 and 2 of the working Definition and three conditions the wording did not state, and
builds everything else inside the proof. This file restates the Definition that way.

**Input (the Definition).** `PrunedDefinition K`: clause 1 (the rigid height datum: a log volume,
its value on identity matrices, convexity, the places `Δ 𝔭` seeing `ord_𝔭`, the product formula as
Hadamard's bound), **homogeneity** `J (c • p) = c J p`, and clause 2 as a two-sided tail law of the
layer at one fixed scale: invariance under local permutations and rotations, the **Chernoff upper
tail**, and the lower bound with the **layer scale** `exp (-5)`.

**Pruned.** The free constant `c > 0` of clause 2 is not data: `normalize` replaces it by `exp (-5)`
and changes nothing else (`normalize_height`, `normalize_layerConstant`). With that, the Definition is
*exactly* Sernau's `LocalLogVolumeFamily` (`toFamily`, `ofFamily`, both round trips). "Submodular in
the shifts" is a theorem (`WorkingDefinition.submodular`).

**Consequences.** Clause 3 (`WorkingDefinition.clause3_seesNoMore`) is a theorem of every Gaussian
model mod `p`. Clauses 4, 5 + 7 and 6 are built inside the abc proof. The derivative is one clause,
clause F (the Frobenius–affine law of the digit flow, `shared-axiom/` and PR 62); its lemmas are in
the closure of `abc` below as theorems, not hypotheses. `CheckPruned.lean` lists them.

**Result.** `abc`: one `PrunedDefinition ℚ` gives the archive's `AbcInequality`.
-/

open NumberField Gaussian

noncomputable section

/-- **The Definition, pruned.** Clauses 1 and 2 of the working Definition with the three conditions
that the abc derivation needs: homogeneity, the Chernoff upper tail, and the layer scale. -/
structure PrunedDefinition (K : Type) [Field K] [NumberField K] where
  /-- Clauses 1 and 2: height datum, places, product formula, symmetry, layer lower bound. -/
  W : WorkingDefinition K
  /-- Homogeneity of the height, `J (c • p) = c J p`. -/
  homogeneous : W.Homogeneous
  /-- The layer's upper tail, `E max (X + β, 0) ≤ exp (β + Q / 2)`. -/
  chernoffTail : W.ChernoffTail
  /-- The layer's scale: its constant is at least `exp (-5)`. -/
  layerScale : W.LayerScale

namespace PrunedDefinition

variable {K : Type} [Field K] [NumberField K]

/-- The pruned Definition is Sernau's datum. -/
def toFamily (D : PrunedDefinition K) : LocalLogVolumeFamily K :=
  D.W.toLocalLogVolumeFamily D.homogeneous D.chernoffTail D.layerScale

/-- Sernau's datum is a pruned Definition, with layer constant `exp (-5)`. -/
def ofFamily (h : LocalLogVolumeFamily K) : PrunedDefinition K where
  W := WorkingDefinition.ofLocalLogVolumeFamily h
  homogeneous := (WorkingDefinition.ofLocalLogVolumeFamily_hyps h).1
  chernoffTail := (WorkingDefinition.ofLocalLogVolumeFamily_hyps h).2.1
  layerScale := (WorkingDefinition.ofLocalLogVolumeFamily_hyps h).2.2

theorem toFamily_ofFamily (h : LocalLogVolumeFamily K) : (ofFamily h).toFamily = h := rfl

/-- **The free constant is not data.** Replace the layer constant by `exp (-5)`. -/
def normalize (D : PrunedDefinition K) : PrunedDefinition K := ofFamily D.toFamily

theorem normalize_height (D : PrunedDefinition K) : (normalize D).W.height = D.W.height := rfl

theorem normalize_Δ (D : PrunedDefinition K) : (normalize D).W.Δ = D.W.Δ := rfl

theorem normalize_layerConstant (D : PrunedDefinition K) :
    (normalize D).W.layerConstant = Real.exp (-5) := rfl

/-- On normalized Definitions the two maps are inverse: the pruned Definition with `c = exp (-5)`
is exactly Sernau's `LocalLogVolumeFamily`. -/
theorem ofFamily_toFamily_normalize (D : PrunedDefinition K) :
    ofFamily (normalize D).toFamily = normalize D := rfl

/-- Not vacuous: a pruned Definition exists over every number field (Sernau's non-constructive
existence theorem; not used by `abc`). -/
theorem nonempty (K : Type) [Field K] [NumberField K] : Nonempty (PrunedDefinition K) :=
  let ⟨h⟩ := LocalLogVolumeFamily.nonempty K
  ⟨ofFamily h⟩

open ShtukaDefinition.Bridge ShtukaDefinition.Bridge.AbcStatement in
/-- **abc from the pruned Definition over `ℚ`.** -/
theorem abc (D : PrunedDefinition ℚ) : AbcInequality :=
  ShtukaThreadedQ.abcInequality_of_workingDefinition_rat D.W D.homogeneous D.chernoffTail
    D.layerScale

open ShtukaDefinition.Bridge ShtukaDefinition.Bridge.AbcStatement in
/-- The same with Sernau's `ε` statement. -/
theorem sernauAbc (D : PrunedDefinition ℚ) : SernauAbc :=
  ShtukaThreadedQ.sernauAbc_of_workingDefinition_rat D.W D.homogeneous D.chernoffTail D.layerScale

end PrunedDefinition
