import OwnAbc.S09Crossing
import P.Framework.TensorValuations.LabelSpaceGeometry.FlatAndLiouvilleCertificate

/-!
# Step 9: the dyadic cycle lower bound LB, with its imported inputs as hypotheses

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md`.

Step 9 is a proof by contradiction. Without LB:

1. no flat is monotone for the polynomial class (**rerouting bound**, imported: `Rerouting`);
2. hence no valuation on four points breaks the tree inequality (**four-point ⇒ flat**, imported: `FourPointFlat`;
   its gap is CN, which belongs to step 10);
3. hence the crossing is at most the sum of the side pairings for every valuation (`val_cross_le`, ours), so by
   **duality** (imported: `Duality`, Strassen-type) `crossT ≲ sumT`, and the unpacking gives cheap crossing (C1)
   (`crossing_of_le`, ours);
4. and cheap routing (C2) (imported for now: `Routing`);
5. which step 8 forbids.

The four imported statements are stated here as `Prop`s; `S09Bridge` proves each from the release.
-/

namespace OwnAbc.Step9
open ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound

/-- **Duality** (Strassen-type; the release's `MemExpCondition.expBound_12`): an inequality between values that holds
for every `O`-monotone valuation is an asymptotic restriction in the class `O`. -/
def Duality (O : MemConstMaxMaxData) : Prop :=
  ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [Nonempty V]
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ), Integral T → T ≠ 0 →
    (∀ F : TensorValuation V, F.distLeAdd O → F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) →
    MemExpCondition O S T

/-- **Four-point ⇒ flat** (the release's `MaxCondition_2.finsuppEqAdd`; step 10's CN sits inside). -/
def FourPointFlat (O : MemConstMaxMaxData) : Prop := MaxCondition_2 O → FlatCondition_2 O

/-- **The rerouting bound** (the release's `notPosHdiam`): without LB no flat is monotone for the polynomial class. -/
def Rerouting : Prop := ¬ DyadicCycleLowerBound → ¬ FlatCondition_2 memC

/-- **Cheap routing** from the tree inequality (the release's `hspanCond`; to be made ours next). -/
def Routing : Prop := ¬ MaxCondition_2 memC → SubmoduleSpanCondition_8

/-- **Cheap crossing (C1)** from the tree inequality, given duality. -/
theorem cheapCrossing_own (hD : Duality memC) (h : ¬ MaxCondition_2 memC) : PermCondition_2 :=
  crossing_of_le fun L => hD (crossT (Fin L → Bool)) (sumT (Fin L → Bool)) (sumT_integral _) (sumT_ne_zero _)
    fun F hF => val_cross_le F L (not_lt.1 fun h' => h ⟨F, hF, h'⟩)

/-- **Step 9.** -/
theorem step9_own (hD : Duality memC) (hFP : FourPointFlat memC) (hRe : Rerouting) (hR : Routing)
    (h8 : PermCondition_2 → SubmoduleSpanCondition_8 → False) : DyadicCycleLowerBound :=
  Classical.byContradiction fun hLB =>
    have hnm : ¬ MaxCondition_2 memC := fun hm => hRe hLB (hFP hm)
    h8 (cheapCrossing_own hD hnm) (hR hnm)

end OwnAbc.Step9
