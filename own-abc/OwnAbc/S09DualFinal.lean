import OwnAbc.S09DualVal
import OwnAbc.S09Routing

/-!
# Step 9, duality part 19: duality is ours, and step 9 without it as an input

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §10.

`duality_own : Duality memC`. If `S ≴ T`, the separating spectral point `φ` on `push_id S`, `push_id T`
gives the valuation `val = log φ ∘ push` with `distLeAdd memC` and `val S > val T`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound OwnAbc.Step9.Dual

/-- **Duality, ours.** -/
theorem duality_own : Duality memC := by
  intro V X Y _ _ _ _ _ S T hT h0 hF
  by_contra hc
  have hT' : Integral (X := fun _ => (ob (V := V) (push id T)).X) (ob (V := V) (push id T)).f := fun z => hT _
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  have h0' : (ob (V := V) (push id T)).f ≠ 0 := fun e => ht (congrFun e (fun _ => t))
  have hn : ¬MemExpCondition memC (X := fun _ => (ob (V := V) (push id S)).X)
      (Y := fun _ => (ob (V := V) (push id T)).X) (ob (V := V) (push id S)).f (ob (V := V) (push id T)).f := by
    intro H
    apply hc
    have r1 : IsRationalTensorRestriction S (push id S) := by
      rcases isEmpty_or_nonempty (∀ v, X v) with hE | ⟨⟨d⟩⟩
      · have e : S = 0 := funext fun x => (IsEmpty.false x).elim
        rw [e]
        exact rs_zero _
      · classical
        exact rs_reindex (fun v a => Function.update d v a) fun x => by
          show S x = S (fun v => Function.update d v (x v) v)
          simp
    have r2 : IsRationalTensorRestriction (push id T) T := rs_reindex (fun v s => s v) fun _ => rfl
    exact mem_of_rs_mem hT r1 (mem_trans hT H (mem_of_restr hT r2))
  obtain ⟨φ, hPt, h1, hmul, hlt, hrel⟩ := spectral _ _ hT' h0' hn
  have hS : SPt φ := ⟨hPt, h1, hmul⟩
  have hle := hF (valOf hS) (valOf_dist hS hrel)
  have hT1 : 1 ≤ φ (ob (push id T)) := one_le_lfun hS id h0
  have hlt' : Real.log (φ (ob (push id T))) < Real.log (φ (ob (push id S))) :=
    Real.log_lt_log (by linarith) hlt
  exact absurd hle (not_le.2 hlt')

/-- **Step 9 with duality and routing ours**: LB from step 8, given four-point ⇒ flat and rerouting. -/
theorem step9_own'' (hFP : FourPointFlat memC) (hRe : Rerouting)
    (h8 : PermCondition_2 → SubmoduleSpanCondition_8 → False) : DyadicCycleLowerBound :=
  step9_own' duality_own hFP hRe h8

end OwnAbc.Step9
