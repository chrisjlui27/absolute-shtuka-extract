import OwnAbc.S08Endgame
import OwnAbc.S09RerMain

/-!
# Step 8 (universality), with its one remaining input named

Status: **ours modulo `Compression`** (Mathlib + release *definitions*).

Step 8 is the release's `dualNumber_3 : PermCondition_2 → SubmoduleSpanCondition_8 → False`. It has two halves:

* **Compression** (still imported, the release's ≈ 3,185 declarations of sorting, routing, compaction and
  hashing): cheap crossing and cheap routing build a matrix on `2^n` cell assignments that is `½ I` mod `ℤ`
  up to `2r/2^s`, with entries `≤ 2^{h+1+r}` and rank `≤ R 2^n / 2^Δ`, at admissible parameters.
* **Parity** (ours, `S08ParityRank`, `S08Endgame`): no such matrix exists, by the product formula for the
  nonzero integer `det(I + 2Z)`.

`step8_own`: step 8 from `Compression`. `step9_own''''`: LB from `Compression` and four-point ⇒ flat only.
-/

namespace OwnAbc.Step8
open ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound

/-- The compression half of step 8, as a named input. -/
def Compression : Prop :=
  PermCondition_2 → SubmoduleSpanCondition_8 → ∃ n h r s R Δ : ℕ, 64 * r * 2 ^ n ≤ 2 ^ s ∧
    R * (h + r + n + 9) < 2 ^ Δ ∧ HalfIdentityCompressed n h r s R Δ

/-- **Step 8 from compression.** -/
theorem step8_own (hC : Compression) : PermCondition_2 → SubmoduleSpanCondition_8 → False :=
  fun h₁ h₂ => dualNumber3_of_compression hC h₁ h₂

end OwnAbc.Step8

namespace OwnAbc.Step9
open ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound

/-- **Steps 8–9 ours** given compression (step 8) and four-point ⇒ flat (step 10). -/
theorem step9_own'''' (hFP : FourPointFlat memC) (hC : Step8.Compression) : DyadicCycleLowerBound :=
  step9_own''' hFP (Step8.step8_own hC)

end OwnAbc.Step9
