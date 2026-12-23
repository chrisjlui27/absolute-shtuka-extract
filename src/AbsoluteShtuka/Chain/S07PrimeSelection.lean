import AbsoluteShtuka.Chain.S06Geometry
import AbsoluteShtuka.Proof.PrimeSelection

/-!
# Step 7. From the geometry to a good prime

*Human proof §7.* Arakelov degree and the bound at 2000, a window of primes `[J*^10, 2J*^10]` with Markov's
inequality against the degree, Frobenius-rigid digit models (`primeConditionDepCoeff`), and the lifts
(`arithmeticInProof_60`). This is the only step that reads the geometry.

Input: one geometry. Output: the interface of step 4 at the budget `geometryBudget`.
-/

namespace AbsoluteShtuka.Chain
open AbsoluteShtuka.Proof

/-- **Step 7a.** The geometry gives a good-prime rule (the only use of the geometry). -/
theorem step7_goodPrimeSelection (A : Shtuka) : GoodPrimeSelection geometryRule :=
  goodPrimeSelection_of_geometry A

/-- **Step 7.** One geometry gives the criterion budget. -/
theorem step7_interface (A : Shtuka) : Interface geometryBudget := criterionBudget_of_geometry A

end AbsoluteShtuka.Chain
