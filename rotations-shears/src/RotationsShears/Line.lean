import Mathlib.Data.Matrix.Reflection
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FinCases

/-!
# One shear line: the three lines of a plane

For two fair bits `a`, `b` and `c = a xor b` the shears generate `GL₂(𝔽₂) ≅ S₃`. In the fibre of the
explicit one-line model this group acts on a plane with basis `e_A`, `e_B` by integer matrices:

* `swap` exchanges `e_A` and `e_B` (the site permutation `a ↔ b`);
* `shear` is the image of `(a, b) ↦ (a, a + b)`. It fixes the line `A`, is upper triangular, and
  takes the line `B` to the line `C` spanned by `e_A + e_B`.

The checks below are the relations of `S₃` and the incidences used in the memo. They hold over `ℤ`,
so over every field: a single shear line has a model in every characteristic.
-/

namespace RotationsShears

open Matrix

/-- The site permutation `a ↔ b`. -/
def swap : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- The shear `(a, b) ↦ (a, a + b)`: upper triangular, a reflection, not unipotent. -/
def shear : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, -1]

theorem swap_sq : swap * swap = 1 := by decide

theorem shear_sq : shear * shear = 1 := by decide

/-- `swap * shear` has order three, so `swap` and `shear` generate a copy of `S₃ = GL₂(𝔽₂)`. -/
theorem swap_shear_cube : (swap * shear) * (swap * shear) * (swap * shear) = 1 := by decide

/-- The shear fixes the vector of the line `A`. -/
theorem shear_mulVec_A : shear *ᵥ ![1, 0] = ![1, 0] := by decide

/-- The shear takes the line `B` to the line `C`, spanned by `e_A + e_B`. -/
theorem shear_mulVec_B : shear *ᵥ ![0, 1] = ![-1, -1] := by decide

/-- The third involution `swap * shear * swap` (the shear `(a, b) ↦ (a + b, b)`) fixes `B` and
exchanges `A` and `C`. -/
theorem shear'_mulVec_B : (swap * shear * swap) *ᵥ ![0, 1] = ![0, 1] := by decide

theorem shear'_mulVec_A : (swap * shear * swap) *ᵥ ![1, 0] = ![-1, -1] := by decide

/-- The site permutation exchanges `A` and `B` and fixes the line `C`. -/
theorem swap_mulVec_C : swap *ᵥ ![1, 1] = ![1, 1] := by decide

end RotationsShears
