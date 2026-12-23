# shear-rotation

Algebraic cores of the Dec 23 test "build an explicit Gaussian model with both rotations and
shears" (memo: `research/rotations-shears/rotations-shears-memo.md` in the project files).

Standalone over Mathlib `d13f23b` (Lean 4.34.1); does not import the root extract.

| module | theorem | what it says |
|---|---|---|
| `Fano` | `fano_two_eq_zero` | the seven collinearities of a Fano plane in `P²(K)` force `2 = 0`; so three-bit affine shears cannot be carried by a "lines" model over ℚ |
| `Fano` | `fano_exists_of_two_eq_zero` | in characteristic 2 the configuration exists |
| `Segre` | `segre_independent` | for distinct `[a],[b],[c] ∈ P¹(K)`, any field, `a⊗a, b⊗b, c⊗c` are independent: tensor copies turn three collinear top steps into a conic, so a rotation cannot be a lattice embedding |
| `ZeroOne` | `zero_or_one_of_near_square` | the real-number step of the 0–1 law for invariant subspaces of the continuous geometry |
| `ZeroOne` | `dirac_rotation` | a Dirac law stable under one rotation sits at 0 |

Build: `lake build`, then `lake env lean Check.lean` for `#print axioms`.
