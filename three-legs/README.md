# three-legs/: the relation a + b = c as a three-leg clause

Lean (Mathlib v4.36.0 only) for clause 7 of the Definition: the addition tensor of ℤ/N is flat away
from its own prime and one Frobenius block of full length at it, with the Witt carry as the
obstruction one level up, and the Gibbs identity behind its value θ_N.

| Lean | statement |
|---|---|
| `X_pow_sub_one_eq` | char p: `X^(p^n) - 1 = (X - 1)^(p^n)` |
| `cyclicEquivTruncated` | `R[X]/(X^(p^n) - 1) ≃ₐ R[X]/(X^(p^n))` (Taylor shift) |
| `cyclic_block_length` | `X - 1` has nilpotency index exactly `p^n` in the cyclic group algebra |
| `sub_one_pow_eq_zero` | `g^(p^k) = 1 ⇒ (g - 1)^(p^k) = 0` (carry-free groups: blocks ≤ exponent) |
| `separable_X_pow_sub_one` / `not_separable_X_pow_sub_one` | flat away from p, not at p |
| `prime_dvd_add_pow_sub`, `carry_mul`, `carry_one_one_dvd_iff` | Witt carry; carry of 1+1 ≡ 0 mod p ⇔ p² ∣ 2^p − 2 |
| `entropy_le_gibbs`, `entropy_gibbs`, `entropy_two_le` | H(P) ≤ log Σxⁱ − mean·log x, attained by Gibbs; D₂ exact |

Build: `lake exe cache get` (inside `.lake/packages/mathlib` if needed), `lake build` (18,256 jobs),
`lake env lean Check.lean` → `check-output.txt` (all: `propext, Classical.choice, Quot.sound`).
Memo and scripts: `reports/`.
