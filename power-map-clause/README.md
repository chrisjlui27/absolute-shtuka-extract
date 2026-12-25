# The power-map clause for the carries

Machine check for `research/power-map-clause/power-map-clause-memo.md` (project files, Dec 25).
Lean 4.36.0, Mathlib v4.36.0, Mathlib only.

**Theorems (`src/PowerMapClause/Basic.lean`).**

- `logLift_comp_pow_iff`: the lift `φ_u(t) = u t^p` commutes with `[L] : t ↦ t^L` iff `u^L = u`.
- `logLift_commute_iff`: `(1 + p c)^L ≡ 1 + p c (mod p²)` iff `p ∣ (L − 1) c`. The log Frobenius lifts of
  the line with marked points `0, ∞` form a line, and `[L]` acts on it by `c ↦ L c`.
- `logLift_fixed_unique`: one `L` with `p ∤ L − 1` pins `c ≡ 0`, the toric lift `t ↦ t^p`.
- `fermatQuotient_pow`: `q_p(x^L) ≡ L q_p(x)`. The carry zero set of the twisted lift is the level set
  `q_p ≡ −c`, and power maps move it to `−L c`. Only the Wieferich level 0 is stable.
- `chain_rule_mod_sq`: `(x^L)^p − x^L ≡ L x^(L−1) (x^p − x) (mod p²)`, the chain rule for the first carry.
- `wieferichDepth_pow`: for odd `p ∤ ac`,
  `v_p(c^((p−1)L) − a^((p−1)L)) = v_p(c^(p−1) − a^(p−1)) + v_p(L)`. The Wieferich depth shifts by the
  different of the Kummer map.

Axioms: `[propext, Classical.choice, Quot.sound]` (`check-output.txt`).
Build: `lake build` (run `lake exe cache get` in `.lake/packages/mathlib` first).
