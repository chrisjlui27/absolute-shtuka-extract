# Lead 4: existence of the datum over F_q(t), the mod 2^b step (Dec 26)

Follow-up to `research/function-field-datum/ff-datum-memo.md`, which found that of the four existence steps
only step 1 (the seed, `hasNonTreeFunctional`, Sernau `src/New/Seed/`, 9,171 lines) uses ℤ in an essential
way: "ℤ read inside 𝓞 K", congruences modulo 2^b, counts in ℤ[1/2]/ℤ. Source: Sernau @ 6b1a33c.

## Answer

**Not finished. The step is located exactly, and its replacement over F_q[t] is exact and compiles. But
the replacement moves the work downstream, into about 4,100 lines of counting and diagonalisation that
would have to be redone with t-adic values.** Existence over F_q(t) therefore stays open. It is plausible
but not proved.

1. **The exact break point.** `IsNetwork.exists_orthogonal_of_imagesInHull` (`ThinCycles.lean:115`) reads
   an integer test vector y inside 𝓞 K and uses `vanishes_iff`: φ·U = 0 in 𝓞 K ⇔ y·U = 0 in ℤ, via
   `Int.cast_eq_zero`, which needs characteristic 0. Over F_q[t] the integers go to F_p, so the tests
   only see counts modulo p (`int_cast_not_injective`, compiled). Everything downstream is set up to use
   congruences of integer counts modulo 2^b with b ≈ const·N. Modulo p is one digit, so the
   number-field route cannot be transcribed.
2. **What replaces it ("t in place of 2").** Do not read integers at all. Keep the counts as elements of
   F_p ⊂ F_q[t] and test with vectors over F_q[t]. Then the asymptotic-restriction bound gives F_q-linear
   orthogonality, which puts U in the F_q-span of the thin-cycle networks Y_i **exactly**. So every
   multiple μ U, μ ∈ F_q[t], is an F_q[t]-combination of the Y_i with **error X = 0 and no modulus t^b**
   (`exists_eq_sum_of_orthogonal`, `exact_thinApproximation`, compiled, any field). The number-field
   version needs Kronecker transference (`Lib/GeometryOfNumbers/Transference`), an error up to 2^(3k+1)
   and the quotient by 2^b. The function-field version needs none of them. This matches the memo's
   remark that function-field transference is exact (Mahler).
3. **What that leaves.** The counts of plane graphs downstream (`PatchLemma`, `VertexReduction`,
   `Diagonalization`) are real numbers, sums of products of powers of −1/2, read in ℝ/ℤ, and the
   diagonal argument ends in "the value is near itself plus 1/4". Over F_q(t) these have to become values
   in F_q((1/t))/F_q[t], with weights powers of 1/t, counts in F_p, "small" meaning high order in 1/t,
   and the shift t^(−1) in place of 1/4. Errors are then ultrametric (they do not accumulate) and
   transference is exact, so every estimate should get easier, not harder. Two places need real care:
   - the circuit that evaluates a model must compute the partition function as an exact identity,
     since there is no archimedean slack left to absorb cancellation of counts mod p;
   - the size bookkeeping (bits per edge, "fewer than 2^r networks", the ×16 size growth per vertex
     reduction) is combinatorial and should transfer unchanged, but I have not checked it line by line.
4. **Whether the conclusion is even true over F_q(t)** (a functional over F_q[t]-tensors that is not a
   tree metric) is the honest open question. The earlier memo `complex-tensor-bound` found the only
   arithmetic input of the number-field proof to be the {2, ∞} determinant-parity lemma. Over F_q[t]
   the natural analogue is {t, ∞}. In characteristic 2, "parity" is the characteristic itself. I have
   no argument either way.

## Size of what remains

| folder | lines | depends on characteristic 0? |
|---|---|---|
| Tensor (functionals, ≼, duality) | 1,451 | only through the house, which over F_q[t] is q^deg (ultrametric) |
| PlaneGraphs, VertexModels | 1,618 | no (combinatorics) |
| Uncrossing | 1,853 | yes, at the point above; replaced here by exact linear algebra |
| VertexReduction | 2,200 | yes: real values, truncation errors, ℝ/ℤ |
| Diagonalization | 1,928 | yes: ℝ/ℤ, the shift 1/4 |

A port is a multi-day Lean project (about 4,100 lines touched), not a session's work.

## Compiled (`FFSeed.lean`, Mathlib d13f23b, Lean v4.34.1)

`int_cast_not_injective` (`[propext]`), `exists_eq_sum_of_orthogonal`, `exact_thinApproximation`
(`[propext, Classical.choice, Quot.sound]`). Output in `check-output.txt`.
