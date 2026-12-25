# prime-above-degree

Lean check for the thread "Check the prime-above-degree Hodge range" (Dec 25 2026). Memo:
`research/prime-above-degree-hodge/prime-above-degree-memo.md` in the project files.

Question: is the abc criterion's `k < p` the lossless (Fontaine–Laffaille) case of the factorial
denominator in the Nov GRH code's A_inf/Kisin layer?

`src/PrimeAboveDegree/Basic.lean` (Lean 4.36.0, Mathlib v4.36.0, no `sorry`; `check-output.txt`):
- `derivative_kernel_trivial_iff`: in characteristic `p`, `∂` has only constants in its kernel on degree `≤ n` iff `n < p`
  (the release's `pDivisibility` regime).
- `lowering_cost_eq`, `lowering_cost_zero_iff`: GRH step costs `v_p(j)` add to `v_p(n!)`, zero iff `n < p`.
- `lossless_iff`: the two lossless conditions coincide.
- `descFactorial_lowering_cost`, `eliminant_const_coprime_iff`: the abc eliminant constant `∏ d!/(d-i)!`
  (numerics in the memo) is prime to `p` iff `d < p`.
- `fl_step_iff`, `fl_range_strictly_inside`: the GRH cokernel lemma's arithmetic needs `w ≤ p - 2`, one less than the
  factorial range `w ≤ p - 1`.

Build: `lake exe cache get` inside `.lake/packages/mathlib`, then `lake build`; `lake env lean Check.lean`.
