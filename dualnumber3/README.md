# dualnumber3: the arithmetic endgame of `dualNumber_3`

Standalone Lean package (Mathlib d13f23b only, Lean 4.34.1). It does not import the root extract.

`dualNumber_3` (reading edition: `SignedSumProduct.off_lines_criterion`) is the hard step of the
AGG existence chain: cheap crossing (H1) and cheap Cayley routing (H2) are incompatible. It splits as

1. **Compression (assumed here).** H1 ∧ H2 ⇒ a matrix `A` on `N = 2^n` cell assignments with
   `rank A ≤ R·N/2^Δ`, `|A| ≤ 2^(h+1+r)`, `A ≡ ½·I (mod ℤ)` up to `2r/2^s`, with
   `64r·2^n ≤ 2^s` and `R(h+r+n+9) < 2^Δ`. This is the release's `false_of_approximation_and_cells`
   minus its last line, about 40k lines. It is compiled in the release and is **not** in this repository.
   Here its output is the proposition `DualNumber3.HalfIdentityCompressed`.
2. **Parity (proved here).** No such matrix exists.

## What is proved

`src/DualNumber3/ParityRank.lean`

| Theorem | Statement |
|---|---|
| `det_add_eq_sum_mixRows` | det(A+B) = Σ_S det(rows S from A, the rest from B) |
| `card_le_rank_of_mixRows_det_ne_zero` | a nonzero mixed determinant has ≤ rank A rows from A |
| `abs_det_add_le` | **∞-place:** \|det(A+B)\| ≤ 2^N·N!·a^r·ε^(N−r) if \|A\| ≤ a, \|B\| ≤ ε ≤ a |
| `ppow_dvd_det_add_ppow_smul` | **p-adic place:** c^(N − rank_ℚ Y) ∣ det(Y + c·W) for integral Y, W |
| `ppow_le_abs_det` | the same as a size bound when the determinant is nonzero (ATG's divisible-error shape) |
| `det_add_ppow_not_dvd`, `one_le_abs_det_add_ppow` | p ∤ det U ⇒ p ∤ det(U + p^q Z) ⇒ 1 ≤ \|det\| |
| `one_le_of_near_ppow_inv` | **general parity rank lemma:** A = p^(−q)U + Z + E ⇒ 1 ≤ 2^N·N!·(p^q ε)^N·(a/ε)^rank |
| `four_pow_le_of_near_half_identity` | the release's 4^N ≤ (2^h·16N)^rank, recovered |
| `two_mul_card_le_rank_mul_log` | 2N ≤ rank·(h + log₂N + 5), twice the release's bound |
| `card_le_rank_mul_log` | the release's N ≤ rank·(h + log₂N + 8), as a corollary |

`src/DualNumber3/Endgame.lean`

| Theorem | Statement |
|---|---|
| `not_halfIdentityCompressed_of_gap` | no compressed half-identity if 32r·2^n ≤ 2^s and R(h+r+n+6) < 2·2^Δ |
| `not_halfIdentityCompressed` | the release's `no_low_rank_half_identity_approx` parameters |
| `dualNumber3_of_compression` | (H1 → H2 → compression with admissible parameters) → H1 → H2 → False |
| `fibonacci_half_identity` | the hypotheses hold at rank 1 < N = 2, so the lemma is not vacuous |

All theorems use only `propext`, `Classical.choice`, `Quot.sound` (see `check-output.txt`).

## What is still assumed

Only the compression half (1), as the hypothesis `compression` of `dualNumber3_of_compression`. It is
proved in Alpöge's release (`exists_recursiveStep`, `exists_universal_diagonal_correction`,
`controlledApprox_lineFamily`, `combine_half_identity_approximations`), not here.

**Dec 22 update:** the hypothesis is discharged in `../compression/` (`Compression.compression`, from the release's
own proof cut before its parity step), which gives `Compression.dualNumber_3` with no assumed input.

Plain-math discussion (sharp version of the lemma, constructions, tightness):
`research/dualnumber3-parity/dualnumber3-parity-memo.md` in the project files.

## Build

```
cd dualnumber3
lake build            # builds the needed part of Mathlib from source (no cache reachable here)
lake env lean Check.lean
```
