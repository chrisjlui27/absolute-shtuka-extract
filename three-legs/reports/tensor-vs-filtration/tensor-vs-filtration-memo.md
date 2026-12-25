# Clause 7: the tensor value against the filtration count

*Dec 25 2026. Thread "Match the tensor value to the filtration count", following "Write the a + b = c clause as three legs" (memo `research/three-leg-clause/`, PR 45). Labels: **(Lean)** compiled, **(hand)** proof written here, **(numerics)** script in this folder, **(lit)** from a paper, **(reading)** my interpretation.*

## Verdict in one paragraph

**The two readings do not agree, and no degree count of the three-point pencil reproduces the deficit D_N.** They agree at exactly one place. When N = q = p^k, the three-point count (Alpöge's `frobeniusLimit` on {0, 1, ∞}, which is Han's syzygy gap of x^N, y^N, (x+y)^N) equals q, and that number is the length of the Frobenius block that ATG's tensor value sees. Everywhere else they come apart, in both directions, with small explicit cases and hand proofs. **(A)** For p odd and N = 2q, the tensor value pays D_q > 0, but the filtration count has no characteristic-p excess at all (gap 0, as in characteristic 0). **(B)** For p ∤ N just below a power of p (N = 7 at p = 2, N = 4 at p = 5), the tensor value is flat, but the filtration count has a large excess, gap ≥ 3N − 2q, from the Frobenius-graph syzygy. Along exact prime powers the count is Frobenius-invariant (normalised gap 1 for every k), while D_{p^k} strictly increases in k. So D is not a function of the count. The precise relation is this: **the tensor value reads only the Frobenius divisibility of the configuration** (the largest q such that the data is a q-th Frobenius pullback). It then applies a Gibbs functional to that block length. **The filtration count reads the real ratio N/q** (Han's t), so it sees how close N is to a power of p. The two are two different limits of the same truncated algebra k[Y]/(Y^q). The count is a Frobenius-power limit with three legs on P¹. The tensor value is a tensor-power limit with q fixed.

## 1. The two numbers

Fix p, N, and write N = m·q with q = p^{v_p(N)} and p ∤ m.

**R1, tensor value (ATG).** Over F̄_p, k[ℤ/N] = k[ℤ/m] ⊗ k[ℤ/q] ≅ k^m ⊗ k[Y]/(Y^q). So the addition tensor is ⟨m⟩ ⊗ T_q, where T_q is one block of length q. Its value is log m + log θ_q, and its loss against log N is **D_q**. That loss depends only on q. **(Lean in PR 45** for the block; this note adds `X_pow_two_q_sub_one`, X^{2q} − 1 = (X² − 1)^q.)

**R2, filtration count (Alpöge, Sernau).** The three-point rank-2 `frobeniusLimit` with weights (N, N, N) at {0, 1, ∞} has gap δ_p(N, N, N), Han's syzygy gap of x^N, y^N, (x+y)^N over F_p. Its Hilbert–Kunz shadow is the colength ℓ_p(N) = dim k[x,y]/(x^N, y^N, (x+y)^N) = (3N² + δ²)/4. (The dictionary is from the Hilbert–Kunz memo, `research/hk-frobenius-limit/`, where 615/615 triples matched Alpöge's HN engine. Here the engine is rerun on (N, N, N) for N ≤ 9, and the Han formula and the direct syzygy computation are compared for N ≤ 27, p ∈ {2, 3, 5, 7}.)

## 2. Where they agree: exact prime powers (hand)

**Proposition 1.** If N = q = p^k, then δ_p(q, q, q) = q and ℓ_p(q) = q². In characteristic 0 the values are q mod 2 and about 3q²/4.

*Proof.* (x+y)^q = x^q + y^q, so (1, 1, −1) is a syzygy in degree q, and the third generator is redundant: the colength is that of (x^q, y^q), which is q². The syzygy module is O(−q) ⊕ O(−2q), since the degrees sum to 3q. So the gap is q. ∎

So **the gap equals the block length** of R1 exactly. That is the one point of contact between the readings: R2's gap at a pure prime power is the Jordan block length of X − 1 on k[ℤ/q] (PR 45, `cyclic_block_length`).

**Proposition 2 (Frobenius multiplicativity).** δ_p(mq, mq, mq) = q·δ_p(m, m, m).

*Proof.* (x+y)^{mq} = (x^q + y^q)^m, so the ideal is the Frobenius pullback of (x^m, y^m, (x+y)^m). Then k[x, y] is free over k[x^q, y^q] (Kunz), so syzygy degrees scale by q. ∎ (numerics: 108/108 cases in `compare-out.txt`.)

## 3. Where they disagree (hand, numerics, Lean for the algebra)

**Discrepancy A: R1 pays, R2 is silent.** Take p odd and N = 2q.
- R1: k[ℤ/2q] = k[ℤ/2] ⊗ k[ℤ/q] and k[ℤ/2] ≅ k × k, so the tensor is ⟨2⟩ ⊗ T_q. Its loss is D_q > 0 (0.0852 at q = 3, 0.1372 at q = 9). **(Lean:** `X_pow_two_q_sub_one` plus separability of X² − 1.)
- R2: δ_p(2q, 2q, 2q) = q·δ_p(2, 2, 2) = 0. When 2 ≠ 0, x², y², (x+y)² are independent **(Lean:** `squares_independent`), so there is no syzygy in degree 2 and the module is O(−3)². The colength is 3N²/4, the same as in characteristic 0: no excess.
- Numerics: (p, N) = (3, 6), (3, 18), (5, 10), (5, 50), (7, 14), (7, 98) all give gap_p = gap_0 = 0, while D_q ranges from 0.085 to 0.166.

**Discrepancy B: R2 has an excess, R1 is flat.** Take any p-power q ≥ N.
- R2: **δ_p(N, N, N) ≥ 3N − 2q.** *Proof.* x^j·x^N + y^j·y^N − (x+y)^j·(x+y)^N = x^q + y^q − (x+y)^q = 0 with j = q − N. This is a syzygy in degree q, so the smaller syzygy degree is ≤ q and the gap is ≥ 3N − 2q. ∎ **(Lean:** `frobenius_graph_syzygy`.) This is the Frobenius graph of track 37, contact q against degree j.
- R1: if p ∤ N, then X^N − 1 is separable and the tensor is the unit tensor, so the loss is 0 **(Lean, PR 45)**.
- Numerics: the bound holds in 395/395 cases and is attained in 127. Examples with p ∤ N: (p, N) = (2, 7): gap 5 vs 1 in characteristic 0; (2, 15): 13 vs 1; (2, 31): 29 vs 1; (3, 8): 6 vs 0; (5, 4): 2 vs 0; (7, 48): 46 vs 0.

**Theorem 3 (no function of the normalised count gives D).** Along N = p^k, every normalised invariant of R2 (gap/N, colength/N², the HN fibre at s) is the same for all k, since the data at q is the q-th Frobenius pullback of the data at N = 1, and `frobeniusLimit` is Frobenius-invariant by construction. But D_{p^k} is strictly increasing in k. So D_N is not a function of the normalised R2 data.

*Proof that D_N is strictly increasing in N (hand).* This strengthens the PR 45 numerics, which covered N < 40. From the PR 45 memo, D_N = max_β φ_N(β) with φ_N(β) = φ_∞(β) − g(β/N). The maximiser satisfies β_N/N ≤ log 2 (PR 45 §4(ii)). On (0, log 2], g′(u) = 1/u − 1/(e^u − 1) − 1/3 > 0: the function 1/u − 1/(e^u − 1) decreases from 1/2 to 1/log 2 − 1 = 0.4427 > 1/3, and g′(log 2) = 0.109. So for M > N, φ_M(β_N) > φ_N(β_N) = D_N, hence D_M > D_N. ∎ (numerics: strictly increasing for 2 ≤ N < 400.)

The table, from `compare-out.txt`, shows how the two readings track different data:

| p | N | q | m | R1 loss D_q | R2 gap_p | gap_0 | colength_p/N² |
|---|---|---|---|---|---|---|---|
| 2 | 4 | 4 | 1 | 0.1024 | 4 | 0 | 1.000 |
| 2 | 6 | 2 | 3 | 0.0566 | 2 | 0 | 0.778 |
| 2 | 7 | 1 | 7 | 0 | 5 | 1 | 0.878 |
| 2 | 8 | 8 | 1 | 0.1333 | 8 | 0 | 1.000 |
| 2 | 15 | 1 | 15 | 0 | 13 | 1 | 0.938 |
| 3 | 6 | 3 | 2 | 0.0852 | 0 | 0 | 0.750 |
| 3 | 8 | 1 | 8 | 0 | 6 | 0 | 0.891 |
| 3 | 9 | 9 | 1 | 0.1372 | 9 | 1 | 1.000 |
| 5 | 4 | 1 | 4 | 0 | 2 | 0 | 0.813 |
| 5 | 10 | 5 | 2 | 0.1139 | 0 | 0 | 0.750 |

## 4. What the relation actually is

**R1 reads the Frobenius divisibility of the R2 configuration.** The configuration (x^N, y^N, (x+y)^N) is a q-th Frobenius pullback exactly for q | p^{v_p(N)}. R1's value is log m + log θ_q with that maximal q, where

  log θ_q = min_x [log H_q(x) − ((q−1)/3)·log x],  H_q(x) = 1 + x + … + x^{q−1},

which is the Legendre transform, at one third of the top degree, of the log Hilbert series of the block k[Y]/(Y^q) (Gibbs identity, **Lean** in PR 45). R2's count is q times the gap of the Frobenius-primitive part (Proposition 2), and that factor depends on the real number N/p^{⌈log_p N⌉} through Han's distance to the odd lattice **(lit:** Han 1991, as stated in Teixeira arXiv:1008.0583 Thm 3.9). So R1 is a function of one datum that R2 carries (its Frobenius divisibility), but not of R2's count.

**Two limits of one algebra (numerics, classical).** Both readings are degree counts on A_q = k[Y]/(Y^q) = k[ℤ/q] over F_p. They take different limits:
- R2 fixes the number of legs (three points, rank 2) and sends q → ∞ by Frobenius (`frobeniusLimit`, q^{−f}·HN).
- R1 fixes q and sends the number of copies n → ∞: log θ_q = lim (1/n)·log #{α ∈ [0, q)^n : |α| ≤ n(q−1)/3}. This is the Chernoff/slice-rank count in A_q^{⊗n} = k[Y₁, …, Y_n]/(Y_i^q). The check at n = 3000 is within 0.0013 of log θ_q for q = 2, 3, 4, 5, 8 (`checks-out.txt`).

So the count that does reproduce D is a degree count, but on the n-fold product A_q^{⊗n} graded by total degree, not on P¹ with three marked points. The three-point Frobenius count cannot see it, by Theorem 3.

## 5. Consequences for the Definition

- **Clause 7 keeps the filtration form R2 as its operative statement**, as it is the one abc uses. The tensor value R1 becomes a derived quantity: "R1 = log m + log θ_q, with q the Frobenius divisibility of the three-leg configuration." D_N is **not** a theorem of the models, and the open item "R1 ⇔ R2" from PR 45 closes negatively.
- **R2 is not a reduced quantity.** It sees the real ratio N/q, how close N is to a power of p from below, through the Frobenius-graph syzygy. So the filtration side of clause 7 mixes size with support, while R1 sees support (p | N) plus a bounded, saturating dependence on v_p. For the radical question this points the wrong way for R2: the count abc uses is size-sensitive. This matches tracks 32 and 33, where every path ends in height.
- **Shared mechanism, different readouts.** Both readings come from the identity (x+y)^q = x^q + y^q. R1 uses it to make k[ℤ/q] one block. R2 uses it as a syzygy, which is also available when N < q (Discrepancy B) and gets diluted when m is even (Discrepancy A).

## 6. Caveats

- R2 here uses weights (N, N, N), the instance that matches legs E, D, E + D uniform mod N. Alpöge's abc step feeds weights built from a, b, c. Han's formula covers those as well, but I did not build an R1 analogue for unequal weights, since R1 has no natural weighted version.
- The Kunz flatness step in Proposition 2 and the syzygy-module splitting are classical and are not in Lean. Lean covers the three algebraic identities behind the discrepancies, not the HN gaps themselves.
- R1 for ⟨m⟩ ⊗ T_q uses multiplicativity of spectral points (classical, Strassen).

## Files

- `compare.py` / `compare-out.txt`: R1 and R2 for N ≤ 27, p ∈ {2, 3, 5, 7}. Han = syzygy for all cases and = Alpöge's HN engine for N ≤ 9, Frobenius multiplicativity checked, p-power table, and δ_p(m, m, m) for p ∤ m (< 3 s; imports `../hk-frobenius-limit/hk.py` and `../track37-frobenius-limit/tests.py`).
- `checks.py` / `checks-out.txt`: the 3N − 2q bound (395 cases), discrepancy families A and B, the tensor-power count, and monotonicity of D_N (< 2 s).
- Lean: repo `three-legs/src/ThreeLegs/FiltrationCount.lean` (`frobenius_graph_syzygy`, `X_pow_two_q_sub_one`, `squares_independent`). Built with Mathlib v4.36.0 (18,258 jobs). Axioms `propext, Classical.choice, Quot.sound`, no `sorry`. Output in `three-legs/check-output.txt`.
