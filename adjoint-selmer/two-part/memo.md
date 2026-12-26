# The 2-part of the Frey curve's modular degree

Dec 26 2026. Thread "Explain the 2-part of the modular degree" (item 5 of the coordinator's L-function list; Lui: "Run the first 5"). Follows `adjoint-selmer/synthesis.md` (PR 87), lead 1: "is the 2-part really a prime count?". Uses optimal curves and Cremona's tables, as the referee (`research/referee-kato-motive/referee-report.md`) asked.

Marks: [N] numerics here, [K] literature, [R] our reading, [P] proved here.

## 0. Answer

1. **The 2-part has a sharp floor of exactly 3 bits per odd bad prime.** On all 27,935 Frey isogeny classes with conductor N < 500,000 (from every coprime triple with c ≤ 40,000 plus 10 famous triples), with deg φ taken from Cremona's `degphi` table for the optimal curve:

   v₂(deg φ) ≥ 3·ω_odd(N) + f₂ − 7,  where f₂ = v₂(N) ∈ {0, 1, 3, 5}.

   There are 0 violations, and equality is attained in every (f₂, ω_odd) bucket with ω_odd ≥ 3 (372 classes sit exactly on the floor). [N]

2. **One of the three bits is a theorem, the other two have a known mechanism but no proof here.** The Atkin–Lehner group gives v₂(deg φ) ≥ ω(N) − 1 − dim E(ℚ)[2] (Dummigan–Krishnamoorthy, Prop. 2.1; restated in arXiv 2308.13708 §2.5). It holds on 27,935/27,935. The other two bits per prime match the factor (p+1−a_p)(p+1+a_p) in Esparza-Lozano–Pasten's twist lemma (arXiv 2102.04185, Lemma 3.1 and Prop. 3.2: "each such prime contributes at least 3"). For a Frey curve the analogue at a multiplicative prime q is Ribet's level-raising index (q+1)² − a_q(g)² for forms g of level N/q. Both factors are even because ρ̄_{E,2} is trivial, so the index is divisible by 4. That is our reading, not a proof. [K, R]

3. **Above the floor, the excess is bounded in our range but is not a pure prime count.** Excess e = v₂(deg) − floor: mean 4.7 bits, max 18, and the max does not grow with log c (12, 15, 18, 16, 17, 17 across log c bins 0–11). Most of it is per-prime 2-adic data: Tamagawa 2-parts, 2-adic valuations of the exponents v₂(v_q(Δ)) and v₂(2v₂(abc) − 8), v₂(q − a_q), and the rank (+0.55 bits per unit rank). But after those controls, a height slope remains. At fixed conductor (4,528 conductors with ≥ 2 Frey classes), the excess still rises by 0.17 bits per nat of log c. [N]

4. **Where the height lives once the floor is removed.** Regressing on log N and log c over all classes (nats of log deg per nat of log c, at fixed log N): **odd part 0.54, 2-excess 0.29, floor 0.** So the floor is pure rad-type, but about a third of the height sensitivity in our range still sits at ℓ = 2, above the floor. [N]

   | abc quality | n | log deg / log N | = floor (2) | + excess (2) | + odd part |
   |---|---|---|---|---|---|
   | 0.4–0.5 | 4472 | 0.953 | 0.353 | 0.210 | 0.390 |
   | 0.5–0.6 | 8537 | 1.024 | 0.355 | 0.261 | 0.408 |
   | 0.6–0.7 | 7485 | 1.102 | 0.354 | 0.297 | 0.451 |
   | 0.7–0.8 | 4853 | 1.188 | 0.364 | 0.318 | 0.506 |
   | 0.8–0.9 | 1821 | 1.246 | 0.377 | 0.342 | 0.528 |
   | 0.9–1.0 | 446 | 1.266 | 0.404 | 0.351 | 0.512 |
   | 1.0–1.2 | 179 | 1.278 | 0.391 | 0.381 | 0.506 |
   | ≥ 1.2 | 35 | 1.261 | 0.345 | 0.361 | 0.556 |

**Verdict.** "The 2-part only counts bad primes" is right for its floor and wrong as a full statement. The floor 3ω_odd + f₂ − 7 is a prime count, sharp, and accounts for about 0.35 of log N. Its first bit is a theorem (Atkin–Lehner), and the other two bits match a known mechanism (level-raising). The excess above the floor is small (≤ 18 bits here) and mostly per-prime, but it keeps a measurable height slope. In this range we cannot tell a genuine height term from log-of-exponent terms (Σ log v_q(Δ), which are c^{o(1)} and harmless for abc). The two are collinear at fixed N: when both are in the fit, log c gets +0.50 and log-exponents −0.69. So removing the 2-part does not isolate the height in the odd primes. Removing the **floor** cleanly isolates a rad-type piece, and the height then splits about 2 : 1 between the odd part and the 2-adic excess.

## 1. Method

- `gen_triples.py`: all coprime a < b, a + b = c ≤ 40,000 with odd part of rad(abc) ≤ 499,999, plus 10 known high-quality triples (72,277 triples).
- `s1_frey.py`: y² = x(x−a)(x+b) and its twists by −1, ±2. Keep the minimal-conductor twist, its minimal model, if N < 500,000 (28,876 triples).
- `s2_lookup.py`: match the minimal model exactly against Cremona `allcurves` (0 misses), keep one triple per isogeny class (27,935 classes), read the optimal curve and its degree from Cremona `degphi`. PARI's `ellmoddegree` is not used anywhere, so the referee's circularity point does not arise. The Frey twist is not the optimal curve in 26,616 of 27,935 classes.
- `s3_features.py` (PARI 2.17 via cypari2): for the optimal curve, local root numbers (= Atkin–Lehner signs), a_q, v_q(Δ_min), Tamagawa numbers, torsion, plus rank from Cremona.
- `s4`–`s9`: floor check, regressions, within-conductor fixed effects, quality split. Outputs in the matching `*-out.txt`; per-class data in `frey-classes.csv`.

## 2. Floor table (`floor-out.txt`)

| f₂ \ ω_odd | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| 0 | 0 (85) | 2 (1240) | 5 (3728) | 8 (2540) | 11 (118) |
| 1 | 1 (429) | 4 (3355) | 7 (6759) | 10 (3379) | |
| 3 | 3 (119) | 6 (1477) | 9 (2708) | 12 (706) | |
| 5 | 5 (63) | 8 (550) | 11 (635) | 14 (35) | |

Entry = min v₂(deg φ) (number of classes). Every row steps by exactly 3, and the offset is f₂ − 6 for f₂ ≥ 1 and −7 for f₂ = 0.

## 3. Literature placement

- Atkin–Lehner bound: Dummigan–Krishnamoorthy; survey arXiv 2308.13708 (§2.5, Thm. 6) gives μ − 2 or μ − 3 for semistable curves with rational 2-torsion. Ours is the same argument: φ ∘ w = λ_w φ + P_w, and P_w ∈ E(ℚ)[2] when λ_w = +1, so the kernel of W⁺ → E(ℚ)[2] divides deg φ.
- Three bits per prime: Esparza-Lozano–Pasten, arXiv 2102.04185, for primes of a twisting discriminant D (good primes of E made bad by the twist). We see the same 3 at the multiplicative primes of N itself. We found no statement of that in the literature. [K, checked by reading the two abstracts/main statements only]
- Calegari–Emerton (odd modular degree ⇒ at most two odd bad primes) is the ω_odd ≤ 2 corner of the floor: the floor is ≤ 0 only when ω_odd ≤ 2 and f₂ ≤ 1, or ω_odd ≤ 1, which agrees with their theorem.

## 4. Open

1. **Prove the 3-bit floor.** Route: ARS gives v₂(r_E) = v₂(deg) when 4 ∤ N. Then exhibit, for each odd q ∥ N, a congruence of f with the q-old space at level N of 2-adic modulus ≥ 4, and show the AL bit and these congruences are independent in the congruence module. The f₂ = 3, 5 rows need ARS's 4 | N correction.
2. **Separate height from log-exponents** in the excess: needs Frey classes with N > 500,000 (modular symbols, not tables) or triples of fixed radical with growing exponents.
3. **Yoo's Eisenstein-ideal index** for squarefree N (numerators of Π(q ± 1)) as the predictor for the excess, instead of our ad hoc Σ v₂(q − a_q) (coefficient only +0.15).

## Not checked

- Proofs in the cited papers; only their statements were read.
- The Manin-constant convention behind Cremona's `degphi` (we take the table's degree as given).
- Conductors ≥ 500,000; triples with c > 40,000 except the 10 listed.
