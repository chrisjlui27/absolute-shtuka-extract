# Pass `bounds`: unconditional upper bounds on |Sel(Ad)| ≈ η_f ≈ deg φ in terms of N

Dec 26 2026. Adjoint Selmer round, pass `bounds`. Marks: [K] literature (cited, read in the primary source unless noted), [N] computed here (cypari2 / PARI 2.19.1), [R] our reading, [K?] cited from memory or a secondary source, not re-read.

## 0. Answer in one screen

**Verdict: no unconditional method bounds the adjoint Selmer group, congruence module or modular degree by *any* power of N. The best unconditional bound is exponential: log deg φ ≪ N log log N (Pasten, Sep 2026). abc needs log deg φ ≤ (2+ε) log N. So the gap is exponential (N log log N against log N), not a gap in the exponent. Every method loses at the same step: it charges each of the ≈ N/12 other Hecke eigensystems a full log(4√ℓ) for a possible congruence with f, when in fact only 1–3 of them are congruent to f.**

1. **Dictionary [K, N].** log deg φ = 2h_F + log N + log L(Sym²E,1) + O(1) (memo §0.3), and L(Sym²E,1) = N^{±o(1)} (GHL lower bound; upper bound by convexity at the edge of the strip). So for every E: **deg φ ≤ N^A ⇔ h_F ≤ ((A−1)/2) log N + O(log log N) ⇔ max(|c₄|³, c₆²) ≤ N^{6(A−1)+ε}**. For Frey curves |c₄|³ ≍ c⁶, so this gives **c ≤ N^{A−1+ε} (abc with exponent A−1)** and |Δ| ≤ N^{6(A−1)+ε} (Szpiro with exponent 6(A−1)). A = 2 is exactly abc. Watkins: deg φ ≫ N^{7/6}/log N, so A ≥ 7/6 always.
2. **Euler systems give no size bound by themselves [K].** Flach (1992, 1995) shows deg φ · Sel(ℚ, ad⁰E[p^∞]) = 0. The Kolyvagin/Stark-system refinement (Kim, arXiv 2403.01500) and Taylor–Wiles (Diamond–Flach–Guo 2512.02348) give length Sel_p = ord_p deg φ, i.e. |Sel| ≍ L(1,Ad f)/(period) · (local factors). The period is the area, ≍ e^{−2h_F}, so the output is |Sel| ≍ N^{1±ε} e^{2h_F}: the identity of item 1, not a bound. The height enters only through Ω. Loeffler–Zerbes (1512.03678) is the same Λ-adic statement.
3. **Direct bounds, best first [K].** General E: log δ ≪ N log log N (Pasten 2609.17390, via Σ log η_f([χ]); h ≪ N for E semistable outside S). Before that: (1/12+ε)·N log log N under GRH, (1/24+ε)·N log N unconditionally (Pasten 1705.09251, Thms 7.2, 7.4), and Murty–Pasten 2013, h ≪ N log N. Frey curves only, by other methods: log c ≪ N^{1/3+ε} (Stewart–Yu 2001), and **log c ≤ N^{κ/log log N} (Pasten, arXiv 2612.02284, Dec 1 2026)**, so log deg φ ≪ N^{o(1)}. That is subexponential, but still exponentially far from log N.
4. **The one polynomial bound is on a ratio, not a size [K].** By Ribet–Takahashi as refined by Pasten, log(δ_{1,N}/δ_{D,M}) = log ∏_{p|D} v_p(Δ) + O(log D/log log D). This ratio is bounded by N^{11/2+ε} (E semistable) and by R^{8/3+ε} (abc triples) (1705.09251 Thms 1.5, 1.10, 1.12). In Selmer terms: the change in the congruence module under Jacquet–Langlands transfer, i.e. the Tamagawa factors at p | D, is polynomially bounded. The minimal congruence module itself is not. Pasten's Dec 2026 subexponential abc uses exactly this ratio bound as its modular input. [R for the Selmer reading]
5. **The losing step, in numbers [N].** On 7 Frey curves with N ≤ 3360, the odd part of ∏_{[χ]≠f} gcd_p Norm(a_p(f)−a_p(g)) **equals the odd part of deg φ exactly**, and it is carried by 1–3 Galois orbits. The single-prime charge that the proofs use is 45–505, against log deg φ of 5–12. That is 9× to 44× too big, and the factor grows like N/log N (§2).

## 1. Table: method → bound → abc exponent

X := log deg φ ≈ log|Sel(Ad)| ≈ log η_f (exactly so at ℓ with ℓ² ∤ N, by ARS). "abc exp." is the exponent the method would give in c ≤ rad^{e}, via item 1.

| method | bound proved | as A (deg ≤ N^A) | abc exp. | source |
|---|---|---|---|---|
| target | X ≤ (2+ε) log N | 2 | 1+ε | Frey, Murty [K] |
| lower bound (every E) | deg ≫ N^{7/6}/log N (and CM sextic twists of X₀(27) reach N^{7/6+ε}) | A ≥ 7/6 | — | Watkins math/0408126 Thm 5.2 [K] |
| Euler system (Flach, LZ, Kim) | ord_p Sel ≤ ord_p deg φ | none: bounds Sel by deg φ | — | Flach 92/95 via Kim 2403.01500 Thm 2.1 [K] |
| Bloch–Kato / Taylor–Wiles (Hida, DFG) | ord_λ Sel = ord_λ(L(1,Ad)/Ω-normalised) for λ ∤ Nk! | identity; size = N e^{2h_F} N^{±ε} | — | DFG 2512.02348 [K] |
| Ribet m_f + Sturm | X ≪ N log N | ∞ (exponential) | none | Murty–Pasten 2013 (JNT 133) [K via Pasten] |
| eigen-system η + Sturm | X < (1/24+ε) N log N | ∞ | none | Pasten 1705.09251 Thm 7.2 [K] |
| same + GRH (small separating prime) | X < (1/12+ε) N log log N | ∞ | none | ibid. Thm 7.4 [K] |
| Shimura curves + multiplicity of a_ℓ | X ≪ N log log N (h ≪ M φ(D) log ℓ) | ∞ | none | Pasten 2609.17390 Thm 1.1, Cor 1.2 [K] |
| linear forms in logs (Frey only) | log c ≪ N^{1/3+ε} | ∞ | none | Stewart–Yu 2001 [K, cited in Pasten] |
| transcendence + Shimura-ratio input (Frey only) | log c ≤ N^{κ/log log N} | ∞ (subexponential) | none | Pasten 2612.02284 Thm 1.1 [K] |
| JL ratio (Ribet–Takahashi) | log(δ_{1,N}/δ_{D,M}) ≤ (11/2+ε) log N | polynomial, but for a ratio | — | 1705.09251 Thms 1.5, 1.12 [K] |

Best unconditional A: **none exists.** A bound deg φ ≤ N^A for any fixed A would be a new theorem: the weak abc conjecture with exponent A−1.

## 2. Where exactly the loss happens [K, N]

Pasten's chain (2609.17390 §2): h(E) ≪ Σ_{[χ]≠[χ₀]} log η_f([χ]) (1705.09251 Thms 5.5, 1.5–1.7). Each term is bounded by Prop. 5.4: η_f([χ]) divides P_χ(a_ℓ(f)), where P_χ is the minimal polynomial of a_ℓ(g). Hence **log η_f([χ]) ≤ #[χ] · log(4√ℓ)** when a_ℓ(g) ≠ a_ℓ(f). Summing over r ≍ φ(D)M/12 systems gives r · log ℓ. The 2026 improvement takes ℓ ≪ log N and bounds the multiplicity of a_ℓ(f) (Murty–Sinha), with Shimura curves (D > 1) shrinking r.

That step treats every g as if f ≡ g modulo the whole norm of a_ℓ(f) − a_ℓ(g). Scripts `loss.py` and `eta_orbits.py` (outputs `loss-out.txt`, `eta-out.txt`) compare the two sides. Per Galois orbit [g] of newforms at levels d | N, they compute G([g]) = gcd over p ≤ 200, p ∤ N, of |Norm(a_p(f) − a_p(g))|, which is an upper bound for η_f([g]):

| a+b=c | N | log deg | odd part of log deg | Σ log G, odd part | orbits with odd G > 1 | single-prime charge |
|---|---|---|---|---|---|---|
| 1+48=49 | 336 | 4.85 | 0 | 0 | none | 45.1 |
| 1+26=27 | 1248 | 5.95 | 1.10 | 1.10 | 1 (level 416, mod 3) | 117.3 |
| 1+242=243 | 1056 | 7.56 | 2.71 | 2.71 | 2 | 128.1 |
| 1+224=225 | 1680 | 8.03 | 1.10 | 1.10 | 1 | 246.2 |
| 1+2400=2401 | 1680 | 10.11 | 1.10 | 1.10 | 1 | 246.2 |
| 27+512=539 | 462 | 6.87 | 2.71 | 2.71 | 2 (one cubic orbit, mod 5) | 53.4 |
| 1+4374=4375 | 3360 | 11.59 | 4.65 | 4.65 | 3 (mod 7, 5, 3) | 505.2 |

- At odd primes, δ = ∏η holds exactly on all 7 curves, and the congruences live in 1–3 orbits out of 23–156. [N]
- The 2-part of Σ log G is 24–214, far above v₂(deg). Frey curves have ρ̄₂ reducible, so they have Eisenstein congruences modulo 2^k with many forms. Theorem 5.5 only gives divisibility, and this is where it is slack. Taylor–Wiles, Hida and DFG all exclude ℓ = 2. [N, R]
- The two curves at N = 1680 get the same charge (246.2) but have different deg φ (2¹⁰·3 against 2¹³·3). The resultant method sees only (N, a_ℓ(f)), never the height. [N]
- The charge grows like r ≍ N/12, while abc needs the true sum to be ≤ (2+ε) log N. **The missing input is an equidistribution statement for congruences: Σ_{[g]} log η_f([g]) ≪ log N. Roughly, f is congruent to O(1) orbits, each modulo N^{O(1)}.** This is Cohen–Lenstra-type (Watkins' heuristics for p | deg φ). No unconditional method controls how congruences are distributed over the ≈ N/12 forms. Each tool bounds congruences one form at a time, by a norm. [R]

## 3. Why it is circular [R]

Every exact formula for |Sel(Ad)| (Bloch–Kato, Hida, Flach, Ribet–Takahashi) expresses it as L-value × N × e^{2h_F}, up to local factors. The L-value is harmless (N^{±ε}). So any bound of the form |Sel| ≤ N^A is literally the height bound h_F ≤ ((A−1)/2) log N: modified Szpiro, which is abc. The Selmer formulation therefore reaches abc only through some *non-identity* input, i.e. an inequality on η.

The two inequality inputs known are both one-form-at-a-time:
1. norms of a_ℓ-differences, which give the exponential bounds;
2. lower bounds for Petersson norms of integral quaternionic forms (Arakelov geometry, Heegner/Colmez), which control only ratios δ_{1,N}/δ_{D,M}.

The Petersson input is the one place where a polynomial bound appears. It bounds the local (D-new) part of the congruence module, not the global part. This matches memo §6.3: Taylor–Wiles gives the identity, and the inequality must come from elsewhere. In Alpöge's release, the inequality comes from the height side directly.

## 4. Not checked

- Murty–Pasten 2013 and Murty 1999 ("Bounds for congruence primes", PSPM 66) were not read; their statements here come from Pasten's and Watkins' citations. The coordinator's "Murty deg φ ≪ N^{7/6+ε}" is not an upper bound. 7/6 is Watkins' **lower** bound. Watkins notes that Murty's Thm 2 (a CM lower bound of N^{3/2−ε}) is wrong, and that N^{7/6+ε} growth is attained by sextic twists of X₀(27). [K]
- Flach 1992 (Invent. 109) and Hida 1981 (Invent. 63) were not read; they are cited via Kim 2403.01500 and the DFG introduction. I found no explicit "Hida bound on congruence primes by a power of N" in what I read. [K?]
- Zhang's subexponential abc preprint (2026) is known only through Pasten's citation. It is not on arXiv under an obvious search.
- Watkins' 2002 computations, Delaunay's heuristics and Hamidi 2607.23244 (D-new degree = Shimura degree = congruence numbers) were not examined beyond their abstracts.
- Numerics: the gcd is over p ≤ 200, so it is an upper bound for η, not η itself. Only 7 curves, all with N ≤ 3360. ellmoddegree is for the given model, which may be non-optimal, but the isogeny classes here have only 2-power degrees, so odd parts are unaffected.

## Sources

- Pasten, [Improved bounds for Szpiro's conjecture](https://arxiv.org/abs/2609.17390) (Sep 2026): Thm 1.1, Cor 1.2–1.3, §2.
- Pasten, [Shimura curves and the abc conjecture](https://arxiv.org/abs/1705.09251) (JNT 254, 2024): Thms 1.5–1.12, Prop 5.4, Thms 5.5, 7.2–7.6.
- Pasten, [A bound related to the abc conjecture](https://arxiv.org/abs/2612.02284) (Dec 2026): Thm 1.1, §5 (uses ∏ v_p(abc) ≪ R³ from 1705.09251).
- Watkins, [Explicit lower bounds on the modular degree](https://arxiv.org/abs/math/0408126): Thms 5.1–5.2, remarks on Murty.
- Kim, [Adjoint Selmer groups of semi-stable elliptic curves and Flach's zeta elements](https://arxiv.org/abs/2403.01500): Thm 2.1 (Flach annihilation), Cor 1.4.
- Diamond–Flach–Guo, [Adjoint motives of modular forms and the TNC](https://arxiv.org/abs/2512.02348).
- Loeffler–Zerbes, [Iwasawa theory for the symmetric square of a modular form](https://arxiv.org/abs/1512.03678).
- Hamidi, [D-new modular degree vs Shimura degree](https://arxiv.org/abs/2607.23244); Bingol, [Unobstructed deformation rings … modular degrees](https://arxiv.org/abs/2611.41465) (Cohen–Lenstra frequency for p | deg φ, Nov 2026).
- Scripts and outputs in this folder: `loss.py`, `loss-out.txt`, `eta_orbits.py`, `eta-out.txt`.
