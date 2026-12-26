# Adjoint Selmer of Frey curves, prime by prime: where the size of deg φ sits (pass `numerics`, Dec 26 2026)

## 0. Answer in one screen

**Verdict: the size is not in generic ℓ.** On 167 Frey curves (optimal curve of the isogeny class, minimal-conductor twist), deg φ is about **two-thirds a power of 2**. Of Σ log deg φ, 0.68 comes from ℓ = 2, 0.10 from ℓ = 3, 0.07 from ℓ ≥ 5 with ℓ | N, and 0.15 from ℓ ≥ 5 with ℓ ∤ N. The ℓ ≥ 5, ℓ ∤ N part is the only one where ARS plus R = T gives |Sel(Ad ρ_{E,ℓ})| = deg_ℓ cleanly, so it is the "honest generic Selmer" part. It is **sporadic and does not grow with the abc quality q**. In 2/3 of curves it is trivial. Otherwise it is usually one prime to the first power, of size N^{0.31} at the median and N^{0.67} at most (unexplained part). **[N]**

What grows with q is the excess of log deg/log N, from 0.85 (q < 0.6) to 1.54 (q ≥ 1.4). That growth comes from **2, 3, and primes forced by level lowering**, i.e. ℓ | v_p(Δ) for some p ∥ N. For a Frey curve, ℓ | v_p(Δ) means ℓ divides an exponent in a, b or c. **[N]**

| q bin | n | log deg / log N | ℓ=2 | ℓ=3 | ℓ≥5, ℓ\|N | ℓ≥5, ℓ∤N, level-lowering | ℓ≥5, ℓ∤N, unexplained |
|---|---|---|---|---|---|---|---|
| [0, 0.6) | 87 | 0.854 | 0.597 | 0.071 | 0.044 | 0.002 | 0.141 |
| [0.6, 0.9) | 31 | 0.865 | 0.664 | 0.095 | 0.055 | 0.000 | 0.051 |
| [0.9, 1.2) | 7 | 0.886 | 0.700 | 0.102 | 0.034 | 0.000 | 0.049 |
| [1.2, 1.4) | 27 | 1.232 | 0.753 | 0.179 | 0.140 | 0.094 | 0.065 |
| [1.4, 2) | 5 | 1.544 | 0.792 | 0.236 | 0.208 | 0.175 | 0.133 |

(Mean of each part / log N over curves with N ≥ 100.) **[N]**

Key facts:
1. **v₂(deg φ) ≈ 3.1·ω(N) − 4.4** (LSQ, n = 167; means 4.3, 8.4, 10.1, 14 for ω = 3, 4, 5, 6). Each prime of N adds about 2³ to deg. ρ̄_{E,2} is trivial for a Frey curve (full rational 2-torsion), so no R = T or adjoint-Selmer equality is available at ℓ = 2. So the bulk of deg φ sits where the Selmer dictionary does not apply. **[N]; [K] for the R = T hypothesis "ρ̄ absolutely irreducible"; [R] for the reading.**
2. **Level lowering always divides deg.** If p ∥ N, ℓ ≥ 5 and ℓ | v_p(Δ), then ℓ | deg φ in 31/31 cases. For ℓ = 3 it holds in 28/28. The forward direction fails: 56 of 116 occurrences of ℓ ≥ 5 dividing deg have no such p. **[N]** The predicted mechanism (Ribet, then a congruence with oldforms at level N/p, then ARS) was confirmed in 6/6 tested cases. In each, the congruent form found has level exactly N/p, with p the prime where ℓ | v_p(Δ), including p = ℓ (Mazur's principle, N = 770). **[N, K]**
3. **Unexplained ℓ means a congruence between newforms of the same level.** For all 8 unexplained (curve, ℓ) pairs tested (N ≤ 2877), the only form satisfying the mod-ℓ congruence condition was a newform of exact level N, with Hecke field degree 1, 1, 1, 2, 2, 3, 13 or 19. None was at a lower level. **[N]** These are the genuine generic adjoint-Selmer classes. They look random: about one prime ℓ per three curves, with no trend in q.
4. **ARS holds on all 38 curves with N ≤ 1248** where the congruence number r_E was computed directly. r_E/deg = 1 when 4 ∤ N (27 curves). When 4 | N it is 2 (9 curves) or 1 (2 curves). There is no discrepancy at any odd ℓ. **[N]**
5. The best triple, 11² + 3²5⁶7³ = 2²¹·23, has N = 53130 and deg_opt = 2¹⁵·3⁴·5·7·17 = N^{1.947}. Here 17 | v₂(Δ) = 34, 3 | v₅(Δ) = 12, and 2¹⁵·3⁴ supplies 1.36 of the 1.95. For 2 + 3¹⁰·109 = 23⁵, deg = 2¹⁰·3²·5³·3863 = N^{1.793}: 5 | v₂₃(Δ) = 10, and 3863 is the one generic prime (N^{0.67}). **[N]**

**Reading.** In the computable range, abc's N^{2+ε} for Frey curves is a statement about **non-generic ℓ**: the trivial residual representation at 2, small ℓ = 3, and Ribet's level-lowering primes, which encode exactly the perfect-power structure that makes a triple high-quality. The honest generic adjoint Selmer part (ℓ ≥ 5, ℓ ∤ N, no level lowering) is small and sporadic. If this pattern persists, "abc ⇔ |Sel(Ad)| ≤ N^{2+ε}" is mostly about the ℓ where the Selmer description is weakest. **[R]** Caveat: N ≤ 4·10⁵ and q ≤ 1.63. This says nothing asymptotic. A level-lowering prime ℓ contributes only log ℓ per prime, while the high powers it encodes contribute about ℓ·log p to the height. So the ℓ-adic decomposition cannot by itself track the N^{1+q} growth. The growth is visible mainly in v₂ and v₃. **[R]**

## 1. Method

- **Curves.** I used (a) the 20 triples of `l-functions-motives/frey-out.txt`, (b) all 33 triples with c ≤ 20000 and q > 1.2 (numpy sieve), (c) the triples 2 + 3¹⁰·109 = 23⁵ and 11² + 3²5⁶7³ = 2²¹·23, and (d) a random batch of ordinary triples (c ≤ 20000) whose Frey curve has N ≤ 60000. For each triple I took the twist of y² = x(x−a)(x+b) by d ∈ {±1, ±2} with the smallest conductor, as a minimal model (`s1_deg.py`). This differs from the memo's table: for 343 + 59049 the conductor is 1218, not 9744. 167 curves completed. Timeouts: 3 triples with rad ≈ 10⁶ (283 + 5¹¹13², 239 + 5⁸17³, 13·19⁶ + 2³⁰·5) and 5 large-N ordinary triples (`timeouts-out.txt`).
- **deg φ of the optimal curve.** PARI `ellmoddegree(E)` returns deg/m², where m is the Manin constant of E (doc). For non-optimal E, m can be > 1, so "min over the isogeny class" is wrong. It failed at N = 39 and N = 55, giving 1 instead of 2. I therefore identified the strong Weil curve as the one with Smith invariants [1,1] in `ellweilcurve` (`s4_weil.py`), done for 105 curves with N ≤ 15000. The min rule agrees on 103 of those 105. For N > 15000 the min rule is used, so the 2-part there may be off by a factor 2. The Frey curve itself is optimal in only 21/105 classes, so memo §0.3 degrees are often deg_opt × 2. **[N]**
- **Congruence number** (`s2_cong.py`). L = S₂(Γ₀(N), ℤ) is the full cuspidal space with oldforms. It is computed from `mfinit([N,2],1)` q-expansions up to the Sturm bound (index/6 + 10), saturated with `matrixqz(·,−2)`. V′ is the Hecke complement of f, Σ_p Im(T_p − a_p(f)) over p ∤ N until rank d−1, with Hecke matrices conjugated to the L-basis so that everything is integral. Then r_E = [L : ℤf ⊕ (L∩V′)] = |det(f | ℤ-basis of L∩V′)|. Validation against known values: 37a, 389a (r = deg = 2, 40), 54b1 (deg 2, r 6), 64a1 (deg 2, r 4). This matches ARS's ℓ² | N examples. Cost about 40 s at N = 1056. N = 1218 timed out. **[N]**
- **Which form is congruent** (`s5_whichform.py`). For each level M | N and each newform g (`mfeigenbasis`) I test whether ℓ | Norm(a_p(g) − a_p(f)) for all p ≤ 150 with p ∤ Nℓ, and report g ≠ f. This is a necessary condition for f ≡ g mod some λ | ℓ, not a proof. **[N]**
- **Residual irreducibility.** `ellisomat(E, ℓ)` is trivial for every ℓ ≥ 5 dividing deg (116/116), as expected: full 2-torsion plus an ℓ-isogeny is ruled out by Mazur–Kenku. **[N, K]**

## 2. Further numbers [N] (all in `s3-analyse-out.txt`)

- **Aggregate shares of Σ log deg.** All (167 curves): 2 0.679, 3 0.104, ℓ≥5 ℓ|N 0.072, ℓ≥5 ℓ∤N 0.145 (level-lowering 0.023). For q ≥ 1.2 (36 curves): 0.577 / 0.149 / 0.118 / 0.156 (level-lowering 0.087). For q < 1 (126 curves): 0.714 / 0.090 / 0.056 / 0.140 (0.002). Additive vs semistable at 2 differ little.
- **LSQ through 0:** log deg ≈ 0.955 log N. 2-part 0.640, 3-part 0.098, ℓ | N 0.070, ℓ ∤ N 0.146 (level-lowering 0.020).
- **ℓ ≥ 5 dividing deg, by explanation:** level lowering only 13, level lowering and ℓ | N 16, ℓ | N without level lowering 31, neither 56. ℓ | N divides deg in 47 of 358 (curve, ℓ | N) pairs. 16 of these are level-lowering. For the other 31 (≈ 10%, roughly the 1/ℓ rate), one tested case, 1 + 4374 with ℓ = 5, is again a newform–newform congruence at level N.
- **ARS:** ℓ-parts of r_E and deg are equal at every ℓ with ℓ² ∤ N on 38/38 curves. The factor 2 appears only when 4 | N.
- **Unexplained generic part:** present on 52/157 curves with N ≥ 100. Median size N^{0.31}, max N^{0.67}. The largest primes are 3863 (N = 240672), 397 (52152) and 131 (12648).

## 3. Not checked

- Anything asymptotic. N ≤ 387168, q ≤ 1.63, and the ordinary sample is biased to smooth small-N triples by the N ≤ 60000 filter.
- Optimality for N > 15000: these rows use the min rule (2-part possibly off by ×2). Manin constant 1 is assumed for the strong Weil curve, as in PARI.
- Congruence numbers above N = 1248. The ARS comparison at ℓ = 2 where ℓ² | N is only described, not explained.
- Whether the 2-part follows an exact formula, e.g. via Atkin–Lehner sign patterns or Mazur's Eisenstein ideal. I only fitted v₂ against ω(N).
- The "which form" test is a necessary norm condition for p ≤ 150. I did not construct the prime λ, and ran it only for N ≤ 3360 (14 cases).
- I did not verify Ribet's ⇒ ARS ⇒ "ℓ | deg" chain as a theorem, in particular at ℓ = 3 and at p = ℓ (Mazur's principle). Only the numerical 31/31 and 28/28 checks are mine.
- No Selmer group was computed directly. All sizes are via deg and r_E plus the [K] dictionary.

## 4. Sources

- Agashe, Ribet, Stein, *The modular degree and the congruence number of a weight 2 cusp form*, Acta Arith. (2012): deg | r_E, with equal ℓ-parts when ℓ² ∤ N. **[K]** (I could not reach an arXiv link; export.arxiv.org was refused.)
- Ribet, *On modular representations of Gal(Q̄/Q) arising from modular forms*, Invent. Math. 100 (1990): level lowering, ρ̄ unramified at p ∥ N iff ℓ | v_p(Δ) (Tate curve). **[K]**
- Wiles (1995), Taylor–Wiles (1995), Diamond (1997): R = T and |Sel(Ad)| = η for ρ̄ irreducible. Hida's Pune lectures, and Diamond–Flach–Guo (arXiv 2512.02348, as cited in `l-functions-motives/memo.md`). **[K]**
- Calegari–Emerton, *Elliptic curves of odd modular degree*, Israel J. Math. (2009): the 2-part of deg is forced up by bad primes / 2-torsion. This is consistent with fact 1, but I have not compared their statements exactly. **[K, not rechecked]**
- Watkins, *Computing the modular degree of an elliptic curve*, Experiment. Math. 11 (2002): the algorithm behind `ellmoddegree`. **[K]**
- PARI/GP 2.19.1 via cypari2: `ellmoddegree`, `ellweilcurve`, `ellisomat`, `mfinit`, `mfheckemat`, `mfeigenbasis`.
- Scripts and outputs: `/mnt/project-files/research/adjoint-selmer/numerics/` (`s1_deg.py`, `s2_cong.py`, `s3_analyse.py`, `s4_weil.py`, `s5_whichform.py`, `gen_triples.py`; `deg-out.txt`, `cong-out.txt`, `weil-out.txt`, `which-out.txt`, `s3-analyse-out.txt`, `timeouts-out.txt`).
