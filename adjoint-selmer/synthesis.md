# How big is the Frey curve's adjoint Selmer group? Synthesis of five parallel passes

Dec 26 2026. Thread "Size the Frey curve's adjoint Selmer group" (Lui: "spend a round of parallel passes on the size of the Frey curve's adjoint Selmer group"). Background: `research/l-functions-motives/memo.md` (PR 82), §0.6 and §6.3. Common brief: `BRIEF-common.md`. Marks as in the brief: [L] Lean, [S] release source, [N] numerics here, [K] literature, [R] our reading.

Pass memos (same folder):
- `numerics/numerics-memo.md`: deg φ factored on 167 Frey curves, congruence number computed directly on 38.
- `local-global/local-global-memo.md`: Greenberg–Wiles dimension count and length decomposition into global × local.
- `bounds/bounds-memo.md`: best unconditional bounds, the step every method loses.
- `function-field/function-field-memo.md`: the exact analogue over k(C), Hodge split.
- `release-scan/release-scan-memo.md`: what any Lean (Alpöge, OpenAI, ours) formalises; new arXiv papers.

---

## 0. Answer in one screen

1. **Size, as a formula.** For ℓ ≥ 5, ℓ ∤ N (N = conductor ≈ rad(abc) up to powers of 2):
   ord_ℓ deg φ = ord_ℓ η_f = length H¹_f(ℚ, Ad⁰ρ_{E,ℓ}⊗ℚ_ℓ/ℤ_ℓ) + Σ_{q∥N} ord_ℓ v_q(Δ).
   The first term is the honest (minimal) Selmer group, the second is Ribet level lowering (Tamagawa-type local factors). [K chain: Wiles, Diamond–Flach–Taylor, Agashe–Ribet–Stein, Diamond–Flach–Guo 2512.02348; R for the explicit local index] And log deg φ = log N + 2h_F + log L(Sym²E,1) + O(1), so the total is ≍ N·e^{2h_F}·N^{±ε}. [N, K]

2. **abc ⇔ the total is ≤ N^{2+ε}, but half of that is free.** The N¹ is the conductor factor and is automatic. The content is e^{2h_F} ≤ N^{1+ε}, i.e. the period/height part. [K, N] The function-field pass makes this exact: over k(C) the adjoint Selmer *dimension* is 3(2g−2+s), a pure count of bad places that comes for free, and the height sits in one Hodge piece h^{3,0} = n+g−1. Szpiro is "the complementary Hodge piece h^{2,1} = 2g−2+s−n has dimension ≥ 0", i.e. injectivity of Kodaira–Spencer. That piece has no known number-field counterpart. [K, N on 36 + 13 examples]

3. **Rad versus height split cleanly.** Local pieces see a bad prime q only through v_q(Δ) and its class mod ℓ (dimension count adds ≤ 2ω(N); lengths multiply to Π v_q(Δ) ≤ 2^{ω(N)}·d(abc) = c^{o(1)}). The height (Σ v_q log q) never enters a local piece, so asymptotically it must sit in the global minimal Selmer group (or at ℓ ∈ {2,3} and ℓ | N, outside the R = T theory). This repeats the project's standing finding: rad is a per-prime count, the hard part is global and height-type. [R, N]

4. **In the range we can compute, the honest Selmer part is small.** On 167 Frey curves (N ≤ 3.9·10⁵): shares of Σ log deg φ are ℓ = 2: 0.68, ℓ = 3: 0.10, ℓ ≥ 5 with ℓ | N: 0.07, ℓ ≥ 5 with ℓ ∤ N: 0.15. The growth of log deg/log N with quality (0.85 → 1.54) comes from 2, 3, ℓ | N and level-lowering primes (ℓ | v_p(Δ) ⇒ ℓ | deg: 59/59 cases). The unexplained generic part does not grow with quality; it looks Cohen–Lenstra (trivial on two-thirds of curves, otherwise one prime). v₂(deg φ) ≈ 3.1·ω(N) − 4.4, a prime count. [N] Bingol (arXiv 2611.41465) reports the same Cohen–Lenstra behaviour for all curves up to conductor 5·10⁵. [K] Caveat: c ≤ ~10⁸ here, so c^{o(1)} terms are not yet small; this says nothing asymptotic.

5. **Unconditional bounds miss by an exponential, not an exponent.** Best: log deg φ ≪ N log log N (Pasten 2609.17390); for Frey triples log log c ≪ log R/log log R (Pasten 2612.02284, Dec 1 2026, new to the project). abc needs (2+ε) log N. Euler systems (Flach, Kim 2403.01500), Bloch–Kato (DFG) and Khare–Patrikis's new explicit bounds (2611.33361) all give identities or bounds *in terms of congruence data*, so they restate the size rather than bound it. Every method loses at one step: it charges each of the ≈ N/12 other Hecke eigensystems a full log(4√ℓ) for a possible congruence, while only 1–3 are actually congruent. On 7 small curves the charge is 45–505 against log deg 5–12, and two N = 1680 curves with different deg get the identical charge: **the methods never see the height**. [K, N] The missing input is a Cohen–Lenstra-type bound Σ_g log η(f,g) ≪ log N on congruences between f and the other newforms of level N, which (by item 1) is abc again. [R]

6. **Formalisation.** No released Lean has adjoint Selmer groups, congruence modules or modular degrees (Alpöge: 0 hits in 100,752 files; OpenAI `openai/math` has only the residual tangent space with Taylor–Wiles primes, `Modularity.Def.SelmerBound`; Mathlib has no Tate modules, Hecke operators or deformation rings). Only link 1 of "abc ⇒ deg φ ⇒ η ⇒ Sel" is machine-checked (our `ModularDegree.lean`). One concrete lead: OpenAI's `EC.ModularityTheorem.assembled` uses the same Lean 4.34.1 + Mathlib pin as our repo and may discharge our `hMod` hypothesis (not built). [S, R]

**Verdict.** The Frey curve's adjoint Selmer group (minimal, ℓ ≥ 5, ℓ ∤ N) has size ≤ deg φ ≤ C·N^{2+δ}, as a corollary of Alpöge's abc, and conversely bounding it is abc up to the parts at 2, 3 and ℓ | N. Its *dimension* is rad-type and free; its *length* is height-type and is exactly abc's content. Nothing in the Selmer/Euler-system toolbox sees that length; every method computes it through congruence data. So the adjoint Selmer group is the right place to *state* abc on the motive side, not a place to *prove* it, and the Kodaira–Spencer injectivity that proves Szpiro in function fields has no number-field object yet.

---

## 1. How the passes fit

| question | answer | pass |
|---|---|---|
| what is the size? | ord_ℓ deg = Selmer length + Σ ord_ℓ v_q(Δ); total ≍ N·e^{2h_F} | local-global, numerics |
| what is free? | dimension (≤ 2ω(N) relaxation; 3(2g−2+s) over k(C)) and the N¹ factor | local-global, function-field |
| what is abc? | e^{2h_F} ≤ N^{1+ε}, the Hodge/period piece | function-field, bounds |
| where does the size sit numerically? | 2, 3, ℓ | N, level lowering; generic part Cohen–Lenstra-small | numerics |
| best unconditional bound | exponential (N log log N); loses by charging every eigensystem | bounds |
| formalised? | only abc ⇒ deg φ (ours) | release-scan |

Agreement checks between passes: ARS ratio η/deg = 1 when 4 ∤ N (38 curves, numerics) matches the chain assumed in local-global and release-scan. The level-lowering divisibility (local-global 94/94 pairs, numerics 59/59) agrees. Numerics and local-global both find the 2-part ≈ two-thirds of log deg; numerics fits it to ω(N), local-global left it open. Numerics also found the Frey curve itself is not the optimal curve in 84 of 105 isogeny classes, so the PR 82 table's degrees are often 2× the optimal value; the N^{2.010} on the best triple drops to N^{1.947} for the optimal curve. The PR 82 identity is unaffected (its constant c₀ absorbs the isogeny).

## 2. Open leads, ranked

1. **Is the 2-part really a prime count?** If v₂(deg φ) ≤ C·ω(N) for all Frey curves, then the converse "Selmer bound ⇒ abc" loses nothing at 2. Mod 2 is Eisenstein (full rational 2-torsion), so this is a question about Eisenstein congruences (Mazur's Eisenstein ideal, Yoo), not R = T. Testable further numerically and probably provable by Ribet/Yoo-style counting. Small paper round.
2. **Discharge `hMod` with OpenAI's modularity theorem** in our Lean, so link 1 has only the newform hypothesis left. Concrete build task.
3. **Asymptotic test of the generic part:** push the numerics along families of high-quality triples (larger N, by modular symbols rather than ellmoddegree) to see whether the ℓ ∤ N part ever starts to carry the height, as item 3 says it must asymptotically.
4. Not worth doing: Euler-system or Bloch–Kato routes to an abc-strength size bound (identities only); Khare–Patrikis bounds (in terms of congruence data, circular for this purpose).

## 3. Not checked

- Several literature statements were cited by passes from memory or secondary sources (DDT, Murty 1999, Murty–Pasten 2013, Flach 1992, Hida 1981, Ribet–Takahashi); passes marked these. I confirmed the arXiv ids 2612.02284, 2611.33361, 2611.41465, 2609.17390, 2403.01500, 2512.02348 exist with the stated titles and authors.
- The local factor at q ≡ ±1 mod ℓ and q = ℓ, and examples with ord_ℓ v_q(Δ) ≥ 2.
- Bounds-pass per-orbit η values are gcds over p ≤ 200 (upper bounds for η).
- Optimal-curve identification above N = 15000 used the smallest degree in the isogeny class (right on 103/105 checked below that).
- No Lean was built in this round.
