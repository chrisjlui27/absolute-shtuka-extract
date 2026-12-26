# The Lean reread through L-functions: where they sit, and where they meet abc

Dec 26 2026. Thread "Re-evaluate the Lean through L-functions". Asked (Lui): re-evaluate the Lean in terms of L-functions and where anything might overlap or intersect.

**Marks.** **[L]** checked today on a compiled build (declaration-level proof-term closure). **[G]** checked by script on source or explorer graphs (import or graph level). **[S]** stated in a source docstring. **[R]** our reading.

**Sources (fresh clones today).** Release reading edition `AndrewVSutherland/alpoge-anon-claude` @ d4095ec (56 explorer views, Mathlib reference tables). Sernau's rewrite `lsernau/abc-lean` @ 6b1a33c, built here (`lake build` of Theorems.{Riemann, Abc, Artin, SerreUniformity, ZilberPink, Szpiro, NumberFields, Torsion}, 22,001 jobs, exit 0), then `DepCheck.lean` (from `eighth-clause/`) run on 10 roots. Our earlier memos: Weil explicit formula (Dec 10), track 23, Lang–Trotter, sha-bound, stepanov-over-z, eighth-clause, grh-withheld-layer, rh-from-definition, rh-two-properties.

**Files.** Repo `l-function-reread/` (Run.lean, DepCheck.lean, `reports/` with one closure report per root, module lists, constant lists for abc and RH, the release scan `scan-out.json`, Sernau import table `sclosure-out.csv`; `scripts/`).

---

## 0. Answer in one screen

1. **L-functions live in one corner, and that corner is thin.** In Sernau's tree the RH proof term has 119,049 constants. Of these, 101,602 (85%) are shared with the abc proof term. Only 1,022 are L-function-specific: 755 in `New.Zeta` (Castelnuovo–Severi for primes, which Sernau files under the namespace `ExplicitFormula`) and 267 in `Lib.LFunction` (Laplace/Mellin transforms, Landau's lemma, Hecke's continuation by theta series). **[L]** Everything else RH needs is the same base abc uses: Seed, the Geodesic/Gaussian/Adelic models, the digit line (ModP), and the Lift.

2. **abc reads no L-function, at proof-term level.** 0 constants from `Lib.LFunction` and 0 from `New.Zeta` in the closure of `Theorems.abc` (108,604 constants). The same holds for Szpiro, class-group ℓ-torsion and Malle's upper bound. **[L]** The only prime-distribution fact abc uses is **Chebyshev's 1852 lower bound** θ(y²) ≥ y²/10, used to find an auxiliary integer prime to N in (x, x²] (`Lib.NumberField.Prime.CoprimeIntegers`). **[L, S]** The release agrees: all abc, Szpiro, Roth, Subspace, Vojta, Mordell and class-group views have zero references to zeta, L-series, Dirichlet characters, von Mangoldt, Mellin or modular forms. **[G]** (abc's *import* closure contains 11 L-function library files, but only because `Lift.DigitPoint.Frobenius` imports one file for a definition. None of it reaches the proof term.)

3. **The overlap is one object: the digit line with dμ/μ.** On the shared step 5, the scaling line μ > 0 carries dμ/μ, and a prime p is a closed orbit (t, pt] of mass log p. **[S]** That is the support of the von Mangoldt measure. RH reads it through Frobenius at the counted primes, as the prime side of Weil's explicit formula: a one-sided quadratic bound on smoothed Chebotarev errors, with an autocorrelation test function whose Mellin transform is ≥ 0 on the critical line. abc reads the same line through the Witt/Teichmüller action at one auxiliary prime. **[S, L]** So the intersection is not an L-function. It is the measure an L-function's logarithmic derivative is built from, before any Dirichlet series is formed. **[R]**

4. **Only one theorem outside the zeta family uses RH: Zilber–Pink (and André–Oort).** Path, 24 steps: large Galois orbits → toral lift → `exists_isFrobenius_pow_mem_coset`, an effective Frobenius density theorem proved from GRH (Lagarias–Odlyzko style, "a power of Frobenius is enough"). **[L]** ZP is also the only theorem whose proof uses both chains (Witt vanishing: 2,007 constants; RH: 341 `Lib.LFunction` + 755 `New.Zeta`). Torsion has the Witt chain but no RH. **[L]** The release agrees: ZP's views carry Dirichlet L, ζ_K, von Mangoldt and Chebyshev ψ. **[G]**

5. **Modular forms are not L-functions here.** Serre uniformity reads 907 `Lib.Modular` constants and 742 Mathlib modular-form constants, but no L-series. **[L]** The proof is abc ⇒ Serre through the Legendre λ-line and the Frobenius isogeny of degree l, i.e. the Eichler–Shimura congruence. **[S]** That is the local Euler-factor relation, used as a congruence on modular curves, never as a Dirichlet series. **[R]**

6. **New find: the release ships an abc ⇒ L(E,1) bound that no statement uses.** In project 10 (Szpiro over ℚ), 205 files and 38,099 lines (modular parametrization, newform levels, Manin constant, L-series bounds, canonical heights) are compiled but reached by **no** of the 56 published-statement closures. **[G]** They prove, as a closed theorem `hCoeffIcoIci : QualitativeNaturalAbc → …` (file `LSeriesBounds/HCoeffIcoIci.lean:85`), for an elliptic curve E/ℚ **given a weight-2 newform f on Γ₀(M) whose q-expansion is E's a_n** (modularity as a hypothesis, since Mathlib lacks it):
   - ‖L^{(r)}(E,1)‖·|E(ℚ)_tors|² ≤ C·N′^{1/2+δ}·M^{θ+δ}·Ω·(heights of any k independent points);
   - if L(E,1) ≠ 0, the numerator of L(E,1)/Ω is ≤ C·N′^{1/2+δ}·M^{θ+δ};
   - Mordell–Weil has generators of height ≤ C·(heights of any basis).
   Here N′ = ∏_{p|Δ} (p² if p | c₄, else p), a conductor-type product, and θ = 1/4 comes from the Fricke functional equation (convexity). Unconditionally it also proves a modular-degree bound D ≤ C·M^{1+δ}·max(|c₄|³, c₆²)^{1/6} (`icoIci_3`). **[S, G]** This is the Goldfeld–Szpiro direction (abc/Szpiro ⇒ a bound on the Ш-part of BSD) with the convexity exponent, so N^{3/4+ε}, not N^{1/2+ε}. **[R]** Sernau's rewrite dropped all of it: no `CuspForm` in Szpiro's closure. **[L]** It is the only place in either edition where abc and an L-value appear in one theorem, and the arrow points abc ⇒ L-value.

7. **No arrow points the other way.** Nothing in either edition derives abc, Szpiro or a height bound from an L-function. This confirms the Dec 10 verdict ("the explicit formula pins L-values; abc lives in an integer") at the level of the code. **[L, R]**

---

## 1. Inventory: every L-function object and who reads it

### 1.1 Sernau's tree, declaration level [L]

Closure sizes in constants. "LFun" = `Lib.LFunction.*`, "Zeta" = `New.Zeta.*`, "Mathlib ζ/L" = Mathlib names matching riemannZeta, dedekindZeta, LSeries, LFunction, vonMangoldt, Chebyshev ψ/θ, mellin, RiemannHypothesis.

| root | total | LFun | Zeta | Mathlib ζ/L | Mathlib modular | Lib.Modular | WittVanishing |
|---|---|---|---|---|---|---|---|
| abc | 108,604 | 0 | 0 | 47 (Chebyshev θ only) | 0 | 0 | 1,861 |
| riemannHypothesis | 119,049 | 267 | 755 | 428 | 91 | 0 | 0 |
| artin_holomorphy | 126,240 | 371 | 776 | 145 | 0 | 0 | 0 |
| serre_uniformity | 128,791 | 0 | 0 | 160 (Chebyshev, Mellin and Hurwitz ζ for Eisenstein q-expansions) | 742 | 907 | 1,987 |
| zilber_pink | 178,865 | 341 | 755 | 192 | 5 | 112 | 2,007 |
| andre_oort | 178,876 | 341 | 755 | 192 | 5 | 112 | 2,007 |
| szpiro | 109,414 | 0 | 0 | 47 | 0 | 0 | 1,861 |
| classGroup_torsion_le | 113,962 | 0 | 0 | 49 | 0 | 0 | 1,870 |
| malle_upper_bound | 114,067 | 0 | 0 | 49 | 0 | 0 | 1,870 |
| torsion_conjecture | 155,588 | 0 | 0 | 49 | 5 | 112 | 2,007 |

RH vs abc: shared 101,602; RH-only 17,447 (New.Zeta 755, Lib.LFunction 267, Lib.Analysis 132, Lib.ClassField 37, rest Mathlib/core); abc-only 7,002 (WittVanishing 1,861, Vojta 309, Lib.WittJet 252, Lib.NumberField 290). Shared `New` constants by area: ModP 1,627, Model 1,531, Seed 1,290, Foundations 1,216, Lift 631.

Note: class-group ℓ-torsion ≪ |Δ|^ε is classically a GRH-flavoured statement (Ellenberg–Venkatesh use GRH for small split primes). Here its proof term reads no L-function at all; it comes from the abc/Vojta side. **[L, R]**

### 1.2 Release, graph level [G]

`scan-out.json`, per view, counts of closure nodes whose direct Mathlib references hit each family. All abc, Roth, Ridout, Subspace, Szpiro (all four), Mordell, Vojta, Faltings, Bombieri–Lang, Shafarevich, class-group, Skolem, four-term and Erdős–Szemerédi views: zero. Non-zero rows:

| view(s) | what | reading |
|---|---|---|
| ERH, Artin, Dedekind ×2 | ζ, ζ_K, LSeries, von Mangoldt, Mellin/Fourier, Γ | the L-function project (14) |
| ZilberPink ×2 | all of the above + Dirichlet L, 64 von Mangoldt nodes | consumes project 14 (Frobenius density) |
| Serre ×4 | 555–1,384 modular-form nodes, ζ(4), Eisenstein series | modular curves, no L-series |
| FueterPolya.IntegerStatement, PolynomialValues ×2 | `DirichletCharacter` (29 nodes), Chebyshev θ | characters as counting tools, no L-function |
| HeightConjecture, LangSilverman, Torsion | Jacobi θ₂ + Fourier integrals (20–30 nodes) | theta functions for abelian heights, no L-function |

Release names are machine-made and unreliable (README, Dec 18), so the scan used only Mathlib reference tables, which are exact.

## 2. How RH is proved, and where it touches the base

Sernau's docstrings (`Zeta/CastelnuovoSeveri`, `Zeta/RiemannHypothesis/{ErrorTerms,Main}`, `Lib/LFunction/Artin/OneSidedBound`, `Zeta/Artin/{Positivity,Holomorphy}`) **[S]**, in order:

1. **Base (shared with abc):** filtration cone over a Galois L ∋ √−1, height H ≥ 0 subadditive with local terms, digit points on the line μ > 0 with dμ/μ, where a period (t, pt] has mass log p.
2. **CS for primes (`ExplicitFormula.exists_castelnuovoSeveri`):** Σ Λ_σ(m) ∫ f_τ(mμ) f_{στ}(μ) dμ ≤ ∫f dμ · ∫f dμ/μ + error. Weil's D·D ≤ 2d₁d₂ with f in place of D. Local gain at 𝔭 ≥ Weil's term uses Frobenius at the counted prime (clause 8).
3. **Error terms:** CS ⇒ the ladder bound, a quadratic form in the prime errors e_σ(u) bounded above ⇒ one-sided bound e_σ(u) ≤ Cu.
4. **Analytic seam (all classical):** upper bounds suffice (Bombieri); Landau's lemma makes the Laplace transform of e^{u/2}e_σ converge for Re s > ½; the transform is −ŵ f′/f with ŵ ≠ 0 in the strip, so ζ_K has no zero with ½ < Re s < 1. Hecke continuation via theta series on the Arakelov class group (van der Geer–Schoof).
5. **Artin:** Brauer induction + Artin reciprocity reduce to Dedekind zeros and poles; positive definite class functions plus the ladder bound at large N exclude poles on the line.

So the explicit formula is present, but only on the prime side and only as an inequality. The zeros side is reached by the classical Landau/Bombieri argument. No L-function object is used to *build* anything in the base. **[R]**

## 3. Where L-functions could meet abc, case by case

| possible meeting point | status | evidence |
|---|---|---|
| digit line dμ/μ, closed orbits log p | **shared, used by both** | step 5, shared at proof-term level; RH reads Frobenius at counted primes, abc the Witt action at one prime [L] |
| prime counting in abc | Chebyshev only, elementary | `Chebyshev.sq_div_ten_le_theta` [L] |
| L-value bound from abc | written, proved, orphaned | release project 10, `hCoeffIcoIci` [G, S] |
| Eichler–Shimura (Euler factor as congruence) | used, by abc ⇒ Serre | `Corollaries/Serre/{Frobenius,Abel/HeckeRelation}` [S, L] |
| GRH as input to a Diophantine theorem | ZP / André–Oort only | path in `reports/zp.txt` [L] |
| Arakelov class group | in `Lib.LFunction.Hecke` for continuation only; the base's Arakelov-type height is a separate construction | import graph [G] |
| A_inf / Kisin denominators (Nov GRH code) | gone from Dec RH | grh-withheld-layer memo |
| L-function ⇒ abc | absent in both editions | all closures above [L, G] |

## 4. What this means for the Definition

- The Definition's base (the shared 85%) is what RH and abc have in common. It contains the von Mangoldt-shaped measure (closed orbits of length log p) but no Dirichlet series, no Euler product and no functional equation. Euler products, Mellin transforms and Hecke's continuation all sit on the RH side after CS. So "the Definition is an L-function object" is ruled out at code level. "The Definition carries the measure whose Mellin transform is −ζ′/ζ" is supported. **[R]**
- The asymmetry repeats the Frobenius split (eighth-clause memo): RH uses Frobenius at the counted primes plus the Witt action, abc uses the Witt action only. L-functions enter exactly where the counted-prime Frobenius does.
- The orphaned Goldfeld–Szpiro code shows the authors had, at some stage, an abc ⇒ L(E,1)/Ω route with modularity as a hypothesis. It plays no part in any published statement.

## 5. Not checked

- Proof bodies of the orphaned project-10 theorems (only statements and the top theorem's term were read). The θ = 0 branch of `NatAbsMinCondition` was not vetted.
- Whether N′ equals the conductor at 2 and 3. It is a product over primes dividing Δ with exponent 2 at additive primes.
- The release's ERH route (StepJoins + Frob) was not re-traced; see rh-two-properties.
- OpenAI's ERH, Sym^m RH and BSD papers were not re-read here; see stepanov-over-z, lang-trotter, bsd-claim.
- No new Lean theorems were proved; this is a dependency audit.
