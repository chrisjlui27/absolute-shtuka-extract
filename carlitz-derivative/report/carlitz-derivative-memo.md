# Where Mason–Stothers' derivative goes: a Carlitz-type test

*Dec 25 2026. Thread "Locate the missing derivative's replacement" (step 5 of the Dec 25 evening list). Question carried from the Mason–Stothers thread (`../mason-route/mason-route-memo.md` §6, R-a): over ℤ, clauses 2–4 plus one prime stand in for Mason's degree-lowering derivative. Is that derivative carried by clause 5+7 (the dlog / torus half of the Frobenius configuration, Reading A) or by clause 4 (the infinitesimal cheapest lift, Reading B)? Files here: `e1_elimination.py` (+ `e1-p3-out.txt`, `e1-p5-out.txt`), `e2_global_forms.py` (+ `e2-out.txt`), `wittjet.py` (from track 48), `lean/Basic.lean` and `lean/check-output.txt`. Repo dir `carlitz-derivative/` (Lean 4.36.0, Mathlib v4.36.0 only, 12 theorems, standard axioms, no sorry). Marks: **[Lean]** compiled, **[N]** exact computation, **[H]** hand proof, **[R]** reading.*

## 1. Verdict

1. **Neither reading as stated. The derivative is the additive carry, i.e. the swap half of clause 5+7, which is the same object clause 4 prices.** The torus/dlog half is not it. The Carlitz model keeps the whole Frobenius configuration intact (multiplicative Teichmüller lift, Frobenius lift, ghost weights, F·V = P, a non-trivial Fermat quotient, exact three-leg symmetry) and has a zero additive carry. In that model the release's elimination fails exactly as it does for jets **[N]**, and the Mason route built on the Frobenius-twisted derivation proves nothing **[N, Lean]**. So Reading A (dlog from the torus) is refuted: everything it names is present and the derivative is absent. What is missing is the swap half's defect [s] + [t] − 1, which is zero in equal characteristic.
2. **Refinement of track 48: what matters is that the digit extension does not split, not a non-zero p-map.** A Frobenius-twisted Witt group (carry S₁^p instead of S₁) has a first-order translation with p-map 0, yet it eliminates at exactly the Witt cost, through Hasse derivatives of order p **[N]**. The release's D_I uses all Hasse orders, so the needed property is "the top digit is reached by a carry from the residue digit". Jets and Carlitz fail because their extension splits.
3. **Mason's derivative does three jobs, and over a function field they come apart** **[N, Lean, H]**:
   - *order drop at every zero* (pole law e − 1) and *budget* (degree − 1) come only from the infinitesimal derivation. In a function field any derivation at one place is the global d/dT (`derivation_eq_derivative_smul`), so these two jobs cannot be done locally there.
   - *separability* (the kernel is the constants) is done by the Frobenius lift alone: the Carlitz quotient's kernel is the constants (`frob_fixed_iff_const`), and its Moore form sees the pullback 1 + t^p = (t+1)^p (`moore_pullback_ne_zero`). But the Moore form drops no order (`moore_order_exact`) and multiplies degrees by p, so it gives no inequality on any of 353,886 triples tested.
   Over ℤ the carry joins the two: the translation that does the elimination is non-split because p ≠ 0, so one local object does separability and the order bookkeeping. In equal characteristic nothing local can join them, because no local Witt-type group there has an additive carry (`ghost_add_coordinatewise`).
4. **Answer to the Mason thread's next step (§8.1):** clauses 2–4 alone cannot reproduce Mason's leading constant 1 in a function field without the global derivation. The only local derivative there is the global one, and the only carry-free Frobenius structure proves nothing. So the Definition's replacement for "budget" over ℤ is specifically the carry at one prime, which has no function-field model.
5. **For the Definition rewrite (step 1 of the list).** If the Frobenius axiom becomes the single derivative clause, the part that proves must be its translation (swap) half with a non-zero carry, "p ≠ 0 in the lift along t = ℓ". The torus half (toric lift, δ(t) = 0) holds in the Carlitz model, which has no derivative, so it is base-like structure, not the derivative.

## 2. The Carlitz model

A = 𝔽_q[T], a place P of degree d, Q = q^d, completion O_P = 𝔽_Q[[π]].

| Structure | Over ℤ at p | Carlitz model at P | Status |
|---|---|---|---|
| Digit ring | W(𝔽̄_p), ghost x₀^p + p·x₁ | A-typical Witt vectors W_{A,P}, ghost x₀^Q + P·x₁ (Borger's Λ_A) | [H] |
| Additive law | carry S₁ = −Σ C(p,i)/p x^i y^{p−i} | coordinatewise: ghost is additive in char p | **[Lean]** `ghost_add_coordinatewise`; [N] derived from the ghost in e1 |
| Multiplicative law | Witt product | twisted: (xy)₁ = x₀^Q y₁ + x₁ y₀^Q + P x₁y₁ | [H] |
| Teichmüller | multiplicative | multiplicative (constant embedding) | [H] |
| Torus half (toric lift, δ(t) = 0) | yes | yes | [H] |
| Swap half: defect [s] + [t] − 1 | first digit −£₁(s) ≠ 0 | 0 | [N] e1 header line |
| Clause 4 carry price | non-zero, bounded | 0 (Taylor lift, Teichmüller additive) | mason-route §2 |
| Fermat quotient | δ_p(x) = (x − x^p)/p, carry C_p | δ_P(f) = (f − f^Q)/P: defined, additive, twisted Leibniz | **[Lean]** `carlitz_dvd`, `carlitz_add`, `carlitz_leibniz` |
| Kernel of the Fermat quotient | Teichmüllers | constants | **[Lean]** `frob_fixed_iff_const` |
| Global derivation | none (Ω_ℤ = 0) | d/dT; every local derivation is a multiple | **[Lean]** `derivation_eq_derivative_smul` |

So the Carlitz model is the release's per-prime structure with exactly one thing switched off: the additive carry (equivalently clause 4's price, equivalently the swap defect). That is what makes it a clean test.

## 3. Test E1: the release's elimination in five digit groups [N]

Track 48's test (least derivative weight c such that the ideal of all Witt-Taylor coefficients D_I Q of weight ≤ c contains a non-zero polynomial in the residue digit), run for five translation groups. Weights come from the grading that makes each law homogeneous, top digit 1. p = 3 and p = 5, identical pattern (`e1-p*-out.txt`).

| Q (top digit y) | Witt (ℤ_p) | jets | Carlitz | Frobenius-twisted Witt | ramified, π² = p |
|---|---|---|---|---|---|
| y | 1/p | 1 | 1 | 1/p | 1/p |
| y² | 2/p | 2 | 2 | 2/p | 2/p |
| y³ | 3/p | 3 | 3 | 3/p | — |
| y³ + x₀y | 1/p | 1 | 1 | 1/p | — |
| Teichmüller defect | −£₁(s) | 0 | 0 | (−£₁(s))^p | −£₁(s), at π-digit 2 |

- **Carlitz = jets on every row.** The Carlitz digit 1 has Frobenius weight Q (from the ghost) but no carry reaches it, so it has to be paid at full weight. At the release's own parameters this is track 48's failure (Q = x₁⁵, p = 127).
- **The Frobenius-twisted group G₁** (top coordinate z = x₁^p, carry S₁(x₀, y₀)^p) has the same 𝔽̄_p-points as W₂ and the same defect up to Frobenius. Its Lie algebra has p-map 0, but the Hasse derivative of order p in the x₀ direction contains −x₀^{p(p−1)}∂_z, and the cost per degree is 1/p, exactly the Witt cost. So the property the elimination reads is that the extension is non-split, not the restricted p-map.
- **Ramified prime, e = 2** (digits a₀, b₀, a₁ with π² = p): the carry from π-digit 0 lands in π-digit 2, and π-digit 1 starts a second chain. Elimination still works: a₁ goes through the carry, and b₀ has Frobenius weight 1/p, so killing it directly is cheap. Ramification moves the carry but does not break elimination. Only e = ∞, which is the Carlitz model, breaks it.

## 4. Test E2: the global route with the Carlitz derivation [N, Lean]

Replace d/dt in the Mason route by the Carlitz σ-derivation δ(f) = (f^p − f)/(t^p − t) (σ = Frobenius). Its Wronskian is the Moore form M(a, b) = a^p b − a b^p = b·∏_{λ∈𝔽_p}(a − λb). All coprime triples a + b = c over 𝔽_p[t], not all constant: p = 2 with degree ≤ 5 (2,046 triples), p = 3 with degree ≤ 4 (39,360), p = 5 with degree ≤ 3 (312,480).

| Job | Wronskian ab′ − a′b | Moore form | Source |
|---|---|---|---|
| Three legs | yes | yes, exactly | `moore_three_legs` [Lean]; mason-route `three_legs` |
| Pole law at a zero of order e | order ≥ e − 1, all triples | order exactly e, all triples | e2 [N]; `moore_order_exact` [Lean] |
| Budget | deg ≤ deg a + deg b − 1 | deg = (p+1)·d | [H] |
| Kernel on coprime pairs | Frobenius pullbacks (30 at p = 2, 48 at p = 3, 0 at p = 5 in range) | never (only constants) | e2 [N]; `moore_kernel` [Lean] |
| Inequality obtained | Mason for separable triples; every Mason failure has W = 0 | none: abc ∣ M and deg M ≥ deg abc in every case | e2 [N] |
| δ's own order drop | — | drops by 1 at its own place only (31/31, 80/80, 124/124); no drop at the other places (75/75, 338/338, 896/896) | e2 [N] |
| Factorisation M = b∏(a − λb) | — | all triples | e2 [N] |

So the Frobenius-lift derivative has exactly the property the ordinary derivative lacks in characteristic p (its kernel excludes Frobenius pullbacks), and it lacks exactly the two properties that make Mason work (order drop at every zero, degree lowering). The order drop of a Fermat quotient happens only at its own place. That is the function-field picture of "Fermat quotients at different primes do not glue" (track 17), now with a global object to compare against.

## 5. What this says about each clause

- **Clause 4 (cheapest lift with non-zero carry price)**: carries the elimination derivative. Its "non-zero" half is exactly what the Carlitz model switches off, and that is the only switch needed to kill the elimination. This confirms the Mason thread's reading that a non-zero carry price is the arithmetic form of separability. It sharpens it in one respect: separability alone is also available from the Frobenius lift (the Moore kernel). What the carry adds is separability *inside the same translation that does the order bookkeeping*.
- **Clause 5+7, torus half**: present and inert in the Carlitz model. It gives the three-leg symmetry and the kernel, not the derivative.
- **Clause 5+7, swap half**: its defect [s] + [t] − 1 is the carry seen on the relation line. It vanishes in the Carlitz model together with the elimination. In every model tested, cheap elimination holds exactly when this defect is non-zero (5 models × 2 primes). So "the carries are the defect of the relation" and "the carry has a non-zero price" name one fact, read on the relation line and on the digit line respectively.
- **Budget (Mason's −1)**: no clause, as the Mason thread found, and now also no local substitute in the Carlitz model: the only Frobenius-side derivative multiplies degrees by q.

## 6. Bearing on the constants (note from the constants thread)

The constants memo (`../exponents-vs-constants/`) reads the tower as the price of getting the saving (q − 2)μ at half the jet rate. Here the two effects of the carry are separated by model. The carry-free groups (jets, Carlitz) give the full-rate saving (witt-saving-mason §2), and their elimination fails. Every group whose elimination works has a non-zero carry, and for W₂ that same carry halves the saving (witt-saving-mason §3). The Frobenius twist G₁ only rescales both effects. **One untested lead toward "full rate plus Witt elimination"**: at a ramified auxiliary prime, π-digits 1, …, e − 1 are carry-free (jet-like, so full-rate saving is plausible there), while the chains through π-digits 0, e, 2e, … keep Witt elimination. The NF criterion maps O_F into W(𝔽̄_p), an unramified choice (research-nf-criterion). Whether a ramified choice changes the count is open.

## 7. Lean (`carlitz-derivative/` in the repo)

| Theorem | Statement |
|---|---|
| `ghost_add_coordinatewise` | char p: (x₀+y₀)^{p^n} + P(x₁+y₁) = (x₀^{p^n} + Px₁) + (y₀^{p^n} + Py₁) |
| `witt_carry_ne_zero` | over ℤ, (1+1)^p ≠ 1^p + 1^p |
| `carlitz_dvd` | X^p − X ∣ f^p − f in 𝔽_p[X] |
| `carlitz_add`, `carlitz_leibniz` | additive with no carry; δ(fg) = f^p δg + g δf (numerators) |
| `frob_fixed_iff_const` | f^p = f in 𝔽_p[X] ⇒ f constant |
| `moore_three_legs` | char p, a + b + c = 0 ⇒ M(a,b) = M(b,c) = M(c,a) |
| `moore_kernel` | K[X], coprime, non-zero, a^n b = a b^n (n ≥ 2) ⇒ a is a unit |
| `moore_pullback_ne_zero`, `wronskian_pullback_eq_zero` | at (X^p, 1): Moore ≠ 0, Wronskian = 0 |
| `moore_order_exact` | a = X^e u, u(0), b(0) ≠ 0, e ≥ 1 ⇒ X^e ∥ M(a, b) |
| `derivation_eq_derivative_smul` | every K-derivation of K[X] into any module is D(X)·d/dX |

Axioms: propext, Classical.choice, Quot.sound (`check-output.txt`). Build: `lake exe cache get` inside `.lake/packages/mathlib`, then `lake build` (~15 s after the cache).

## 8. Limits

- E1 tests the elimination lemma at Witt length 2 (and 3 π-digits for the ramified model), not the release chain at scale. The Carlitz digits at length ≥ 3 are coordinatewise by the same ghost argument (the Lean theorem covers every Q = p^n).
- The claim "non-split ⇔ cheap elimination" is checked on five groups. It is not proved for every extension class. Ext¹(G_a, G_a) over a perfect field is generated by Frobenius twists of the Witt class, and mixed classes such as S₁ + S₁^p were not tried.
- The ramified saving count (§6) was not run.
- The Carlitz module's own A-action (C_T = T + τ) adds nothing to the additive law: Drinfeld modules are additive groups. Its derivative in the coefficient variable t, which commutes with τ, lives on A ⊗ A, not on A. That is the function-field shtuka's leg direction. It was not tested here, and it is the natural next place to look for a "derivative along the leg".
