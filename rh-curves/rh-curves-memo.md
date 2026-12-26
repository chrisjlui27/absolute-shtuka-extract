# RH for curves from the Definition's route: the function-field test of the eighth clause

## Referee corrections (26 Dec 2026)

Applied from the independent Fable referee report `research/referee-mason-rh-curves/referee-mason-rh-curves.md`. The paper derivation is correct and the five theorems compile. The text below is unchanged.

- "Weil bound 2g√q from clauses 1 and 8 is compiled" is corrected. The Lean file is real arithmetic only: it takes the Hodge index inequality and N ≤ Γ·Δ as hypotheses on real numbers. There is no curve, no intersection theory, no height and no clause in it. It should read: the release's RH route, transported to a curve by the source's own analogy, is Weil's Castelnuovo–Severi proof plus Bombieri's averaging; the transport is on paper and the arithmetic is compiled.
- The dictionary is the source author's stated analogy made explicit (Sernau's file heads say "Compare D·D ≤ 2 d₁ d₂ in Weil's proof" and "Upper bounds suffice (Bombieri)"). That lowers its risk and also its novelty.
- "The release proves 8b by Stepanov's count" is a reading: the source argues a degree-versus-contact count of Stepanov type and does not name Stepanov.
- "If one only knew Δ² ≥ −c, the upper constant would be c/2": the algebra gives N − q − 1 ≤ (c + 2)√q, so the constant in units of 2√q is c/2 + 1. RH still follows.
- The fake-numbers example is trivial (A = −10 is negative, so every one-sided test passes), and the numerics are a consistency check of the code, not a test of the route. The Lean for Bombieri is the averaging step only.
- The clause table and "entropy layer = missing generic point, Witt action = missing global Frobenius" are readings.
- The prediction "exponents, not sharp constants" is an interpretation; it has not been tested against a statement that could have contradicted it.

Dec 25 2026. Thread "Prove RH for curves from the eighth clause". Follows `research/eighth-clause-rh/eighth-clause-memo.md` (clause 8, the compiled RH proof term) and `research/stepanov-over-z/`.

**Marks.** **[P]** proved here by hand (standard algebraic geometry, each step checkable). **[L]** Lean-checked (`lean/Basic.lean`, Mathlib v4.36.0, axioms `propext, Classical.choice, Quot.sound`). **[N]** numerics (`ffcs.py`, output `ffcs-out.txt`). **[S]** stated in a source file head (Sernau `abc-lean` @ 6b1a33c: `New/Zeta/CastelnuovoSeveri.lean`, `New/Zeta/RiemannHypothesis/Main.lean`, `New/Zeta/Artin/Positivity.lean`). **[R]** our reading.

---

## 0. Verdict

1. **The route works over a function field and gives the Weil bound with the right constant** **[P, L, N]**. Instantiated on a curve C over 𝔽_q, every step of the release's RH proof becomes a known step of Weil's proof as rewritten through heights: the height datum is the Néron–Tate height on the constant curve C over its own function field K = 𝔽_q(C) (equivalently Hodge index on C × C), local pairings are local intersection numbers of Frobenius graphs over the closed points of the base, and clause 8 is the fact that on the fibre over a point x of degree e, the e-th power of geometric Frobenius acts as the Frobenius element c ∈ G of a Galois cover.

2. **The constant.** The route's inequality, with only nonnegative test profiles and only "each coincidence counts at least once", gives N_σ − q − 1 ≤ 2g√q exactly, for every twist σ **[L: `hodge_route_upper`, `upper_iff_oneSided`]**. The upper constant is Weil's, with no loss. The lower bound does **not** follow from the one-sided inequality for a single curve (fake Weil numbers 8, 2 at q = 16 pass every one-sided test, **[L: `oneSided_not_enough`, N]**). It comes from the second step of the release, Bombieri's averaging over sheets: Σ_σ N_σ = |G|(q + 1) over ℙ¹ **[L: `bombieri_lower`]**. For a double cover of ℙ¹ this is already the sharp two-sided bound |N − q − 1| ≤ 2g√q **[L: `weil_hyperelliptic`]**. In general it gives |N_e − q^e − 1| = O(q^{e/2}) for all e, hence RH, hence 2g√q through the 2g zeros (Riemann–Roch).

3. **Nothing fails.** The one place where the function-field route is stricter than the ℤ route is the diagonal term: the exact constant 2g needs Δ·Δ = 2 − 2g, which is adjunction, i.e. the canonical class. The release only bounds that term (`C ∑ s_i h_i² ((i+1)x + log N)`), and RH needs only the exponent. So: **the Definition proves the exponent ½; genus-type constants come from the canonical class, which the Definition does not have** **[P/R]**.

4. **Clauses** (§4): used = 1 (height = Néron–Tate / Hodge index), 8a (coincidence), 8c (residues); free in characteristic p = 3's local half (bilinearity), 8b (separation), 4 and 5+7 (no carries: Frobenius is additive); idle = 2 (the entropy layer, replaced by the generic point of the base), 6's meter. The **entropy layer is the missing first factor of Spec ℤ × Spec ℤ**: over a curve, the generic point ξ of the base is "uniform modulo every prime power at no cost"; over ℤ the random V = U + Q^r W manufactures it, pays r log Q in size, and gets r log Q back at the primes over Q. The **Witt action is the missing global Frobenius**: over a curve, the sections P_r = F^r(ξ) exist because x ↦ x^q is a ring map; over ℤ it is not, so digit points are built with Teichmüller lifts at a digit prime P, and Witt carries pay for additivity.

5. **What this explains over ℤ** (§5): the Definition's RH route is Weil's proof in the one form that survives the loss of three things ℤ does not have: (a) transversality dF = 0, replaced by Bombieri's averaging over Galois sheets (hence clause 8 needs the Galois datum, and "only ≥"); (b) the canonical class, replaced by a crude error term (hence no differentials, and lossy constants); (c) a second copy of the base, replaced by the entropy layer (hence the asymmetry size × entropy). And the two Frobenius roles that the eighth-clause memo found in one chain (counted prime p, digit prime P) are **one** endomorphism F in the function field, split in two over ℤ.

---

## 1. Setting and dictionary

Let k = 𝔽_q, C/k smooth projective geometrically irreducible of genus g, F: C → C the q-power Frobenius, S = C × C over k̄, π₁: S → C the first projection (the "base"), K = k(C) the function field of the base. Fibre classes: F₁ = {x₀} × C (fibre of π₁), Σ₀ = C × {y₀} (a constant section). F₁² = Σ₀² = 0, F₁·Σ₀ = 1.

For a Galois cover Y → ℙ¹ with group G (the function-field L), write Γ_{σ,r} for the graph {(y, σF^r y)} on Y × Y.

| Release (over a Galois number field L ∋ √−1) | Function field |
|---|---|
| sheets k (embeddings of L), Frobenius element c permuting them | G acting on Y; on the fibre over x ∈ ℙ¹ of degree e, F^e acts as c_x ∈ G (geometric points over x form a G-torsor) |
| digit line μ > 0, measure dμ/μ, period (t, pt] of mass log p | μ = q^r, r ∈ ℤ; a closed point x of degree e has period e·log q |
| profile f_τ(μ) = Σ h_i φ(μ/s_i), h_i > 0 | weights a_{τ,r} ≥ 0 on the graphs Γ_{τ,r}; D = Σ a_{τ,r} Γ_{τ,r} |
| random V over 𝒪_L, digit points y_i | generic point ξ of the base and its Frobenius twists P_{τ,r} = τF^r(ξ) ∈ Y(K): sections of π₁ |
| ∫ f dμ (size, ∞ places) | d₂ = D·Σ₀ = Σ a_r q^r (degree of the maps F^r) |
| ∫ f dμ/μ (entropy, finite places) | d₁ = D·F₁ = Σ a_r (number of sections, degree on the generic fibre) |
| B = Σ Λ_σ(m) ∫ f_τ(mμ) f_{στ}(μ) dμ | B = Σ_{r>s} a_r a_s Γ_r·Γ_s, half of D·D without the diagonal |
| Λ_σ(m) | deg x, for x with F^{deg x} = σ on its fibre and deg x ∣ e |
| local pairing β_𝔭, local gain | local intersection number of two sections over the point x of the base |
| H ≥ 0, subadditive, product formula | Néron–Tate height ĥ ≥ 0 on Y(K) ⊗ ℝ, decomposed into local intersections (constant family: good reduction everywhere) |
| index inequality (Hodge index) | −E² ≥ 0 for E ⊥ ⟨F₁, Σ₀⟩, which is ĥ(E\|_{generic fibre}) ≥ 0 |
| error C Σ s_i h_i² ((i+1)x + log N) | (g − 1) Σ a_r² q^r = −½ Σ a_r² Γ_r², the diagonal |
| one-sided prime bound per σ, Bombieri, average against Gal(L/K) cosets | twisted counts N_{σ,e}(Y), Σ_σ N_{σ,e} = \|G\|·#ℙ¹(𝔽_{q^e}) + O(1), then C = Y/H |

The two degree columns match the eighth-clause memo's asymmetry: d₁ counts (entropy), d₂ measures size. Over a curve this asymmetry is already present in Weil's proof once it is written as heights on the fibration π₁; it is not a defect of the ℤ version **[P/R]**.

## 2. The route, step by step (untwisted case first)

Steps are numbered as in the head of `CastelnuovoSeveri.lean` **[S]**.

**Step 1 (digit points).** Put P_r = F^r(ξ) ∈ C(K), the section Γ_r = {(x, F^r x)} of π₁. Profile: a_r ≥ 0, finitely many. D = Σ a_r Γ_r. No expansion of anything is taken: the sections are the Frobenius twists of the generic point.

**Intersection facts used** **[P]**. Γ_r = (F^r × 1)^*Δ, reduced (local equation y − x^{q^r}). Hence:
- Γ_r·F₁ = 1, Γ_r·Σ₀ = q^r (F^r has degree q^r).
- Γ_r² = q^r Δ² = q^r (2 − 2g). (Δ² = 2 − 2g is adjunction: the one use of the canonical class.)
- For r > s: Γ_r = (F^s × 1)^*Γ_{r−s}, Γ_s = (F^s × 1)^*Δ, so Γ_r·Γ_s = q^s (Γ_{r−s}·Δ). At a point of Γ_e ∩ Δ the local multiplicity is **at least 1**. (It is exactly 1 because d(x^{q^e} − x) = −dx, i.e. dF = 0; the route never uses this.) So Γ_r·Γ_s ≥ q^s N_{r−s}.

**Steps 2–3 and 6 (upper bound, H ≥ 0, index inequality).** Let E = D − d₁Σ₀ − d₂F₁. Then E·F₁ = E·Σ₀ = 0 and E² = D² − 2d₁d₂. Since ⟨F₁, Σ₀⟩ contains an ample class, Hodge index gives E² ≤ 0, i.e.

  **D² ≤ 2 d₁ d₂** (Castelnuovo–Severi).

In height language: E restricted to the generic fibre is the degree-0 divisor Σ a_r (P_r − O), and ĥ(Σ a_r(P_r − O)) = −E² = 2d₁d₂ − D² ≥ 0. This is the release's "H ≥ 0 takes the place of the Hodge index theorem"; here it *is* the Hodge index theorem. The term 2d₁d₂ is the projection of D on the ample plane (the release's upper bound "Σ H(y_i) ≤ z ∫ f dμ"); the local terms are the lower bound.

**Step 4 (clause 8: local gain ≥ Weil's term).** At a closed point x of the base of degree e, F^e fixes x, so P_{s+je} and P_s pass through the same point over x for every j ≥ 1, with local intersection ≥ q^s. This is (8a) verbatim: "a digit at (pμ) acts as one more digit at μ", T_x(μ) = μ/q^e. Pairs on different T_x-orbits do not meet over x (8b). Summing over x with weight deg x:

  B = Σ_{r>s} a_r a_s Γ_r·Γ_s ≥ Σ_{e≥1} K(e) N_e =: B_count, with K(e) = Σ_s a_{s+e} a_s q^s ≥ 0,

since Σ_{x: deg x ∣ e} deg x = N_e. Positivity of a is what lets the lower bound on each multiplicity pass to B.

**Step 5 (uniform V) is empty.** The generic point reduces to x at every x: it is "uniform modulo every prime" and costs nothing. There is no r log Q to cancel.

**Conclusion of the route** **[P]**. D² = Σ a_r² Γ_r² + 2B, so

  **B_count ≤ d₁ d₂ + (g − 1) Σ_r a_r² q^r**,

which is `exists_castelnuovoSeveri` with the error term computed exactly. Equivalently, with N_e = q^e + 1 − Σ_i α_i^e, b_r = a_r q^{r/2}, c_e = Σ_s b_{s+e} b_s, β_i = α_i/√q:

  −Σ_{e≥1} c_e Σ_i β_i^e ≤ g c₀.

When |β_i| = 1 the slack is exactly ½ Σ_i |Σ_r b_r β_i^r|² (Weil's positivity); **[N]** confirms this identity to 10⁻¹⁴ on four genus-2 curves (p = 7, 11, 13, 17) over 2,000 random profiles each.

## 3. The constant

**Upper bound, sharp, directly** **[L]**. Take a supported on {0, e}: D = nΔ + mΓ_e with m, n ≥ 0. The inequality is m n (N_e − q^e − 1) ≤ g (m² q^e + n²) (`hodge_route_upper`), and over all m, n ≥ 0 this is *equivalent* to N_e − q^e − 1 ≤ 2g q^{e/2} (`upper_iff_oneSided`; the optimum is n/m = q^{e/2}, the geometric mean of the two degrees 1 and q^e). This is where the exponent ½ comes from: the two degrees of a Frobenius graph are 1 and q, and the quadratic form balances them at their geometric mean.

**One-sided is not enough for one curve** **[L, N]**. q = 16, g = 1, "Weil numbers" 8 and 2 (numerator 1 − 10T + 16T², a_q = 10 > 8): every test with a ≥ 0 passes, since all c_e ≥ 0 and β > 0 (`oneSided_not_enough`; numerics: max(lhs − rhs) = −0.009 over 3,000 profiles). Weil's own proof gets the lower bound from mn < 0, which needs Γ·Δ = N exactly, i.e. dF = 0. The route does not have that.

**Lower bound by averaging over sheets (Bombieri)** **[P, L]**. On Y × Y with group G, the graph of σF^e is (F^e × 1)^*Γ_σ, so it has degrees 1, q^e and square q^e(2 − 2g_Y); the same algebra gives N_{σ,e}(Y) ≤ q^e + 1 + 2g_Y q^{e/2} for every σ. Over an unramified point of ℙ¹ of degree dividing e, each of the |G| geometric points above it is fixed by exactly one σF^e, so Σ_σ N_{σ,e} = |G|(q^e + 1) up to a ramification correction bounded independently of e. Then (`bombieri_lower`) every N_{σ,e} ≥ q^e + 1 − (|G| − 1)·2g_Y q^{e/2} − O(1). The same counting for Y → C = Y/H gives N_e(C) = |H|⁻¹ Σ_{h∈H} N_{h,e}(Y) + O(1), so |N_e(C) − q^e − 1| = O(q^{e/2}) for all e.

- **Double covers: sharp at once.** For y² = f(x), G = {1, ι}, the twist has the same genus and N + N' = 2(q + 1) exactly (ramification points are counted on both sides). So the route's two upper bounds give |N − q − 1| ≤ 2g√q (`weil_hyperelliptic`; numerics: N₁ + N₁' = 2(q + 1) on all four test curves). The twist catches the fake example: twisted max(lhs − rhs) = +26.4.
- **General curves: through the zeros.** Rationality and the functional equation (Riemann–Roch on C) give N_e = q^e + 1 − Σ_{i=1}^{2g} α_i^e with α ↦ q/α permuting the α_i. Σ_i α_i^e = O(q^{e/2}) for all e makes Σ_i α_i T/(1 − α_i T) converge for |T| < q^{−1/2}, so |α_i| ≤ √q, and the functional equation gives |α_i| = √q. Hence |N − q − 1| ≤ 2g√q, sharp. This is the release's last step word for word: "Upper bounds suffice (Bombieri)", "average against the permutation character on the cosets of Gal(L/K), whose L-function is ζ_K", with ℙ¹ (exact count q^e + 1) in place of ℚ ("ζ has no zero in |s − 3/2| ≤ 1") **[S]**.

**Where 2g comes from** **[P/R]**. Twice, both times from the canonical class: in the upper bound through Δ² = 2 − 2g (if one only knew Δ² ≥ −c, the upper constant would be c/2 and RH would still follow), and at the end through deg of the L-polynomial = 2g. Over ℚ the release bounds the diagonal by C ∫ f² dμ · (log scale + log N): "2g − 2" is played by a log conductor that grows with the scale, and only its order matters.

## 4. Clauses: used, free, idle

Clause numbering as in the progress summary (rev 85).

| Clause | Function-field form | Status in the route |
|---|---|---|
| 1 height datum (H ≥ 0, subadditive, product formula) | Néron–Tate height on Y(K) for the constant curve; product formula = sum of local intersections over closed points of the base; good reduction everywhere | **used**: H ≥ 0 is Hodge index, the global half of CS |
| 2 information / entropy layer | counting degree d₁ = Σ a_r on the generic fibre; the generic point ξ | **idle**: no randomness, nothing to cancel (step 5 empty) |
| 3 pairing ≤ mutual information | local intersection of distinct sections ≥ 0 and bilinear | **local half free** (bilinearity); the "≤ MI" bound idle |
| 4 cheapest lift, bounded carry price | none: no carries in characteristic p | **idle** |
| 5 + 7 Witt action from s + t = 1, a + b = c as three legs | (s + t)^q = s^q + t^q: the Frobenius lift is the identity's Frobenius | **automatic**, not an axiom |
| 6 radical: meter / residues | x ∈ C(𝔽_{q^e}) ⇔ F^e x = x; residues of ξ at x | residues **used** (as 8c); meter idle |
| 8a coincidence along T_x | on the fibre over x, F^{deg x} = c_x ∈ G | **used**: the one arithmetic input of step 4 |
| 8b separation | sections on distinct orbits do not meet over x; intersection bilinear | **free** (the release proves it with Stepanov's count, `FixedPrime/Swap`, because its β is not bilinear) |
| 8c residue law | r Frobenius periods at x meet at the one point over x | **used** |

Outside the Definition, as in the release: Bombieri's averaging (needs the Galois datum G and an exact base count), rationality and functional equation of ζ_C (Riemann–Roch), the radius-of-convergence lemma.

**Entropy layer on a surface.** It becomes the first factor of C × C: the base curve and its generic point. Its only trace in the inequality is d₁ = ∫ f dμ/μ, the fibre degree. Over ℤ there is no generic point of a second copy of Spec ℤ, so the release builds one statistically (V uniform modulo high powers of all counted primes), and the Gaussian/information layer is the bookkeeping for that randomness **[R]**.

**Witt action on a surface.** It becomes the Frobenius endomorphism F of the second factor, which makes P_r = F^r(ξ) honest sections. The Teichmüller lift becomes the constant field k̄ ⊂ 𝒪_{C,x} (equal characteristic: residues lift as constants). Over ℤ, x ↦ x^p is not a ring map and 𝔽_p has no multiplicative section into ℤ, so the release takes Teichmüller lifts at a digit prime P and pays for additivity with carries (clauses 4–5) **[R]**. This is why (8c), the residue law, is where the Witt action enters RH's proof term (eighth-clause memo §0.1).

## 5. What this explains about the Definition over ℤ

1. **Two Frobenius roles = one F.** In the function field the Frobenius at counted points (F^{deg x} = c_x on fibres, clause 8) and the Frobenius that builds the digit points (P_r = F^r ξ) are the same global endomorphism. Over ℤ there is no global F, so the release splits it: the counted-prime Frobenius survives only as the Galois datum c (a permutation of sheets), and the twisting Frobenius is rebuilt locally from Witt vectors at an auxiliary prime P → ∞. The eighth-clause memo's "both Frobenius roles in one chain" is this split, seen from ℤ.
2. **Why "only ≥".** Transversality of Γ_F and Δ is the statement dF = 0, a differential. Without it, one gets only upper bounds, and one curve alone does not give RH (§3). The Galois sheets and Bombieri's averaging replace transversality. So clause 8 must carry the Galois structure, and the Definition can stay without differentials. This matches Scholze's remark (track 15) that differentials/Kodaira–Spencer are for Diophantine problems, not for RH.
3. **Why the asymmetry size × entropy.** Weil's proof written as heights on π₁: C × C → C already has it: sections are counted (d₁) and their maps have degree (d₂). Spec ℤ × Spec ℤ is not needed; what the Definition needs is a fibration over Spec ℤ with a generic fibre that carries Frobenius twists of a generic point. The entropy layer supplies the generic point, the Witt action supplies the twists.
4. **Why constants are lossy.** The diagonal term needs the canonical class; the Definition has none, so the release bounds it by a log-conductor term. Prediction **[R]**: any theorem the Definition proves by this route comes with the right exponent and non-sharp constants, and sharp constants need an archimedean/canonical input from outside (Γ-factors, functional equation).
5. **Stepanov's count is the price of a non-bilinear pairing.** Over a curve, local gains add because intersection is bilinear, so (8b) is free. The release's β_𝔭 is a Busemann pairing on a CAT(0) cone, so it proves (8b) by Stepanov's degree-versus-contact count on ℙ¹ over 𝔽̄_p. This refines the eighth-clause memo's "global Weil, local Stepanov": Stepanov is there to make a cone pairing behave like an intersection number.

**Where it could fail and did not.** The test could have failed at three places: the route might need transversality (it does not, §2 step 4), the constant might come out wrong (the upper one is exact, the lower one is recovered by averaging or through the zeros, §3), or the error term might hide a genus that the Definition cannot see (it does, but RH needs only its order). None is a failure; the third is a limit on constants, recorded as a prediction.

## 6. Files

- `ffcs.py`, `ffcs-out.txt`: genus-2 counts over 𝔽_p and 𝔽_{p²}, L-polynomials, |α|/√p = 1, the CS slack identity, the twist sum N + N' = 2(q + 1), the fake-Weil-number test.
- `lean/Basic.lean`, `lean/check-output.txt`: five theorems (`hodge_route_upper`, `upper_iff_oneSided`, `oneSided_not_enough`, `bombieri_lower`, `weil_hyperelliptic`). Lean 4.36.0, Mathlib v4.36.0 (fc4f59e5); build 77 s wall with the cache. Repo dir `rh-curves/`.

Not done: the twisted CS was checked numerically only for G = ℤ/2; the general-G ramification correction is argued, not computed. No Lean for Hodge index or intersection theory (Mathlib has neither); the bridge statements take them as hypotheses.
