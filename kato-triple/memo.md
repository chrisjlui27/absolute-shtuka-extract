# Kato heights for the abc triple itself

## Referee corrections (26 Dec 2026)

Applied from the independent Fable referee report `research/referee-kato-motive/referee-report.md`. The strong claims (height = κ log c, conductor = rad) are confirmed. The text below is unchanged except where marked.

- "Clause 1 vs Kato: the half match becomes a full match" is downgraded. What matches is the classical picture of clause 1 (Schmidt height, Δ_p with all profiles zero). Both sides are Weil heights of the point (a : b : c) for the same line bundle, so they agree up to scale and O(1) automatically. It should read: both reduce to the naive height of the point, and this gives no information about the Definition's non-classical part. It is not evidence that the Definition's height is Kato's.
- "Hilbert norm, κ = 3": the arithmetic is right, but the Hilbert (max − min) norm is not a polarisation, so this is not literally a Kato height. With the S₃-invariant form, κ = √6 and the finite part is √(2/3)·log(abc). The two inequalities are unchanged up to that scale.
- The numerics cover 27 distinct triples, not 28 (1 + 4374 = 4375 appears twice).
- Conductor = rad(abc) is standard and not new (track 26 had it). The Lean `conductor_eq_rad` proves only that ∏_{p|abc} p¹ = rad(abc) for a hand-defined exponent; the Galois step is on paper.
- "Szpiro" here means Szpiro restricted to Frey curves.
- Kato's Remark 2.5.5 rests the g = 1 case on Mochizuki's preprint, so it is a remark about a claimed proof.
- "The Definition holds the conductor" (field-14 index at n = 1) is still a reading: nobody has checked that the abc proof applies the Schmidt law to the scalar abc at n = 1.

Dec 26 2026. Thread "Define Kato heights for the triple". Big project (b) of §6.4 in
`l-functions-motives/memo.md` (PR 82): apply Kato's height of a motive to the triple a + b = c
directly, not to the Frey motive, and test the "half a match" with clause 1 of the Definition
(`definition-statement-v3.md`).

**Marks.** **[L]** compiled Lean (`src/AbsoluteShtuka/LFunctions/KatoTriple.lean`, standard axioms only). **[P]** proved here on paper (short, complete proof given). **[N]** checked numerically
(`kato_triple.py`, `kato_triple-out.txt`, PARI 2.x via cypari2, 28 triples). **[K]** in the
literature (cited). **[R]** our reading.

**Sources.** Kato, *Heights of mixed motives*, arXiv 1306.5693 (local heights h_{w,d,v}, d-th root,
Kummer example 3.7.1, Bloch–Kato specialisation formula 5.4–5.5). Kato, *Height functions for
motives*, Selecta Math. 24 (2018), arXiv 1701.07082 (H♦, H⋆♦, H♠, Kummer example 1.7.8,
Prop. 1.4.18, motivic Vojta Questions 4–6 and Remark 2.5.5).

---

## 0. Answer in one screen

1. **The triple has a canonical motive, and it is mixed, not pure.** a + b = c (coprime, λ = a/c)
   gives the 1-motive M_T = [ℤ → T, 1 ↦ (a : b : c)], T = 𝔾_m³/𝔾_m, which is the generalised
   Jacobian of ℙ¹ with modulus 0 + 1 + ∞; the point is the Abel–Jacobi image of λ. Weight graded
   pieces ℤ (weight 0) and ℤ(1)² (weight −2). S₃ permutes the legs. Its only Kato height is the
   d = 2 extension height H♦,0,2 (all graded pieces are Tate, so every pure-part height is 1). **[P, K]**

2. **Kato height of the triple = κ · log c + O(1), for every polarisation.** At each place v the
   local datum is the vector τ_v = (log|a|_v, log|b|_v, log|c|_v) mod the diagonal (at a prime p this
   is −log p times the valuation vector, i.e. the monodromy N_p; at ∞ it is the period δ_∞). Kato's
   local height is ‖τ_v‖_Q, the polarisation norm (the d-th root with d = 2). Then
   **log H♦(M_T) = κ_Q · log c + E, |E| ≤ 2κ_Q log 2, κ_Q = ‖e_a‖ + ‖e_b‖ + ‖e_c‖**,
   for any norm Q on ℝ³/ℝ(1,1,1). κ_Q is exactly Kato's geometric height of the universal family
   over ℙ¹ ∖ {0,1,∞} (sum of the monodromy norms at the three cusps), so this is the Bloch–Kato
   formula h(M(t)) = h_geom · h(t) + O(1) with an explicit O(1). The choice of polarisation changes
   only the scale κ. Checked on 28 triples for three norms (A₂ Euclidean κ = √6, Hilbert/tropical
   κ = 3, a skew quadratic form κ = 4.10): worst |E|/(κ log 2) = 0.32. **[P, N]**

3. **Conductor of the triple = rad(abc), exactly.** At p ∤ abc, M_T has good reduction. At p | abc
   inertia acts unipotently through N_p = valuation vector ≠ 0 (rank 1), tamely for every ℓ (and
   semistably at ℓ = p), so the conductor exponent is 1. Kato's "product of residue sizes at bad
   places" ∏_{v∈Σ(M_T)} ♯𝔽_v is rad(abc). **[P]**

4. **So abc and Szpiro become one inequality on one motive, differing by the archimedean place.**
   With the Hilbert norm (κ = 3): the finite part of the Kato height is Σ_p log p · ‖τ_p‖ = log(abc),
   the total is 3 log c + O(1), and the conductor is rad(abc). Then
   - **abc ⇔ total Kato height ≤ 3(1+ε) · log cond(M_T) + C_ε**,
   - **Szpiro (Frey) ⇔ finite Kato height ≤ (3+ε) · log cond(M_T) + C_ε**, because
     v_p(Δ_min(Frey)) = 2·v_p(abc) at every odd p (all 28 triples, exact).
   Kato's local heights of the triple are half the Frey curve's discriminant valuations: the triple's
   Kummer motive is the tropical shadow of the Frey motive at its multiplicative primes.
   "Modified Szpiro ⇔ abc" is the statement that adding the archimedean local height closes the gap.
   **[P, N, K]**

5. **Kato's own motivic Vojta question is empty for the triple.** H♠ (Kato's analogue of the K + D
   height) depends only on the graded pieces (Selecta Prop. 1.4.18 and §1.4.17), which are Tate, so
   H♠(M_T) = 1. The period space of M_T is the torus 𝔾_m² (log Calabi–Yau, K + D trivial), and
   Question 4 there says only ∏ ♯𝔽_v ≥ C·H_Λ^{−ε}, which is trivial. abc appears only after
   restricting to the curve a + b = c, i.e. AJ(ℙ¹ ∖ {0,1,∞}) ⊂ 𝔾_m², where K + D has degree 1. Kato
   reaches abc only through the Frey motive (Remark 2.5.5: g = 1 of Question 4 is Vojta for modular
   curves). In his language **the triple has an ample height but no canonical height; the canonical
   height comes from the relation a + b = c**, which is exactly where the Kodaira–Spencer map of the
   Legendre family (ω² ≅ Ω¹(log cusps) on X(2) = ℙ¹ ∖ {0,1,∞}) lives. **[K, R]**

6. [Corrected 26 Dec 2026: the match is automatic and is not evidence; see the referee corrections at the top.] **Clause 1 vs Kato on the triple: the "half a match" becomes a full match on the height side,
   and the Definition holds more.**
   - Same per-prime datum. The triple is a rank-2 configuration whose Plücker vector is (a, b, c)
     (the relation vector). Clause 1's local height Δ_p(β) = max_I(β_I − ord_p p_I) is a tropical
     polynomial in the shifts whose corner is τ_p. Kato reads the length ‖τ_p‖_Q·log p. **[P]**
   - Same global number. At β = 0, Δ_p = 0 for a primitive triple, so Schmidt/clause 1 puts all of
     the height at ∞ (the house, log(a+b+c)), while Kato spreads it over the bad primes by monodromy.
     By the product formula both equal a constant times log c up to O(1). **The missing archimedean
     Hodge metric does not matter for the triple**: any norm gives the same height up to scale (item 2).
     **[P]**
   - The Definition also holds the conductor. Field 14's index taken modulo πⁿ is the truncated
     count Σ_p log p · min(v_p, n): at n = 1 it is log rad (Kato's conductor, the *rank* of N_p), and
     as n → ∞ it is log|·| (Kato's finite local height, the *size* of N_p). For a scalar x with the
     classical lattices this is a one-line computation: length 𝒪/(x𝒪 + πⁿ𝒪) = min(v_p(x), n).
     Kato's framework keeps height and conductor separate and conjectures the comparison
     (Question 4). In the Definition they are the two ends of one family of lattices, indexed by
     Witt depth n. **[P for the scalar computation, R for the reading]**

7. **Verdict.** "Kato height for the triple" is well defined, canonical up to the scale of the
   polarisation, and equals κ·h(a:b:c) + O(1). It sees no radical: the radical is the conductor of the
   same motive, which is the set where N_p ≠ 0, not its size. So the triple's motive cleanly states abc
   (item 4). It cannot prove anything new about abc, because on the triple's own period space the
   canonical height is trivial (item 5). The one thing Kato's language adds to the Definition picture
   is a name for the gap: clause 1 matches Kato's *H♦* (the ample-type height), and what abc needs is
   the *H♠*-type (K + D) height, which the triple only gets through the relation a + b = c. The
   Definition's Witt-depth truncations (n = 1 vs n large) are what put rank and size side by side.

---

## 1. Kato's definitions used

For a mixed motive M over a number field F with polarised graded pieces, and d ≥ 2,
H♦,w,d(M) = ∏_v H♦,w,d,v(M), with
- v finite: H♦,w,d,v = ♯𝔽_v^{l(v)}, l(v) = ⟨N_{v,w,d}, N_{v,w,d}⟩^{1/d}, where N_{v,w,d} is the
  weight −d component (Deligne splitting) of the log of tame inertia, in Hom(gr_w, gr_{w−d}), and the
  pairing comes from the polarisations (Selecta 1.7.2–1.7.3);
- v archimedean: exp((δ_{v,w,d}, δ_{v,w,d})^{1/d}) (real) or its square (complex), with δ the CKS
  nilpotent of the mixed Hodge structure (Selecta 1.7.6–1.7.7).

Kummer example (Selecta 1.7.8, arXiv 1306.5693 §3.7.1): for x ∈ F^×, M_x = [ℤ → 𝔾_m, 1 ↦ x] has
N_v = ord_v(x), δ_∞ = −i log|x|_v, so H♦,0,2,v = max(|x|_v, |x|_v^{−1}) and H♦(M_x) = H(x)².
H♠ (the "K + D" height) and H⋆ (pure parts) depend only on gr^W (Selecta 1.2.2, 1.4.17–1.4.18).

## 2. The triple's motive

Let a + b = c, gcd(a, b) = 1, a, b, c > 0. Put T = 𝔾_m³/𝔾_m (diagonal), with cocharacter lattice
ℤ³/ℤ(1,1,1), and M_T = [ℤ → T, 1 ↦ (a : b : c)]. Equivalently, with λ = a/c, the point
(λ, 1 − λ) of 𝔾_m² = J_{0+1+∞}(ℙ¹), the Abel–Jacobi image of λ. Up to sign conventions this is also
H_1(ℙ¹ ∖ {0,1,∞}, {base, λ}), the first layer of the motivic π₁ of the thrice-punctured line.

- gr_0 = ℤ, gr_{−2} = X_*(T) ⊗ ℤ(1) ≅ ℤ(1)². A polarisation is a positive form Q on X_*(T)_ℝ =
  ℝ³/ℝ(1,1,1). S₃ acts by permuting legs; the S₃-invariant forms are multiples of the A₂ form.
- Local monodromy at p: N_p = −(v_p(a), v_p(b), v_p(c)) mod diagonal (the Kummer class of the point
  read at p). Since a, b, c are pairwise coprime, N_p is a multiple of one basis vector e_a, e_b or e_c.
- At ∞: δ_∞ = (log a, log b, log c) mod diagonal.

## 3. Height formula [P]

Write ‖·‖ for any norm on ℝ³/ℝ(1,1,1) and n_x = ‖e_x‖, κ = n_a + n_b + n_c, A = log a etc.
Assume a ≤ b (else swap), so C − B ∈ (0, log 2].
- Finite part: Σ_p log p·‖N_p‖ = n_a A + n_b B + n_c C (coprimality, each prime touches one leg).
- Archimedean: δ_∞ ≡ (A − C, B − C, 0) = (A − C)e_a + (B − C)e_b, so
  ‖δ_∞‖ = n_a(C − A) + θ with |θ| ≤ n_b(C − B).
- Total: n_a C + n_b B + n_c C + θ = κC − n_b(C − B) + θ, so |H − κ log c| ≤ 2 n_b log 2 ≤ 2κ log 2.

Only the triangle inequality is used, so the formula holds for every norm, quadratic (Kato) or not.
κ is the geometric height Σ_{x∈{0,1,∞}} ‖N_x‖ of the universal family (cusp monodromies e_a, e_b,
e_c), matching Kato's §5.4.

Numbers (`kato_triple-out.txt`): for all 28 triples and all three norms, H/κ agrees with log c to
within 0.32·log 2; the largest errors are on balanced triples (7 + 9 = 16, 17 + 64 = 81), as the
proof predicts (θ is largest when a ≈ b).

## 4. Conductor [P]

For ℓ ≠ p, the ℓ-adic realisation of M_T is an extension of ℚ_ℓ by ℚ_ℓ(1)², given by the Kummer
classes of (λ, 1 − λ). Inertia at p acts through the tame quotient by u ↦ 1 + t_ℓ(u)·N_p, so
dim V − dim V^{I_p} = rank N_p = 1[p | abc]. No wild part. At ℓ = p the representation is
semistable with monodromy N_p (Tate-curve-type Kummer extension), crystalline iff N_p = 0. So
cond(M_T) = ∏_{p|abc} p = rad(abc), and the bad-reduction set Σ(M_T) = {p | abc}.

## 5. abc and Szpiro on M_T [P, N, K]

With the Hilbert norm (max − min on ℝ³/ℝ(1,1,1); n_x = 1, κ = 3):

| quantity | value |
|---|---|
| finite Kato height Σ_p log p·‖N_p‖ | log(abc) |
| total Kato height | 3 log c + O(1) |
| log conductor | log rad(abc) |

abc (log c ≤ (1+ε) log rad + C) ⇔ total ≤ 3(1+ε) log cond + C′. Szpiro for the Frey curve
(log|Δ_min| ≤ (6+ε) log N) ⇔ finite ≤ (3+ε) log cond + C′, since v_p(Δ_min) = 2v_p(abc) at odd p
(script column "Frey": zero on all 28 triples) and the conductor of the Frey curve is rad(abc) up
to a power of 2. Szpiro is the finite-place half of abc for this motive. The archimedean term
3 log c − log(abc) = log(c²/ab) is what the modified Szpiro conjecture (with max(|c₄|³, c₆²))
restores, which is why that version, and not plain Szpiro, is equivalent to abc.

## 6. Why Kato's motivic Vojta is empty here [K, R]

Selecta Question 4(2): ∏_{v∈Σ_S(M)} ♯𝔽_v · |D_F| ≥ C · H♠(M) · H_Λ(M)^{−ε} for generic M. For M_T,
H♠ = 1 (graded pieces Tate; H♠ is computed from H_r(gr^W) and is invariant under Tate twist), so the
inequality is trivial. Geometrically: the moduli of such 1-motives is the torus 𝔾_m², whose log
canonical class is trivial, and S-unit points are Zariski dense, so no Vojta inequality can hold on
it. abc is Vojta for the curve ℙ¹ ∖ {0,1,∞} inside the torus (deg(K + D) = 1), i.e. it needs the
relation. Kato reaches abc only through the Frey motive: his Remark 2.5.5 says the g = 1 case of
Question 4 is Vojta for modular curves. The bridge is the Legendre family over
X(2) = ℙ¹ ∖ {0,1,∞}, whose Kodaira–Spencer isomorphism ω^{⊗2} ≅ Ω¹(log cusps) converts the Frey
motive's Hodge bundle (its H♠/Faltings height) into the K + D height of λ. This is big project (c)
(global vs local Kodaira–Spencer) seen from the triple's side.

Mixed-Tate enrichments do not help either. Any mixed Tate motive built from the unipotent motivic π₁
of ℙ¹ ∖ {0,1,∞} at λ (dilogarithm, polylogarithms) has Tate graded pieces, so H♠ = 1 again, and
Bloch–Kato's formula (arXiv 1306.5693 §5.4, case (ii): graded pieces have trivial monodromy) gives
each H♦,w,d = κ_{w,d}·h(λ) + O(1). [K: stated as "proved in many cases"; we did not check the d ≥ 4
case.] No Kato-type height of a mixed Tate motive of the triple sees the radical.

## 7. Clause 1 against Kato, on the triple [P, R]

Clause 1 (v3 §2–3): the height h with the Schmidt law; one rung down, J and local log volumes
Δ_𝔭(β) = max_I(Σβ_I − ord_𝔭 det v_I).

- **Configuration.** Three vectors v_a, v_b, v_c in a rank-2 lattice with a·v_a + b·v_b = c·v_c have
  Plücker coordinates proportional to (a, b, c) (for three vectors in a plane, p₂₃v₁ − p₁₃v₂ + p₁₂v₃
  = 0). So τ_p = ord_p of the Plücker vector, and Δ_p(β) = max_x(β_x − ord_p p_x) is a tropical
  polynomial whose corner locus is the point τ_p. Clause 1 and Kato have the same per-prime input.
- **Reading.** Kato takes the length ‖τ_p‖_Q·log p. Clause 1 at β = 0 takes −min_x ord_p p_x = 0
  (primitive triple) and puts the whole height at ∞ through the house: size(row (a b c)) =
  log(a + b + c + 1) = log c + O(1). Both are κ·log c + O(1) (§3). This is the product formula
  moving height between places, not a difference of invariants.
- **Archimedean metric.** v3 says the Definition has no archimedean Hodge metric. On the triple this
  costs nothing: §3 holds for every norm, so the Hodge (quadratic) metric, the tropical norm and the
  house all give the same height up to scale.
- **Conductor inside the Definition.** Classical lattices lat(S, n) = S ∩ 𝒪_𝔭^N + πⁿ𝒪_𝔭^N; for a
  scalar x, the field-14 index at 𝔭 = p is w_p·length(𝒪/(x𝒪 + πⁿ𝒪)) = log p·min(v_p(x), n). With
  x = abc and s ⊇ {p | abc}: n = 1 gives log rad(abc) (Kato's conductor, rank N_p), n ≥ max v_p gives
  log(abc) (Kato's finite height, size N_p). Witt depth n interpolates between them. This matches
  the project's earlier finding that the radical enters at the one-prime Witt step (research memo
  "radical entry"), and it explains it in Kato's terms: depth 1 sees the rank of the monodromy,
  depth n sees its size truncated at n.

**Revised entry for the "half a match".** Clause 1 = Kato's H♦ of the triple's motive, up to the
scale of a polarisation, with the archimedean metric replaced by houses (harmless on the triple).
What it is *not* is Kato's H♠ (the K + D height), which the triple does not have. The Definition
replaces H♠ by the relation a + b = c and the Witt-depth comparison of rank and size.

## 8. Not checked / next steps

- Lean (added after the first draft, `src/AbsoluteShtuka/LFunctions/KatoTriple.lean`, builds with
  `lake build AbsoluteShtuka.LFunctions.KatoTriple`; `#print axioms` = propext, Classical.choice,
  Quot.sound for all five theorems). The cocharacter space is any seminormed real vector space V
  with ea + eb + ec = 0, so the result covers every polarisation and every seminorm.
  - `finitePart_eq`: Σ_{p | abc} log p·‖N_p‖ = ‖ea‖ log a + ‖eb‖ log b + ‖ec‖ log c (coprime a + b = c).
  - `katoHeight_bounds`: κ log c − 2‖eb‖ log 2 ≤ H ≤ κ log c for 0 < a ≤ b (sharper than the memo's
    |E| ≤ 2κ log 2: the error is never positive).
  - `monodromy_nonconst_iff`: (v_p a, v_p b, v_p c) is non-constant (N_p ≠ 0 mod the diagonal) iff p | abc.
  - `conductor_eq_rad`, `log_conductor_eq`: ∏_{p | abc} p^{f_p} = rad(abc), with f_p = 1 iff N_p ≠ 0.
  Not formalised: "conductor exponent = rank of tame unipotent monodromy" (Galois theory) and the
  §7 lattice-index computation.
- The conductor computation at ℓ = p (semistable, crystalline iff N_p = 0) is standard for Kummer
  1-motives but was not written out in p-adic Hodge theory here.
- Kato's (i)–(ii) conditions (ℓ-independence, positivity) are trivially satisfied for this rank-3
  Kummer motive (N_p is rational, the polarisation is a positive form on a lattice), but we did not
  check Kato's Deligne-splitting conventions beyond d = 2.
- Possible next round: write the Frey ↔ triple "tropical shadow" (v_p(Δ) = 2 v_p(abc), Tate
  parameter as the Kummer class) as a statement about the limit mixed Hodge structure of the Legendre
  family at its cusps, and see whether the arithmetic KS map of project (c) is the coboundary from
  H♦ of the triple to H♠ of the Frey motive.
