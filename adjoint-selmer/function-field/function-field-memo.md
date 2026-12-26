# Adjoint Selmer of the Frey family over a function field: dimension vs size vs Szpiro

Dec 26 2026, pass `function-field` of the adjoint-Selmer round. Marks: [N] checked numerically here, [K] literature (cited), [R] our reading. No Lean in this pass.

## 0. Answer in one screen

**Verdict: in function fields the adjoint Selmer group's dimension depends only on the radical and costs nothing. The height lives in one Hodge piece of it, and Szpiro is the statement that the complementary Hodge piece has dimension ≥ 0, which is the same as saying the Kodaira–Spencer map is injective. So the number-field statement to copy is "period part ≤ conductor part", not "dimension ≤ something". "|Sel(Ad)| ≤ N^{2+ε}" is the right total, but N^{1} of it is free, and the content is e^{2h_F} ≤ N^{1+ε}, which is deg φ ≤ N^{2+ε} again.**

Setting. C/k is a curve of genus g with char k = 0. E/k(C) is the Frey family y² = x(x−a)(x+b), a+b=c, non-isotrivial. S is the set of bad places (the poles of j, i.e. the zeros of abc), s = #S. λ = a/c : C → X(2), n = deg λ. V is the rank-2 local system on U = C∖S, Ad = Sym²V(1), 𝓛 = F¹(Ad) = ω^{⊗2} is the Deligne-extended Hodge line, and deg 𝓛 = n.

1. **Dimension (rad-type, free).** dim H¹(U, Ad) = 3(2g−2+s). dim H¹(C, j_*Ad) = 6g−6+2s. Each bad place drops the count by 1, because the local monodromy is a single unipotent Jordan block on Sym², so dim Ad^{I_v} = 1 and the local conductor of Ad is 2. dim H¹(C, j_*Ad) is also the degree of the L-polynomial of Ad, i.e. log_q of the analytic conductor of Ad, which plays the role of 2 log N + archimedean terms in the number field. It never sees n. [K: Grothendieck–Ogg–Shafarevich. N: exact parabolic cohomology on 36 Belyi pullbacks, all match.]
2. **Hodge split of the same group (Zucker).** H¹(C, j_*Sym²V) is pure of weight 3:
   - h^{3,0} = h⁰(C, 𝓛⊗Ω¹_C) = **n + g − 1**. This is height-type: deg 𝓛 = 2 deg ω = deg j/6 = deg Δ_min/6 when E is semistable. These are the weight-4 "cusp forms" on the base.
   - h^{2,1} = (6g−6+2s)/2 − h^{3,0} = **2g−2+s−n = length of coker(KS: 𝓛 → Ω¹_C(log S))** = the Mason/Szpiro defect = the number of moving branch points of λ (the Hurwitz tangent space).

   [K: Zucker. R: identification. N: h^{2,1} equals the explicitly counted zeros of the KS section on 13 char-0 triples.]
3. **Szpiro ⇔ h^{2,1} ≥ 0 ⇔ 2·h^{3,0} ≤ dim H¹ ⇔ deg 𝓛 ≤ deg Ω¹_C(log S).** Equivalently 12 deg ω ≤ 6(2g−2+s), which is Mason when g = 0 (n ≤ s−2). Positivity is the whole content. The dimension is fixed by s, and the inequality says the height-type Hodge piece can fill at most half of it. Equality holds exactly when λ is Belyi, i.e. C∖S = Γ\ℍ for a finite-index Γ ⊂ Γ(2) and the family is "modular" (Viehweg–Zuo maximal Higgs). Then H¹_par = S_4(Γ) ⊕ conj. [K: Arakelov/Szpiro/Peters/Viehweg–Zuo. N: equality rows.]
4. **Classifying-map degree = height.** deg j = 6n on every row, deg Δ_min = 6n when the model is semistable (6n+6 when n is odd, with one I*_m at ∞), and 2h ↔ n. The function-field analogue of log deg φ = 2h_F + log N + log L(Sym²,1) − c₀ is (n + s + 3g−3)·log q + log L(Ad,1). The conductor term is (½·dim H¹)·log q and comes for free. The n term is the period term. Szpiro bounds n by s + 2g − 2. [N for degrees. R for the dictionary.]
5. **Char p.** Take Frobenius pullbacks λ ↦ λ^{p^e}. KS = 0 and n gets multiplied by p^e, while the ℓ-adic local system stays the same (it is Frobenius-isogenous), so dim H¹ and s stay the same. Example: t^{p^e}+1=(t+1)^{p^e} has s=3, dim_par = 0, n = p^e, and Szpiro ratio 4 → 50 on our rows. The ℓ-adic Selmer group is isogeny-invariant, so it cannot see the height. Only the p-adic (crystalline/flat, Hodge filtration) side can, and the surviving inequality is Pesenti–Szpiro: deg Δ ≤ 6p^e(2g−2+s), with p^e the inseparable degree of j. [N for rows. K for Pesenti–Szpiro.]

**Dictionary entry the number field must copy** [R]:

| function field | number field |
|---|---|
| Ω¹_C(log S), degree 2g−2+s | ω_{O_K}(log rad): log\|d_K\| + log rad(abc) (+ bounded terms at 2, 3), i.e. the tame different + radical |
| Hodge line 𝓛 = F¹Ad = ω², degree n = 2 deg ω | ω_E^{⊗2} with Faltings metric, Arakelov degree 2h_F ≈ h(a/c) = log c (memo: 2h_F − log c ∈ [−5.3, −2.6]) |
| KS: 𝓛 ↪ Ω¹(log S) (nonzero ⇔ separable) | missing "arithmetic KS"; no derivation on Z |
| dim H¹(C, j_*Ad) = deg L(Ad,T), q^{dim/2} | √cond(Sym²E) ≈ N: the free "conductor part" of η |
| h^{3,0} = n+g−1 | 2h_F: the "period part" of η (Bloch–Kato period of Ad, Hida's Ω⁺Ω⁻) |
| h^{2,1} = coker KS ≥ 0 | (1+ε)log N − 2h_F ≥ −C: **abc itself; no number-field object is known to be this cokernel** |

So Szpiro bounds the degree of the classifying map (the height, = deg φ / N), and the Selmer group's DIMENSION is rad-type. The number-field analogue that matters is "the Hodge/period factor of η is at most the conductor factor". The order |Sel(Ad)| ≈ η is their product, so "|Sel| ≤ N^{2+ε}" is correct but N^{1} of it is automatic.

## 1. Dimension (task 1)

χ(U, Ad) = 3·χ(U) = 3(2−2g−s). Non-isotrivial means the monodromy is Zariski-dense in SL₂, so H⁰ = 0. U is affine, so H² = 0. Hence dim H¹(U,Ad) = 3(2g−2+s). For j_*: χ(C, j_*Ad) = χ(U,Ad) + Σ_v dim Ad^{I_v}. A multiplicative (or potentially multiplicative) place has inertia acting by ±(unipotent), Sym² of that is one Jordan 3-block, and invariants = 1. So dim H¹(C, j_*Ad) = 6g−6+2s. Remarks:
- Ad is blind to quadratic twists, so the Frey curve's I*_m at ∞ for odd n costs nothing. An I₀* place has Ad^{I} = Ad and drops 0. Potentially good places with inertia of order 3, 4, 6 drop 2.
- Function-field "Sel(Ad)" with ℓ ≠ p conditions is this j_* cohomology. Over F_q it is finite with integral order ≈ |det(1−F | H¹_geom)| = |L(Ad, 0)| ≈ q^{dim/2}·L(Ad,1), and Weil II gives L(Ad,1) ∈ [(1−q^{−1/2})^{d}, (1+q^{−1/2})^{d}]. So the ℓ≠p Selmer order is about N_Ad^{1/2} with no height in it. This is the function-field shadow of "GRH is idle" (memo §0.5). [K: Grothendieck–Lefschetz, Deligne. R: Selmer reading.]
- Check (`dessins.py`): for a Belyi pullback with permutations (σ₀, σ₁) on n sheets, Shapiro and the projection formula give H¹_par(C∖S, Ad) = H¹_par(F₂, Sym²ρ ⊗ ℚ[sheets]), where ρ(x)=[[1,2],[0,1]] and ρ(y)=[[1,0],[−2,1]] (Γ(2)). The script computes exact rational linear algebra with the parabolic conditions at x, y and xy. Legendre gives 0 (S_4(Γ(2)) = 0). The cyclic covers t^m give 2m−2. 30 random transitive dessins (n ≤ 6, g ≤ 2) all have dim = 6g−6+2s = 2·h^{3,0}. **36/36 OK** [N] (`dessins-out.txt`).

## 2. Where the height is (task 2)

- Classifying map: λ = a/c and j = 256(λ²−λ+1)³/(λ²(λ−1)²), so deg j = 6 deg λ = 6n. The semistable model has deg Δ_min = deg j = 12 deg ω (Tate: v(Δ) = −v(j) at multiplicative places). Hence deg 𝓛 = deg ω² = n. [N: 20/20 rows deg j = 6n.]
- Higgs/KS. The Hodge filtration of Ad is 𝓛 ⊃ … with graded pieces ω², O, ω^{−2}. Griffiths transversality gives θ: ω² → O ⊗ Ω¹(log S), and this θ is the KS map. Explicitly it is the log form dλ/(λ(1−λ)) = (a′c−ac′)dt/(ab), a section of Ω¹_C(log S) ⊗ λ*O(−1). Its zeros are the critical points of λ off the cusps. If θ ≠ 0 then deg 𝓛 ≤ deg Ω¹(log S). That is Szpiro, and it is a degree (positivity) statement about one line. [K: Szpiro, Arakelov; Peters math/0007102 for general Hodge bundles.]
- The same inequality read inside H¹: Riemann–Roch gives h^{3,0} = deg(𝓛⊗Ω¹_C) + 1 − g = n + g − 1, using h¹(𝓛⊗Ω¹_C) = h⁰(𝓛^{−1}) = 0 because n > 0. Hodge symmetry plus dim = 6g−6+2s force h^{2,1} = 2g−2+s−n. So "h^{2,1} is a dimension" is a second proof of Szpiro, given Zucker's L²/Hodge theory. This is our framing [R]; Peters argues with Higgs bundles, not with this count.
- Table (`triples.py`, `triples-out.txt`) [N]. Columns: n, s, deg j, deg Δ_min, ratio = deg Δ_min/6(s−2), dim H¹(U), dim_par, h30, h21, and the zeros of KS counted from the Wronskian W = a′c−ac′ after removing (factor)^{m−1} at the roots of abc and adding the ramification at ∞:

| triple | n | s | dim_par | h30 | h21 | KS zeros |
|---|---|---|---|---|---|---|
| t^m+(1−t^m)=1, m=2..6 | m | m+2 | 2m−2 | m−1 | 0 | 0 |
| (t³+3t)²+(3t²+8)=(t²+2)³ (Davenport–Stothers) | 6 | 8 | 10 | 5 | 0 | 0 |
| T_m²−(t²−1)U_{m−1}²=1, m=3,4,5 | 2m | 2m+2 | 4m−2 | 2m−1 | 0 | 0 |
| t²(t−1)³+(2t⁵+7) | 5 | 12 | 18 | 4 | 5 | 5 |
| t³(t+2)+…=(t−1)²(t+3)² | 4 | 8 | 10 | 3 | 2 | 2 |
| random degree 6 | 6 | 18 | 30 | 5 | 10 | 10 |
| t^5+((t+1)^5−t^5+t) over F₇ (separable) | 5 | 10 | 14 | 4 | 3 | 3 |

The Mason-equality triples (Belyi) have h^{2,1} = 0, so KS is an isomorphism and the Szpiro ratio is 1 for the semistable even-n rows. Belyi maps are rigid (no Hurwitz moduli), which matches h^{2,1} = 0: every one is defined over ℚ̄.

## 3. Which inequality is Szpiro (task 3)

There are three numbers, all functions of (g, s, n):
- (A) dim Sel = 6g−6+2s. Rad-type. Free from Euler characteristic.
- (B) "size" of the classifying map = deg λ = n = deg 𝓛. Height-type. Plays the role of log deg φ − log N ≈ 2h_F.
- (C) h^{2,1} = (A)/2 − (B) − (g−1). Szpiro is the statement C ≥ 0.

Szpiro bounds (B) by (A). It is not a bound on (A), which is never in doubt. In the number field, η ≈ deg φ ≈ e^{2h_F}·N·L(Sym²,1) is the product of q^{(B)} and q^{(A)/2}. "|Sel(Ad)| ≤ N^{2+ε}" therefore becomes e^{(B)} ≤ N^{1+ε}, the Frey/degree conjecture exactly as the memo has it. Taylor–Wiles/Hida compute η but do not split it into these two factors. The split is what abc needs, and in function fields the split is the Hodge decomposition [R].

## 4. Char p (task 4)

- If λ = μ^{p^e}, then dλ = 0, so KS = 0. The pulled-back family is the e-fold Frobenius twist of E_μ, and it is p^e-isogenous to E_μ (relative Frobenius). The isogeny has degree prime to ℓ, so V_ℓ is unchanged and so are dim H¹ and s, while n gets multiplied by p^e. Rows t^{p^e}+1=(t+1)^{p^e}: s = 3, dim_par = 0 (Legendre is rigid), n = 3, 9, 5, 25, 7, 49, deg j = 6n, and the "Hodge count" h^{3,0} = n−1 would exceed dim/2. There is no Hodge decomposition, so the §2 argument dies exactly at Zucker. [N]
- What survives: the separable core μ satisfies Szpiro, and Pesenti–Szpiro gives deg Δ ≤ 6p^e(2g−2+s) [K]. Wild ramification only adds to Riemann–Hurwitz, so separable λ still satisfies n ≤ 2g−2+s. The F₇ separable row checks this.
- Analogue of Selmer size in char p: the ℓ-adic Selmer group is isogeny-invariant, while the height jumps by a factor of p under Frobenius isogenies. In the number field, isogenies move h_F by ≤ ½ log deg (Faltings). The height-sensitive object is the p-adic one: the Hodge filtration of the Dieudonné crystal / flat cohomology. This is where the q^{χ(Lie)} period term in Kato–Trihan's function-field BSD comes from [K, recalled]. KS = 0 means the Hodge line descends along Frobenius. ℤ has no Frobenius-pullback analogue, which is why no p^e correction appears in abc [R; consistent with tracks 25/44 and the Mason-route memo].

## 5. Conclusion for the number field

The function-field Szpiro proof uses neither the Selmer dimension nor its order. It uses that **one map between two line bundles is nonzero**: the Hodge line of Ad (degree = height = deg of the classifying map) maps into Ω¹(log S) (degree = 2g−2 + #rad). In H¹ language, the complementary Hodge piece h^{2,1} has dimension ≥ 0. In the number field: the Hodge line is ω_E^{⊗2} with Arakelov degree 2h_F, the target is the log-canonical sheaf of O_K with log poles at rad (log|d_K| + log rad), and the missing piece is a nonzero arithmetic KS between them. "Sel(Ad) ≤ N^{2+ε}" is the right total, but half of it (N^{1}, the √conductor of Ad) is free. The content is deg φ/N ≈ e^{2h_F} ≤ N^{1+ε}. **Szpiro bounds the classifying-map degree. The Selmer dimension is rad-type.** This refines memo §0.6: "adjoint Selmer = arithmetic KS" should read "the *period/Hodge factor* of adjoint Selmer is bounded by the *conductor factor* via KS" [R].

## Not checked

- Zucker's identification h^{3,0} = h⁰(𝓛⊗Ω¹_C) is used, not re-derived. The numerics check dim = 2h^{3,0} only on Belyi pullbacks, plus h^{2,1} = #KS zeros on non-Belyi triples. Parabolic H¹ was not computed for non-Belyi λ, which would need braid monodromy.
- H^{2,1} ≅ Hurwitz tangent space is matched in dimension only, not as a map [R].
- Function-field modular degree (Drinfeld parametrization X₀(𝔫) → E: Gekeler, Papikian JNT 2002) was not re-read. The step "q^{n+s} ↔ deg φ" is a dictionary [R], not a checked formula. Frobenius twists suggest the Drinfeld deg φ grows only linearly in p^e, so that analogue may not be exponential in the height. This is open.
- Kato–Trihan's q^{χ(Lie)} period was recalled, not re-read. The function-field Bloch–Kato for Ad with p-part was not worked out.
- g > 0 was checked only on dessins (g ≤ 2). The char-p wild-conductor contributions to dim H¹ were not computed.

## Sources

- Zucker, Hodge theory with degenerating coefficients (Ann. Math. 1979): L²-cohomology = H¹(C, j_*𝕍), pure Hodge structure. [K, not re-read]
- Peters, Arakelov-type inequalities for Hodge bundles, https://arxiv.org/abs/math/0007102 (abstract and intro read here)
- Viehweg–Zuo, Families of abelian varieties over curves with maximal Higgs field, https://arxiv.org/abs/math/0204261 (abstract: equality ⇔ modular family)
- Szpiro, Discriminant et conducteur des courbes elliptiques (Astérisque 183, 1990); Pesenti–Szpiro, Inégalité du discriminant pour les pinceaux elliptiques à réductions quelconques (Compositio 2000). [K, recalled]
- Kato–Trihan, On the conjectures of Birch and Swinnerton-Dyer in characteristic p > 0 (Invent. 2003). [K, recalled]
- Background: `/mnt/project-files/research/l-functions-motives/memo.md` §0.3–0.6, §6.3.
- Scripts and outputs: `triples.py`/`triples-out.txt`, `dessins.py`/`dessins-out.txt` in this folder (sympy 1.14; under 5 s each).
