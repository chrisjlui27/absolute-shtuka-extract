# Linking the global and local Kodaira–Spencer classes of the Frey curve

Dec 26 2026. Thread "Link global and local Kodaira–Spencer classes" (big project (c) of `research/l-functions-motives/memo.md` §6.4).
Marks: **[L]** literature, **[C]** computed here (scripts in this folder), **[R]** reasoning.

The two objects:
- **Global class.** The adjoint Selmer group of the Frey curve E = E_{a,b,c}, i.e. the tangent space of its Galois deformations. For each coefficient prime ℓ it is Sel_ℓ = H¹_f(ℚ, Ad⁰ρ̄_{E,ℓ}), and its total size is the congruence module η_f ≈ deg φ_E. abc ⇔ η ≤ N^{2+ε} (l-functions-motives memo).
- **Local classes** (shtuka-gaps memo §3). At each prime ℓ, the obstruction to lifting Frobenius mod ℓ² on (ℙ¹, {0, 1, ∞}) compatibly with the legs. Its value at λ is the entropy mod ℓ, H_ℓ(λ, 1−λ) = −C_ℓ(λ). At ∞ it is the Shannon entropy. That memo found no global class tying the places together.

## 0. Verdict

**Yes, the link exists, and it is classical. But it does not carry abc.** There are three precise bridges, one per kind of place:

1. **At the place ℓ (the "diagonal": coefficient prime = Frobenius prime).** The base class is split by Dwork's excellent Frobenius lift away from the supersingular points. Its correction term has a closed form in terms of the entropy C_ℓ and the Hasse polynomial (§1, new as an explicit formula, verified). The curve's own arithmetic KS class is the canonical-lift defect Θ_ℓ(E) = −δ_ℓ(λ) + λ·H_ℓ(λ,1−λ) + (term vanishing at the legs). It is a vector in the local condition at ℓ of Sel_ℓ [L+C].
2. **Global, for a fixed ℓ.** Poitou–Tate duality is the "product formula" for these classes. The obstruction to moving E mod ℓ² to a global lift that is canonical at ℓ is the image of Θ_ℓ(E) in coker(Sel_ℓ → L_ℓ), and this cokernel is Poitou–Tate dual to (dual Selmer relaxed at ℓ)/(dual Selmer) [L]. *(Corrected Dec 26 evening. The first version said "indexed by the dual Selmer group, which vanishes unless ℓ | η". That is the wrong group, see §2.)* For ℓ ∤ η, Sel_ℓ = 0 and E's lift is rigid. At the four congruence primes tested (§2.1), Sel_ℓ reaches the local line L_ℓ, so no law binds Θ there [C]. On Frey curves, the canonical-lift primes are independent of the congruence primes (1 coincidence in 31, chance level) and of the entropy zeros (0 of 31) [C].
2′. **The vanishing of the local class is a global property (§2.2).** Θ_ℓ(E) = 0 ⟺ ρ̄_{E,ℓ} is split (tamely ramified) at ℓ (Serre–Tate) ⟺ a companion form of weight ℓ−1 exists (Gross; Coleman–Voloch, "Companion forms and Kodaira–Spencer theory"). Checked at ℓ = 5 on 9 Frey curves: 4/4 canonical curves have a companion and 5/5 non-canonical ones do not [L+C]. So the local KS class at ℓ has a global meaning, one prime at a time, but nothing that bounds sizes.
3. **At the legs q | abc.** The local data (Tate parameter, order v_q(Δ) = 2v_q(abc) up to 2-adic shifts) enters the global class through Tamagawa exponents t(q) = v_ℓ(v_q(Δ)). Kim–Ota: ord_ℓ η(N) = ord_ℓ η(N⁺,N⁻) + Σ t(q) [L]. Every predicted ℓ-part divides deg φ: 14/14 on 37 Frey curves [C]. But these terms total ≤ Σ_q log v_q(Δ) = O(ω(abc)·log log c). They are at most 25% of log deg in the examples (mean 6%) and tend to 0 in share [C].

**What carries the size:** The abc-sized part of η is the "new/quaternionic" term η(N⁺,N⁻). By Bloch–Kato for the adjoint (Diamond–Flach–Guo) this is L(1, Ad f)/Ω up to Tamagawa terms. Its local Euler factors use only **order-0 data** (E mod v, i.e. a_v), plus the Petersson norm at ∞. The finite local KS classes are **order-1 data** (E mod v²). They enter the size of the Selmer group only through the pairing at ℓ | η. So "the local class at a generic prime controls the global one" is **false in this form**. Θ_ℓ(E) can be anything without changing |Sel_ℓ|.

The one place where a KS class does carry the size is ∞. There, ‖f‖² is the Hodge (Petersson) metric on the KS isomorphism ω^{⊗2} ≅ Ω¹(log cusps), and the missing input is the lower bound for L(Sym²E,1) from memo §6.1. This sharpens the conclusion of the l-functions-motives memo and of shtuka-gaps §3: the global assembly that abc needs is archimedean/automorphic, not a sum of finite Frobenius-lift classes.

## 1. Bridge at ℓ: Dwork's lift splits the base class [C, new closed form]

Let H_ℓ(λ) = Σ_i C((ℓ−1)/2, i)² λ^i be the Hasse (Deuring) polynomial, and C_ℓ(λ) = ((1−λ)^ℓ + λ^ℓ − 1)/ℓ the Witt carry (−C_ℓ = entropy mod ℓ).

**Fact (verified).** The Deligne–Dwork excellent lift φ on the Legendre line (φ(λ)(q) = λ(q^ℓ), the canonical-subgroup quotient) satisfies, mod ℓ²,

  φ(λ) ≡ λ^ℓ + ℓ · λ^ℓ R_ℓ(λ) / H_ℓ(λ),  where R_ℓ = −(C_ℓ · H_ℓ mod (λ−1)^ℓ),  deg R_ℓ ≤ (ℓ−1)/2.

- Computed from the q-expansion (λ = 16 s ∏((1+s^{2n})/(1+s^{2n−1}))^8, s = q^{1/2}, reversed, composed with s ↦ s^ℓ) for ℓ = 3, 5, 7, 11, 13. Each time the correction is P/H with a **simple** pole at each supersingular point, and P = λ^ℓ R_ℓ matches the closed form coefficient for coefficient (`dwork_lift.py`, `dwork_g_p*.json`, `theta.py`).
- The log conditions hold exactly: ord_0 P = ℓ (leg 0), deg P − deg H = ℓ (leg ∞), ord_{λ=1}(P + C_ℓ H) = ℓ (leg 1) for all five primes (`splitcheck.py`). So the lift respects all three legs, and the cocycle C_ℓ of the shtuka-gaps memo is a coboundary on ℙ¹ − {supersingular}. The class lives on the supersingular points.
- Degree check: the remainder of C_ℓ·H_ℓ (degree (3ℓ−3)/2) mod (λ−1)^ℓ has degree ≤ (ℓ−1)/2 for every prime 3 ≤ ℓ < 400. This is a Padé-type identity: C_ℓ H_ℓ + R_ℓ = (λ−1)^ℓ T_ℓ in 𝔽_ℓ[λ], with deg R_ℓ, deg T_ℓ ≤ (ℓ−1)/2. That is, the entropy times the Hasse invariant is a Padé approximant at the leg 1. We have not seen this stated in the literature. It plausibly follows from the Dwork–Katz theory of excellent lifts.

**Theorem (proved Dec 26; elementary, not found in the literature).** Let ℓ be an odd prime, m = (ℓ−1)/2, h_i = C(m,i)², H = Σ h_i λ^i, L(λ) = Σ_{r=1}^{ℓ−1} λ^r/r (so C_ℓ ≡ −L mod ℓ). In 𝔽_ℓ[λ]/((λ−1)^ℓ) = 𝔽_ℓ[λ]/(λ^ℓ − 1), the product L·H reduces to a polynomial of degree ≤ m.

*Proof.* Reducing mod λ^ℓ − 1 folds exponents mod ℓ. For m+1 ≤ k ≤ ℓ−1, the only products λ^r·λ^i (1 ≤ r ≤ ℓ−1, 0 ≤ i ≤ m) landing on λ^k have r + i = k exactly, since r + i = k + ℓ would need r > ℓ−1. So the coefficient of λ^k is Σ_{i=0}^m h_i/(k−i), with every k−i in [1, ℓ−1]. Consider F(x) = −m!²·∏_{j=1}^m (x+j) / ∏_{i=0}^m (x−i). The numerator has degree m < m+1, so F = Σ_i ρ_i/(x−i) with ρ_i = −m!²·[(i+m)!/i!] / [i!·(−1)^{m−i}(m−i)!]. Wilson's reflection a!(ℓ−1−a)! ≡ (−1)^{a+1} with a = m+i (so ℓ−1−a = m−i) gives (i+m)! ≡ (−1)^{m+i+1}/(m−i)!. Hence ρ_i = m!²/(i!(m−i)!)² = h_i. So Σ_i h_i/(x−i) = F(x), which vanishes at x = −1, …, −m, i.e. at k = ℓ−1, …, m+1. ∎

*Corollaries.* (i) R_ℓ := L·H mod (λ−1)^ℓ has degree ≤ m, and λ^ℓ(1 + ℓR_ℓ/H) is a log Frobenius lift mod ℓ² of (ℙ¹ − {supersingular}, {0, 1, ∞}) with simple poles at the m supersingular points. (ii) It is the **unique** such lift. Poles ⇒ g = P/H. Leg 0 ⇒ λ^ℓ | P. Leg ∞ ⇒ P = λ^ℓQ with deg Q ≤ m. Leg 1, using λ^ℓ ≡ 1 mod (λ−1)^ℓ, ⇒ Q ≡ −C_ℓH mod (λ−1)^ℓ, which fixes Q since deg Q < ℓ. (iii) The residues of R_ℓ/H at the supersingular points are the local KS class of shtuka-gaps §3. They cannot all vanish, because Lean's `no_log_frobenius_lift` rules out a lift on all of ℙ¹.
*Identification with Dwork's lift.* The excellent lift has denominators that are powers of the Hasse invariant (Deligne's theorem as recalled by Beukers–Vlasenko, Dwork crystals III, arXiv 2105.14841, §8; Def. 7.14 gives it abstractly as q^σ = γ^{p−1}q^p, with no explicit mod-p² formula). Simple poles, and hence equality with the closed form, are verified from q-expansions for every prime ℓ ≤ 37 (`series_vs_closed.py`, match through degree 4ℓ+9). A general proof that the excellent lift has simple poles mod ℓ² is still open. Literature: Beukers–Vlasenko and Dupuy (arXiv 1403.2025) describe the lift and the classes abstractly. We found no explicit closed form. The partial-fraction identity is elementary and may be folklore.

**Curve's arithmetic KS class.** For λ ∈ ℤ_ℓ with ordinary reduction, Θ_ℓ(λ) := (φ(λ) − λ)/ℓ mod ℓ is the defect of E_λ mod ℓ² from the canonical lift. In tangent coordinates at the canonical lift, it is E_λ mod ℓ² read as a vector in T = ω^{−2} ⊗ 𝔽_ℓ. Explicitly:

  Θ_ℓ(λ) = −δ_ℓ(λ) + λ R_ℓ(λ)/H_ℓ(λ) = −δ_ℓ(λ) + λ·H_ℓ(λ, 1−λ) + λ(λ−1) T_ℓ(λ)/H_ℓ(λ)   (mod ℓ),

with δ_ℓ(λ) = (λ − λ^ℓ)/ℓ Buium's derivation. So the curve's class is "Buium's derivative of λ + λ·(entropy) + a term that vanishes at the legs". The order-1 part (δλ, depends on λ mod ℓ²) is the curve-specific information. The entropy part depends only on λ mod ℓ.
- Check: CM points are canonical lifts. Θ_ℓ(−1) = Θ_ℓ(2) = 0 for all 37 primes ℓ ≡ 1 mod 4 below 400 (j = 1728). Non-CM λ = 3, 5, −2 have sparse zeros (5: ℓ = 43, 179) [C].
- Check: S₃ symmetry Θ_ℓ(1−λ) = −Θ_ℓ(λ), at every ℓ for all 20 Frey curves [C].
- Literature: Buium's f¹ (arithmetic KS of an elliptic curve) vanishes iff the Serre–Tate parameter is 1, i.e. canonical lift (Pandit–Saha arXiv 2302.08792). Dupuy (arXiv 1403.2025, Rem. 1.7, citing Buium 1995): DI(A) = F*KS([δ t(A) mod p]^{1/p}), where t is the Serre–Tate/moduli coordinate. That is exactly "δ of the moduli coordinate measured from the canonical lift", which is our Θ [L].
- **Identification with the Selmer local condition [L+R].** For ℓ ≥ 3 of good reduction, the Fontaine–Laffaille/flat local condition is L_ℓ = H¹_f(ℚ_ℓ, Ad⁰ρ̄). Via the Bloch–Kato exponential and Grothendieck–Messing/Serre–Tate, it is D_dR(Ad⁰)/Fil⁰ = Hom(ω, ω^{−1}) = ω^{−2}, the same line that the Legendre KS isomorphism ω^{⊗2} ≅ Ω¹(log{0,1,∞}) identifies with the log tangent of the base. So Θ_ℓ(E) ∈ L_ℓ (canonical lift = origin). This is the precise sense in which the shtuka-gaps local class sits inside the Galois tangent space: as the local condition at the **diagonal place** v = ℓ of the ℓ-adic Selmer group.

## 2. Global for fixed ℓ: Poitou–Tate is the reciprocity law [L+C]

For S = {ℓ} ∪ {q | N} ∪ {∞}, Poitou–Tate gives that the image of H¹(ℚ_S/ℚ, Ad⁰ρ̄) in ⊕_{v∈S} H¹(ℚ_v, Ad⁰ρ̄) is the exact annihilator, under Σ_v (local Tate pairings), of the image of H¹(ℚ_S/ℚ, Ad⁰ρ̄(1)). Consequences:
- The local classes (Θ_ℓ at ℓ, Tate-parameter classes at q) satisfy one linear reciprocity law Σ_v ⟨ξ_v, η_v⟩ = 0 for each η in the dual Selmer group. **This is the "global class tying the places together" the shtuka-gaps memo lacked.** It is a family of reciprocity laws of size |Sel*|, not one product formula.
- Concretely: E mod ℓ² can be moved to a global lift of ρ̄ that is canonical at ℓ and has the same types at q | N iff Θ_ℓ(E) pairs to zero with Sel*. For ℓ ∤ η (no congruence) the dual Selmer group vanishes (R = T, Wiles), and Θ_ℓ(E) is unconstrained.
- Data (`frey_ks.py`, `frey_ks-out.txt`, 20 Frey curves, good ordinary 5 ≤ ℓ < 3000): canonical-lift primes (Θ_ℓ = 0): 31 total, mean 1.55 per curve against Σ1/ℓ = 1.51 (random model). Entropy zeros (c^ℓ ≡ a^ℓ + b^ℓ mod ℓ²): 44 total, with the small-prime excess at 7 and 13 already seen in shtuka-gaps. **Overlap 0.** Canonical-lift primes among congruence primes (ℓ | deg φ): **1** (ℓ = 5 for 1 + 512 = 513), consistent with chance. The local order-1 data is statistically independent of the global class.

### 2.0 Correction to the first version of this section
The bullet "Θ_ℓ(E) can be moved to a canonical global lift iff it pairs to zero with Sel*" used the wrong group. Global lifts of ρ̄ with fixed types form a torsor under Sel_ℓ. The canonical-at-ℓ lift exists iff Θ_ℓ(E) ∈ image(Sel_ℓ → L_ℓ). The cokernel of that map is dual to the dual Selmer group relaxed at ℓ, modulo the strict one. For ℓ ∤ η, Sel_ℓ = 0, the cokernel is all of L_ℓ, and E's lift is the only one. So Θ_ℓ(E) is not "unconstrained": it is rigid, and there is no global freedom to move it.

### 2.1 Test at congruence primes [C]
`hecke_tangent.py`: T_m/ℓ acts on the common generalized eigenspace of f's system mod ℓ, in cuspidal plus modular symbols of level N (old and new). Then dim Sel_ℓ = dim m/m² (R = T). The test asks whether n_ℓ = T_ℓ − a_ℓ(f) lies outside m². If so, some Selmer class moves the unit-root character at ℓ, its local class at ℓ is nonzero, and Sel_ℓ → L_ℓ is onto. (L_ℓ is a line when ρ̄|G_ℓ is non-split; see §2.2.)

| triple | N | ℓ | rank T_m/ℓ | dim Sel | n_ℓ ∉ m² | Θ_ℓ(E) |
|---|---|---|---|---|---|---|
| 1+242=243 | 1056 | 5 | 2 | 1 | yes | 1 |
| 1+512=513 | 912 | 5 | 2 | 1 | yes | 0 (canonical) |
| 1+6655=6656 | 1430 | 7 | 3 | 1 | yes | supersingular |
| 1+2047=2048 | 4094 | 7 | 2 | 1 | yes | supersingular |
| controls 1+242 (ℓ=7), 1+512 (ℓ=7), 1+224 (ℓ=11) | | | 1 | 0 | – | – |

At every congruence prime tested, the Selmer group reaches the local line, so no reciprocity law binds Θ_ℓ. Controls (ℓ ∤ deg φ) come out rigid, as they should. (An earlier run with a random-combination eigenspace mixed in other systems. It was replaced by successive restriction.) For 1+512=513 at ℓ = 5, E is canonical mod 25, yet the Selmer class moves away from it. So canonical-ness is not forced globally in either direction.

### 2.2 The vanishing of Θ_ℓ is a companion form [L+C]
For E ordinary at ℓ, Serre–Tate identifies the extension class of ρ̄_{E,ℓ}|G_{ℚ_ℓ^ur} with the Kummer class of the Serre–Tate parameter q mod ℓ-th powers, i.e. with q mod ℓ², i.e. with Θ_ℓ(E). (The twist from the Legendre model is unramified at ℓ, so it does not affect this.) Hence **Θ_ℓ(E) = 0 ⟺ ρ̄_{E,ℓ} is tamely ramified (split) at ℓ** [R]. Gross's tameness criterion (Duke 1990; unchecked compatibilities removed by Coleman–Voloch, "Companion forms and Kodaira–Spencer theory", Invent. Math. 110 (1992)) says: ρ̄_f is split at ℓ ⟺ there is a companion form g of weight ℓ+1−k = ℓ−1 with a_n(g) ≡ n^{ℓ−2}a_n(f) for ℓ ∤ n [L]. Sources say this is settled "in most cases"; we did not pin down the exact k = 2 hypotheses.
Test (`companion2.py`, `companion-out.txt`): ℓ = 5, weight 4, level N, q-expansions to the Sturm bound, integral basis made 5-saturated. Does some g ∈ S₄(Γ₀(N), 𝔽₅) match θ³f at every n with 5 ∤ n?
- Θ₅ = 0: 1+48=49, 1+512=513, 7+9=16, 1+26=27 → companion **exists** (4/4).
- Θ₅ ≠ 0: 1+8=9, 1+63=64, 3+13=16, 17+64=81, 1+242=243 → **no** companion (5/5).
So the local KS class at the diagonal place is globally detected by a mod-ℓ modular form, and the classes at different ℓ are detected by different companion forms. This is a global meaning, but it is one prime at a time and binary. It gives no size and no product formula across ℓ. The frequency of such primes still follows Σ1/ℓ.

## 3. Bridge at the legs: Tamagawa exponents [L+C]

At q ∥ N (multiplicative), the local "KS datum" is the Tate parameter, of order v_q(Δ_min) = 2v_q(abc) (minus 8 at 2 for the normalised Frey model). Buium's δ at the colliding coordinate has order v − 1 there (Mason's local law; shtuka-gaps §3).
- If ℓ | v_q(Δ), then ρ̄_ℓ is unramified at q. Kim–Ota (arXiv 1905.02926, Thm 1.1) show the congruence ideal satisfies ord_λ η_f(N) = ord_λ η_f(N⁺,N⁻) + Σ_{q|N⁻} t_f(q), with t_f(q) the largest t for which ρ mod λ^t is unramified at q, = v_ℓ(v_q(Δ)) here [L]. (Their hypotheses (1)–(6) are not all checked for Frey curves; we use the formula as a prediction.)
- Test (`ribet.py`, `legshare.py`, outputs): over 37 Frey curves (N < 250,000), every predicted ℓ-part (ℓ ≥ 5, ρ̄_ℓ irreducible, q ∥ N) divides deg φ: **14/14**. This includes two places at once (2 + 3¹⁰·109 = 23⁵: t = 1 at q = 3 and q = 23, v_5(deg) = 3 ≥ 2).
- Size: the legs' share Σ t(q) log ℓ / log deg is at most 0.249, with mean 0.057, even on these prime-power families. In general it is ≤ Σ_q log v_q(Δ) ≤ ω(abc)·log(2 log c), which is o(log N). **The legs feed the global class only at log log scale.** abc's content (log c vs log rad) is not in these terms.

## 4. What this settles, and what is left

- The shtuka-gaps "no global assembly" blocker is confirmed from the Galois side, with a sharper reason. The global object that ties the places together exists: Poitou–Tate for each ℓ, and across ℓ the integer η = ∏ ℓ^{ord_ℓ η} ↔ L(1, Ad)/Ω by Bloch–Kato. But its **size** is assembled from order-0 data (Euler factors L_v(Ad, 1), which need E mod v) and the archimedean period. The finite Frobenius-lift classes are order-1 data, invisible to |Sel| except at ℓ | η.
- Consequence for the Definition: a "global KS class" whose degree bounds abc cannot be the Galois-deformation tangent space with its finite local classes. The only KS datum that carries the size is the metrized one at ∞: Petersson ‖f‖² = the Hodge metric on ω^{⊗2} ≅ Ω¹(log cusps). That returns to the L(Sym²E, 1) lower bound (big project (a)). This is consistent with track 44 and memo §6.3: a Mason-grade global derivative over ℤ would be equivalent to abc.
- New: the closed form of the log Frobenius lift mod ℓ² with simple poles at the supersingular points. Its existence and uniqueness are **proved** (§1 theorem, partial fractions + Wilson). It equals Dwork's excellent lift for ℓ ≤ 37 (q-expansions); this is not proved for all ℓ. Not formalised in Lean.
- Follow-ups done (Dec 26 evening): duality at congruence primes (§2.1: no binding law at ℓ | η in 4/4 cases); companion-form meaning of Θ_ℓ = 0 (§2.2: 9/9).
- Open: (i) prove that the excellent lift has simple poles mod ℓ² for all ℓ; (ii) check the k = 2 hypotheses in Coleman–Voloch, and test ℓ ≥ 7 (weight ℓ−1 spaces get large); (iii) the frequency of companion primes for Frey curves vs Σ1/ℓ.

## Reproduce
`python3 dwork_lift.py p [D]` (q-expansion lift); `python3 splitcheck.py`; `python3 series_vs_closed.py 17 19 23 29 31 37`; `python3 hecke_tangent.py a b c l` (cases.txt); `python3 companion2.py 5`; `python3 theta.py` (closed form, CM test); `python3 frey_ks.py 3000`; `python3 ribet.py`; `python3 legshare.py`. Needs `pip install cypari2`. Outputs: `*-out.txt`.
