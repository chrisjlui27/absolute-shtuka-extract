# Linking the global and local Kodaira–Spencer classes of the Frey curve

Dec 26 2026. Thread "Link global and local Kodaira–Spencer classes" (big project (c) of `research/l-functions-motives/memo.md` §6.4).
Marks: **[L]** literature, **[C]** computed here (scripts in this folder), **[R]** reasoning.

The two objects:
- **Global class.** The adjoint Selmer group of the Frey curve E = E_{a,b,c}, i.e. the tangent space of its Galois deformations. For each coefficient prime ℓ it is Sel_ℓ = H¹_f(ℚ, Ad⁰ρ̄_{E,ℓ}), and its total size is the congruence module η_f ≈ deg φ_E. abc ⇔ η ≤ N^{2+ε} (l-functions-motives memo).
- **Local classes** (shtuka-gaps memo §3). At each prime ℓ, the obstruction to lifting Frobenius mod ℓ² on (ℙ¹, {0, 1, ∞}) compatibly with the legs. Its value at λ is the entropy mod ℓ, H_ℓ(λ, 1−λ) = −C_ℓ(λ). At ∞ it is the Shannon entropy. That memo found no global class tying the places together.

## 0. Verdict

**Yes, the link exists, and it is classical. But it does not carry abc.** There are three precise bridges, one per kind of place:

1. **At the place ℓ (the "diagonal": coefficient prime = Frobenius prime).** The base class is split by Dwork's excellent Frobenius lift away from the supersingular points. Its correction term has a closed form in terms of the entropy C_ℓ and the Hasse polynomial (§1, new as an explicit formula, verified). The curve's own arithmetic KS class is the canonical-lift defect Θ_ℓ(E) = −δ_ℓ(λ) + λ·H_ℓ(λ,1−λ) + (term vanishing at the legs). It is a vector in the local condition at ℓ of Sel_ℓ [L+C].
2. **Global, for a fixed ℓ.** Poitou–Tate duality is the "product formula" for these classes. Local classes at {ℓ} ∪ {q | N} come from a global class exactly when they pair to zero with the dual Selmer group. So the reciprocity laws among local KS classes are indexed by the dual Selmer group, which vanishes unless ℓ | η [L]. On Frey curves, the canonical-lift primes are independent of the congruence primes (1 coincidence in 31, chance level) and of the entropy zeros (0 of 31) [C].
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

## 3. Bridge at the legs: Tamagawa exponents [L+C]

At q ∥ N (multiplicative), the local "KS datum" is the Tate parameter, of order v_q(Δ_min) = 2v_q(abc) (minus 8 at 2 for the normalised Frey model). Buium's δ at the colliding coordinate has order v − 1 there (Mason's local law; shtuka-gaps §3).
- If ℓ | v_q(Δ), then ρ̄_ℓ is unramified at q. Kim–Ota (arXiv 1905.02926, Thm 1.1) show the congruence ideal satisfies ord_λ η_f(N) = ord_λ η_f(N⁺,N⁻) + Σ_{q|N⁻} t_f(q), with t_f(q) the largest t for which ρ mod λ^t is unramified at q, = v_ℓ(v_q(Δ)) here [L]. (Their hypotheses (1)–(6) are not all checked for Frey curves; we use the formula as a prediction.)
- Test (`ribet.py`, `legshare.py`, outputs): over 37 Frey curves (N < 250,000), every predicted ℓ-part (ℓ ≥ 5, ρ̄_ℓ irreducible, q ∥ N) divides deg φ: **14/14**. This includes two places at once (2 + 3¹⁰·109 = 23⁵: t = 1 at q = 3 and q = 23, v_5(deg) = 3 ≥ 2).
- Size: the legs' share Σ t(q) log ℓ / log deg is at most 0.249, with mean 0.057, even on these prime-power families. In general it is ≤ Σ_q log v_q(Δ) ≤ ω(abc)·log(2 log c), which is o(log N). **The legs feed the global class only at log log scale.** abc's content (log c vs log rad) is not in these terms.

## 4. What this settles, and what is left

- The shtuka-gaps "no global assembly" blocker is confirmed from the Galois side, with a sharper reason. The global object that ties the places together exists: Poitou–Tate for each ℓ, and across ℓ the integer η = ∏ ℓ^{ord_ℓ η} ↔ L(1, Ad)/Ω by Bloch–Kato. But its **size** is assembled from order-0 data (Euler factors L_v(Ad, 1), which need E mod v) and the archimedean period. The finite Frobenius-lift classes are order-1 data, invisible to |Sel| except at ℓ | η.
- Consequence for the Definition: a "global KS class" whose degree bounds abc cannot be the Galois-deformation tangent space with its finite local classes. The only KS datum that carries the size is the metrized one at ∞: Petersson ‖f‖² = the Hodge metric on ω^{⊗2} ≅ Ω¹(log cusps). That returns to the L(Sym²E, 1) lower bound (big project (a)). This is consistent with track 44 and memo §6.3: a Mason-grade global derivative over ℤ would be equivalent to abc.
- New and checkable: the closed form of Dwork's lift mod ℓ² (§1) and the Padé identity C_ℓH_ℓ + R_ℓ = (λ−1)^ℓ T_ℓ. Both are verified for ℓ < 400 (identity) and ℓ ≤ 13 (against q-expansions), but not proved. A proof would likely go through Dwork's congruences for ₂F₁(½,½;1;λ). Not formalised in Lean.
- Open: (i) prove the Padé identity; (ii) compute Sel* at a congruence prime ℓ | η with good ordinary reduction and test the Poitou–Tate constraint on Θ_ℓ directly. This needs the congruent form g and its own Θ_ℓ. With current data it is possible only for ℓ = 5, 7, 11, 17, 31, 3863 on the curves above.

## Reproduce
`python3 dwork_lift.py p [D]` (q-expansion lift); `python3 splitcheck.py`; `python3 theta.py` (closed form, CM test); `python3 frey_ks.py 3000`; `python3 ribet.py`; `python3 legshare.py`. Needs `pip install cypari2`. Outputs: `*-out.txt`.
