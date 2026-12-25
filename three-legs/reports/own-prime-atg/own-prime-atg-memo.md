# ATG at the own prime: building the theory past the sources

*Dec 25 2026. Thread "Build out ATG theory at the own prime" (one of three parallel ATG threads; the siblings cover what ATG is used for and what the literature has). Builds on `three-leg-clause/` (PR 45), `tensor-vs-filtration/` (PR 48), `extremal-mi-atg/` (PR 43), `bounded-cost-carry/` (PR 49), `padic-spectral-points/` (track 51) and `zl-grading-clause/`. Labels: **(Lean)** compiled, **(hand)** proof written here, **(numerics)** script in this folder, **(lit)** from a paper, **(reading)** interpretation, **(conj)** conjecture.*

## Results in one paragraph

**(1)** The two readings of the own-prime addition tensor, R1 (ATG tensor value) and R2 (three-point filtration count), are **both functions of one object**: the Jordan type λ(N) of ℓ = x + y on A_N ⊗ A_N over F_p (modular Clebsch–Gordan of V_N ⊗ V_N). R2 is its truncated length Σ min(λᵢ, N). R1 is its Benson–Carlson datum: the block q of R1 is the p-part of gcd(λ), and λ(mq) is q copies of the q-fold inflation of λ(m). That is the precise relation PR 48 was missing. **(2)** Over ℤ_ℓ the natural ≥ 3-site functional is a **valued support functional** V(T; ε): Strassen's upper support functional with a Gibbs tilt ε^{v} by the ℓ-adic valuation of the entries. It is ⊗-submultiplicative, equals the two-site spectrum Σ ε^{vᵢ} on matrices (which is exactly the full asymptotic spectrum of ℤ_ℓ-matrices, ε ∈ [0, 1]), and on the addition tensor of ℤ/ℓ^k it interpolates log θ_q (ε = 0) to log q (ε = 1). Two features are new. It is **frozen** at the residue value log θ_q for all ε ≤ ε_c ≈ 0.58–0.80, and its **slope at the generic end is at least 1/2 for every ℓ and k**, with tested bases giving 1/2, 0.875, 1.125, 1.281, 1.375 at ℓ = 2, k = 1…5 (growth slowing). The release's layered form (sInfLog) is a second formulation; it has no frozen phase. Both are carried. **(3)** Across places the functionals assemble with log ℓ weights only through the absolute-value normalisation ε_ℓ = ℓ^(−s). On scalars the s-derivative at 0 is log n (the height, product formula). On the addition tensor of ℤ/N it is Σ_{ℓ | N} σ_ℓ(v_ℓ N)·log ℓ with σ ≥ 1/2. **If the slope saturates in k (conjecture S), this is a radical-shaped quantity with log p weights**, between ½ log rad N and C·log rad N. That is the first place on the ATG side where log p meets a reduced quantity. At the natural normalisation s = 1 the functional is frozen and counts primes, as before.

## 1. The addition tensor of ℤ/N at its own prime, systematically

**Setup.** N = m·q, q = p^{v_p N}. Over F̄_p, F_p[ℤ/N] ≅ F_p^m ⊗ A_q with A_q = F_p[Y]/(Y^q). The addition tensor is ⟨m⟩ ⊗ T_q, T_q the structure tensor of A_q. (Lean, PR 45.)

**1.1 The two limits of A_q (from PR 48, restated).** R1 = log m + log θ_q: tensor-power limit (Chernoff count of A_q^{⊗n} at one third of top degree). R2: Frobenius-power limit, Han's gap δ_p(N, N, N) of x^N, y^N, (x+y)^N, colength (3N² + δ²)/4.

**1.2 Theorem (Jordan bridge).** Let λ(N) be the Jordan type of ℓ = x + y on A_N ⊗ A_N = F_p[x, y]/(x^N, y^N).
- (a) R2: colength = Σᵢ min(λᵢ, N), so δ² = 4Σ min(λᵢ, N) − 3N².
- (b) Inflation: λ(mq) = q copies of (q·λ(m)), for every m.
- (c) R1: q = p-part of gcd(λ(N)), so R1 = log(N/q) + log θ_q is a function of λ(N).

*Proof.* (a) dim A/(ℓ^N) = Σ min(λᵢ, N) for any nilpotent with Jordan type λ. (b) Change variables to (x, ℓ). In characteristic p, (ℓ − x)^{mq} = (ℓ^q − x^q)^m **(Lean `bridge_identity`)**. So A = F[x, ℓ]/(x^{mq}, (ℓ^q − x^q)^m) is free of rank q over R = F[X, ℓ]/(X^m, (ℓ^q − X)^m), X = x^q, with basis 1, x, …, x^{q−1}. R is the base change of R₀ = F[X, L]/(X^m, (L − X)^m) along L ↦ ℓ^q, and F[ℓ] is free over F[ℓ^q] of rank q, so an L-block of size s becomes an ℓ-block of size qs. R₀ with L acting is A_m ⊗ A_m with x + y acting, Jordan type λ(m). (c) By (b), every block of λ(mq) is divisible by q. With p ∤ m, V_m is indecomposable of dimension prime to p, so V_m ⊗ V_m* = V_m ⊗ V_m has the trivial module as a summand **(lit: Benson–Carlson 1986)**, a block of size 1. So the gcd of λ(m) is prime to p. ∎

Numerics (`jordan.py`, `jordan-out.txt`): p ∈ {2, 3, 5, 7}, N ≤ 18. (a), (b), (c) hold in all 72 cases, the gaps agree with PR 48 (e.g. (p, N) = (2, 7): λ = [8⁶, 1], gap 5), and the number of blocks is always N.

**Reading.** The two readings take different functionals of one Green-ring element V_N ⊗ V_N. R1 sees only the projective-ness datum (Benson–Carlson: how much of V_N ⊗ V_N is induced from the q-block), so it is a *support* quantity in p. R2 sees the truncated length, which depends on how close N is to a power of p, so it mixes in size. This explains both discrepancies of PR 48 in one line: they are two different functions of λ.

**1.3 Divided powers and carries (hand, classical pieces).** F_p[(ℤ/p)^k] ≅ A_p^{⊗k} ≅ the divided-power truncation Γ_{<p^k}, whose multiplication tensor in the γ-basis has support {i + j = l with no carries in base p} (Kummer: v_p binom(i+j, i) = number of carries). F_p[ℤ/p^k] = A_{p^k} has the full triangle {i + j = l < p^k}. So **the carries are exactly the support difference between the two ways of writing an abelian p-group of order p^k**, and the spectral saving k·D_p − D_{p^k} > 0 (PR 45) is the value of that difference. Clause 5's carry C_p and clause 7's deficit are one object read twice.

## 2. The ≥ 3-site per-prime functional over ℤ_ℓ

**2.1 Semiring.** 𝒮_ℓ = tensors over ℤ_ℓ (free modules of finite rank), ⊕, ⊗, preorder: S ≤ T iff S = (A ⊗ B ⊗ C)·T with ℤ_ℓ-linear A, B, C. Strassen's conditions hold (⟨r⟩ ≤ T ≤ ⟨#terms⟩), so the asymptotic spectrum Δ(𝒮_ℓ) exists and the duality theorem applies **(lit: Strassen 1988; Zuiddam, Fritz)**. Base change to ℚ_ℓ and to F_ℓ are monotone semiring maps, so Δ(ℚ_ℓ) and Δ(F_ℓ) pull back into Δ(𝒮_ℓ).

**2.2 Theorem (two sites).** On ℤ_ℓ-matrices the asymptotic spectrum is exactly {F_ε : ε ∈ [0, 1]}, F_ε(M) = Σ ε^{vᵢ} over the Smith exponents vᵢ of M.
*Proof (hand).* Smith form: M ~ ⊕ᵢ (ℓ^{vᵢ}) as 1 × 1 matrices, both ways. A spectral point F is additive and multiplicative, so F(M) = Σ F(ℓ)^{vᵢ}. Monotonicity with (ℓ) ≤ (1) gives ε := F(ℓ) ∈ [0, 1]. Conversely each F_ε is monotone (Smith exponents of PMQ dominate those of M entrywise after sorting), multiplicative (exponents of M ⊗ M′ are vᵢ + wⱼ), additive and normalised. ∎ ε = 1 is the ℚ_ℓ rank, ε = 0 is the rank mod ℓ. This is the track-51 segment. Its Legendre transform in log ε is the "precision curve" of Yan–Gan arXiv 2612.27001 at two legs (lit, per the sibling survey; I have not read the paper).

**2.3 Definition (valued support functional).** For θ in the simplex and ε ∈ [0, 1],

  V_θ(T; ε) = min over bases g ∈ GL(ℤ_ℓ)³ of max over laws P on supp(g·T) of [ Σ θᵢ H(Pᵢ) + log ε · E_P v(g·T) ],

with v the ℓ-adic valuation of the entry. Here ε = 1 is Strassen's ζ^θ over ℤ_ℓ-bases, and ε = 0 is ζ^θ of the reduction mod ℓ (GL(ℤ_ℓ) → GL(F_ℓ) is onto). Proved facts **(hand)**:
- On matrices with θ = (½, ½) the inner max at a Smith basis is Gibbs: max_P [H(P) + log ε E v] = log Σ ε^{vᵢ}. So V restricts to the spectrum of 2.2.
- ⊗-submultiplicative: in product bases the supports and valuations add, H is subadditive and E v is additive.
- Scaling: V(ℓT; ε) = V(T; ε) + log ε (the track-51 identity ψ(ℓT) = ψ(T) − 1 in this normalisation).
- Monotone and continuous in ε. Valuations are locally constant on the compact GL(ℤ_ℓ)³, so the min is over finitely many smooth functions.
**(conj)** Monotone under ℤ_ℓ-restriction, so an upper functional. The regularisation Ṽ = lim (1/n) V(T^{⊗n}) is then multiplicative on powers. **(conj)** Ṽ is a point of Δ(𝒮_ℓ) on the subsemiring of tensors that are tight in some ℤ_ℓ-basis with valuations given by a potential v = α(i) + β(j) + γ(l). There the valuation is a rescaling and Strassen's tight-support argument goes through.

**2.4 Second formulation (release sInfLog, layered).** L(T; ε) = inf over Laurent lifts T = Σ_m ℓ^m T_m of log Σ_m ε^m e^{φ(T_m)}. Since T is a restriction of ⊕_m ℓ^m T_m, V ≤ L whenever φ dominates V(·; ε) on the layers **(hand)**. The two agree on matrices. They differ on the addition tensor (`layered-out.txt`): in the Y-basis L rises linearly from ε = 0 with no frozen phase, while V is frozen. Both are carried. V is the one with a phase transition and a generic-end slope. L is the one in Alpöge's source.

**2.5 The addition tensor of ℤ/ℓ^k over ℤ_ℓ.** Bases: group basis g^i (all entries 1); Y-basis Y^i, Y = g − 1, unimodular over ℤ_ℓ; digit basis ∏ⱼ (g^{ℓ^j} − 1)^{aⱼ} (Witt-like, also unimodular).
- **Residue end (Lean + lit).** In the Y-basis the unit entries are exactly the triangle i + j = l < q **(Lean `tri_eq`, `wrap_map_eq_zero`)**, so V(0) = log θ_q (tight, Strassen any field).
- **Generic end (hand).** V(1) = log q: the value is ≤ log dim, and ≥ the value over ℚ̄_ℓ, which is ⟨q⟩.
- **Frozen phase (numerics, and a theorem given the numerics).** V(ε) = log θ_q exactly for ε ≤ ε_c, because log θ_q ≤ V(ε) ≤ f_Y(ε) and f_Y is flat there. ε_c ≈ 0.80, 0.76, 0.73, 0.72 (ℓ = 2, k = 1…4), 0.71, 0.66 (ℓ = 3), 0.63, 0.58 (ℓ = 5), 0.59 (ℓ = 7) (`freeze-out.txt`). Near the residue end, the ℓ-adic structure of the relation costs nothing.
- **Slope at the generic end (hand + Lean step).** Let σ = −dV/d log ε at ε = 1⁻. Then σ ≥ c_B for every basis B with f_B(1) = log q, where c_B = min E_P v over laws with uniform marginals. **Proposition: in the Y-basis every entry satisfies v ≥ d/(q − 1), d = i + j − l.** Each reduction step Y^d ↦ −Σ binom(q, i) Y^{d−q+i} lowers degree by at most q − 1 and multiplies by a multiple of ℓ. Uniform marginals give E d = (q − 1)/2, so **σ ≥ 1/2 for every ℓ and k** **(averaging step Lean `slope_ge_half`; the valuation bound checked on every entry for q ≤ 25, `freeze-out.txt`)**. Lower bounds from tested bases (`valued-out.txt`, `bases-out.txt`, `digit_more-out.txt`; the digit basis is the best one found, and 360 random unipotent perturbations never beat the Y-basis):

| ℓ \ k | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| 2 | 0.5 | 0.875 | 1.125 | 1.281 | 1.375 |
| 3 | 0.5 | 0.778 | 0.907 | | |
| 5 | 0.5 | 0.680 | | | |
| 7 | 0.5 | | | | |

At ℓ = 2 the increments are 0.375, 0.25, 0.156, 0.094, shrinking by about 0.6 each time, which extrapolates to about 1.5. **Upper bound on σ: none proved.** The Fourier restriction over ℤ_ℓ[ζ_q] gives only σ ≲ k.

**(conj S, saturation)** sup_k σ_ℓ(k) < ∞, ideally ≤ C uniformly in ℓ. **(conj H, the alternative)** σ_ℓ(k) grows without bound, like the expected carry count k/2. Both stay live. The numerics favour S, but they are lower bounds only.

**Why σ(1) = 1/2 is worth flagging (reading).** At k = 1 the slope is exactly 1/2 in the Y-basis for every ℓ. OpenAI's Dec 14 papers price a first-order (multiplicity-one) condition at "valuation −1/2" (EMW) and "deduct half the overlap" between Frobenius-related conditions (ASH), per the sibling memo `atg-uses/` (not re-verified here). Our project's "half at the first carry" (clauses 4/5) is the same number. Three appearances of 1/2 at first order. A comparison thread could test whether they are one lemma.

## 3. Assembly across places, and where log p can enter

**3.1 The global functional.** For a ℤ-tensor T set
  Φ_s(T) = Σ_ℓ [ V_ℓ(T; ℓ^{−s}) − V_ℓ(T; 1) ],
using ε_ℓ = |ℓ|_ℓ^s, the product-formula normalisation. The sum is finite: at ℓ ∤ N the addition tensor of ℤ/N is étale and V_ℓ ≡ log N (flat; Lean PR 45 separability). Primes are orthogonal: CRT gives T_{ℤ/N} = ⊗_ℓ T_{ℤ/ℓ^{k_ℓ}} with every other factor flat at ℓ (Lean PR 43 Pythagoras).

**3.2 What it computes (hand).**
- Scalars (1 × 1 × 1 tensor n): V_ℓ = v_ℓ(n)·log ε, so −Φ′_0(n) = Σ v_ℓ(n) log ℓ = log n. This is the height. By the product formula it equals the archimedean log|n|.
- Addition tensor of ℤ/N: −Φ′_0 = Σ_{ℓ | N} σ_ℓ(v_ℓ N)·log ℓ ≥ ½ log rad N. Under conj S it is ≤ C log rad N. The archimedean place sees the unit tensor ⟨N⟩, with no s-dependence. So **the product formula fails by a radical-shaped amount on the relation tensor and holds exactly on scalars**: the height and the radical are read by one functional on two tensors, the number n and the relation (Lui's Dec 17 framing, "number = n and a + b = c, linked").
- At s ≥ s_c (ε_ℓ ≤ ε_c, which already holds for all ℓ at the natural s = 1), Φ_s = −Σ_{ℓ | N} D_{q_ℓ}. It is frozen, counts primes, and has no log p. This matches the extremal-MI verdict (ω(m)·const). **So log p enters only near the generic end s → 0**, through the derivative.

**3.3 Relation to the jet mechanism (reading).** At two sites, the functional of 2.2 on the 1 × 2 jet row (t, ∂t) is ε^{min(v(t), v(∂t))}. With ε = ℓ^{−s} its derivative is OpenAI ASH's d_v. The scalar t gives c_v, and c_v − d_v = log p at p ∤ m, the sibling's v_p(gcd(n, n′)) truncation. So both radical mechanisms are **generic-end slopes of ε-families under ε_ℓ = ℓ^{−s}**. The jet's reduced quantity is exactly 1 per prime (except p | v_p). The three-leg slope's is σ ∈ [1/2, ?).

**3.4 Can the every-prime route reach abc strength? (reading, carried both ways)** abc needs coefficient 1 on log rad, up to o(log rad), against an archimedean cost. The three-leg slope alone gives coefficient ≥ 1/2 and possibly up to ~1.5 at ℓ = 2 for high multiplicity: wrong in both directions, with a k-dependence that has to be absorbed. The jet gives coefficient 1 except at p | v_p, which matches EMW's weak exponent (~0.086) only after their product-formula pricing. Reading A: the every-prime derivative is the right radical but too weakly priced, and Alpöge's single auxiliary prime is what gets full strength. Reading B: a combined functional (jet slope + three-leg slope) is exact at first order. The 1/2 coincidence of 2.5 is the test.

## 4. What each statement gives the Definition (seven clauses)

| Clause | New input | Status |
|---|---|---|
| 7 (a + b = c as three legs) | R1 and R2 are two functionals of one Jordan type λ(N) (Thm 1.2). R2 = truncated length (operative, as before); R1 = Benson–Carlson / gcd datum. Replaces "R1, R2 unrelated" with an exact relation. | hand + Lean identity + numerics 72/72 |
| 5 (carries) | Carries = support difference between A_{p^k} (cyclic) and Γ (elementary), §1.3 | hand / classical |
| 4 (cheapest lift along t = ℓ) | Two formulations: valued V (frozen residue phase, slope ≥ ½) vs layered L (release). Two-site spectrum of ℤ_ℓ-matrices is exactly [0, 1]. Suggest the clause name the valued form, or carry both. | hand, Lean steps, numerics |
| 6 (radical) | New candidate mechanism: rad as the generic-end slope of the relation tensor under ε_ℓ = ℓ^{−s}; coefficient in [½, C] under conj S | conj S open |
| 1 (height datum) | Same derivative on scalars gives the height: height and radical from one functional | hand |

## 5. Open, ranked

1. **Conj S**: bound σ_ℓ(k) above, uniformly in k. This needs a lower bound on V(ε) near ε = 1 (a valued *lower* support functional). It is the deciding question for whether the radical enters here.
2. Monotonicity of V under ℤ_ℓ-restriction (makes V an upper functional), and the tight-potential spectral-point claim.
3. Compare σ(1) = 1/2 with EMW's "r = 1 costs −1/2" and the clause 4/5 half, as one lemma.
4. Lean: the valuation bound v ≥ d/(q − 1) (needs ℓ | binom(ℓ^k, i) plus an induction on modByMonic). Both pieces are routine.
5. ε_c in closed form via the KKT certificate (Thm B of PR 45 gives the dual potentials).

## Files

- `jordan.py` / `jordan-out.txt`, `jordan_check.py` / `jordan_check-out.txt`: Jordan types, gaps, inflation and gcd datum, 72/72 (p ≤ 7, N ≤ 18; < 1 min).
- `valued.py` / `valued-out.txt`: Y-basis tensor, f_Y(ε) curves, LP slope c_Y (~10 min).
- `bases.py` / `bases-out.txt`, `digit_more.py` / `digit_more-out.txt`: digit basis, random unipotent bases (~15 min).
- `freeze.py` / `freeze-out.txt`: valuation bound on all entries, freeze threshold.
- `layered.py` / `layered-out.txt`: layered vs valued formulation.
- Lean: repo `three-legs/src/ThreeLegs/OwnPrime.lean` (`cycRel_monic`, `cycRel_map`, `wrap_map_eq_zero`, `tri_eq`, `slope_ge_half`, `bridge_identity`), Mathlib v4.36.0, 18,260 jobs, std axioms only, no sorry.
