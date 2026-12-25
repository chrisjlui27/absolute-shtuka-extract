# The a + b = c clause as three legs

*Dec 25 2026. Thread "Write the a + b = c clause as three legs", continuing "Explore extremal mutual information with ATG" (memo `research/extremal-mi-atg/`, PR 43). Labels: **(Lean)** compiled, **(hand)** proof written here, **(numerics)** script in this folder, **(lit)** from a paper I opened, **(source)** read in Alpöge's or Sernau's Lean, **(reading)** my interpretation.*

## Results in one paragraph

The Sakabe–Dogan–Walter paper says what the earlier memo said it says, but only over ℂ, and its CAT(0) space is the symmetric space of GL, not our layer. The candidate "the layer's pairing is the Legendre dual of ATG's H" is **false as an identity**: two pairs with identical entropic data have different ATG values, and ATG's value can stay fixed while the mutual information moves. What is true is an **order** at two legs, s ≤ I ≤ log(1 + χ²) ≤ log rank = H (hand proof, numerics), and a Gibbs/Fenchel duality that lives *inside* ATG (entropy against free energy), with the layer supplying the entropy side as squared leg lengths. At three legs and the own prime the order reverses: the layer's value exceeds ATG's by the deficit D. The relation clause is stated below. Both released models already contain it, in its filtration form: the three legs sit at the points 0, 1, ∞ of P¹ over F̄_p (Alpöge's `frobeniusLimit` on `{0, 1, ∞}` with `a, b, c`; Sernau's pencil E + sD and his absorption order). The numerics are now proofs. The deficit lies in [0.0566, 0.1727), it is within 0.36/N of its limit, and it is paid once per prime with carries and k times without. The algebra behind it is compiled: one Frobenius block of full length at the own prime, separable away from it, and the Witt carry as the obstruction one level up. The clause meets the carries clause through the identity (X − 1)^(p^k) = X^(p^k) − 1 and its failure mod p², and it meets the radical clause at the same three points {0, 1, ∞}. It still counts primes, not log p.

## 1. The source check: Sakabe–Dogan–Walter (lit)

arXiv 2601.21553, "Strassen's support functionals coincide with the quantum functionals", FOCS 2026. I read the TeX source.

- **Theorem 1.1**: for every complex tensor t and every θ, F_θ(t) = ζ^θ(t). Here ζ^θ(t) = min_{g ∈ GL} max_{p ∈ Ω(g·t)} 2^{Σθ_i H(p_i)} (Strassen's upper support functional) and F_θ(t) = max_{p ∈ Δ(t)} 2^{Σθ_i H(p_i)} (quantum functional, max over the entanglement polytope). This settles Strassen's 1991 question over ℂ.
- **General form (Thm 1.3)**: min_{p ∈ Δ(t)} F(p) = max_{g} min_{p ∈ Ω(g·t)} F(p) for any convex symmetric l.s.c. F. The proof is Hirai's Fenchel-type duality (Thm 3.19 of Hirai 2025) on the Hadamard manifold PD(n₁) × … × PD(n_d) of positive definite matrices.

What the earlier memo said is accurate, with two scope notes. (i) **Over ℂ only.** The own-prime case lives over F_p, where the paper says nothing. We do not need it there: the tensor at the own prime is tight (support {i + j + k = N − 1} in one basis), and for such tensors Strassen already proved in 1991 that ζ^θ is a spectral point over any field. (ii) **The CAT(0) space is PD(n), the symmetric space of GL_n(ℂ)**, a different space from Sernau's entropy cone. Both are CAT(0), but nothing in the paper maps one to the other.

## 2. The duality candidate: refuted as stated, replaced by an order and a Gibbs duality

**Common domain.** Sernau's tensors (`Lib/AsymptoticSpectrum/Tensor/Classes.lean`, `WeightedSamples`) are weights on a finite sample space with one *partition* per leg. A family of random variables with its law is exactly such a tensor: the legs are the variables, and the weights are the probabilities. So the layer (which reads partitions) and ATG (which reads tensors) do share a domain, and the question has a precise form.

**Theorem A (two legs; hand proof, numerics).** For variables Z, Z′ with joint matrix P (marginals p, p′),

  s(Z, Z′) ≤ I(Z; Z′) ≤ log(1 + χ²(P ‖ p⊗p′)) ≤ log rank P = H(P),

where s is the layer's pairing and H(P) is the value of any spectral point on the matrix P (on two legs every spectral point is the rank).

*Proof.* s ≤ I is Theorem B of PR 40. I ≤ log(1 + χ²) is Jensen: I = E_P log(P/pp′) ≤ log E_P(P/pp′) = log Σ P²/(pp′). For the last step put Q = D_p^{-1/2} P D_{p′}^{-1/2}. Then 1 + χ² = ‖Q‖²_F = Σσ_i², rank Q = rank P, and the operator norm of Q is 1: Cauchy–Schwarz gives |uᵀQv|² ≤ (Σ u_z²)(Σ v_{z′}²), and the vectors √p, √p′ attain it. So every σ_i ≤ 1 and Σσ_i² ≤ rank P. ∎

Equality throughout holds exactly when every non-zero singular value of Q is 1 (the "frame" pairs: a common part plus conditionally independent noise) and P/pp′ is constant on the support **(reading for the characterisation; the inequality is proved)**. `pair_rank.py` checks the chain on 20,000 random sparse laws (minimum slack −2·10⁻¹⁶).

**Why there is no Legendre identity (numerics, exact).**

| pair | H, H′ | I | log₂(1+χ²) | singular values of Q | log₂ rank |
|---|---|---|---|---|---|
| frame pair (a, b), (b, c) | 2, 2 | 1 | 1 | 1, 1 | 1 |
| carry pair: top two digits of E and E+1 mod 8 | 2, 2 | 1 | 1 | 1, .707, .707 | 1.585 |

The two pairs agree on every entropic quantity, including H, H′, I and χ², but their ATG values differ. So ATG's two-leg value is not a function of the layer's data. Conversely, for the circulant carry pairs ⌊E/b⌋, ⌊(E + t)/b⌋, the rank is full (log rank = H(Z)) for every shift t except b = 2t, while I moves with t (`pair_rank-out.txt`). So the layer's data is not a function of H either. Any identity "pairing = Legendre transform of H" would make one a function of the other. **Refuted.**

**Theorem B (d legs, Gibbs/Fenchel; hand proof of a classical fact).** For a finite support S ⊆ X₁ × … × X_d and weights θ,

  max_{P law on S} Σθ_i H(P_i) = min_{q_1,…,q_d laws} max_{s ∈ S} Σθ_i log(1/q_i(s_i)).

*Proof.* H(P_i) = min_{q_i} E_{P_i}[−log q_i] (cross entropy is minimised at q_i = P_i). The function (P, q) ↦ Σθ_i E_P[−log q_i(s_i)] is linear in P and convex and lower semicontinuous in q. Sion's minimax theorem then exchanges max and min, and the inner max over laws on S of a linear function is attained at a point of S. ∎

With the layer normalised to c = 1, ‖𝓘(X_i)‖² = H(X_i) (PR 34). So the left side is **the largest weighted squared leg length that a law carried by S can have**. Strassen's ζ^θ is the minimum of this over bases. This is the precise form of "free energy against entropy": the dual is a potential (q_i) game, and it lives on the ATG side. The layer contributes only the entropy half.

**What survives of the candidate.** Two readings of "dual", carried:

1. *Duality inside ATG* (entropy ↔ free energy, Gibbs at one place, Hirai/Fenchel over ℂ): **true** (Thm B, SDW).
2. *The layer's pairing against ATG's H*: **false as an identity**. It is an order at two legs, layer ≤ ATG (Thm A), and at three legs and the own prime the order reverses, layer = log N > log θ_N = ATG (§3). The reversal is the content of the relation clause.

## 3. The clause

**Clause 7 (the relation a + b = c, three legs).** Fix a prime p, k ≥ 1 and N = p^k. Let E, D be independent and uniform mod N, with legs A = E, B = D, C = E + D.

- **(a) Invisible to two legs.** The three legs are pairwise orthogonal in the layer, and any two of them have the same information point (synergy). **(Lean, PR 43: `addition_triple_synergy`.)**
- **(b) Flat away from p.** At every place ℓ ≠ p, including ∞, the addition tensor T_N = Σ e_a ⊗ e_b ⊗ e_{a+b} is the unit tensor ⟨N⟩, with value log N. **(Lean: `separable_X_pow_sub_one`; the step from separable to the unit tensor over F̄_ℓ is classical Fourier.)**
- **(c) One block at p.** Over F_p, T_N is the structure tensor of F_p[Y]/(Y^N), Y = X − 1, which is one nilpotent block of full length N. **(Lean: `cyclicEquivTruncated`, `cyclic_block_length`, `not_separable_X_pow_sub_one`.)** Its value is log θ_N = max{H(P) : P on {0,…,N−1}, mean (N−1)/3}, which is below the layer's log N by
  **D_N = KL(Gibbs ‖ uniform) ∈ [D₂, D_∞) = [0.05663, 0.17265),  D_N ≥ D_∞ − 0.359/N.**
  (The value θ_N: Kleinberg–Sawin–Speyer, Norin, Pebody, and the upper bound by Tao/Strassen, all (lit). The Gibbs identity is (Lean) in one direction (`entropy_le_gibbs`) with the attaining law (`entropy_gibbs`); the bounds are (hand), §4.)
- **(d) Paid once with carries.** The loss at p is D_{p^k} < 0.1727 for every k. For the carry-free group (ℤ/p)^k of the same order it is k·D_p, and k·D_p > D_{p^k} for every k ≥ 2 and every p **(hand, §4; table in `three_leg_bounds-out.txt`)**. The algebraic reason: in characteristic p an element of order dividing p^j is 1 plus a nilpotent of index at most p^j **(Lean: `sub_one_pow_eq_zero`)**. So (ℤ/p)^k has blocks of length at most p, and ℤ/p^k has one block of length p^k.

**Filtration form (how the models state it).** The three legs are the points 0, 1, ∞ of P¹ over F̄_p. Their digit filtrations are fibres of one Frobenius-stable (strong Harder–Narasimhan) parabolic filtration, and Frobenius additivity (T − s)^{p^m} = T^{p^m} − s^{p^m} lets one subbundle meet all three at full order. This is the same identity as (c), X^{p^k} − 1 = (X − 1)^{p^k}.

**Two readings, carried.** *R1, tensor value (ATG):* the clause is a number per place, log N or log θ_N. *R2, filtration (Alpöge, Sernau):* the clause is a degree count on P¹ with three marked points. They agree on what is flat (ℓ ≠ p), on what is not (ℓ = p), and on the identity that causes it. They differ in what they measure. R1's loss is constant in the depth k. R2's degree grows with the digit weight μ. I have not proved that R2's count for the three-point pencil produces θ_N, so that is open. abc uses R2 (below). R1 is not used by any proof I know.

## 4. Proofs of the numerics (hand)

Write x = e^{−β/N}. Then log θ_N = min_β [log Σ_{i<N} e^{−βi/N} + β(N−1)/(3N)], and D_N = log N − log θ_N = max_β φ_N(β) with

  φ_N(β) = −β(N−1)/(3N) − log((1/N)Σ_{i<N} e^{−βi/N}).

The Riemann sum is exact: (1/N)Σ e^{−βi/N} = ((1 − e^{−β})/β)·(u/(1 − e^{−u})) with u = β/N. Hence

  **φ_N(β) = φ_∞(β) − g(β/N),** where φ_∞(β) = −β/3 − log((1 − e^{−β})/β) and g(u) = log(u/(1 − e^{−u})) − u/3.

D_∞ = max φ_∞ = 0.172647 at β* = 2.14913. This equals −h, h being the maximum differential entropy on [0, 1] with mean 1/3 (the same Legendre computation).

**(i) Gibbs identity.** For every law P on {0,…,N−1} and x > 0, H(P) ≤ log Σxⁱ − mean(P)·log x, with equality for the Gibbs law qᵢ ∝ xⁱ **(Lean)**. The mean of q is continuous and increasing in x, with values from 0 to (N−1)/2, so some x hits (N−1)/3. Hence log θ_N = max H over laws of mean (N−1)/3, and D_N = KL(q ‖ uniform).

**(ii) Upper bound D_N < D_∞.** The maximiser x_N satisfies x_N ≥ 1/2. At x = 1/2 the truncated geometric law has mean ≤ 1 ≤ (N−1)/3 for N ≥ 4. For N = 2 the mean is exactly 1/3, and for N = 3 it is 4/7 < 2/3. The mean increases in x, so x_N ≥ 1/2, that is, u_N = β_N/N ≤ log 2. On (0, log 4], g > 0. To see this, write g ≥ 0 as k(u) = u − e^{u/3} + e^{−2u/3} ≥ 0. Then k(0) = k′(0) = 0 and k″(u) = (4e^{−2u/3} − e^{u/3})/9 ≥ 0 exactly when u ≤ log 4. So D_N = φ_∞(β_N) − g(u_N) < D_∞.

**(iii) Rate.** From 2 sinh(u/2) ≥ u we get log(u/(1 − e^{−u})) ≤ u/2, so g(u) ≤ u/6. Hence D_N ≥ φ_N(β*) ≥ D_∞ − β*/(6N) = D_∞ − 0.3582/N.

**(iv) Lower bound D_N ≥ D₂.** D₂ = log(2^{5/3}/3) = 0.056633 exactly (the law (2/3, 1/3), x = 1/2; **(Lean)** `entropy_two_le`). For N ≥ 4, (iii) gives D_N ≥ 0.0831. For N = 3, D₃ = 0.0852.

**(v) Once versus k times.** The asymptotic subrank satisfies Q̃(T^{⊗k}) = Q̃(T)^k, and F_p[(ℤ/p)^k] = F_p[ℤ/p]^{⊗k}, so the carry-free loss is exactly k·D_p. For k ≥ 4, k·D_p ≥ 4D₂ = 0.2265 > D_∞ > D_{p^k}. For p ≥ 5 and k ≥ 2, (iii) gives D_p ≥ 0.101, so 2D_p > D_∞. The four remaining cases are computed directly: (p, k) = (2,2): 0.1024 vs 0.1133; (2,3): 0.1333 vs 0.1699; (3,2): 0.1372 vs 0.1703; (3,3): 0.1599 vs 0.2555. ∎

`three_leg_bounds.py` checks every step numerically (g > 0 on (0, log 2], u_N ≤ log 2, the bounds for N ≤ 4096, monotonicity for N < 40). The calculus lemmas in (ii) and (iii) are not in Lean.

## 5. Do the models already contain it? Yes, in the filtration form (source)

**Alpöge (release, our extract).** `frobeniusLimit` (`Framework/PointHyperplaneModels/ProjectiveLineConfigurations/OneCoordSub.lean:43`) is the limit, under Frobenius pullback with rescaling, of the fibre at s of the saturated filtration of data at finitely many points of P¹. The abc residue step evaluates it on exactly three points with three filtrations, `elimBoundMembership a b c s = frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a b c) s` (`ResidueGeometry/GroupActionModules/ElimBoundMembership.lean`). Here `onePointZMod_3 p = {0, 1, ∞}` ⊂ P¹(F̄_p), and `onePointZMod_8` puts a at 0, b at 1 and c at ∞ (`PrimePowerFiltrations/StableGLAndDigitModels/Cone.lean:55–60`). The same file proves the symmetry s ↦ 1 − s swaps a and b (`subfieldIdentity_7`). This is the three-leg clause in R2 form, and it is load-bearing: `frobeniusLimit` is in all 56 statement parts (referee report 2), and track 37 identified it with Langer's strong HN filtration of a parabolic bundle on P¹.

**Sernau (`lsernau/abc-lean` @ 6b1a33c).** Two places.

1. *The absorption order* `LeAlong f x y` (`ModP/Family/Order.lean`): x(E + fD) ∔ y(D) = x(E) ∔ y(D) for independent uniform E, D. This is a three-leg statement about (E, D, E + fD). The file's own example says the order fails to be reflexive *because of the carry*: for the top binary digit κ on ℤ/4, 𝓘(κE) ≰ 𝓘(κE), since κE and κD do not determine κ(E + D). The order is used on 377 lines, including the abc branch (`Lift/DigitPoint`, `Zeta/HeightUpperBound`).
2. *Lift fact 3* (`Lift/DigitPoint/DigitFiltration.lean`, head): for independent uniform E, D, the filtrations weighing digit 0 of E + sD, s ∈ F_P, are fibres of one limit of filtrations by subbundles on P¹. The finite model is the subbundle spanned by (1, T^m) with m a power of P, "and T^m − s = (T − s)^m". That is the Frobenius identity of clause 7(c), used as the reason the count has no slack.

Neither model evaluates a spectral point on the group-algebra tensor of ℤ/N (R1). Sernau's tensor preorder uses only 0–1 matrices on legs, so the basis change Y = X − 1 that produces θ_N is not available there. Alpöge's monoid algebras are translation actions in residue geometry and Laurent bookkeeping in the dyadic cycle bound, not the addition tensor (text search).

## 6. How clause 7 meets the carries clause (5) and the radical clause (6)

**Carries (clause 5).** Clause 7(c) exists because Frobenius is additive mod p: (x + y)^p ≡ x^p + y^p, the same identity that made the cyclic group a single block. One level up it fails by exactly the Witt carry, (x + y)^p − x^p − y^p = p·C_p(x, y) **(Lean: `prime_dvd_add_pow_sub`, `carry_mul`)**. For 1 + 1 = 2, C_p(1, 1) = (2^p − 2)/p, which vanishes mod p iff p² | 2^p − 2 **(Lean: `carry_one_one_dvd_iff`)**. That is the Wieferich condition clause 5 places over the marked point 1, and Bachmann's input. Clause 7(d) is the ATG-side shadow of the carry: carrying makes ℤ/p^k one block of length p^k, and the deficit is then paid once. In Sernau's layer the same carry is what breaks reflexivity of the absorption order. In one line: **clause 5 is the carry, clause 7 is what the carry does to the value of a + b = c.**

**Radical (clause 6).** Clause 6 places the residue divisor of the derivative at the places over 0, 1, ∞ of x(1 − x)∞. Clause 7 lives at the same three points: in Alpöge's code, a, b, c sit at 0, 1, ∞. On the arithmetic side the deficit is a *reduced* quantity. It sees whether p divides the modulus (the tensor is non-flat exactly at p | N) but not v_p(N), because it is paid once. That is the shape of the radical, but with the wrong weight, a constant D instead of log p. The weights come from the layer (clauses 1 and 2): ‖𝓘(U mod p)‖² = log p for the first digit, and v_p·log p for all digits (PR 43, Pythagoras). So, as a reading, for a uniform residue U mod m:

  Σ_{p | m} ‖𝓘(first digit of U at p)‖² = log rad m,  Σ_p ‖𝓘(U mod p^{v_p})‖² = log m,

and the difference Σ(v_p − 1) log p is the higher digits, which is what the carries see and what clause 6 calls D − D_red. **Verdict on the radical unchanged:** clause 7 alone counts primes (ω), never log p. The radical needs clause 7's support together with clause 2's first-digit length. No clause of the Definition yet makes that pairing a theorem for an actual triple a + b = c, as opposed to a uniform residue.

## What changes in the Definition

- Add **clause 7 (the relation, three legs)** as stated in §3. It is needed for abc in its filtration form R2: `frobeniusLimit` on {0, 1, ∞} is the residue step. Its tensor-value form R1 is a description, not used by any proof.
- Clause 3's "pairing ≤ mutual information" now has a companion: **pairing ≤ MI ≤ log(1 + χ²) ≤ ATG's two-leg value**, so the layer sits below ATG at two legs and above it by D at three legs at the own prime.
- Retire "pairing = Legendre dual of H". The Legendre/Gibbs duality is internal to ATG (Thm B).

## Open

1. **R1 ⇔ R2.** Does the strong HN degree count of the three-point parabolic pencil over F̄_p, normalised per digit, give log θ_N (or D_N)? This would make the deficit a theorem of the models.
2. Lean for §4 (ii)–(iii) (two calculus lemmas) and for Theorem A in Sernau's cone (needs the singular-value bound).
3. A Sernau-tree theorem that `LeAlong` fails for the top digit by exactly the carry entropy (the docstring states the failure, not its size).

## Files

- `three_leg_bounds.py` / `three_leg_bounds-out.txt`: D_N, the proof inequalities, once versus k times (scipy, < 5 s).
- `pair_rank.py` / `pair_rank-out.txt`: Theorem A chain on the frame, carry and circulant pairs, plus 20,000 random laws (numpy, < 5 s).
- Lean: repo `three-legs/` (Mathlib v4.36.0 only; `lake build`, 18,256 jobs with the Mathlib cache; `lake env lean Check.lean`). `ThreeLegs/GroupAlgebra.lean` (block, separability, carry) and `ThreeLegs/Gibbs.lean` (Gibbs inequality, attaining law, N = 2). 11 theorems, axioms `propext, Classical.choice, Quot.sound`, no `sorry`. Output in `check-output.txt`.
