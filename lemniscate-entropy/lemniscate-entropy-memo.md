# The lemniscate entropy mod 3

Dec 26 2026. Thread "Build the lemniscate entropy mod 3". Scripts and outputs sit next to this memo.

## Verdict

1. **The pasted computations are right.** The tripling table, the lemniscate tripling formula, c⁴(s⁹ − s), the two-state defect x³y³(x³ + y³) with corrections first at degree 21, and the counts (all of 𝔽₉ zero, all of 𝔽₅ zero, 8 of 13 nonzero at p = 13) were all recomputed independently (`verify_writeup.py`).
2. **c⁴(s⁹ − s) is the entropy of a point, not of a distribution.** It is Buium's arithmetic derivative of the coordinate s for the Frobenius lift [−3]. It does not take a probability distribution as input, so it is not yet "the entropy whose combining law is the lemniscate addition".
3. **That entropy exists, and I built it.** For a distribution π it is

   L(π) = λ₀ ⊖ λ₁³ ⊕ λ₂⁹ ⊖ …,

   where (λ₀, λ₁, λ₂, …) are the Witt digits of the one canonical additive invariant of π, λ₀ is minus Leinster's entropy, and ⊕ is lemniscate addition. It satisfies L(π ⊗ ρ) = L(π) ⊕ L(ρ) exactly (checked to order 27) and L(π ⊗ π ⊗ π) = −L(π)⁹.
4. **Its defect mod 3 is the cube of the Witt carry.** L(π ⊗ ρ) − L(π) − L(ρ) = C₃(λ₀, λ₀′)³ + higher, with C₃(x, y) = xy(x + y). The carry C₃ is exactly what the second Witt digit λ₁ fails to add by. This is the same class as the other thread's x³y³(x³ + y³).
5. **Ranking by height works, with one hard limit.** Height h reads Witt digit k through h − 1 extra Frobenius ticks per digit. But at height 2 the entropy only exists for *infinitesimal* distributions (deformations of a certain outcome). On honest 𝔽₃- or 𝔽₉-valued distributions it is forced to be zero, because a supersingular curve has no 3-torsion points.

## 1. What was checked from the two write-ups

| Claim | Result |
|---|---|
| [3](x) mod 3: additive 0, multiplicative x³, C₃-bend 2εx³, C₉-bend 2εx⁹ | confirmed; both bends associative |
| [3](s) = s(s⁸ + 6s⁴ − 3)/(3s⁸ − 6s⁴ − 1), ≡ −s⁹ mod 3 | confirmed from the (sl, cl) addition formulas |
| ([−3](s) − s⁹)/3 ≡ c⁴(s⁹ − s) mod 3 | confirmed, denominator ≡ 1 |
| two-state defect starts x³y³(x³ + y³), next term degree 21 | confirmed (degrees present ≤ 23: 9 and 21) |
| all 𝔽₉ states zero; p = 5 all zero; p = 13 has 8 of 13 nonzero | confirmed (p = 17: 8 of 17 nonzero) |
| S = sl(H): 0.677, 0.994, 0.538; peak 1.891 bits; period 7.566 bits | confirmed; composability error 4·10⁻³² |

Two small corrections. Calling the ε-bent laws "height 1" and "height 2" is loose: over 𝔽₃[ε] they are first-order deformations of the additive group (height ∞ at ε = 0) pointing toward height 1 or 2. And the lemniscate law itself starts x + y − ½C₅(x, y): the degree-5 term is removable mod 3; the first stuck term, after passing to the 3-typical coordinate, is exactly +C₉ (coefficient 1).

Not rechecked here: the 283,144-prime histograms, the reciprocity-symbol statement, prediction 6.

## 2. Sources

- **Tempesta**, Formal groups and Z-entropies (arXiv 1507.07436): Z_{G,α} = ln_G(Σpᵢ^α)/(1 − α); composition law G(G⁻¹(x) + G⁻¹(y)) is a formal group law. Confirmed. The "Euler addition law" remark is in his 2011 paper (arXiv 1105.1935, §IV.B) and is about the **Kaniadakis** entropy, x√(1+κ²y²) + y√(1+κ²x²). That is the degenerate (genus 0) case of Euler's law, not an elliptic curve. Nothing on primes or height.
- **Leinster**, Entropy modulo a prime (arXiv 1903.06961): H(π) = (1 − Σaᵢᵖ)/p = Σ∂(aᵢ) − ∂(Σaᵢ), cites Buium for ∂. Only ℤ/p; other fields are left as speculation. I saw no Witt vectors or Teichmüller lifts in the part I could read (first 100k characters).
- **Peterson–VanKoughnett**, H*M₁¹ via Devinatz–Hopkins (arXiv 2612.13530, Dec 9 2026): exists, reproduces Shimomura. Abstract only; the truncated-logarithm lemma and the p ≥ 5 restriction were not verified.
- **Zhu** (arXiv 1210.3730) and **Nissan**, Delta operation at height 2 (arXiv 2512.12714): both exist as described; "Frobenius² = [−3]" not verified beyond the abstracts.

## 3. The construction

Work over an 𝔽₃-algebra R. A distribution is a finite list π = (πᵢ) in R with Σπᵢ = 1; independent systems give π ⊗ ρ = (πᵢρⱼ).

**Step 1, the universal multiplicative invariant.** u(π) = Σ[πᵢ] ∈ W(R), the sum of Teichmüller lifts. Since [ab] = [a][b], u(π ⊗ ρ) = u(π)u(ρ). Its first Witt component is Σπᵢ = 1.

**Step 2, make it additive.** For p odd, log is an isomorphism (1 + VW(R), ×) → (VW(R), +). Set

Λ(π) = V⁻¹ log u(π) = (λ₀, λ₁, λ₂, …) ∈ W(R).

Then Λ(π ⊗ ρ) = Λ(π) + Λ(ρ) as Witt vectors. In digits: λ₀ adds, λ₁ adds up to the carry −C₃(λ₀, λ₀′), and so on. And λ₀ = −H(π), Leinster's entropy. Over 𝔽_p itself: (1 − u(π))/p ≡ H(π) mod p, checked on every distribution of length ≤ 4 for p = 3, 5, 7, 11 (`genuine_checks.py`). So Leinster's entropy is the first digit of log Σ[πᵢ], and the whole Witt vector Λ is the full additive entropy.

**Step 3, push into the lemniscate.** Let G be the lemniscate formal group mod 3 in its 3-typical coordinate (logarithm x + x⁹/24 + …). Tripling is [3](x) = −x⁹, which says Verschiebung = −Frobenius on G. By Cartier theory the map

φ(a₀, a₁, a₂, …) = a₀ ⊖ a₁³ ⊕ a₂⁹ ⊖ … (sums in G)

is a homomorphism (W(I), +) → G(I) for a nilpotent ideal I; the series stops because a_k^{3^k} = 0 eventually. Define **L(π) = φ(Λ(π))**. It is defined when all but one entry of π is nilpotent (a deformation of a certain outcome).

**Test** (`witt_entropy.py`, R = 𝔽₃[t]/t²⁷, random three-point distributions, four pairs): L(π ⊗ ρ) = G(L(π), L(ρ)) to full precision; λ₀ alone fails the law; L is not additive; the carry rule for λ₁ holds; three independent copies give −L⁹. The identity is tested through degree 26, well past degree 9 where the lemniscate first differs from addition. The Cartier-theory argument is a sketch, not a written proof; the evidence is the computation.

## 4. Ranking by height

Three independent copies of a system: S(π^{⊗p}) = [p](S(π)). So the height is the number of Frobenius ticks that p copies cost.

| Height | Law | Entropy | Lives on |
|---|---|---|---|
| ∞ | x + y | Leinster H = −λ₀ | all 𝔽_p distributions |
| 1 | x + y − xy | 1 − Σπᵢ^q, integer q (Tsallis) | all 𝔽_p distributions |
| 2 | lemniscate at 3 | L = λ₀ ⊖ λ₁³ ⊕ λ₂⁹ … | infinitesimal distributions only |
| h | [p](x) = ±x^{p^h} | Σ ±λ_k^{p^{(h−1)k}} (same argument, not tested) | infinitesimal only for h ≥ 2 |

As h grows, deeper digits are pushed further out and L tends to Leinster's entropy. On honest 𝔽₉-valued distributions Λ lives in a pro-3 group and E(𝔽₉) has 16 points, so every continuous homomorphism is zero. An ordinary curve does have p-torsion points and receives Leinster's entropy as a point of order p; a supersingular one receives nothing.

## 5. How the two "lemniscate entropies" relate

- **Point version** (other thread): δ(s) = ([−3](s) − s⁹)/3 = c⁴(s⁹ − s). Input: a point of the curve. It is the second Witt coordinate of the canonical lift of s.
- **Distribution version** (this memo): L(π). Input: a distribution. It composes by the lemniscate law.

For the multiplicative group the two coincide, because a point L of 𝔾_m is also a probability (L, 1 − L). For the lemniscate they are different objects that share one cocycle: both defects are C₃(·,·)³, the height-1 carry delayed one Frobenius tick.

## 6. Open

- Write the Cartier-theory proof of Step 3 and test the general-h formula.
- Is L related to Nissan's δ or to a quartic residue symbol (the other thread's prediction 6)? Not examined.
- Whether u(π) = Σ[πᵢ] as the form of Leinster's entropy is in the literature (Connes–Consani's Witt-construction papers are the place to look); not searched thoroughly.
- For the Definition: the entropy's defect is a Frobenius-twisted Witt carry, and the only height-2 information is infinitesimal. That fits the carry clause; the sibling thread on height versus carry should use the formula for L.
