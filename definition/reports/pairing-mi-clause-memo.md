# The clause "with pairing at most mutual information"

*Dec 25 2026. Thread "Probe the mutual information pairing bound". This is the third clause of the four-clause Definition shape in the progress summary: "a non-degenerate information layer with pairing at most mutual information". Follows `research/sernau-pairing-mi/` and `research/sernau-flat-triangle/` (Dec 24).*

*Source read: `lsernau/abc-lean` @ `6b1a33c` (`New/ModP/Family/EntropyCone.lean`, `Info.lean`, `OppositeInfo.lean`, `Entropy.lean`, and the use sites in `New/Lift`, `New/Zeta`).*

*Labels: **(Lean)** compiled against his library; **(proof)** complete, by hand, from his stated lemmas; **(checked)** numerics in this folder; **(code)** read in his sources; **(lit)** from the literature, with the source named.*

Notation. Z, Z′ are local variables (functions of finitely many sites). 𝓘(Z) is the information point, ‖𝓘(Z)‖² = H(Z). s = ⟪𝓘(Z), 𝓘(Z′)⟫. H, H′, J are the entropies of Z, Z′ and the pair. I = H + H′ − J is the mutual information. u = H(Z|Z′) = J − H′ and v = H(Z′|Z) = J − H are the two conditional entropies. GK is the entropy of the common part.

## 0. Bottom line

1. **The upper bound is now a complete proof.** s ≤ I(Z; Z′) for all local Z, Z′. Yesterday this was a sketch that quoted privacy amplification. §2 writes it out: one inequality in the cone, one counting lemma with a six-line proof, and a reduction of a non-uniform Z to a uniform one. The step that concerns the cone is a one-shot inequality with an explicit slack term. **(proof)**; the cone step is in Lean, see §9 for its build status.
2. **What the abc proof actually uses is one-sided, and it is the upper side.** The pairing of two unrelated variables enters Sernau's proof at four places, always as "a point on A sees no more of a uniform variable than of 𝓘(A)" (`inner_info_le` in the form `inner_info_coneAdd_nonneg`). The mutual information bound is the special case where the point is itself an information point. The lower bound L of yesterday is ours and is used nowhere. So "at most" is the right wording for the Definition; an equality would be an extra hypothesis. **(code)**
3. **The clause is a statement about distance.** s ≤ I is the same as d(𝓘(Z), 𝓘(Z′))² ≥ H(Z|Z′) + H(Z′|Z), the Rokhlin distance (variation of information). With the lower bound: √(u + v) ≤ d ≤ √u + √v. So Z ↦ 𝓘(Z) carries the square root of the Rokhlin metric into a CAT(0) cone with distortion at most √2, and the flat-triangle question is whether the distortion is 1. **(proof + Lean)**
4. **The band has a closed form.** I − L = √(uv)·(√(HH′) − √(uv))/J. It is at most √(uv), and it vanishes when either conditional entropy does. For a jointly uniform pair, I − s = √(uv)·(−cos γ), where γ is the comparison angle at the point of the pair; γ = 90° is flat. In the smallest carry case γ lies between 90° and 109.47° (cos γ = −1/3). **(proof, checked)**
5. **New: rare carries pin the pairing.** Take E uniform mod 2^(m+k), Z the top m digits of E, Z′ the top m digits of E + t. The carry has probability η = t/2^k, and m − 2h(η) ≤ s ≤ m − h(η) with h the binary entropy. The case studied yesterday (k = 1, η = ½) is the worst one. With eight low digits dropped the band is 0.036 bits wide; with sixteen, 0.0003. So the open question is about frequent carries only. **(proof, checked)**
6. **Wiggles that fail.** (a) Any mixture (1 − θ)·I + θ·GK with θ > 0 falls below the lower bound on noisy copies, so common information cannot be blended in. (b) Rényi-type mutual informations are excluded: orders above 1 exceed I, and no order other than 1 gives ‖𝓘(Z)‖² = Shannon entropy on nested pairs. (c) The χ² information is the only one of these that is positive semidefinite, which is what a Hilbert space would need; Shannon's is not, so curvature is forced. **(proof, checked, lit)**
7. **A new consistency test passes.** If s = I held for all pairs, the points c·𝓘(Z) would have to satisfy every inequality valid in CAT(0) spaces. Yesterday's tests were four-point tests, which by Toyoda's theorem decide embeddability of at most five points. Toyoda's 2024 six-point inequalities do not follow from them. Mutual information passes these too, on partitions of 4 to 7 points and the uniform variables on three bits; common information fails them. **(checked, lit)**
8. **The flat-triangle question, restated.** The carry pair and the pair (a, b), (b, c), which shares a frame and has the forced value 1, have the same three entropies and the same χ². They differ only in their canonical correlations: (1, 1, 0, 0) against (1, 1/√2, 1/√2, 0). So the question is whether the pairing depends on the entropies alone, or also on the angles between the two conditional expectations. **(checked)**

9. **New numerical fact on carries.** On the family of all shifted digit truncations of one residue mod bⁿ, the matrix of mutual informations has a closed form and is positive definite for every base tested from 3 to 30, and at base 2 has exactly one negative eigenvalue at every depth from mod 8 on (tested to mod 2¹¹). So at odd primes the flat values on the carry family could even be Euclidean; at 2 they cannot. §5.7. **(checked)**

**Verdict.** The clause stands as worded, and it can be sharpened to the form in §7: a one-sided "sees no more" law, which gives the mutual information bound, the distance form and the band. Whether the bound is attained is still open, but it is now confined to pairs with frequent carries, and no test separates the flat value from the axioms.

## 1. Excavation: where the clause lives in the source

**(code)**

- **Definition.** 𝓘(Z) is the nearest-point projection P_Z F(I) of the block point F(I) to the points fixed by the permutations that fix Z, for any finite set I of sites that determines Z (`info`, `info_eq_condProj`). It imitates E[F(I) | Z]. Projections to nested convex sets in a CAT(0) space do not compose, which is why even the nested value ⟪𝓘(Z), 𝓘(Z′)⟫ = H(Z′) is only an inequality in general (`norm_sq_le_inner_info`) and an equality for uniform Z (`inner_infoComp_one`).
- **The one axiom behind the upper bound.** `EntropyCone.centered_subset_closure`: a centered point is a limit of points t that every large block splits, ⟪t, F(L)⟫ + ⟪t, F⁻(L)⟫ = 0. This is a remnant of linearity: along the line through a block sum, centered points behave as in a Hilbert space. From it and Reshetnyak's quadrilateral inequality: for centered y on a local A and any Z, −⟪y, 𝓘(A)⟫ ≤ ⟪y, 𝓘⁻(Z)⟫ (`neg_inner_info_le`), hence for uniform Z

  0 ≤ ⟪y, 𝓘(Z)⟫ ≤ ⟪y, 𝓘(A)⟫ (`inner_info_nonneg`, `inner_info_le`).

  "A point on A shows a uniform variable no more than it shows 𝓘(A)." I call this **the sees-no-more law**. In the model the axiom is proved in `CenteredPoint/SelfSimilar.lean` (`centeredPoints_subset_closure_eventually_splits`), from the additivity of ξ ↦ F(ξ).
- **Use sites in the abc proof** (grep over `New/Lift`, `New/Zeta`):

  | file | lemma used | role |
  |---|---|---|
  | `Lift/FiltrationCone/LocalPairing.lean:210` | `inner_info_coneAdd_nonneg` | adding 𝓘(Z) can be undone after reduction mod 𝔭 |
  | `Zeta/HeightLowerBound/RandomVector.lean:194` | `inner_info_coneAdd_nonneg` | the class of V mod M costs nothing against the opposite |
  | `Zeta/FixedPrime/Central.lean:87` | `inner_info_nonneg` | only 𝓘⁻(Z) can pair negatively with a digit point |
  | `Zeta/FixedPrime/Central.lean:181` | `inner_info_coneAdd_nonneg` | period sums have opposites |

  In each, the point 𝓘(T) ∔ 𝓘⁻(A, T) "plays −𝓘(A)" and the law says a point on T costs nothing against it. A pattern search finds no inner product of two information points anywhere outside the folder `ModP/Family`, and no lower bound for a cross pairing is used. Cross terms are always handled through the law. This supports by search what yesterday's memo inferred from file heads; it is a text search, not a closure computation.
- **The archive side.** In Alpöge's `ArithmeticGaussianGeometry` the same content sits in the field `chain` ("on a chain of partitions the pairing of two members is the mutual information", track 30). A chain is the nested case, where mutual information is the entropy of the coarser member. Neither edition states a value for a non-nested dependent pair.

## 2. The upper bound, in full

**Theorem B.** For all local Z, Z′: ⟪𝓘(Z), 𝓘(Z′)⟫ ≤ I(Z; Z′).

**Step 1, the cone step (Lean: `inner_info_add_entropy_le_add_sqrt`).** Let Z and W be uniform and independent, Z′ local. Then

 s + H(W) ≤ H(Z′) + √(H(W)·H(W | Z′)).

*Proof.* The pair (Z, W) is uniform and 𝓘(Z, W) = 𝓘(Z) ∔ 𝓘(W). Superadditivity and the sees-no-more law for the point 𝓘(Z′) give *monogamy*:

 ⟪𝓘(Z′), 𝓘(Z)⟫ + ⟪𝓘(Z′), 𝓘(W)⟫ ≤ ⟪𝓘(Z′), 𝓘(Z, W)⟫ ≤ ‖𝓘(Z′)‖² = H(Z′).

The pair (W, Z′) sees all of W: ⟪𝓘(W, Z′), 𝓘(W)⟫ ≥ H(W). Its point is within √H(W | Z′) of 𝓘(Z′) (`dist_info_sq_le`), and the inner product is Lipschitz (`inner_sub_inner_le`), so ⟪𝓘(Z′), 𝓘(W)⟫ ≥ H(W) − √(H(W)·H(W | Z′)). ∎

If W is a function of Z′ the slack vanishes; that is yesterday's exact case.

**Step 2, a counting lemma.** Let (Z_i, Y_i), i ≤ n, be independent copies of a pair on finite alphabets, and δ > 0. Put M = ⌈exp(n(H(Y|Z) − δ))⌉. For large n there is a map w from 𝒴ⁿ to {1, …, M} such that, on average over z, the law of w(Yⁿ) given Zⁿ = z is within ε_n of uniform in total variation, with ε_n → 0.

*Proof.* Let G be the set of (z, y) with P(y | z) ≤ q := exp(−n(H(Y|Z) − δ/2)). By the law of large numbers for −log P(Y_i | Z_i), P(G) → 1. Fix z, put Q(y) = P(y | z) on G and 0 elsewhere. Colour 𝒴ⁿ at random, independently and uniformly, and let S_m be the Q-mass of colour m. Then E S_m = Q(𝒴ⁿ)/M and Var S_m ≤ (1/M) Σ Q(y)² ≤ q/M, so E Σ_m |S_m − Q(𝒴ⁿ)/M| ≤ M·√(q/M) = √(Mq) ≤ √2·exp(−nδ/4). The mass off G adds at most 2P(Gᶜ | z). Average over z, and take a colouring that does at least as well as the average. ∎

This is the leftover hash lemma for independent copies (Bennett, Brassard, Crépeau, Maurer 1995; Ahlswede and Csiszár's balanced colouring lemma). Only the second moment is used.

**Step 3, uniform Z.** Let Z be uniform. Take n copies of (Z, Z′) on disjoint sites. By `info_pair` and `inner_coneAdd_coneAdd`, ⟪𝓘(Zⁿ), 𝓘(Z′ⁿ)⟫ = n·s exactly, and Zⁿ is uniform. Let V = w(Z′ⁿ) with w from Step 2 for Y = Z′. All probabilities are rational, so on a fresh site there is a uniform A and a variable W, a function of (Zⁿ, Z′ⁿ, A), that is exactly uniform on M values, exactly independent of Zⁿ, and has P(W ≠ V) ≤ ε_n (a maximal coupling for each value of Zⁿ). By Fano's inequality H(W | Z′ⁿ) ≤ H(W | V) ≤ log 2 + ε_n log M. Step 1 for (Zⁿ, W, Z′ⁿ) gives

 n·s + log M ≤ n·H(Z′) + √(log M·(log 2 + ε_n log M)).

Divide by n: log M ≥ n(H(Z′|Z) − δ) and log M ≤ n log|𝒴|, so s ≤ I + δ + o(1). Let n → ∞, then δ → 0. ∎

**Step 4, any Z.** Let δ > 0 and M = ⌈exp(n(H(Z) − δ))⌉. Number each type class of 𝒵ⁿ. Given Zⁿ = z with index i in a class of size qM + r (0 ≤ r < M): put U = i mod M if i < qM, and let U be fresh and uniform otherwise. Then U is exactly uniform on M values. It is fresh with probability o(1), because a class of a typical type has more than M·exp(nδ/2) elements. So H(U | Zⁿ) = o(n), and H(Zⁿ | U) = H(Zⁿ) − log M + H(U | Zⁿ) ≤ nδ + o(n). By `dist_info_le_sqrt_add_sqrt` (Lean), d(𝓘(Zⁿ), 𝓘(U)) ≤ √(nδ) + o(√n). The inner product is Lipschitz, and Step 3 applies to the pair (U, Z′ⁿ):

 n·s ≤ ⟪𝓘(U), 𝓘(Z′ⁿ)⟫ + √(n H′)·(√(nδ) + o(√n)) ≤ I(U; Z′ⁿ) + n√(H′δ) + o(n) ≤ n·I + n√(H′δ) + o(n),

since U is a function of Zⁿ and fresh randomness. So s ≤ I + √(H′δ) + o(1). ∎

**Status.** Steps 1 and the distance bound of Step 4 are cone statements and are formalised (§9). Steps 2 to 4 are information theory with complete proofs here; they are not formalised, and formalising them would need typical sequences in Lean, which is work of a different kind.

**No argument of this shape can go below I**, as yesterday's memo showed: monogamy applied to (Z′, W) itself caps ⟪𝓘(Z′), 𝓘(W)⟫ at I(Z′; W) ≤ H(Z′ | Z).

## 3. Three equivalent forms of the clause

**(a) Monogamy (Lean: `inner_info_add_inner_info_le`).** For independent uniform Z₁, …, Z_k and any local Y: Σ ⟪𝓘(Z_i), 𝓘(Y)⟫ ≤ H(Y). Information points pair as sets do under a measure: disjoint pieces cannot overlap Y by more than Y has. Mutual information itself obeys this (462,000 triples on three bits, no violation, 33,888 equalities). **(checked)**

**(b) Distance.** d(𝓘(Z), 𝓘(Z′))² = H + H′ − 2s, so

 s ≤ I ⟺ d² ≥ H(Z|Z′) + H(Z′|Z) = ρ(Z, Z′),

where ρ is the Rokhlin metric on partitions (Rokhlin 1967), rediscovered as the variation of information (Meilă 2003). The other side is `dist_info_le_sqrt_add_sqrt` (Lean): d ≤ √u + √v ≤ √(2ρ). So

 √ρ ≤ d(𝓘(Z), 𝓘(Z′)) ≤ √2·√ρ.

**The information layer contains the square root of the Rokhlin metric on finite partitions, up to a factor √2, inside a CAT(0) cone, with norms √H, equivariantly under local permutations.** Flatness everywhere is the statement that the factor is 1. Two remarks. First, √ρ is not a Hilbert metric: that would need the matrix of mutual informations to be positive semidefinite, and it is not from four variables on (Jakobsen 2013; a, b, a⊕b, (a, b) is the standard example and it is realised in the cone). Second, a CAT(0) embedding of a square-root metric is not automatic: Eskenazis, Mendel and Naor (2019) give metric spaces with no coarse embedding in any CAT(0) space, and a coarse embedding does not notice the square root. I have not found this embedding property of the Rokhlin metric in the literature; I did not search for it specifically.

**(c) Angle at the join.** Let j = 𝓘(Z, Z′). Then d(j, 𝓘(Z))² ≤ v and d(j, 𝓘(Z′))² ≤ u, with equality when the pair is jointly uniform. For such a pair the comparison angle γ at j satisfies

 I − s = √(uv)·(−cos γ).

The upper bound says γ ≥ 90°: seen from the pair, the two variables are at least orthogonal. Flat is γ = 90°, a right angle and Pythagoras. The lower bound caps γ.

**The band (checked on all 21,934 pairs of partitions of 4, 5, 6 points, error 7e-16).**

 I − L = √(uv)·(√(HH′) − √(uv)) / J.

So the width is at most √(uv), at most 0.371·ρ on the pairs tested, and it is zero exactly when u = 0, v = 0 or the pair is independent. For the carry mod 8: u = v = 1, H = H′ = 2, J = 3, width 1/3, and cos γ lies in [−1/3, 0].

## 4. Rare carries pin the pairing

Take E uniform mod 2^(m+k), Z = the top m digits of E, Z′ = the top m digits of E + t, with 0 < t < 2^k. Then Z′ = Z + B where B is the carry, P(B = 1) = η = t/2^k, and H = H′ = m, u = v = h(η) (binary entropy). Hence, in bits,

 m − 2h(η)·m/(m + h(η)) ≤ s ≤ m − h(η), and 2h(η) ≤ d² ≤ 4h(η).

| m | k | t | carry probability | L | I | width |
|---|---|---|---|---|---|---|
| 2 | 1 | 1 | 0.5 | 0.667 | 1.000 | 0.333 |
| 2 | 2 | 1 | 0.25 | 0.846 | 1.189 | 0.343 |
| 2 | 4 | 1 | 0.0625 | 1.423 | 1.663 | 0.240 |
| 2 | 8 | 1 | 0.0039 | 1.9276 | 1.9631 | 0.036 |
| 8 | 16 | 1 | 0.000015 | 7.99947 | 7.99973 | 0.00027 |
| 30 | 30 | 1 | 9e-10 | 30 − 6e-8 | 30 − 3e-8 | 3e-8 |

**(checked, `carry.py`)** The lower end is compiled Lean from yesterday. The upper end is Theorem B; for k = 1 it is also Lean (the exact case).

Reading. The family x : E ↦ 𝓘(top digits of E) moves under translation by t by a distance between √(2h(η)) and 2√h(η). The cost of a carry in the information layer is its entropy, up to a factor 2 in d². This is the quantitative form of Sernau's remark that x ≤ x fails "because of the carry", and it is where this clause meets the fourth one (carries as a derivative): a carry of probability η displaces the high digits by about √h(η), which is small but not Lipschitz in η.

**The carry as a point (proof).** Write Z′ = Z + B with B the carry. B is independent of Z, and also of Z′, and (Z, B) and (Z′, B) determine each other. By `info_pair`,

 𝓘(Z) ∔ 𝓘(B) = 𝓘(Z, B) = 𝓘(Z′, B) = 𝓘(Z′) ∔ 𝓘(B), with ‖𝓘(B)‖² = h(η).

So the join of the pair is 𝓘(Z) ∔ b = 𝓘(Z′) ∔ b, where b = 𝓘(B) is the information point of the carry, of squared length the Shannon entropy of the carry, orthogonal to both. In a Hilbert space one would cancel b and get 𝓘(Z) = 𝓘(Z′). In the cone the two points are the two ways of removing the carry from the join, each at distance √h(η) from it, and **the pairing question is the angle between these two ways: a right angle is flat.** This is the same non-uniqueness Sernau records for opposites (𝓘⁻(Z) "varies with the choice").

It also places yesterday's open case. The single carry mod 8 has η = ½, the largest carry entropy there is. For the pairing between digit blocks separated by several digits, which is what a Witt-depth argument reads, the value is forced up to k·2^(−k).

## 5. Wiggling the clause

**5.1 Can common information be blended in?** No. For s_θ = (1 − θ)·I + θ·GK the lower bound forces θ ≤ (I − L)/(I − GK) on every pair. On the noisy copy Z′ = Z + B mod N with P(B = 1) = η the graph is a cycle, GK = 0, and the ratio is 0.21 (N = 8, η = ¼), 0.046 (N = 64, η = 0.05), 0.0007 (N = 2¹⁶, η = 0.001). So θ = 0. In general (I − L)/I → 0 as u, v → 0 at fixed H: near a nested pair the pairing agrees with I to first order, whatever the common part is. **(proof, checked)**

**5.2 Other orders of information.** The Hilbert–Schmidt pairing of the two conditional expectations (§6) gives log(1 + χ²), the mutual information of order 2. It is ≥ I always (Jensen), with equality when the density p(z, z′)/p(z)p(z′) is constant on its support, as for coset variables. Since s ≤ I, order 2 is excluded as the value of s wherever it exceeds I: (bit, majority) has I = 0.189 and log(1 + χ²) = 0.322. More simply, every order other than 1 fails on nested pairs: for uniform Z and Z′ = f(Z) the pairing is exactly the Shannon entropy of Z′, while an information of order α gives a Rényi entropy of another order there (order 1/α for Sibson's form; quoted from memory). So within this family Shannon's is the only candidate. **(proof for order 2, checked)**

**5.3 Positive semidefiniteness.** On random sets of 3 to 6 partitions of six points (2,000 sets each): the χ² matrix is positive semidefinite every time; Shannon's fails for 0, 5, 36, 117 sets; log(1 + χ²) fails for 1, 26, 151, 425. This reproduces Jakobsen (2013) and Robertson (arXiv 2601.08929, 2026), who characterises the f-informations with positive semidefinite matrices: exactly those whose generator is a power series in (t − 1) with nonnegative coefficients from degree 2, of which χ² is the first term. **So a Hilbert space can carry χ², and cannot carry any pairing whose nested values are Shannon entropies. The CAT(0) curvature of the layer is the price of the logarithm.** **(checked, lit)**

**5.4 Six points.** Andoni, Naor and Neiman: a finite metric space embeds isometrically in a CAT(0) space iff it satisfies every quadratic inequality valid in CAT(0) spaces. Toyoda: for at most five points the weighted four-point inequalities suffice; for six points they do not, and his 2024 paper (arXiv 2411.13877, Theorem 1.3) gives the first explicit six-point inequalities, a five-parameter family. `sixpoint.py` searches for a violation under the hypothesis s = I everywhere, with d² = c²H + c′²H′ − 2cc′I on the origin and the points c·𝓘(Z), c in {½, 1, 3/2, 2}, by coordinate descent over the six points for 1,500 random parameter values and 12 starts each.

| points | mutual information | common information |
|---|---|---|
| Euclidean controls (R¹, R⁴) | passes (as it must) | |
| unsnowflaked 6-cycle (control) | | fails (−0.14) |
| partitions of 4 points (15 variables) | no violation | −0.048 |
| partitions of 5 points (52) | no violation | −0.059 |
| partitions of 6 points (203) | no violation | −0.078 |
| partitions of 7 points (420 sampled) | no violation | −0.086 |
| uniform variables on three bits (142) | no violation | |

The search reaches slack exactly 0 (coincident points) from every start and never goes below. Passing does not build a cone. It says that no known obstruction to "s = I everywhere" exists up to six points. **(checked)**

**5.5 Catalysts.** The pairing is additive over independent pairs, so one could hope to improve L for a pair by tensoring with a pair of known value. On a grid of independent and nested catalysts for the carry pair the best bound stays 2/3. **(checked)**

**5.6 Entropies or angles?** `rivals.py`, first table:

| pair on three bits | GK | L | I | log(1+χ²) | canonical correlations |
|---|---|---|---|---|---|
| (a, b), (b, c): shares a frame, s = 1 forced | 1 | 0.667 | 1 | 1 | 1, 1, 0, 0 |
| carry: top two digits of E and of E + 1 | 0 | 0.667 | 1 | 1 | 1, 0.707, 0.707, 0 |
| bit, majority | 0 | 0.104 | 0.189 | 0.322 | 1, 0.5 |

The first two rows have the same H, H′, J and the same χ². In the Hilbert space L² the carry pair is the frame pair with one plane turned by 45°. If the pairing is a function of the joint entropies it is 1 on both; the band allows it to depend on the angles. This is the cleanest form of the open question I know.

**5.7 The carry family: Euclidean at odd bases, not at 2.** Take E uniform mod N = bⁿ and all shifted digit truncations Z_{k,t} = ⌊(E + t)/b^k⌋, 0 ≤ k ≤ n, 0 ≤ t < b^k: the digits of E + t above position k. Their mutual informations have a closed form (checked against direct counts, error 1e-15): for max(k, l) < n,

 I(Z_{k,t}; Z_{l,u}) = (n − max(k, l))·log b − b^(−|k−l|)·h(frac((u − t)/b^min(k,l))).

The first term is the Brownian kernel of a chain. The second is the entropy of the carry, diluted by the ratio of the two scales. `carry_gram.py` asks whether this matrix is positive semidefinite, that is, whether the flat values on this family can sit in a Hilbert space (equivalently, be the covariance of a Gaussian process indexed by (k, t)).

| base b | sizes tested | result |
|---|---|---|
| 3 | n ≤ 7 (1,093 variables) | positive definite, smallest eigenvalue 7.5e-4 at n = 7 |
| 4, 5, 6, 7 | up to 341, 781, 259, 400 variables | positive definite |
| 9, 10, 11, 12, 15, 30 | n = 2 or 3 | positive definite |
| 2 | n = 2 | positive semidefinite |
| 2 | n = 3, …, 11 (2,047 variables) | exactly one negative eigenvalue: −0.087, −0.22, −0.47, −0.96, …, −30.9, doubling with n |

(Depths up to n = 6 at base 2 and n = 5 at base 3 by direct count in `carry_gram.py`; the larger ones from the closed form in `carry_gram3.py`.) At every base from 3 on the smallest eigenvalue is strictly positive and shrinks roughly like b^(−n). At base 2 the signature is (all but one, one): a single negative direction at every depth.

At base 2 the failure starts mod 8, the same depth as the open carry case, and the smallest bad subfamily is four variables: the top two digits of E + 1, and the top bits of E, E + 1, E + 3. The top bits of E + 1 and E + 3 are independent and together are the top two digits of E + 1 (a shift by half a block is an XOR with the next digit), while the top bit of E has 0.5 bits in common with the pair and only 0.189 with each: strict superadditivity, which a Hilbert space cannot have. At an odd base a shift by b^(k−1) changes the top digit with probability 1/b, never independently, and the obstruction does not arise inside the family. A single orbit t ↦ Z_{k,t} is positive semidefinite at every base, by Pólya's criterion: m − h(θ) is even and convex on the circle.

**Where the negative direction sits (proof for the reduction, checked).** Translation E ↦ E + 1 acts on the family, so the matrix splits into blocks by frequency φ in ℚ/ℤ, one row per level in each block.

- *Nonzero frequency.* The block is a_min(k,l)·b^(−|k−l|/2) with a_k = −Σ_δ h(δ/b^k) e(−φδ), which is a rescaling of the min-kernel g(min(k, l)), g(k) = b^k a_k. Such a kernel is positive semidefinite iff g ≥ 0 is nondecreasing. Passing from level k to k + 1 replaces h by b·Σ_w h((x + w)/b), and the difference q(x) = b·Σ_{w<b} h((x + w)/b) − h(x) has q″ = −(1/ln 2)·[1/(b − x) + 1/(b − 1 + x) + middle terms] < 0. A concave even function on the circle has nonpositive Fourier coefficients at nonzero frequencies, also after sampling, so g increases. **Every block of nonzero frequency is positive semidefinite, at every base, 2 included.** (Checked for all frequencies at bases 2, 3, 5, 6, 7.)
- *Zero frequency.* What is left is the n × n matrix of orbit averages C₀[k, l] = (n − max(k, l))·log b − b^(−|k−l|)·τ_min(k,l), with τ_k the average of h over the grid of step b^(−k). So **the whole family is positive semidefinite iff C₀ is.** At base 2, n = 3: C₀ = [[3, 2, 1], [2, 1.5, 0.75], [1, 0.75, 0.3444]] with determinant −0.0153. Its one negative eigenvalue settles at −0.034 as n grows. At base 3 the smallest eigenvalue of C₀ settles near +0.036 (n up to 16), at base 4 near +0.07, and it grows with b.

C₀ has a classical meaning. The average over shifts of I(Z_{k,t}; Z_{l,u}) is the mutual information of two *dithered quantisers*, and a dithered quantiser of step b^k is equivalent to E plus independent uniform noise of width b^k. So C₀ is the mutual information matrix of the n noisy copies E + N_k, and the statement is that these copies are Hilbert-consistent for b ≥ 3 and not for b = 2. I have not proved the b ≥ 3 half for all n; both terms of C₀ are inverses of tridiagonal matrices, which is the route I would try.

What this does and does not say. It does not decide flatness. It says that **on the translation family of one residue, at an odd prime, "pairing = mutual information" is consistent not only with CAT(0) but with zero curvature, and an explicit Gaussian process with the closed-form covariance above would realise it.** At 2 the same family already needs curvature (or a deficit) from depth 3. Adding the low digits E mod b^k to the family breaks the Hilbert property at every prime: they are independent of every Z_{k,t} and complete each of them to E, which is Sernau's non-cancellation 𝓘(E + D) ∔ 𝓘(D) = 𝓘(E) ∔ 𝓘(D). I have no proof of positive semidefiniteness at odd bases; it is a numerical statement. **(checked)**

## 6. Motivation: why mutual information, and why only "at most"

**The Hilbert shadow.** In L²(Ω) let P_Z be the conditional expectation given Z, an orthogonal projection of rank |values of Z|. Then

 tr(P_Z P_Z′) = Σ p(z, z′)² / (p(z) p(z′)) = 1 + χ²(Z; Z′) = Σ (canonical correlation)².

For independent variables the projections multiply as tensors, and ranks multiply. The entropy cone is the logarithm of this picture: ranks become norms² = log(rank) for uniform variables, tensor products become ∔, and the pairing sits below the logarithm of the trace:

 s ≤ I ≤ log tr(P_Z P_Z′).

**Commuting and not.** P_Z and P_Z′ commute iff Z and Z′ are conditionally independent given their common part (Rota's "stochastically commuting" Boolean algebras; C. H. Yan's 1997 thesis with Rota develops the lattice theory). Then I = GK, all canonical correlations are 0 or 1, and two equivalence relations that commute generate a modular (linear) lattice, where "dimension of the meet = dim + dim − dimension of the join" is exactly I = H + H′ − J. When the pair shares a frame, Z = (C, A), Z′ = (C, B) with C, A, B independent, Sernau's additivity gives s = H(C) = I outright. All of his calculus of families lives here: subgroups of an abelian group always commute.

When the projections do not commute there is no meet of the right size: the hard intersection (common part) has entropy GK < I, and I counts a soft overlap, cos² of the oblique angles. Witsenhausen (1975) is the classical statement that this soft overlap cannot be distilled: GK = 0 iff the maximal correlation is below 1, and it stays below 1 for any number of copies. Yesterday's finding that n copies never create a square is the same fact.

In group terms (Chan and Yeung 2002: entropy vectors are limits of ones coming from subgroups G_i of a finite group, H = log |G|/|G_i|): I = log(|G|/|G₁G₂|) counts the product set, GK = log(|G|/|⟨G₁, G₂⟩|) counts the generated subgroup, and they agree iff G₁G₂ = G₂G₁. The carry pair is two reflections in the dihedral group of order 8. Matveev and Portegies' tropical probability (2019) makes the asymptotic version precise: every diagram of probability spaces is asymptotically homogeneous, and the abelian ones satisfy Ingleton's inequalities, which general ones need not.

**Why the cone can only say "at most".** The upper bound comes from superadditivity, which every CAT(0) cone has, plus the sees-no-more law. Superadditivity is an inequality precisely because the cone has no negatives; equality (splitting) is what a Hilbert space would add. Sturm's theory of conditional expectations in spaces of nonpositive curvature (2002) has the same feature: nearest-point projections are contractions but are not linear and do not compose. So: mutual information is what a modular lattice with dimension, or a Hilbert space, would assign; the cone assigns at most that, and the deficit I − s = √(uv)·(−cos γ) is an obtuse angle at the join. It vanishes on commuting pairs. Whether it vanishes on all pairs is the flat-triangle question.

**Entropy prices the carry at both kinds of place.** The sibling thread on clause 5 finds that the first Witt carry at ℓ is minus the entropy mod ℓ (Kontsevich's "1½ logarithm", Leinster's entropy modulo a prime). §4 finds that in the information layer the carry is a point of squared length the real Shannon entropy h(η), and it displaces the high digits by between √(2h) and 2√h. There is a known bridge: Connes (arXiv 1009.1769) shows that in characteristic one the entropy function "occurs uniquely as the analogue of the Teichmüller polynomials", that is, as the carry of the Witt construction at the real place, and Marcolli and Thorngren (arXiv 1108.2874) build the same construction for other information measures. So "carries are priced by entropy" is one statement with an ℓ-adic and a real reading, and clauses 3 and 5 of the Definition are its two halves. This is a parallel, not a theorem: nobody has shown that Sernau's pairing reduces mod ℓ to a pairing built from the Witt cocycle, which is the test the clause 5 memo proposes.

**Why the abc proof is content with one side.** At the four use sites the proof needs to know that a point on T cannot gain against a substitute for −𝓘(A). That is a statement that nothing unexpected is seen, an upper bound. A lower bound on a cross pairing would be a statement that something is seen, and the proof gets all such statements from nested pairs, where the value is the entropy.

## 7. The clause, sharpened

Proposed wording for the third clause of the Definition, in three layers.

> **(3) Information layer.** A CAT(0) cone X with an isometric action of the local permutations and a point 𝓘(Z) for each local variable Z, such that
> (i) ‖𝓘(Z)‖² = H(Z), and 𝓘(Z, W) = 𝓘(Z) ∔ 𝓘(W) for independent Z, W;
> (ii) **sees-no-more:** for a centered point y fixed by the permutations that fix A, and every uniform U: 0 ≤ ⟪y, 𝓘(U)⟫ ≤ ⟪y, 𝓘(A)⟫.
>
> **Consequences (theorems, not clauses).** For all local Z, Z′, with u = H(Z|Z′), v = H(Z′|Z):
> I − √(uv)·(√(HH′) − √(uv))/J ≤ ⟪𝓘(Z), 𝓘(Z′)⟫ ≤ I(Z; Z′); equivalently √(u + v) ≤ d(𝓘(Z), 𝓘(Z′)) ≤ √u + √v.
> The value is I whenever Z and Z′ share a frame.
>
> **Optional strengthening (not known to hold, not used by abc).** *Flatness:* ⟪𝓘(Z), 𝓘(Z′)⟫ = I(Z; Z′) for all pairs; equivalently d² is the Rokhlin metric; equivalently the angle at every join is a right angle.

Notes on the wording.

- In Sernau's file (i) is a theorem and (ii) follows from his axiom `centered_subset_closure`. I state (ii) because it is the form the proof uses and the form that yields the bound; the axiom is one way to get it.
- "Pairing at most mutual information" is then a corollary, and the short description can stay as it is.
- Flatness, if true in one model, would make the layer canonical on information points: the metric would be determined by entropies alone. It is the natural candidate for a uniqueness statement, and §5.4 says no finite obstruction is known. It may also be model-dependent (reduction mod 𝔭 can only raise the pairing, yesterday's §0.7).
- None of this sees the radical. The clause is about the information layer at one prime and at all primes alike.

## 8. Open

1. Flatness for a frequent carry (η = ½, the mod 8 case): still open. New reductions: it is the question "entropies or angles" of §5.6, and it is γ = 90° against γ ≤ 109.47°.
2. Is s = I for every stochastically commuting pair, or only for pairs that share a frame? The upper bound gives s ≤ GK = I; the lower bound needs the pairing to be monotone under coarsening, which I could not get from the axioms.
3. Does the square root of the Rokhlin metric embed isometrically in a CAT(0) space at all? Independent of abc; a yes would give a model-free candidate for the layer on information points. Toyoda's six-point family and the Andoni–Naor–Neiman inequalities are the available tests; all pass so far.
4. Steps 2 to 4 of Theorem B in Lean.
5. Prove that the n × n matrix C₀ of §5.7 is positive definite for every n at every base b ≥ 3 (the rest of the carry-family matrix is done), and write down the Gaussian process. This would be an explicit flat model of the translation part of the layer at odd primes.

## 9. Lean

File `definition/pairing/PairingBound/Slack.lean` in the extract (library `PairingBound`, imports only `New.ModP.Family.Entropy` through `PairingBound`). Statements:

| Lean name | statement |
|---|---|
| `ModP.inner_info_add_inner_info_le` | Z, W uniform and independent, Z′ local: ⟪𝓘(Z), 𝓘(Z′)⟫ + ⟪𝓘(W), 𝓘(Z′)⟫ ≤ H(Z′) |
| `ModP.entropy_sub_sqrt_le_inner_info` | Z′, W local: H(W) − √(H(W)·H(W|Z′)) ≤ ⟪𝓘(Z′), 𝓘(W)⟫ |
| `ModP.inner_info_add_entropy_le_add_sqrt` | Z, W uniform and independent, Z′ local: s + H(W) ≤ H(Z′) + √(H(W)·H(W|Z′)) |
| `ModP.dist_info_le_sqrt_add_sqrt` | Z, Z′ local: d(𝓘(Z), 𝓘(Z′)) ≤ √H(Z′|Z) + √H(Z|Z′) |

**Build status: compiled.** All four compile against `lsernau/abc-lean` @ `6b1a33c` (Lean 4.36.0, Mathlib v4.36.0, 18,321 jobs, no `sorry`), and each depends only on the standard axioms `[propext, Classical.choice, Quot.sound]`. The full output is `check-output.txt` in this folder and `definition/pairing/check-output.txt` in the repository. Steps 2 to 4 of Theorem B (the counting lemma, the coupling, the reduction to uniform Z) are hand proofs and are not formalised.

## 10. Literature used

| source | what it gives here |
|---|---|
| T. Toyoda, *Inequalities on six points in a CAT(0) space*, arXiv 2411.13877 | the six-point family (1.2); five points are decided by four-point inequalities; open whether CAT(0) spaces satisfy the octahedron comparison |
| A. Andoni, A. Naor, O. Neiman, *Snowflake universality of Wasserstein spaces* | finite subsets of CAT(0) spaces are cut out by quadratic inequalities (as quoted by Toyoda) |
| A. Eskenazis, M. Mendel, A. Naor, *Nonpositive curvature is not coarsely universal*, Invent. Math. 2019 | CAT(0) embeddings of snowflakes are not automatic |
| S. K. Jakobsen, *Mutual information matrices are not always positive semi-definite*, arXiv 1307.6673 | PSD up to three variables, fails beyond |
| Z. Robertson, *A global characterization of f-divergences yielding PSD mutual-information matrices*, arXiv 2601.08929 | χ² is PSD, Shannon and Jensen–Shannon are not; exact criterion |
| R. Matveev, J. Portegies, *Tropical probability theory and an application to the entropic cone*, arXiv 1905.05351 | asymptotic cone of diagrams of probability spaces, entropy distance, homogeneous (group) and abelian diagrams, Ingleton |
| T. Chan, R. Yeung, *On a relation between information inequalities and group theory*, 2002; T. Chan, arXiv cs/0702064; H. Li, E. Chong, arXiv 0710.1254 | entropies from subgroups; common information is neither sub- nor supermodular on subgroup lattices |
| C. H. Yan, *The theory of commuting Boolean algebras*, MIT thesis 1997 (advisor G.-C. Rota) | commuting σ-algebras = conditional independence; lattices of commuting equivalence relations |
| H. S. Witsenhausen, *On sequences of pairs of dependent random variables*, 1975 | common information zero iff maximal correlation below 1; no gain from copies |
| V. A. Rokhlin 1967; M. Meilă 2003 | the metric H(ξ|η) + H(η|ξ) |
| A. Connes, *The Witt construction in characteristic one and quantization*, arXiv 1009.1769; M. Marcolli, R. Thorngren, *Thermodynamic semirings*, arXiv 1108.2874 (abstracts read) | Shannon entropy as the Witt carry in characteristic one |
| K.-T. Sturm, nonlinear martingales in spaces of nonpositive curvature, 2002 (from memory, not re-read) | conditional expectation as nearest-point projection |
| Bennett, Brassard, Crépeau, Maurer 1995; Ahlswede, Csiszár 1998 (from memory, not re-read) | Step 2 of Theorem B; proved here directly |

A search for public text on Sernau's entropy cone itself found nothing beyond the repository.

## 11. Files

- `sixpoint.py`, `sixpoint-out.txt`: the six-point search (48 s; `--quick` 5 s). Needs numpy.
- `rivals.py`, `rivals-out.txt`: band identity, Hilbert shadow, Gram matrices, rivals, catalysts, monogamy (about 1 minute).
- `carry.py`, `carry-out.txt`: the carry family, band widths.
- `carry_blocks.py`, `carry_blocks-out.txt`: the frequency blocks and the matrix C₀.
- `carry_gram.py`, `carry_gram2.py`, `carry_gram3.py` and outputs: positive semidefiniteness on the carry family, closed form, the bad subfamily at base 2 (about 1 minute).
- `Slack.lean`, `CheckPairing.lean`: copies of the Lean files.
