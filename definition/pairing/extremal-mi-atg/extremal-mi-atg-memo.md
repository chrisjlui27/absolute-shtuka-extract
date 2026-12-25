# Extremal mutual information and ATG: what "most mutual information among primes" gives

*Dec 25 2026. Thread "Explore extremal mutual information with ATG". Labels: **(Lean)** compiled, **(hand)** short argument here, **(numerics)** script in this folder, **(lit)** from a paper, **(reading)** my interpretation.*

## The question, and the two readings carried

Lui: the "most mutual information" shape (the Definition's pairing is at most mutual information, with equality exactly at flat triangles) seems to pair with OpenAI's arithmetic tensor geometry (ATG), whose central object is extremal too (H = the pointwise-minimal Strassen functional; Alpöge's minimal flats). Can this give something new, for example "most mutual information among primes"?

- **Reading 1 (duality).** Is the layer's maximal pairing (≤ I, equality = flat) the dual of ATG's minimal functional, in a precise sense?
- **Reading 2 (primes).** What is a mutual information between primes, or between the per-prime legs of an integer or of a + b = c, and does anything (independence of primes, product formula, prime selection, the radical) appear as a zero-MI or extremal statement?

## Results in one paragraph

Between different primes there is no mutual information at all: the layer is exactly flat across primes, and the product formula log N = Σ v_p(N) log p is Pythagoras in the layer **(Lean)**. The relation a + b = c is *pure synergy* at each prime: its three legs are pairwise orthogonal, yet any two have the same information point **(Lean)**. So no two-leg pairing, including the Definition's, can see a + b = c; it lives in a three-leg object, which is exactly ATG's addition tensor. ATG evaluated on that tensor is log|G| at every place except the tensor's own prime. At its own prime it drops by a fixed **carry-free max-entropy deficit** D, and the extremal three-leg law that attains the drop is forced to carry pairwise mutual information **(numerics + lit)**. This deficit counts primes, not log p, so the radical still does not appear, the same verdict as before. On Reading 1, the duality is real and already in the literature as a Gibbs/Legendre and minimax (Fenchel on Hadamard = CAT(0) manifolds) statement **(lit)**, and it matches the layer's "≤ I, equality flat" in shape.

## 1. Across primes: zero mutual information, exactly (Lean)

For N = ∏ p^{v_p} and n uniform mod N, the legs n mod p^{v_p} are independent (CRT). In Sernau's entropy cone:

- `ModP.inner_info_eq_zero_of_mutualInfo_eq_zero`: if H(Z, Z′) = H(Z) + H(Z′) then ⟪𝓘(Z), 𝓘(Z′)⟫ = 0. Upper bound = Theorem B (PR 40); lower bound = Thm A (`entropy_mul_sub_sqrt_le`), whose left side is HH′ − √(H·H′·H′·H) = 0 at independence.
- `ModP.norm_info_pair_sq_of_mutualInfo_eq_zero`: ‖𝓘(Z,Z′)‖² = ‖𝓘(Z)‖² + ‖𝓘(Z′)‖².
- `ModP.entropy_crt_legs`, `ModP.inner_info_crt_legs`: for U uniform on ZMod(m·n), m ⊥ n, the legs U mod m and U mod n have zero mutual information and orthogonal information points.

So "most mutual information among primes" is **zero**, and that is a theorem of the layer as it stands (no new axiom). Every curvature effect we found earlier (carries at 2, completion at every p, the mod-8 flat-triangle case) is *within* one prime. The layer is a product of per-prime pieces glued orthogonally, with ‖·‖² = v_p log p on each: the height datum's weights appear as squared lengths.

Numerics (`prime_mi.py`, 1.37 M coprime triples a + b = c, c ≤ 3000; leg X_p = capped valuations of (a, b, c) at p): pairwise MI between the legs at 2, 3, 5, 7 is ≤ 0.0014 nats over all triples (the residue is a finite-size effect). Conditioning on low radical (quality > 0.8, 448 triples) raises it to 0.10–0.17 nats against a shuffle baseline of 0.09–0.11, which is a weak, noisy dependence. That is a collider effect (conditioning on a function of all legs), not a structural one.

## 2. a + b = c is pure synergy at each prime (Lean)

`ModP.addition_triple_synergy` (any finite abelian group G; G = ZMod p is a + b = c at one prime): for (A, B) uniform on G × G and C = A + B,

- ⟪𝓘(A), 𝓘(B)⟫ = ⟪𝓘(A), 𝓘(C)⟫ = ⟪𝓘(B), 𝓘(C)⟫ = 0, and
- 𝓘(A, B) = 𝓘(A, C) = 𝓘(B, C).

In Shannon terms the pairwise MIs are 0 and the interaction information is −log|G|: a secret-sharing triple. Two consequences:

1. **The pairing clause cannot see the relation.** Any statement built from two-leg pairings of a, b, c is blind to a + b = c. This is a structural reason, sharper than before, for "rad and the relation are invisible to the base": the relation's whole content at each prime is a three-body term.
2. **Non-cancellation is a + b = c.** 𝓘(A) ∔ 𝓘(B) = 𝓘(A) ∔ 𝓘(C) with 𝓘(B) ≠ 𝓘(C). The "XOR triple" that forces a non-cancellative cone (information-layer memo) is exactly this at G = Z/2. At G = Z/p the same triple exists at every prime, so the layer's non-cancellation is a + b = c, prime by prime.

## 3. The three-leg object is ATG's addition tensor, and its own prime is special

The tensor is T_G = Σ_{a,b} e_a ⊗ e_b ⊗ e_{a+b}, the structure tensor of the group algebra k[G].

- **At a place ℓ ∤ |G| (including ∞).** Fourier diagonalises k[G], so T_G ≅ the unit tensor ⟨|G|⟩. Every spectral point is log|G|: flat, no loss **(lit, classical)**.
- **At ℓ = p, G = Z/p^n.** In characteristic p, x^{p^n} − 1 = (x − 1)^{p^n}, so F_p[Z/p^n] ≅ F_p[y]/(y^{p^n}): the truncated-polynomial tensor. Its support {i + j + k = N − 1} (after reversing one leg) is tight. Its asymptotic subrank (and the symmetric support functional) is θ_N = min_{0<x<1} (1 + x + … + x^{N−1}) / x^{(N−1)/3}. The upper bound is Tao/Ellenberg–Gijswijt slice rank = Strassen's support functional, which holds over any field. The lower bound is Kleinberg–Sawin–Speyer + Norin + Pebody (tricoloured sum-free sets, combinatorial, so field-free). Strassen determined the asymptotic subrank of C[x]/(x^d) (cited in arXiv 2604.19872) **(lit; the identification F_p[Z/p^n] ≅ F_p[y]/y^{p^n} is a one-line hand check)**.
- **The value is a maximum entropy (Gibbs).** log θ_N = max H(P) over laws on {0, …, N−1} with mean (N−1)/3 (`theta.py`, agreement 1e-8). The deficit at the own prime is
  **D_N = log N − log θ_N = KL(P_Gibbs ‖ uniform)**.

| N | 2 | 3 | 5 | 7 | 11 | 27 | 243 | ∞ |
|---|---|---|---|---|---|---|---|---|
| D_N (nats) | 0.0566 | 0.0852 | 0.1139 | 0.1285 | 0.1431 | 0.1599 | 0.1712 | 0.1726 |

D_N → −h = 0.17265, where h is the max differential entropy on [0,1] with mean 1/3 (truncated exponential, β = 2.1491).

**Carries save spectral value (numerics).** Same order p^n, at the place p: the cyclic group Z/p^n (Witt-style, with carries) has value log θ_{p^n}, losing at most 0.173 in total. The elementary group (Z/p)^n (no carries) has value n·log θ_p, losing n·D_p. At p = 3, n = 6 the losses are 0.172 vs 0.511 nats. That is a clean, ATG-side companion to the project's "Witt saving" clause: carrying concentrates the whole p-adic group into one big digit and pays the deficit once.

**The extremal law carries pairwise mutual information (numerics).** The max-entropy coupling on the carry-free support {a + b + c = N − 1} with all three marginals Gibbs (`kss_triple.py`, IPF to 1e-8) has I(a;b) = 0.17, 0.24, 0.30, 0.35, 0.37 nats at N = 2, 3, 5, 11, 16. The with-carries triple a + b = c mod N has I(a;b) = 0. **At its own prime, the Frobenius (char p) forbids carries; the best surviving three-leg law must turn some synergy into pairwise mutual information, and the spectral point pays D_N for it.** This is the precise sense in which "most mutual information" and ATG meet at a prime **(reading)**.

**Sum over places.** For T_{Z/m}, the total defect is Σ_{ℓ | m} D_{ℓ^{v_ℓ(m)}} ∈ ω(m)·[0.057, 0.173]. It counts primes, weighted neither by log ℓ nor by v_ℓ. This is the same shape as track 11's large-λ end of ATG's P_{p,λ} (ω(abc)·log(3/2)). **Verdict on the radical: no.** The deficit is a per-prime constant, and log rad needs log p weights, which in our picture come only from the height datum (clause 1) and the one-prime Witt step.

## 4. Reading 1: the duality is real, and it is Gibbs/Fenchel (lit)

- **Gibbs variational principle at one prime.** ATG's local functional on a matrix is P_{p,λ} = log Σ_j |d_j|_p^λ (Smith invariants, track 11). That is a log partition function, so P_{p,λ} = max_w [H(w) − λ log p · Σ w_j v_j]: a *maximum of entropy minus energy*. Its Legendre dual is the entropy. The agg-vs-adelicmodel memo already used exactly this to pass from the release's `logWeightPlusEntropy` to Sernau's row-sum Hadamard bound.
- **Minimax for spectral points.** Sakabe–Dogan–Walter (arXiv 2601.21553, Jan 2026) prove Strassen's support functionals equal the quantum functionals over C: min over GL of max-entropy-over-support = max-entropy-over-moment-polytope. The proof uses Hirai's Fenchel-type duality on Hadamard manifolds (CAT(0)). So ATG's spectral points *are* max-entropy functionals, and the min/max exchange happens on a CAT(0) space, the same kind of space as our layer cone.
- **Two-leg interpolation.** Jensen–Vrana (arXiv 1807.05130): for bipartite states ψ_P the LOCC conversion rates are governed by log Σ p_i^α, α ∈ [0,1]. α = 0 is log rank (ATG's two-leg value, H on matrices = log rank), and α → 1 is Shannon entropy (the layer's two-leg value; for nested pairs I = H). So on two legs, ATG's minimal functional and the layer's MI are the two ends of one Rényi family. Our earlier finding that "Rényi orders ≠ 1 are dead for the pairing" picks the α = 1 end for the layer.

**The dictionary (reading).** The layer is the α = 1 (entropy, vanishing-error) end, maximal, with equality at flats. ATG's H is the α = 0 (rank, exact) end, minimal, existing by Zorn plus compactness. The two are Legendre-dual through Gibbs at each place, and minimax-dual on CAT(0) spaces globally. I found no single theorem that says "the layer's pairing is the Legendre dual of H". That is a candidate statement, not a result.

## What this changes for the Definition

1. **New compiled facts for clause 3 (pairing).** Primes are orthogonal; the product formula is Pythagoras; a + b = c is a synergy triple with equal pair points. All are theorems of Sernau's cone with no new axiom.
2. **Sharpened wording of what the layer cannot do.** A two-leg clause cannot see a + b = c. The relation enters only through a three-leg term, and the natural one is ATG's addition tensor. Its only non-flat place is the residue characteristic, where the loss is the carry-free max-entropy deficit D. If the Definition needs a clause for the relation, it should be a *three-leg* clause evaluated at the own prime, and it will not by itself produce log rad.
3. **Witt/carry clause gets an ATG companion.** Cyclic Z/p^n loses a bounded deficit; (Z/p)^n loses linearly in n.

## Open / next

- A statement "pairing = Legendre dual of H" on a common domain (two-leg first: does the layer's MI equal the α → 1 derivative of ATG-type log Σ p^α on Smith/Schmidt spectra of the pair matrix?). Not attempted.
- Is θ_N really the value at the own prime for *every* spectral point of interest (all θ), not just the symmetric one? Only the symmetric support functional and the subrank are covered by the sources above.
- A three-leg pairing in Sernau's cone (e.g. the remainder r of PR 32 for the triple) that equals the interaction information −log p. That would be the layer-side twin of D.

## Files

- `theta.py` / `theta-out.txt`: θ_N, max-entropy check, D_N, cyclic vs elementary (needs scipy; < 1 s).
- `kss_triple.py` / `kss_triple-out.txt`: max-entropy carry-free triple law and its pairwise MI (~1 min).
- `prime_mi.py` / `prime_mi-out.txt`: MI between prime legs of a + b = c, all vs low radical (~40 s).
- Lean: repo `definition/pairing/PairingBound/PrimeLegs.lean` (7 theorems, std axioms; `lake build PairingBound CheckPairing`, 18,340 jobs; axiom report in `definition/pairing/check-output.txt`).
