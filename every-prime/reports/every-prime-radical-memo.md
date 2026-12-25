# The every-prime route to the radical: bounded slope, which half, and how strong

*Dec 25 2026. Thread "Test the every-prime route to the radical" (follow-up ATG thread under Lui's "extrapolate and build out the theory"). Builds on `own-prime-atg/` (PR 50: valued support functional V, slope σ ≥ 1/2, conj S), `witt-jet-papers/` (OpenAI Dec 14 EMW/ASH A_inf derivative, the three halves), `all-primes-abc/`, `radical-entry/`, `wieferich-second-order/`. Labels: **(Lean)** compiled here, **(hand)** proof written here, **(numerics)** script in this folder, **(lit)** classical, **(reading)** interpretation, **(conj)** conjecture.*

## Results in one paragraph

**(1) Conjecture S is true.** The generic-end slope of the valued support functional on the addition tensor of ℤ/ℓ^k is bounded at every depth: **τ_ℓ(k) ≤ σ_ℓ(k) ≤ τ_ℓ(k) + 1/(ℓ−1) + (k+1)/(2ℓ^k) < ½ + 3/(ℓ−1)**, with τ_ℓ(k) = ((ℓ+1)(1+ℓ+⋯+ℓ^{k−1}) − k)/(2ℓ^k). The lower value τ is the volume per dimension of the spectral norm of ℚ_ℓ[ℤ/ℓ^k] relative to the group ring. It equals **half the discriminant of ℤ_ℓ[ℤ/ℓ^k] per dimension, with the wild part removed**, and it reproduces every number in PR 50's table exactly (½, 7/8, 9/8, 41/32, 11/8 at ℓ = 2; 7/9, 49/54 at ℓ = 3; 17/25 at ℓ = 5). An independent-leg basis search never beats τ (**conj E**: σ = τ). So across places, **−Φ′₀(ℤ/N) = ½ log rad N + O(Σ_{ℓ|N} log ℓ/(ℓ−1)) = ½ log rad N + O(log log N)**. The every-prime functional is an exact radical meter with coefficient ½. **(2)** Its ½ is a fourth half. It is the Minkowski square root (the covolume of ℤ[ℤ/N] is N^{N/2}) with the wild discriminant taken out. It is not EMW's −1/2: that is the full tame different of a double cover, while ours is the index of the group ring plus half the tame different, and at ℓ = 2 ours is pure index with no ramification at all. It is not the carries half (p+1)/(2p) either: ours is exactly ½ at depth one for every ℓ and tends to (ℓ+1)/(2(ℓ−1)) with depth, where the carries half tends to 1. **(3)** Strength: the meter has full strength, but metering is the easy side. ATG's product formula bounds finite-place deficits *by* the archimedean term, so all it can give is rad ≤ height. The hard direction needs an inequality the meter does not contain. Done at every prime at once at full strength, that inequality is Pasten's small-derivative condition, which is equivalent to abc. **Verdict on the two readings:** they are two jobs, not two candidates. Reading A (every prime, ATG-priced) is the Definition's way of *measuring* the radical, now exactly. Reading B (one auxiliary prime) is how the inequality is *proved*. A as a proof engine is not refuted, but it is equivalent to abc at full strength and stays weak (EMW χ ≈ 0.086) without new input.

## 1. The slope is bounded

**Setup (from PR 50).** For a ℤ_ℓ-tensor T and ε ∈ [0, 1], with θ = (⅓, ⅓, ⅓),
V(T; ε) = min over g ∈ GL(ℤ_ℓ)³ of f_g(ε), f_g(ε) = max over laws P on supp(gT) of [Σ θᵢ H(Pᵢ) + log ε · E_P v].
T = addition tensor of ℤ/q, q = ℓ^k, and V(T; 1) = log q. The slope is σ = lim_{ε→1} (log q − V(ε))/|log ε|.

**1.1 Slope = an LP over lattices (hand).** For a fixed basis, the envelope theorem gives f_g(ε) = log q − |log ε|·c_g + o(|log ε|), where c_g = min E_P v over laws with uniform marginals. That is a linear program, and its dual is

  c_g = max (1/q)(Σα + Σβ + Σγ) subject to αᵢ + βⱼ + γ_l ≤ v(T^g_{ijl}) on the support.

Read the potentials as diagonal norms: ‖eᵢ‖₁ = ℓ^{−αᵢ}, ‖eⱼ‖₂ = ℓ^{−βⱼ}, output norm ‖Σ x_l e_l‖₃ = max |x_l| ℓ^{γ_l}. Feasibility is exactly **‖xy‖₃ ≤ ‖x‖₁‖y‖₂** on K = ℚ_ℓ[ℤ/q], and the objective is log det N₃ − log det N₁ − log det N₂ (base ℓ, det = product of norms of a Λ-basis orthogonal for the norm, Λ = ℤ_ℓ[ℤ/q]). Any norm and Λ have a common orthogonal basis (Goldman–Iwahori; two points of the building share an apartment, **lit**). So

  **sup_g c_g = (1/q) · sup { log det N₃ − log det N₁ − log det N₂ : ‖xy‖₃ ≤ ‖x‖₁‖y‖₂ }**,

a sup over submultiplicative norm triples on the étale algebra K.

**1.2 Upper bound (hand + Lean core).**
- *Multiplication determinant.* For x ∈ K, multiplication m_x : (K, N₂) → (K, N₃) has operator norm ≤ ‖x‖₁. In Λ-bases orthogonal for N₂ and N₃ its matrix satisfies |a_ij| ≤ ‖x‖₁ r_j/s_i, so |N_{K/ℚ_ℓ}(x)| ≤ ‖x‖₁^q · det N₂/det N₃ **(Lean `norm_det_le_scaled`, the ultrametric Hadamard bound `norm_det_le_prod`)**. Hence objective ≤ q log‖x‖₁ − log|Nx| − log det N₁ for every x.
- *Average x over a ball.* Write ‖eᵢ‖₁ = ℓ^{−aᵢ} in an orthogonal Λ-basis, so −log det N₁ = Σaᵢ. The ball B_c = {‖x‖₁ ≤ ℓ^{−c}} is the lattice ⊕ ℓ^{⌈c−aᵢ⌉} ℤ_ℓ eᵢ, of index Σ⌈c − aᵢ⌉ in Λ. For x Haar-random in a lattice L with component minima μ_t = min v_ℓ(L_t): E v_ℓ(Nx) ≤ Σ n_t μ_t + q/(ℓ−1). The excess is a sum of gaps ≤ e_t weighted by tail probabilities ≤ ℓ^{−i} **(Lean `excess_valuation_le`)**. Also Σ n_t μ_t ≤ ind(L) + ι, because L ⊂ ⊕ π_t^{e μ_t} O_t and ι = log_ℓ [O_max : Λ].
- *Average c ∈ [0, 1).* ∫₀¹ ⌈c − a⌉ dc = 1 − a, so the bound averages to q/2 + ι + q/(ℓ−1).
- *Index.* v_ℓ disc Λ = kq and v_ℓ disc ℚ_ℓ(ζ_{ℓ^j}) = ℓ^{j−1}(jℓ − j − 1). So **ι = (q − 1)/(ℓ − 1) = 1 + ℓ + ⋯ + ℓ^{k−1}** **(Lean `disc_sum_identity`, `geom_index`)**.

**Theorem 1.** σ_ℓ(k) ≤ ½ + ι/q + 1/(ℓ−1) = τ_ℓ(k) + 1/(ℓ−1) + (k+1)/(2q) < ½ + 3/(ℓ−1), uniformly in k.

The bound holds for every basis, including bases whose support might carry no uniform-marginal law. If the primal LP were infeasible, Farkas would make the dual unbounded, which the bound forbids. So **every ℤ_ℓ-basis carries a uniform-marginal law with E v ≤ ½ + ι/q + 1/(ℓ−1)**, which gives **V(ε) ≥ log q − (½ + ι/q + 1/(ℓ−1))·|log ε| for all ε**, not only near 1. (This also re-proves V(1) ≥ log q without Strassen's spectral-point argument.)

**1.3 Lower bound τ (hand).** The spectral norm S(x) = max_t |x_t|_{K_t} is submultiplicative, so (S, S, S) is feasible. Its objective is −log det_Λ S = ι + Σ_t f_t(e_t − 1)/2. The first term is the index. The second is the volume of |·| on a ramified field: Σ_{i<e} i/e = (e − 1)/2 per residue dimension. The components are ℚ_ℓ (j = 0) and ℚ_ℓ(ζ_{ℓ^j}) with e = φ(ℓ^j), f = 1, and Σ_j φ(ℓ^j) = q − 1 **(Lean `sum_totient_prime_pow`)**. So

  **τ_ℓ(k) = (ι + (q − 1 − k)/2)/q = ((ℓ+1)(1+ℓ+⋯+ℓ^{k−1}) − k)/(2ℓ^k)** **(Lean `tau_closed`)**,

with ½ ≤ τ < (ℓ+1)/(2(ℓ−1)) and τ_ℓ(1) = ½ **(Lean `half_le_tau`, `tau_lt_limit`, `tau_one`)**. Tame case: −log det S = ½ v disc O_max, so τq = ι + ½ v disc O = **½ v_ℓ disc Λ − ½(wild different excess)**, i.e. τ = (kq − w)/(2q) with w = Σ_j (d_j − e_j + 1) **(numerics `global_check.py`, ℓ ≤ 7, k ≤ 5)**.

**1.4 Numerics.**
- The digit (Witt-like) basis of PR 50 gives c = τ in all eight tested cases, to 4 decimals.
- New in this thread: hill-climbing over *independent* bases on the three legs, starting from the digit triple. The runs were ℓ = 2 (k = 1, 2, 3), ℓ = 3 (k = 1, 2) and ℓ = 5 (k = 1), up to 1,500 steps × 3 seeds. None beats τ (`slope_search.py`, `slope_search-out.txt`).
- **(conj E)** σ = τ exactly. What blocks a proof: for a field K, the one-element argument gives τ exactly (choose x of least N₁/S ratio in a joint orthogonal basis). For étale K, |Nx| < S(x)^q off the diagonal, and averaging over x loses the 1/(ℓ−1) + (k+1)/(2q).

| ℓ \ k | 1 | 2 | 3 | 4 | 5 | k → ∞ |
|---|---|---|---|---|---|---|
| 2 | 1/2 | 7/8 | 9/8 | 41/32 | 11/8 | 3/2 |
| 3 | 1/2 | 7/9 | 49/54 | 26/27 | 479/486 | 1 |
| 5 | 1/2 | 17/25 | 183/250 | 466/625 | | 3/4 |
| ℓ | 1/2 | | | | | (ℓ+1)/(2(ℓ−1)) |

PR 50's "increments shrink by about 0.6, extrapolates to about 1.5" is the exact limit 3/2 at ℓ = 2.

**1.5 Across places (hand).** With ε_ℓ = ℓ^{−s}, the s-derivative at 0 on the addition tensor of ℤ/N is F(N) = Σ_{ℓ^k ∥ N} σ_ℓ(k) log ℓ, and

  **½ log rad N ≤ F(N) ≤ ½ log rad N + 3 Σ_{ℓ | N} log ℓ/(ℓ−1) ≤ ½ log rad N + O(log log N).**

This holds for all N < 2·10⁵ with both τ and the upper value, and F_τ/log rad ∈ [0.5000, 1.4999] (`global_check-out.txt`). Under conj E, F(N) = (1/2N) · log of the tame part of |disc ℤ[ℤ/N]| (the full discriminant is N^N, which would give ½ log N, the height). So **the wild discriminant is exactly what turns height into radical** in this functional.

## 2. Which half is it?

| Half | Object | Value at depth 1 | Depth limit | Same as ours? |
|---|---|---|---|---|
| Ours (this memo) | volume of spectral norm per dim = ½(v disc Λ − wild)/q | exactly ½ for every ℓ | (ℓ+1)/(2(ℓ−1)) | n/a |
| EMW "r = 1 costs −1/2" | tame different (e−1)/e of the double cover z⁶ − z⁻⁶ = 2ix | ½ because e = 2 (2/3 for cubic) | n/a | **No.** They share the different as an ingredient. Per ramified component ours contributes ½ × that different per dimension, plus the index ι, which EMW has no analogue of. At ℓ = 2 ours is pure index (both components unramified). |
| Our carries half (clause 5) | Padé count of Witt-length-2 forms | (p+1)/(2p): 0.667 at p = 3, 0.600 at 5 | → 1 | **No.** Different p-dependence at depth 1, different limit. |
| ASH "deduct half the overlap" | midpoint of a contact error band | exactly ½ at every p | n/a | Same number, different mechanism (a convention on an O(log p/p) contact). Not identified. |

**Reading.** Our ½ is the classical square root in "covolume = √|disc|". The Haar volume of a norm is half the discriminant because a ramified field's absolute value spreads its e coordinates evenly over the e steps of the valuation (average (e − 1)/(2e)), and because index² = discriminant ratio. One more data point: OpenAI's jet truncation (EMW d) charges **log p** per prime (except p | v_p(n)), and the three-leg slope charges **½ log p + O(log p/p)** per prime with no exception. The jet is a two-site measurement and the three-leg slope a three-site one. The factor 2 between them is the same square root.

## 3. Can the every-prime derivative reach full abc strength?

- **As a measurement: yes, now proved.** Coefficient exactly ½ on log rad, error O(log log), at every depth (Theorem 1 + 1.3). The radical side is no longer the bottleneck of reading A. That answers the Dec 25 worry (PR 50 §3.4) that a k-dependence would have to be absorbed: it is bounded, and it vanishes like 1/ℓ.
- **As an inequality: only the easy side.** The functional depends only on N. On ℤ/abc it cannot see a + b = c or the size of c. ATG's only cross-place inequality is the product formula (SAC A3, EMW Thm F:PF): Σ_v n_v(C − E W_v) ≤ archimedean terms. That bounds finite-place deficits by the archimedean one. Here it reads ½ log rad N ≤ ½ log N + ⋯ (archimedean covolume ½ log N per dimension), and the gap is the wild part ½ log(N/rad N). This is the easy direction rad ≤ height, matching track 41 ("all triple-rad touches are the easy side") and the Dec 20 all-primes verdict.
- **The hard direction at every prime is abc-equivalent.** Getting log c ≲ (2 + ε)F(abc) needs a hard-direction certificate. Done at every prime at once at full strength, that is Pasten's small-derivative condition (arXiv 2106.16165: triple-adapted small ψ ⇔ abc; `radical-entry/`). Paying one first-order unit per prime uniformly is the W2 regime that `wieferich-second-order/` shows is beyond reach. EMW's all-primes construction does produce a hard-direction inequality, but weakly (χ ≈ 0.0855). Our bounded slope is consistent with W2: it is a first-order per-prime *cost*, and it asserts no Wieferich-type inequality.

**Verdict on the two readings (reading).** Close the either/or. The Definition's derivative has two jobs:
1. **Measure** (reading A): every prime, ATG-priced, through ε_ℓ = ℓ^{−s} at the generic end. Output ½ log rad + O(log log), exact up to conj E. This is the clause-6 "rad read at every place" made quantitative, and on scalars the same derivative gives the height (PR 50 §3.2).
2. **Prove** (reading B): one auxiliary prime, Witt-length vanishing / Liouville at p. This is the only known full-strength source of the hard inequality.

Reading A as a proof engine is **not refuted**. It is **equivalent to abc at full strength** (via Pasten), and its only unconditional output is weak (EMW). Suggested clause-6 wording: "rad is *measured* at every place (generic-end slope of the relation tensor, coefficient ½, error O(log log)) and *bounded* at one auxiliary prime".

## 4. Open, ranked

1. **Conj E (σ = τ):** the exact upper bound for étale K. It probably needs a multi-element version of 1.2 (a determinant over a block-diagonal choice of x), or a valued *lower* support functional.
2. A tensor that encodes a + b = c *with its archimedean size*, on which the same slope reads log rad(abc) − log c. That is where the hard direction would have to be priced. It is the three-leg clause 7 object with an ∞ leg.
3. Lean the averaging lemma ∫₀¹(⌈c − a⌉ − (c − a)) dc = ½ and the Farkas step, then assemble Theorem 1 for a general étale ℚ_ℓ-algebra (the argument never uses the group structure beyond ι and the components).

## Files

- `slope_search.py` / `slope_search-out.txt`: independent-leg hill-climb vs τ and the upper value (~15 min).
- `global_check.py` / `global_check-out.txt`: discriminant reading of τ, global bounds for N < 2·10⁵, comparison with the EMW jet loss (needs sympy; ~1 min).
- `lean/Slope.lean`, `lean/Check.lean`, `lean/check-output.txt`: repo `every-prime/src/EveryPrime/Slope.lean`, 10 theorems, Mathlib v4.36.0, 18,254 jobs, std axioms only, no sorry: `norm_det_le_prod`, `norm_det_le_scaled`, `sum_totient_prime_pow`, `disc_sum_identity`, `geom_index`, `tau_closed`, `half_le_tau`, `tau_one`, `tau_lt_limit`, `excess_valuation_le`.
