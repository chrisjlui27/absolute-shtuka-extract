# Step 9 in our own words (own-existence thread, Dec 30)

Step 9 proves the dyadic cycle lower bound **LB** by contradiction from step 8. Lean: `OwnAbc.Step9` (files
`own-abc/OwnAbc/S09*.lean`). Every theorem named "ours" below has **0 release theorems** in its proof closure
(`#audit_ours`); it uses only Mathlib and the release's *definitions*.

## 1. Shape

Without LB:

1. no flat is monotone for the polynomial threshold class `memC` (`n₀(C) ≤ a·C³`) — **rerouting bound**, imported
   (`Rerouting`, release `notPosHdiam`, 271 release theorems);
2. so no valuation on four points breaks the tree inequality — **four-point ⇒ flat**, imported (`FourPointFlat`,
   release `MaxCondition_2.finsuppEqAdd`, 595; its gap CN belongs to step 10);
3. so cheap crossing (C1) — **ours** (`cheapCrossing_own`), given **duality** (imported, `Duality`, release
   `MemExpCondition.expBound_12`, 247);
4. and cheap routing (C2) — imported for now (`Routing`, release `hspanCond`);
5. contradicting step 8.

`step9_own : Duality memC → FourPointFlat memC → Rerouting → Routing → (C1 → C2 → False) → LB` is ours (0).
`S09Bridge.lowerBound_own` feeds it the release's four inputs and step 8.

## 2. Pairings (`S09Val`)

A tensor valuation `F` (fields `val, zero, mono, mul, push, add, const`) on labels `P`, `d(p,q) = F(E₂ at p,q)/log 2`.

* *Leg maps.* If `S(x) = T(f(x))` leg-wise, then `S` is a restriction of `T` (`A_v(a,b) = [b = f_v a]`), so
  `F S ≤ F T`; maps both ways give equality.
* *One bit.* The pairing `[x_a = x_b]` on `Bool` legs equals, by leg maps both ways, `push` of the two-leg
  equality along `![a,b]`; `push` gives `log 2 · d(y_a, y_b)`.
* *`L` bits.* On `Fin L → Bool`, `mul` adds bits: value `L log 2 · d(y_a,y_b)` (`L = 0` by `v = v + v`).
* *Two disjoint pairings* `[x_a=x_b][x_c=x_d]`: leg maps to the Kronecker product, then `mul`.
* *Comparison.* `crossT = [z₀=z₂][z₁=z₃]`; `sumT` = direct sum of `[z₀=z₁][z₂=z₃]` and `[z₀=z₃][z₁=z₂]`, each leg
  carrying a bit for the summand. Each summand is a leg-map restriction of `sumT`. The tree inequality
  `d₀₂+d₁₃ ≤ max(d₀₁+d₂₃, d₀₃+d₁₂)` gives `F(crossT) ≤ F(sumT)`.

## 3. Unpacking (`S09Unpack`, `S09Cycle`, `S09Assemble`)

One coordinate of `sumT` is a sum of point masses: `sumT(w) = Σ_{ω,s,t} [w = ψ(ω,s,t)]` with `ψ₀=(ω,s)`,
`ψ₁=(ω, ω?s:t)`, `ψ₂=(ω,t)`, `ψ₃=(ω, ω?t:s)`. So a sign restriction of `sumT^{⊗l}` is
`Σ_{ω,s,t} Π_v A_v(x_v, Ψ_v)`, and for fixed `ω` vertex 0 reads `s`, vertex 2 reads `t`, vertex 1 reads `s|ω, t|¬ω`,
vertex 3 reads `t|ω, s|¬ω`: a square with sides `a=s|ω` (0–1), `b=t|ω` (2–3), `c=s|¬ω` (3–0), `d=t|¬ω` (1–2).

On `Fin (2^n)` with `n = L l + r`, a leg is `(x', x'') ∈ Q^l × Fin 2^r`. Sides `a,b ∈ Fin 2^{Lm} ≅ Q^ω`,
`c,d ∈ Fin 2^{n−Lm} ≅ Q^{¬ω} × Fin 2^r` with the `Fin 2^r` part pinned to 0, and `x''` matched to `(u,w)` along the
diagonals. Summed over `(ω,u,w)` this is `E_r(x'') · (restriction)(x')`, and `E_n = E_{Ll}(x')·E_r(x'')`. A square
network is exactly the release's `SignTypeCondition resultantIffRoots ![p,p,n−p,n−p]`, entries `≤ 4^n`.

## 4. Dyadic format (`S09House`)

From `|2^{−hi}E − Σ_k s_k/2^{h_k} − Z| ≤ 2^{−(hi+acc+1)}` with `≤ 2^n` terms: multiply by `2^hi`; terms with
`h_k = 0` go into `Z`, terms with `h_k > hi+lo` into the error (`≤ 2^{3n−lo−1}`), the rest keep exponent
`hi−h_k ∈ [−lo,hi)`. Needs `lo ≥ acc+3n+1`, `z ≥ 3n+2`. Unused slots get the zero network.

## 5. Counting (`S09Crossing`)

Given `ρ`: `L = 4ρ`, `η = log 2`, `n = Ll + r`, power `l`, accuracy `e^{−C₁ l}`, `C₁ = 2L(C+C′)+1`. Count
`J·2^l·4^r ≤ 2^{2l+2r} ≤ 2^{4l} ≤ 2^{n/ρ}` once `l ≥ 4ρ`; threshold `n₀ = L(27⌈a⌉L³ + 4ρ + 2)`, `β = 5`.

## 6. Cheap routing (C2), ours given duality (Dec 31)

Lean: `S09Cut`, `S09Expander`, `S09RouteVal`, `S09RouteNet`, `S09RouteHouse`, `S09Routing`;
`routing_own : Duality memC → Routing` and `step9_own'` have **0 release theorems** (audit Dec 31).

* *Metric facts* from the axioms alone: `d p p = 0` (`const`), symmetry (pairing ignores leg order), triangle
  inequality (`[x₀=x₂]` is a restriction of `[x₀=x₁′][x₁″=x₂]` on `Bool × Bool`, the middle leg checking `x₁′=x₁″`).
* *Pull-back* of a valuation along a label map, so a four-point violation anywhere gives one on `Fin 4`.
* *Cut lemma.* Gromov product `G(u,v) = (d(u,o)+d(v,o)−d(u,v))/2` at a base point. The tree inequality makes
  `min(G(u,v),G(v,w)) ≤ G(u,w)`. Then `d = Σ m_i · δ_{S_i}` with `m_i ≥ 0` and cut metrics `δ_S`: peel off the smallest
  nonzero value of `G` on the cluster `{u | G(a,u) > 0}` and induct on the support. Hence if every cut of `S`
  separates at most as much weight of `E` as of `E′`, then `Σ_E a·d ≤ Σ_{E′} a′·d`.
* *Expander.* On `𝔽₂^(a·a)` take the `4^a` rank-one matrices `u vᵀ`. For a character `ξ ≠ 0`,
  `Σ_{u,v} (−1)^{uᵀξv} = 2^a·#ker(ξᵀ) ≤ 4^a/2`. With `Σ_u 1_S(u)1_S(u+g) = 2^{−k}Σ_ξ \hat{1_S}(ξ)²χ_ξ(g)` this gives at
  least `D|S||Sᶜ|/2^k ≥ D·min/2` cut edges. Unit matrices are rank one, so the generators span.
* *Valuation half.* With `β = 4^a`, each cut of the permutation's edges `v—πv` costs
  `β·#{v | S v ≠ S(πv)} ≤ 2β·min ≤ 4·#cut(S)`. So the permutation tensor (β bits per leg) is at most the expander's edge
  tensor (4 bits per edge) for every valuation without four-point violation. Duality turns this into `≲_O`.
* *Unpacking.* A sign restriction of `edge^{⊗n}` is a sign network on the Cayley graph (the edge tensor forces the
  two ends of each edge to agree, so the sum over legs is a sum over edge labels). On a connected graph, `J ≤ 2^w`
  networks with `l` bits add up to one with `l+w` bits (an extra label per edge, constant by connectivity). Then the
  dyadic format, then one slot per exponent: `5n` bits per edge, `K = 5`, threshold `n₀(C) ≤ a·C³`.

## 7. Still imported in step 9

| input | release theorem | size | plan |
|---|---|---|---|
| duality | `MemExpCondition.expBound_12` | 247 | **ours (Dec 31): `duality_own`, 0 release theorems, §10** |
| rerouting | `notPosHdiam` | 271 | after duality |
| four-point ⇒ flat | `MaxCondition_2.finsuppEqAdd` | 595 | step 10 thread (CN) |

## 8. Duality, read (Dec 31; Lean not started)

Statement (`Duality O`): if `F(S) ≤ F(T)` for every valuation `F` monotone for `≲_O`, then `S ≲_O T` (`T` integral,
nonzero). Release proof (`OrderDual.h0Push`, 247 release theorems), in our words:

1. **Rank function.** `ν_m(W) = min{J | W ≲_O GHZ_J ⊗ T^{⊗m}}`. It is monotone, subadditive on sums and `0` on `0`
   (needs the `≲_O` algebra: transitivity, tensoring, sums; ≈150 release theorems).
2. **Amplification.** If `S ≴_O T` there is `η > 0` with `S^{⊗m} ≴_O GHZ_J ⊗ T^{⊗m}` whenever `J ≤ e^{ηm}`
   (`univValueNonneg`, 76).
3. **A normalised limit.** `p_m(W) = e^{−ηm} ν_m(S^{⊗m}·W)` lies in a compact cone of functionals (bounded by
   `c(W)·p(1)`, Tychonoff); averaging `Σ_{m≤N} p_m` and letting `N → ∞` gives `f` with `f(1) = 1`,
   `e^η f(T·W) ≤ f(S·W)` and `f` monotone for `≲_O` (`mulIdentity_854`, 8).
4. **Zorn.** Among functionals dominated by `f` and respecting the same relations, a minimal one is multiplicative:
   a spectral point `φ` with `φ(T) < φ(S)` that is monotone for `≲_O` (`aevalIdentity_2`, `Cone.finInf`, 28).
5. **Back to a valuation.** `F(x) = log φ(push_y T)`. Every axiom is direct except `add`, which uses
   amplification again: `(S+T)^{⊗n} = Σ_k` (binomial terms), each a restriction of
   `GHZ_{C(n,k)} ⊗ S^{⊗k} ⊗ T^{⊗(n−k)}` with `C(n,k) ≤ 2^n`. So `φ(S+T)^n ≤ (n+1)(max·φ(GHZ_2))^n`, and the
   `n`-th root gives the axiom (`logMatrixPush`, `logIdentity_14`, 77).

Then `F(T) < F(S)` contradicts the hypothesis. Order of work: 1 and 2 (the `≲_O` algebra) first, since the rerouting
bound needs them too.

## 9. Duality in Lean, part 1: the `≲` algebra starts (Dec 31)

Own route, not the release's (`CardAccCondition` / `MaxConditionCondition` / `cardBound_74`):

* **Loose format** (`S09DualBits.Loose`): `θ S ≈ Σ_i c_i A_i(T) + Z` with integer matrices `|A_i| ≤ H`, real weights
  `|c_i| ≤ 1`, error `acc`, at most `J` terms. The release's signed dyadic format is the case `H = 1`
  (`loose_of_sign`).
* **Back to signed dyadic** (`loose_sign`): binary digits of each entry (`int_bits`, `|a| < 2^L` gives `L` signed
  digits), multilinear expansion over digit choices (`appR_bits`, `L^{|V|}` sign terms per term), weights rounded to
  `m/2^P` and `m` absorbed into one leg; terms whose weight is `2^{≥0}` are integers when `T` is integral and move to
  `Z`. Cost: `J·(P+L)^{|V|}` terms, extra error `J·2^{-P}·H^{|V|}·Σ|T|`.
* **Composition at one power** (`S09DualComp`): `loose_push` (push an approximation of `cT` through an integer
  restriction; error times `#Y·H^{|V|}`, entries `H·H'·max|Y_v|`), `loose_trans`.
* **Asymptotics** (`S09DualMem`): `mem_of_loose` (loose approximations at every power with `e^{ηn}` terms, entries
  `B^n`, error `e^{-(C+1)n}`, for `n ≥ aC³`, give `≲` for the polynomial class; `(nM)^{|V|} ≤ e^{ηn/2}` once
  `n ≥ M, (8|V|/η)²` via `log n < 2√n`), and **`mem_trans`** (transitivity of `≲_memC`, `U` integral): 0 release
  theorems.

* **Restrictions** (`S09DualRestr.mem_of_restr`): a rational restriction of an integral `T` is `≲ T`. Clear
  denominators, `S^{⊗n} = q^{-n|V|}A^{⊗n}(T^{⊗n})` exactly; the weight `θq^{-n|V|}` splits into integer part (to `Z`)
  and fractional part (weight in `[0,1)`). 0 release theorems.
* **Tensoring** (`S09DualKron.mem_kron`): `S ≲ T ⇒ S⊗U ≲ T⊗U` for integral `T, U` (matrix `A ⊗ id`, error times
  `(Σ|U|)^n`, absorbed by `C' = C + 1 + log(Σ|U|+1)`; `loose_rename` transports along `(X×W)^n ≅ X^n × W^n`).
  0 release theorems.

Next: sums (`F ≲ GHZ_J⊗B, G ≲ GHZ_{J'}⊗B ⇒ F⊕G ≲ GHZ_{J+J'}⊗B`), then the rank function and amplification
(§8 steps 1–2).

Note on sums (for the next session). The release's `existsIntegralCondition` is
`F ≲ GHZ_J⊗B, G ≲ GHZ_{J'}⊗B ⇒ F + G ≲ GHZ_{J+J'}⊗B`. Our route: `(F⊕G)^{⊗n}` is block diagonal over words in
`{F, G}^n`; a block `F^{⊗k}⊗G^{⊗(n−k)}` with both `k, n−k` large is handled by `mem_kron`-style products of the two
approximations; a block with `k` small has no cheap approximation of `F^{⊗k}` by `B^{⊗k}`, but `F^{⊗k}` is a
restriction of `GHZ_{N^k}` (its support) and `GHZ_1 ≤ B` (`B ≠ 0`), so the GHZ on the right absorbs it at a cost
`N^k ≤ e^{ηn}` for `k ≤ εn`. Then `F + G` is a restriction of `F ⊕ G`, so `mem_of_restr` and `mem_trans` finish.

Sums, worked out further (Dec 31, 05:10 UTC):

* Reduce to direct sums: `F + F'` is a restriction of `F ⊕ F'` (all legs left or all legs right), so
  `mem_of_restr` and `mem_trans` reduce `F + F' ≲ GHZ_{J+J'}⊗B` to `F ⊕ F' ≲ (GHZ_J⊗B) ⊕ (GHZ_{J'}⊗B)`, and the
  right side is a restriction of `GHZ_{J+J'}⊗B`.
* `(F⊕F')^{⊗n}` is block diagonal over words `w ∈ {L,R}^n` (zero where legs disagree). Words with the same number
  `k` of `L`s have the same approximation up to permuting coordinates, so the same weights; combine them into one
  block-diagonal matrix per term. Count `Σ_k J_k ≤ (n+1)·max_k J_k`, not `2^n`.
* Block `k`: if `k, n−k ≥ n₀(C)`, take the product of the two approximations (counts and errors multiply). If
  `k < n₀`, write `F^{⊗k}` exactly as `≤ N^k` rank-one terms, each a sign restriction of the nonzero integral target
  block times a weight (the weight's integer part goes to `Z`), at a cost `N^{n₀} ≤ e^{ηn/3}` once `n ≥ 3n₀ log N/η`;
  polynomial `n₀` keeps this in the class.
* Why sums can't be skipped: a route through monoid homomorphisms only (Riesz extension, order unit `GHZ_2`) gives a
  multiplicative monotone `φ`, but the valuation's `add` axiom (`val(S+T) ≤ max + val GHZ_2`) needs `φ(F⊕F') ≤
  φ(F)+φ(F')`, which only the additive structure provides.

**Done in Lean (Dec 31, 06:20 UTC):** `S09DualProd` (`loose_exact`, `loose_prod`), `S09DualBlock` (`loose_block`),
`S09DualWord` (`dsum`, patterns, `blockEquiv`, `extM`, `loose_fin`), `S09DualSum` (`loose_dsum`), `S09DualSumMem`
(`per_power`: approximations of every `F^{⊗m}`, `m ≤ n`, at error `e^{-Cn}`; **`mem_dsum`**: `F ≲ T, F' ≲ T' ⇒
F ⊕ F' ≲ T ⊕ T'` for integral nonzero `T, T'` and integral `F'`). 0 release theorems.

Size estimate (before the sums were done): sums ≈ 600 lines; rank function and amplification ≈ 300; compactness and Zorn ≈ 400 (Mathlib's
Tychonoff and Zorn); valuation step ≈ 300. Several sessions.

## 10. Duality is ours (Dec 31)

`OwnAbc.Step9.duality_own : Duality memC` and `step9_own''` (step 9 from step 8 given four-point ⇒ flat and
rerouting only) audit at **0 release theorems**. Files and the math, in order:

1. **Cones** (`S09DualCone`, Mathlib only). A set `C` of functionals on a monoid-up-to-`C`, closed, a convex cone,
   stable under `f ↦ f(S·_)`, with `0 ≤ f(U) ≤ c(U)·f(1)`. Normalised members are compact (Tychonoff);
   approximate linear constraints have exact solutions (ultrafilter limit). **Dichotomy**: for `S` and `l > 0`, the
   Cesàro sums of `l^{-n} f(S^n·_)` give a member with `l·g ≤ g(S·_)` everywhere or `g(S·_) ≤ l·g` everywhere.
   **Multiplicative point**: finite intersections over pairs `(S, l)` (dichotomy, then cut the cone), compactness;
   then `g(SU) = g(S)g(U)` from both inequalities at `l = g(S) ± δ`. **Averaging**: `l·p_{m+1}(TW) ≤ p_m(SW)` and
   `p_{m+1}(1) ≥ 1` give a normalised `f` with `l·f(TW) ≤ f(SW)` (sum `p_0..p_N`, divide, limit).
2. **Exact restrictions** (`S09DualRAlg`): reindexing, composition, Kronecker products, zero, scalars, the unit,
   **pushing labels** (fix unread coordinates at a base point), `F+G ≼ F ⊕ G`, `U ≼ GHZ_J ⊗ B` once `J` exceeds the
   entry count, `GHZ_J⊗B ⊕ GHZ_{J'}⊗B ≼ GHZ_{J+J'}⊗B`.
3. **One-alphabet tensors** (`S09DualOb`): objects `Ob V`, product `⊗`, unit; `Pt ψ` = monotone under `≼`,
   subadditive, `ψ(0) = 0`. These form a cone with `c(U) = #entries` (`U = Σ_x U(x)δ_x`, each `≼ 1`).
4. **Rank function** (`S09DualRank`): `ν_B(U) = min{J | U ≲ GHZ_J ⊗ B}`. Monotone (rational `≼` then `≲`, by
   clearing denominators), subadditive (`F+G ≼ qF ⊕ qG ≲ … ≼ GHZ_{J+J'}⊗B`, with `F ≲ GHZ_0⊗B ⇒ F = 0` for the
   edge case), respects `≲` after tensoring with any `U`, and the **power step**
   `ν_{T^{m+1}}(S^{m+1}TW) ≤ ν_{T^m}(S^m SW)`.
5. **Amplification** (`S09DualAmp`): `(GHZ_J ⊗ U)^{⊗k}` is `J^k` integer slices of `U^{⊗k}`, so a GHZ factor costs
   only a count; powers of powers are powers; a leftover `S^{⊗r}`, `r < m`, is exact by rank-one pieces. Hence if
   every `η` has `S^m ≲ GHZ_J ⊗ T^m` with `J ≤ e^{ηm}`, then `S ≲ T`.
6. **Spectral point** (`S09DualPoint.spectral`): from `S ≴ T`, amplification gives `η`; `p_m(W) =
   e^{-ηm}ν_{T^m}(S^m W)` averages to `f` with `e^η f(TW) ≤ f(SW)`; a multiplicative point of the cone cut by these
   relations and by `≲` between integral tensors has `φ(T) < φ(S)`.
7. **Binomial bound** (`S09DualBinom`): for monotone, subadditive, multiplicative, normalised `ψ` on tensors with legs
   `V`: `(S+T)^{⊗n} ≼ (S⊕T)^{⊗n} = Σ_k D_k`, `D_k ≼ G_k ⊗ S^{⊗k} ⊗ T^{⊗(n−k)}` with `G_k` the GHZ tensor on
   weight-`k` words, `G_k ≼ GHZ_2^{⊗n}`. So `ψ(S+T)^n ≤ (n+1)(max·ψ(GHZ_2))^n`; `n`-th roots.
8. **Valuation** (`S09DualVal`): `val(T, y) = log φ(push_y T)`; `≲` survives pushing labels (`mem_push`), so
   `distLeAdd memC` holds; `add` is the binomial bound; `const`: a tensor reading one leg is `≼ 1`.
9. **Duality** (`S09DualFinal.duality_own`): if `S ≴ T` then `push_id S ≴ push_id T`, the spectral point separates
   them, and its valuation contradicts the hypothesis.

Open targets: moves **T2** only (the existence chain is more ours). T1 does not move: the spectral point is
obtained by compactness (Tychonoff, ultrafilter limits), not constructed.

## 11. The rerouting bound: our own proof (plan, Dec 31)

Target: `Rerouting := ¬LB → ¬FlatCondition_2 memC` (release `notPosHdiam`, 269 release theorems). Read against
`research/human-proof-6-11/resists/gadget-bounds.md` §2; the proof below is ours and differs in the bookkeeping.
No duality and no compactness enter. Constants are loose on purpose (κ = 100, error rate 1/1000, u large).

**Input (no conversion lemma needed).** ¬LB gives, for any fixed `C'` and all large `u`, `J ≤ 2^{u/1000}` dyadic
square tables and an integer `Z` with `|2^{-C'u} E − Σ t_j − Z| ≤ 2^{-2C'u}` (E = `[x₀ = x₂][x₁ = x₃]` on `Q⁴`,
`Q = [2^u]`). Multiply by `2^{C'u−1}`; a table times `2^m` is a table with smaller `h`, plus an integer when `h < m`.
So `|½E − Σ t'_j − Z'| ≤ 2^{-C'u}`. Put `L₀ = 2Σt'`, `L₂ = 2Z'`, `L₁ = E − L₀ − L₂`. Then `X := L₀ + L₁ = E − L₂`
is integral, `L₂ ∈ 2ℤ`, `‖L₁‖₁ ≤ e := 2^{(5−C')u}`, `‖L₀‖₁, ‖L₂‖₁ ≤ b := 2^{8u}`.

**Square networks.** A *cycle network* on legs 0–1–2–3–0 with side bit counts `(n₀₁, n₁₂, n₂₃, n₃₀)` is
`Σ_{side bits} Π_l a_l(w_l, bits of the two sides at l)` with integer `a_l`. A table `t'` is `2^{-h}` times one
with bits `(p, u−p, p, u−p)`. Any tensor `D·L` with `D·L` integral is one with bits `(u, 2u, u, 0)` (a path).
Products over `k` letters add the bit counts. A sum of `M ≤ 2^λ` cycle networks with the same counts is one with
`λ` more bits on every side (carry the summand's name around the cycle; each leg checks its two sides agree).

**Cell tensors.** For a cell with `k` factors, `E^{⊗k} = Σ_{σ,τ} B^{σ,τ}` where `B^{σ,τ}` sums the words with `σ`
factors `L₂`, `τ` factors `L₁`, rest `L₀` (two uses of `Π(f+g) = Σ_S Π_S f Π_{Sᶜ} g`). `Σ_τ B^{σ,τ} ∈ 2^σ ℤ`
(only `X`, `L₂` appear). Expanding each `L₀ = Σ_j 2t'_j` and grouping by `P = Σ p_j`: `B^{σ,τ} = Σ_P B^{σ,τ,P}` with
`D^k B^{σ,τ,P}` a cycle network with bits `(P + uμ + λ, u(k−μ) − P + 2uμ + λ, P + uμ + λ, u(k−μ) − P + λ)`,
`μ = σ + τ`, `λ = k(2 + ⌈log₂ J⌉)`. Total bits per cell `2uk + 2uμ + 4λ`: **an `L₀` factor costs 2u bits, any
other factor 4u**.

**The fine grid.** Cells `(a, c) ∈ [g]²`, `g = κh`; fine edges `inl(a, c)` (`a ≤ g`) and `inr(a, c)` (`c ≤ g`).
Cell legs: 0 = `inl(a,c)`, 1 = `inr(a,c)`, 2 = `inl(a+1,c)`, 3 = `inr(a,c+1)`. Positions in `ℤ²`:
`inl(a,c) ↦ (a−c, a+c)`, `inr(a,c) ↦ (a−c+1, a+c)`. So each cell is a unit lattice square with legs at its
corners in cyclic order; the crossing pairs (0,2), (1,3) are its **diagonals** (length √2), the cycle network's
sides are its **sides** (length 1). Row `c` and column `a` are straight fine wires along the two diagonal
directions. The contraction of `E^{⊗k}` in every cell, with the boundary edges matched to given words, is the
product of the `2g` fine wires of alphabet `Q^k`.

**Regrouping (n copies of W).** `W` = the `2κ` coarse wires of alphabet `Q` from `(−j, j)` to `(κ−j, κ+j)` and from
`(j, j)` to `(j−κ, j+κ)` (`j < κ`), each of length `κ√2`: `W = edgesT`. With `h = ⌈C⌉`, `k = ⌈n/h⌉`, fine wire
`hj + r` carries copies `rk + t < n` of coarse wire `j`. So `W^{⊗n}` = the fine-grid contraction above.

**Truncation.** Expand every cell into `Σ_{σ,τ}`. Type families with `Σσ ≥ A` sum to `2^A ℤ`; those with `Σσ < A ≤ Στ`
are *bad*, of total size `≤ 16^N e^A b^N ≤ 2^{-N}` (`N = kg²`, `A = ⌊N/1000⌋ + 1`, `C' = 10⁴`); the rest are *good*.
Write `θ = m + θ₁ + r`, `θ₁ ∈ 2^{-A}ℤ ∩ [0,1)`, `|r| ≤ 2^{-A}`: `θ·W^{⊗n} − θ₁·good ∈ ℤ + [−2^{1−A}, 2^{1−A}]`.

**Placement (random shift).** Round fine points by `m ↦ ⌊(m + s)/h⌋` in both coordinates, `s ∈ [h]`, then clamp
into `Λ = [−κ, κ] × [0, 2κ]` (clamping is 1-Lipschitz). A side moves one coordinate by 1, and for exactly one
`s` its two ends round apart (by 1). So some `s` makes `Σ bits · |rounded side| ≤ (1/h) Σ bits` for any loads.
Boundary fine points round within `ℓ∞`-distance 1 of their coarse endpoint.

**Wiring.** A contraction of local integer factors (bits `ξ` homed at coarse points, factors at coarse points) is an
integer restriction of `N^{⊗m}` when each coarse edge `e` carries `k_e ≥ r_e / L_e` copies, where `r_e` is the number
of bits read across `e` and `N = Σ_e N_e` is the direct sum over ordered pairs of distinct points of the wire with
`L_e = ⌈u / (|e| log 2)⌉` bits. With `Σ_e k_e ≤ (log 2/u)·Σ_bits |e| + |E|` and the shift above,
`Σ k_e ≤ n · 1.01 · log 2 · (2.01κ² + 8κ) + |E| ≤ βn` for `β = 14 700`.

**Count, size, conversion.** Summands: good type families × `P`-families, at most `(3un)^{12κ²C²} ≤ e^{ηn}` once
`n ≥ aC³`. Coefficients `θ₁/D^N ∈ [−1, 1]`. Matrix entries `≤ B^{Cn}` (all bits and factors are counted).
A variant of `mem_of_loose` with entries `≤ B^{Cn}` gives `W ≲_memC N^{⊗β}`.

**Flat.** `F(W) = 2κ · u log 2 · κ√2` (`val_edgesT`), `F(N) ≤ u + c` (each wire costs `L_e |e| log 2 ≤ u + |e| log 2`;
the add axiom costs one GHZ value per summand, a constant of `Λ`). For `u ≥ 100c`:
`19 603 u ≤ F(W) ≤ β F(N) ≤ 14 700 · 1.01 u`, a contradiction.

Lean files (planned): `S09RerData` (input), `S09RerCyc` (cycle networks, cells), `S09RerGrid` (grid, wires,
truncation), `S09RerShift` (placement), `S09RerWire` (contraction ⇒ restriction of `N^{⊗m}`), `S09RerFlat`
(valuation bounds), `S09RerMain` (assembly).

**Done in Lean (Dec 31).** `OwnAbc.Step9.Rer.rerouting_own : Rerouting`, 0 release theorems in its closure
(29,229 constants; axioms propext, Classical.choice, Quot.sound). With it, `OwnAbc.Step9.step9_own'''` derives
`DyadicCycleLowerBound` from step 8's input and `FourPointFlat memC` (step 10) only; also 0 release theorems.
Files, in order: `S09RerData` (input), `S09RerWire` (contraction ⇒ restriction), `S09RerFlat` (valuation
bounds), `S09RerCyc`, `S09RerCell` (cycle networks, cells), `S09RerGrid`, `S09RerCoarse` (grid, regrouping),
`S09RerPlace`, `S09RerShift` (placement, random shift), `S09RerTrunc` (high/bad/good split), `S09RerLoose`
(loose ⇒ `≲_memC` with entries `B^{(⌈C⌉+1)n}`), `S09RerGood` (good key families are restrictions; cost),
`S09RerCore` (one loose approximation per `n`), `S09RerMain` (numerics, flat side, final proof).
Constants actually used: `κ = 100`, `β = 21 000`, input precision `C' = 8000` (`data_of_notLB`), `u ≥ 8000`,
`h = ⌈C⌉`, `k = ⌊n/h⌋ + 1`, `A = ⌊k g²/1000⌋ + 1`, `λ = 2^{8000u}` in the bad-part weight, `lb = ⌊u/1000⌋ + 2`
bits per summand name. Cost per copy `≤ 20 890 (n + h) + 4 + |E| ≤ 21 000 n` once `n ≥ 10⁸`, `10⁶ h ≤ n`.
Count of good families `≤ (10un)^{6g²} ≤ e^{ηn}` by the case split `K L ≤ aC` or `C < K L` with
`(K log(10un))³ ≤ n` eventually. Flat: `20 000√2 · u log 2 ≤ 21 000 (log 2 · (u + 400) + |E| · ghz)` fails once
`u ≥ 8000 + 5 |E| ghz`. Masses: `Σ_ℓ wt_ℓ ‖L_ℓ‖₁ ≤ D 2^{7u+4}` (each `L₀`-letter `‖·‖₁ ≤ 2D 64^u`).
