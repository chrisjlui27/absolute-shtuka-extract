# Are the layers with the largest c unique? (top face of the layer set)

## Referee corrections (26 Dec 2026)

Applied from the independent Fable referee report `research/layer-set/referee/referee-layer-set-ceiling.md` (new compiled lemma `Flat.lean` there). The ceiling c ≤ G(12) = 0.8806 with its equality case is confirmed as a paper proof, every step re-derived. The text below is unchanged.

- The ceiling is a paper theorem. Its two soft spots are closed: frame flatness is now compiled (`GaussianModel.isFlat_frame`, `exists_distributive_frame`; the source never proved it for Gaussian models), and the measure-algebra step is restated. "A distributive lattice with a modular dimension is a measure algebra" is false as worded; the correct statement is the Smiley–Horn–Tarski extension of a modular valuation to the generated Boolean algebra. The only machine-checked parts of the ceiling are frame flatness and the bound 0 ≤ ℓ ≤ 5.
- In the verdict, "all pair rows pinned" means pairs with one zero profile. Other one-frame values (J = E max_I …) are inference.
- The cited `atoms_eq_zero` is not a name in Sernau's tree at this commit.
- Unverified: the ergodic split of Case B (given deterministic V the numbers reproduce); that the duality J* is a layer; "release datum's exact pair field = c at its ceiling".
- Referee's remark, on paper: T_s with s > 1 is a map of layers whenever s²·V_q ≤ log q, so the ceiling is attained if and only if some layer has deterministic V_q = w·log q with one constant w > 0.

26 Dec 2026. Follows `research/layer-set/layer-set-memo.md` §5 (PR 80), which left open: *is the J-part of the
top face F_max = {L : c(L) = c_max} a single point?* Source read: Sernau `lsernau/abc-lean` @6b1a33c
(`LogVolume/Basic.lean`, `Model/Steps.lean`, `Model/OfLogVolume.lean`, `Profile/Basic.lean`, `Profile/Copies.lean`,
`Rank/Tails.lean`). Numerics: `checks.py` → `checks-out.txt` (seconds). No Lean this round.
Marks: **[S]** read in source; **[P]** proved on paper here; **[I]** inference, not checked.

## 0. Verdict

Not settled as a yes/no, but cut down to two precise questions, and one part is now decided.

1. **New ceiling.** Every layer has c(L) ≤ G(12) = **0.88060**, where G(R) = E min(5, (−1 − √R·Z)₊) for a
   standard normal Z. This replaces the ceiling 5 of the layer-set memo. Equality holds **exactly** when every frame
   of the layer is the standard Gaussian process: X_ξ ~ N(0, Σ ξₙ² log qₙ), jointly Gaussian with independent sites. **[P]**
2. **So if the top reaches the ceiling, the top face is pinned on everything c can see.** Then c_max = 0.8806 and
   every top layer has the same pair values (the Gaussian ones) and the same law on every frame. The J-part is then
   unique on all pair rows and all one-frame data, and any remaining freedom sits only on matrices whose columns
   need two different frames (the XOR-type configurations, bits a, b, a+b). **[P for pair rows and frame laws; I for
   all one-frame matrices]**
3. **Whether the ceiling is reached is open.** It is equivalent to the existence of a layer whose frame laws are
   exactly Gaussian, which is the content of the release datum's exact `pair` field (agg-vs-adelicmodel memo).
   Sernau's existence proof never computes the law, so it does not decide this.
4. **Whether the cross-frame part is pinned is open.** One structural handle: matroid duality J ↦ J*,
   J*(v; x, β) = Σβ + J(v^⊥; x, −β), negates every variable at once, keeps c exactly, and fixes all Gaussian frame
   data. So a top face that is a point must be self-dual. Whether J* is always a layer is unchecked. **[I]**

Plain reading: the most non-degenerate layer, if it exists at the Gaussian value, is "the Gaussian process" on
every single coordinate system. Whatever is left to choose is how different coordinate systems fit together.
That is exactly where earlier threads found the non-classical behaviour (XOR, the Fano no-go, the 0.824 triple in
the shear-line model).

## 1. What c reads

c(L) = inf over (g, ξ) with siteVariance ξ = 12 of ℓ_{g,ξ}(L) = M(0) − M(−5), with M(r) the pair value of the
labels (g·ofCoeffs ξ, 1), (0, r) **[S]**. By `invariant` (g moves both labels and fixes the zero profile)
ℓ_{g,ξ} = ℓ_{1,ξ}. So c reads only pair values on frame 1.

**Pair values are a law.** M is convex in r with slopes in [0,1] (`convexOn`, `raise`), and M(r) − r → 0 as
r → ∞ by Chernoff + `raise`. So M(r) = E max(X + 1, r) for one law μ_ξ. This law is the model's: the step
lattice at depth n is the t → ∞ limit of the layers of t·p, whose value is M_{tp}(−n) − M_{tp}(0) =
t(M_p(−n/t) − M_p(0)) → −n·μ(X + β < 0) (`Steps.lean`: `pairLogVolume_sub_le`'s computation, `tendsto_layers`,
homogeneity). Hence dim step(x, β) = μ(X + β ≥ 0). **[P from S]**
Then ℓ_ξ = E h(X_ξ), h(y) = min(5, (−1 − y)₊).

## 2. Frame 1 is a commutative probability space with exchangeable, rotation-stable sites

- The filtrations F(ofCoeffs ξ) of one frame lie in one distributive lattice (`IsFlat.exists_isDistributive`,
  via `splits_map_neg`; rotations-shears memo §10) **[S, as read there]**. A distributive lattice with a
  modular dimension of total 1, complete in its metric, is a measure algebra, so the frame is a probability space
  and each F(ξ) is a random variable X_ξ.
- In such a lattice the cone sum ∔ is the pointwise sum: the two inclusions of `filtration_ofCoeffs_add` force
  {X_{ξ+η} ≥ c} = {X_ξ + X_η ≥ c} (take a = X_ξ(ω), b = c − a). With homogeneity, X_ξ = Σ ξₙ Yₙ, Yₙ = X_{eₙ}. **[P]**
- Swapping the symbols of two sites with the same q is a local permutation that keeps frame 1, so (Yₙ) is
  separately exchangeable within each class of equal q. **[P]**
- A rotation maps ofCoeffs ξ to ofCoeffs(rotateCoeffs c ξ) (`rotate`, with k acting trivially) **[S]**, so the
  process (Yₙ) has the law of (c₀ Y_{copy₀ n} + c₁ Y_{copy₁ n}). **[P]**

**Lemma (Gaussian scale mixture).** There are random variances V_q ≥ 0 such that, given V, the Yₙ are independent
N(0, V_{qₙ}). *Proof.* de Finetti for separately exchangeable classes: given the directing measures Θ = (θ_q), the
Yₙ are independent with laws θ_{qₙ}. The rotated sequence is again separately exchangeable with directing measure
T_cθ = (c₀)_*θ ∗ (c₁)_*θ, so law(Θ) = law(T_cΘ). Thin tails (Chernoff) give finite conditional moments a.s.
Iterating c = (1/√2, 1/√2): the mean is multiplied by √2 each time, so it is 0 a.s.; and T^kθ → N(0, var θ)
(CLT), so Θ is a.s. Gaussian. **[P]**

This is how the missing `prod` field (gaussian-law-needed memo) is replaced: exchangeability gives conditional
independence, so rotations force Gaussian *scale mixtures*, not the exact Gaussian. The radial segment (L₀, L] of
the layer-set memo is the special case V = 0 with probability 1 − s. Rademacher laws (value 1.232 in the
information-layer memo) are excluded, consistent with `atoms_eq_zero`.

## 3. The ceiling

**Chernoff ⇒ V_q ≤ log q a.s.** Take ξ = s·eₙ, β = −s²v with v > log q, and suppose P(V_q ≥ v) = p > 0. Then
E max(X + β, 0) ≥ p·E(N(0, s²v) − s²v)₊ ≈ p·e^{−s²v/2}·poly(s), while Chernoff allows e^{−s²v + s² log q /2}.
Since v/2 < v − (log q)/2 exactly when v > log q, the bound fails for large s. **[P]** (`checks-out.txt`: e.g.
v = 1.2 log 2, p = 0.01 fails from s = 12.)

**G is strictly increasing.** For h as above, d/dσ E h(σZ) = φ(1/σ) − φ(6/σ) > 0. **[P]** (checked numerically.)

**Theorem.** ℓ_ξ(L) = E G(R_ξ) with R_ξ = Σ ξₙ² V_{qₙ} ≤ Σ ξₙ² log qₙ = 12. So ℓ_ξ ≤ G(12) = 0.88060 for every ξ,
hence c(L) ≤ 0.88060. Equality c(L) = G(12) forces R_ξ = 12 a.s. for every ξ; one site at a time gives
V_q = log q a.s. for all q, so Θ is deterministic and frame 1 is exactly the independent Gaussian process. Every
frame is the image of frame 1 under a symmetry, so the same holds in every frame. **[P]**

Note the true Gaussian satisfies Chernoff (E(X+β)₊ ≤ E e^{X+β} = e^{β+Q/2}), so the ceiling is not vacuous at
the law level; the question is only whether a whole layer realises it.

## 4. What the top face looks like in each case

**Case A, c_max = G(12).** F_max = layers with exact Gaussian frames. Pinned: all pair values
(E max(X + β, r), X ~ N(0, Q)), all frame step dimensions, so the model restricted to any frame is the standard
Gaussian process. One-frame matrices: in a common distributive frame the lattice Σ vᵢ π^{−βᵢ} U(xᵢ) splits over
the atoms, giving J(v; p) = E max_I Σ_{i∈I}(βᵢ + X_{ξᵢ}) **[I: needs J recovered from the steps by level
integration; true in the head-of-file picture]**. Free so far: values on matrices whose labels need two frames.
Smallest case: the bits a, b, a+b. Each pair fits in one frame (via (a, b) ↦ (a, a+b)), so each pair is two
independent Gaussians, but the triple does not, and the shear-line limit model gave a non-classical triple value
(0.824 at level 0). Whether the layer laws pin that value is the remaining open question.

**Case B, c_max < G(12).** Then V is genuinely random or not proportional to log q on every top layer. If the
model splits along the directing σ-algebra (ergodic decomposition; **[I]**), extreme layers have deterministic
V_q = ν(q), completely additive (the Z₆ ≅ Z₂ × Z₃ local permutation gives V₆ = V₂ + V₃), so ν(p) = w_p log p
with w_p ≤ 1. Best dilation then gives c = G(12·min w / max w) (`checks-out.txt`: w = (1, 0.8) gives 0.769;
(1, 0.5) gives 0.552). So in case B the top face is decided by which prime-weight vectors w are realisable:
this is the information-layer memo's wiggle W4 (ν(2) vs ν(3)) showing up as the obstruction to the top.

## 5. Corrections and consequences for earlier notes

- Layer-set memo §3 ceiling: 5 → 0.88060 (G(12)); the "Gaussian value 0.881" quoted there is the exact maximum
  possible, not just one example.
- Information-layer memo: "Rademacher var 12 passes (1.232)" holds for the bare pair field, but no layer can have
  Rademacher frame laws; rotations + exchangeability exclude it.
- The release datum's exact `pair` field is "c at its ceiling" in Sernau's language. If the release datum can be
  made rotation-invariant and convex in coefficients (the two missing items in agg-vs-adelicmodel), it would land
  on Sernau's top face and settle case A.

## 6. Next

- Settle case A vs B: either push a release-style exact-law datum into Sernau's format (needs rotation invariance
  and convexity in coefficients), or show the Banach-mean layer has deterministic V.
- Cross-frame pinning: compute the range of the XOR-triple value allowed by the layer laws with Gaussian pairs
  (LP over the 2×3 and 1×3 matrices with S₃ and rotation constraints), and check whether duality J ↦ J* is a
  layer (rule `vol_le_of_ker_mul_le_ker` under matroid duality).
- Lean: the ceiling needs de Finetti and a CLT on Sernau's tree, both missing from Mathlib in this form. The
  Chernoff ⇒ V ≤ log q step and the monotonicity of G are small enough to compile.
