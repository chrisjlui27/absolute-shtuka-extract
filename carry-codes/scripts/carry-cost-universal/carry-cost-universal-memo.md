# Universal carry cost: how many hidden Fano pieces a dependency can carry

Dec 25, 2026. Thread "Bound Fano pieces to get a carry cost". Follows `research/matroid-carry/` (PR 56), `research/carry-readings/` (PR 59), `research/carry-cost-bound/` (PR 51), `research/bounded-cost-carry/` (PR 49), `research/two-code-lift/` (PR 47).

Marks: **[Lean]** compiled in `carry-codes` (file `src/CarryCodes/MatrixSpace.lean`, copy in `lean/`), `#print axioms` = propext, Classical.choice, Quot.sound. **[hand]** proof written here. **[exact]** finite computation (`scripts/`, outputs `*-out.txt`). **[open]**.

Readings as before: R1 = c(S) ≤ λ·m for a universal λ; R2 = sub-exponential price under tensor powers.

## Verdict

1. **The number of independent hidden Fano pieces is at most linear, so it is not where R1 can fail.** Flatten S along B⊗C: every carry class lives in A ⊗ (M/W), where M = B⊗C and W = span{bᵢ⊗cᵢ}, and each rank-one term contributes a rank-one *matrix* there. So the number of independent obstructions a dependency can carry, measured by the flattening rank ρ(S), is at most min(dim A, codim W) ≤ m, in each of the three flattenings [hand]. Direct sums reach this: **c(S₁ ⊕ … ⊕ S_k) ≥ #{j : S_j obstructed}** for every k and every ℓ [hand, §2]. So k disjoint Fano copies cost exactly k terms (only k = 2 was known, by exhaustive search).
2. **R1 now reduces to the price of a single piece.** c(S) ≤ ρ(S)·κ(S), where κ is the rank-metric covering radius of the flattening space W (§3) [hand]. Also **c(S) ≤ codim W** in any flattening [Lean, `cost_le_codim`]. So R1 fails only if every flattening space of a family has an unbounded rank covering radius *and* the obstruction actually needs high-rank matrices. No such family is known, and none was found.
3. **The matrix-space conjecture L\* of PR 59 is false [Lean].** The flattening lemma (`flatten_lift`) shows: if any flattening space W of a dependency has a lift containing rank-one lifts of the flattened terms, the dependency lifts. So the Fano dependency refutes L\* (`not_LStar_fano`): W = {X ∈ 𝔽₂^{3×7} : p·X_p = 0 for each Fano point p}, dim 14, has no saturated ℤ/4-lift containing rank-one lifts of its 49 rank-one points [also exact with PR 59's own solver `wlift.solve`]. PR 59 tested up to 6×6, and the smallest counterexample here is 3×7.
4. **This revives the tensor-power family as a possible R1/R2 separator [exact].** PR 59 said the family could only separate R1 from R2 on a minimal-rank tensor with two optimal decompositions whose union doesn't lift, and that no instance existed. Here is one. Take T ∈ 𝔽₂^{7×7×46}: W is the (B,C) flattening space of the Fano dependency (dim 46, codim 3), and P, Q are two rank-one bases of W whose union is the 49 Fano points. P ⊎ Q (92 terms) does not lift, and its cost is exactly 1 (codim of the tangent span 44; one fix e₁⊗e₁⊗e₄₆, checked). On Dₖ = P^{⊗k} ⊎ Q^{⊗k}, 46^{k−1}/rank(Φ) ≤ c(Dₖ) ≤ k·46^{k−1} with rank(Φ) ≤ 49. So **R1 holds on this family iff c(Dₖ) = O(46^{k−1})**, i.e. iff PR 51's "factor k" is not real. R2 holds either way. Deciding it needs D₂ (49×49×2116), which is out of exhaustive range. One structural fact: none of the 13,440 single-term fixes of D₁ has its (B,C) part in W.
5. **The two-basis form of L\* survives on the small Fano space.** In 3×7, every greedy-minimal failing subset of the 49 points has 30–33 points, more than the 28 = 2·dim W of two bases. In 200 random pairs of rank-one bases, none failed. So minimal-rank tensors with a 3×7 matrix space give no instance; the 7×7 flattening does.
6. **Odd ℓ: the ℓ = 3 picture matches ℓ = 2 [exact].** Explicit obstructed dependencies of singular points of the diagonal form: Möbius–Kantor (AG(2,3)∖e, 34 terms, tangent codim 1) and AG(2,3) (50 terms, codim 20). Each has cost exactly 1, with a single fix e₃ ⊗ e₈ ⊗ z (resp. e₃ ⊗ e₉ ⊗ z). Obstructions needed y, z of weight 3: weight ≤ 2 singular points give none (1,160 resp. 1,656 kernel vectors, all even). The direct-sum lower bound (item 1) and the flattening lemma (item 3) hold verbatim mod ℓ², so L\* fails at ℓ = 3 too (via Möbius–Kantor) [hand].
7. **Reed–Muller triorthogonal families all lift [exact].** An m-term dependency is the same thing as a code triple (C_A, C_B, C_C) of length m with C_A * C_B ⊥ C_C (§4). RM(r₁,n), RM(r₂,n), RM(r₃,n) with r₁+r₂+r₃ = n−1 are the natural wide family: all three factors wide, slice bound super-linear, tangent codim up to 16,170. Yet E ∈ Tan in every case (n ≤ 7, (1,1,1), (1,1,2), (1,2,2), (1,1,3), (1,2,3), (2,2,2)). So the obvious wide algebraic family carries no carry at all.
8. **A basis-dependent upper bound that explains the small costs seen [hand].** E = Σ_{i<j} uᵢ∘uⱼ (Hadamard products in a fixed basis), so c(S) ≤ h(S) := dim((Tan + span{uᵢ∘uⱼ})/Tan). Pairs whose supports are disjoint in one factor contribute 0. Pairs whose supports are nested in two factors at the same index lie in the tangent. In point coordinates h is tiny: Fano 1; F⊕F 2; PG(3,2) plane sums 1–2; PG(4,2) plane sums 1–4 (m up to 560). In a random basis h jumps to the full codimension (216 for F⊕F). So the natural basis is what keeps costs small, and h by itself gives no general bound.

**Net for the open item.** R1 vs R2 is still open. What changed:
- The "many independent Fano diagonals" route to breaking R1 is closed: their number is at most the smallest factor dimension. They add exactly in direct sum, so that count is linear.
- What remains is the price per piece, a rank-metric covering-radius question on flattening spaces.
- The tensor-power family now has a concrete instance (7×7×46) on which R1 and R2 could differ. The single number to compute is the growth of c(Dₖ)/46^{k−1}.

## 1. Flattening

Write S = (aᵢ⊗bᵢ⊗cᵢ), Σuᵢ = 0, and view V = A ⊗ M with M = B⊗C and Mᵢ = bᵢ⊗cᵢ. Tan_S ⊇ Σᵢ A⊗Mᵢ = A⊗W. Hence V/Tan_S = (A⊗M/W) / Σᵢ aᵢ⊗π(T_{Mᵢ}), where π: M → M/W and T_{Mᵢ} = B⊗cᵢ + bᵢ⊗C is the matrix tangent. A rank-one x⊗y⊗z maps to x⊗π(y⊗z), a rank-one matrix. So:

- **Lower bound:** c(S) ≥ ρ(S) := min over τ ∈ Σᵢ aᵢ⊗π(T_{Mᵢ}) of rank(Ē + τ), where Ē is the image of E, viewed as a matrix A* → M/W. Note ρ ≤ min(dim A, dim M/W).
- **Exact form:** c(S) = min_τ of the rank of Ē + τ with respect to the "rank-one" set {α ⊗ π(y⊗z)}.
- **Codim bound [Lean `cost_le_codim`]:** choose rank-one y_l⊗z_l (l ≤ q) spanning M modulo W. Then E ≡ Σ_l α_l⊗y_l⊗z_l mod A⊗W. The A⊗W part is absorbed by re-lifting the aᵢ (aᵢ ↦ ãᵢ + 2δᵢ). So c(S) ≤ q = codim W.
- **Flattening lemma [Lean `flatten_lift`]:** let P be a saturated ℤ/4-submodule of M̃ that reduces into W and contains rank-one lifts Ñᵢ of all Mᵢ. Then Xₕ := Σᵢ c̃ᵢ[h]·Ñᵢ ∈ P is even, so Xₕ = 2Yₕ with Yₕ ∈ P. Then Yₕ mod 2 = Σᵢ δᵢₕ Mᵢ, and re-lifting the remaining factor by −2δ makes the lifted dependency vanish mod 4. Stated in Lean for the (A,C) flattening, with any N, r, s, t.

## 2. Direct sums: one term per obstructed block [hand]

Let S = S₁ ⊕ … ⊕ S_k, with each S_j in A_j⊗B_j⊗C_j and the blocks independent, and let W_j = span{b⊗c : u ∈ S_j}. Tan_S splits over the k³ blocks. The block (j′, j, j) with j′ ≠ j receives only A_{j′}⊗W_j, from S_j's A-tangents. Suppose E + Σ_{t≤c} x_t⊗y_t⊗z_t ∈ Tan_S, and split x_t = Σ_j x_{t,j}, and likewise y_t, z_t. Put

𝔐 = Σ_t (⊕_{j′} x_{t,j′}) ⊗ (⊕_j π_j(y_{t,j}⊗z_{t,j})) ∈ (⊕A_j) ⊗ (⊕ M_j/W_j).

The off-diagonal block (j′, j) is the image of the (j′, j, j) component of Σ r_t, which lies in A_{j′}⊗W_j, so it is 0. The diagonal block N_j is nonzero whenever S_j is obstructed: otherwise Σ_t x_{t,j}⊗y_{t,j}⊗z_{t,j} ∈ A_j⊗W_j ⊆ Tan_{S_j}, and then E_j ∈ Tan_{S_j}. So 𝔐 is block-diagonal with that many nonzero blocks, while it is a sum of c rank-one matrices. Hence c ≥ #obstructed blocks, and more precisely c ≥ Σ_j ρ(S_j). With subadditivity (PR 49), c(⊕S_j) = k when each piece costs 1. Over 𝔽_ℓ the argument is unchanged.

## 3. Price per piece: rank covering radius [hand]

Write Ē + τ = Σ_{s≤ρ} α_s ⊗ β̄_s. Each β̄_s ∈ M/W has a representative β_s ∈ β̄_s + W of rank ≤ κ(W) := max over cosets of the min rank, i.e. the covering radius of W in the rank metric. So α_s⊗β_s is a sum of ≤ κ rank-one 3-tensors, which gives c(S) ≤ ρ(S)·κ(W) for each flattening. Together with ρ ≤ dim A:

**c(S) ≤ min over the three flattenings of dim(A_F)·κ(W_F), and c(S) ≤ min_F codim(W_F).**

So R1 can fail only on families where every flattening space has a large rank covering radius *and* the obstruction can't be routed through low-rank cosets. For W spanned by m rank-one matrices in s×t, codim ≥ st − m, so the sphere-covering bound allows κ up to about (st − m)/(s+t). The question is whether carries ever use that room. **[open]**

## 4. Dependencies are triorthogonal code triples [hand]

Let the columns of the label matrices be codewords: C_A = column space of (aᵢ)ᵢ, and likewise C_B, C_C, all of length m. Then Σᵢ aᵢ⊗bᵢ⊗cᵢ = 0 ⇔ Σᵢ xᵢyᵢzᵢ = 0 for all x ∈ C_A, y ∈ C_B, z ∈ C_C, i.e. C_A * C_B ⊥ C_C. Any ℤ/4-lift of the three generator matrices gives rank-one lifts of the terms, so lifting mod 4 ⇔ lifting the generator matrices so that the triple products vanish mod 4. The carry is E[s,t,u] = wt(g_s * g_t * g_u)/2 mod 2. Cost = the least number of doubled columns to append. For generic codes (dim C_A · dim C_B < m), Tan_S = V and there is no carry. Obstructions need Schur-small codes (products of low dimension), which is why matroid and RM families are where to look. The RM family lifts (verdict 7). This is the setting of triorthogonal codes in magic-state distillation (Bravyi–Haah); I did not find the mod-4 lifting question treated there.

## 5. The 7×7×46 instance [exact]

`d1.py`, `d1cost.py`, `fixes.py`; data `PQ77.json`, `D1terms.json`.
- W = span of the 49 (B,C) slices bᵢ⊗cᵢ of the Fano dependency: dim 46 in 𝔽₂^{7×7}. 46 points form a basis P, and the 3 others plus 43 of P form a basis Q.
- PR 59's solver: no lift of W contains rank-one lifts of P ∪ Q. As a 3-tensor, P ⊎ Q (92 terms, 7×7×46) has tangent codim 44 and E ∉ Tan. `cost1` finds the fix e₁⊗e₁⊗e₄₆, and E + r ∈ Tan is re-checked.
- All 127×127 pairs (x, y): 13,440 admit a single-term fix (affine z-spaces of dim 19 or 21), and none has x⊗y ∈ W. That is expected: x⊗y ∈ W gives a term in W⊗C ⊆ Tan.
- Bounds on Dₖ: the upper bound k·c·rank(T^{⊗(k−1)}) = k·46^{k−1} comes from PR 51's telescoping. For the lower bound, contract one slot with a certificate Φ (Φ(E₁) = 1, Φ ⊥ Tan). This kills Tan_{Dₖ} and sends E_k to T^{⊗(k−1)}; a rank-one goes to a tensor of rank ≤ rank Φ ≤ 49. Here E₂ ≡ E₁⊗T + T⊗E₁ mod Tan_{D₂} exactly, from (X_P⊗X_P + X_Q⊗X_Q)/2 with X_P + X_Q = 2Z.

## 6. Matrix-space conjecture L\*: what survives

- **False in general:** 3×7, dim 14 (Fano diagonal space), and 7×7, dim 46. [Lean + exact]
- **Two-basis form (what the tensor-power lemma needs):** false in 7×7 (item 4), but holds in the 3×7 Fano space. Greedy-minimal failing sets there have 30–33 points, more than 28 = 2·14 [exact, 4 seeds]; random pairs: 0/200 fail.
- **What it was used for:** PR 59's conclusion "R1 holds on the tensor-power family granting L\*" is withdrawn. The family is now the live test (item 4).

## 7. For the Definition

The grading clause's finite-level carry price stays as PR 49/56 worded it. The refinement: the price is *additive over independent pieces* (direct-sum theorem), and the number of pieces is at most linear. Canonicity (R2) is untouched, and so is abc (upper form). The remaining question R1 is a rank-metric covering-radius statement about flattening spaces. It is not a matroid or foundation statement.

## 8. Next steps

1. Decide whether the factor k is real on the 7×7×46 family. A first target is a better lower bound on c(D₂) than 46/49: use all 44 annihilator functionals in both slots, not one certificate.
2. Find a dependency whose flattening spaces all have rank covering radius ≥ 2 *and* whose obstruction needs it (c > ρ). No example with c > ρ is known.
3. Lean the direct-sum lower bound (needs a general cost-lower-bound framework; the current Lean has only `CostLE`).
4. ℓ = 3: the 7×7×46 analogue from Möbius–Kantor, and the converse of the matroid theorem.

## Files

`scripts/` (they import `gf2.py`, `configs.py`, `run_cost.py`, `pg.py`, `cost1.c` from `../bounded-cost-carry/scripts/` and `search1.py`, `wlift.py` from `../carry-readings/scripts/`; copy those next to them):
- `gf2np.py`: packed GF(2) elimination.
- `rm.py`: Reed–Muller families (`rm-out.txt`).
- `hs.py`, `hs2.py`: the Hadamard-span bound h (`hs-out.txt`).
- `lstar.py`, `lstar_fano.py`: L\* tests on the flattenings (`lstar-out.txt`).
- `pq.py`, `pq2.py`, `minfail.py`: two-basis tests and minimal failing sets.
- `d1.py`, `d1cost.py`, `fixes.py`: the 7×7×46 instance (`d1cost-out.txt`, `fixes-out.txt`).
- `l3/`: ℓ = 3 tools (`l3.py`, `run_mk2.py` to find dependencies, `cost1_l3.py`) and the dependencies `dep_MK.pkl`, `dep_AG23.pkl`.

`lean/MatrixSpace.lean`: `flatten_lift`, `not_LStar_fano`, `cost_le_codim`.
