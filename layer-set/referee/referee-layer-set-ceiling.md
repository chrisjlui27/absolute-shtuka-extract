# Referee report: the set of all layers and the ceiling c ≤ G(12) = 0.8806

26 Dec 2026. Independent referee (Fable) of `research/layer-set/layer-set-memo.md` (PR 80),
`research/layer-set/top-face/top-face-memo.md` (PR 85), and §2 of
`research/entropy-growth-layer/entropy-growth-layer-memo.md`.

What I did: read Sernau's source at 6b1a33c myself (`LogVolume/Basic`, `ProductFormula/Defs`, `Profile/Basic`,
`Profile/Copies`, `Model/Basic`, `Model/Laws`, `Model/Rotation`, `Model/Steps`, `Model/OfLogVolume`,
`Foundations/Filtration/Split`, `Lib/CatZero/Flat`, `Lib/CatZero/Opposite`, `Lib/ValuedLattice/Basic`);
rebuilt the tree here (Lean 4.36.0, Mathlib cache) and recompiled `layer-set/Convex.lean`; re-derived every
step of the ceiling proof on paper; recomputed the numbers with separate code; and compiled one new lemma
(`Flat.lean`, this folder) for the one step of the ceiling proof that was cited but not in the source.

Marks: **CONFIRMED** (I re-derived or recompiled it), **CORRECTED** (true after a stated change),
**UNVERIFIED** (not checked or not checkable here; reason given).

## 0. Verdict

The headline results stand. The set of layers is convex (Lean, recompiled). The ceiling c ≤ G(12) = 0.88060
with its equality case is a correct paper proof: I found no gap that changes the statement, and the two places
where the write-up was thin are now closed (one by a compiled lemma, one by a standard extension theorem).
Corrections are of wording and scope, listed in §4. The largest one: "truncated cone" should be "star-shaped
towards the classical datum", and "never a point, unconditionally" holds only in the c > 0 reading, not in
Sernau's literal type with the fixed e⁻⁵.

## 1. Layer-set memo (PR 80)

| # | Claim | Status | Note |
|---|---|---|---|
| 1 | Rung = `LocalLogVolumeFamily K`; fields as listed | CONFIRMED | Read in source. |
| 2 | Convex: `LayerSet.mix` is a `LocalLogVolumeFamily` | CONFIRMED | Recompiled here, exit 0, axioms `[propext, Classical.choice, Quot.sound]`. Statement is what the memo says, for Sernau's own type (fixed e⁻⁵). |
| 3 | ℓ affine along segments; ℓ(f₀)=0 ⇒ ℓ(mix) = t·ℓ(g) (`NondegAt.mix_classical`) | CONFIRMED | Recompiled. Note it is a statement about bare `LogVolume`s and a hypothesis ℓ(f₀)=0. The classical datum L₀ is not constructed in Lean. |
| 4 | L₀ (max over nonzero minors of Σβ, with −ord_𝔭 det locally) satisfies every field except non-degeneracy | CONFIRMED on paper | Cauchy–Binet for rule 1, block minors for rule 2, max of linear maps for convexity, max(β,0) ≤ e^{β+Q/2} for Chernoff, product formula + row-sum Hadamard for `sum_loss_mem_Icc`. Sernau's own doc-comments name this example and say non-degeneracy "excludes" it. |
| 5 | 0 ≤ ℓ ≤ 5 for every convex log volume (`nondeg_mem_Icc`) | CONFIRMED | Recompiled. Superseded by 0.8806 for layers. |
| 6 | "Truncated cone with apex L₀" | CORRECTED | What is proved: the set is star-shaped towards L₀ (segment (L₀, L] ⊂ layers in the c > 0 reading, c linear on it). Nothing shows a ray continues past L. By the top-face lemma it cannot in general: L₀ + s(L − L₀) has frame law (1−s)δ₀ + sμ, a signed measure for s > 1 unless μ has an atom at 0 of mass ≥ (s−1)/s. So each ray stops exactly where the mass of {V = 0} runs out, not at a common ceiling. |
| 7 | "Non-uniqueness is unconditional" / `mix_injective` | CORRECTED | `mix_injective` is correct but only says two different layers span a segment. In the c > 0 reading (PR 73's `layerExp`) non-uniqueness follows from one layer. In Sernau's literal type it needs a layer with c > e⁻⁵, or a second layer; neither is proved. |
| 8 | Compact for fixed c | CONFIRMED in outline | Closedness: every field is a closed condition on finitely many values or a convexity condition (checked field by field). Bounds: row-splitting via rule 1 with stacked identities is right; J ≥ max_I Σβ is right; the Δ lower bound via convexity through the frame origin is right (all frames share the zero profile). One step I did not re-prove: the row (1,…,1) is bounded by a sum of pair values through Sernau's realization (`val_mapSup_box` exists and is of the right shape). Two small things the memo skips: index types range over all finite types, so first reduce to `Fin n` by reindexing (rule 1 with permutation matrices); Tychonoff already gives compactness, countability is only needed for metrizability. |
| 9 | Countable determination, metrizable, Krein–Milman | CONFIRMED | Local permutations, matrices over K and over the algebraic integers are countable; values are convex in (ξ, β), so continuous on each finite-dimensional coordinate space. |
| 10 | Top face non-empty (c upper semicontinuous on a compact set) | CONFIRMED given 8 | c is an infimum of continuous linear readings. |
| 11 | Gal(Q̄/K) acts on each Δ_𝔭 separately; Galois average is a finite average and stays in the set | CONFIRMED | Rules are stable under ring automorphisms; `hasOrderGE` and Hadamard only involve entries from 𝒪_K. |
| 12 | "Galois orbits add infinitely many more layers" | UNVERIFIED | Needs a layer whose Δ_𝔭 is not Galois-invariant. True for mixtures with L₀'s local part, not shown in general. |
| 13 | Aut(K) acts | CONFIRMED in outline | Needs a choice of extension of each automorphism to Q̄; harmless. |
| 14 | Profile dilation T_s (s ≤ 1) maps layers into the Chernoff region, not c-linear | CONFIRMED | And see §3 remark: T_s with s > 1 is also allowed when the variances have room. |
| 15 | t → 0 limit removable (`tendsto_dilationSlope_smul_sub`) | UNVERIFIED | Lemma exists at the cited place; I did not trace that it removes the filter. |
| 16 | Banach mean replaceable by compactness | UNVERIFIED | The memo already marks it inference and names the missing uniformity. I agree it is not proved. |
| 17 | Strassen leaves the Definition (no ⊗ on all pairs at this rung) | CONFIRMED as a reading | The fields contain only block sums. This is a judgement about the rung, not a theorem. |

## 2. Top-face memo (PR 85): the ceiling proof, step by step

| # | Step | Status | Note |
|---|---|---|---|
| 1 | c reads only pair values on frame 1 (ℓ_{g,ξ} = ℓ_{1,ξ}) | CONFIRMED | `invariant` for local permutations, which fix the zero profile. |
| 2 | Pair values are a law: M(r) = E max(X + β, r) | CONFIRMED | M is convex in r (`convexOn`), slopes in [0,1] (rule 1 and `raise`), M(r) − r ∈ [0, e^{β−r+Q/2}], bounded below by β (`one`). So M′ is a distribution function. |
| 3 | That law is the model's step law: dim step(x, β) = P(X + β ≥ 0) | CONFIRMED | Source only proves an inequality (`pairLogVolume_sub_le`). The equality follows as the memo says: val(stepLattice n) = n(dim − 1), val(layers(tp) n) = t(M(−n/t) − M(0)) by homogeneity, and the limit t → ∞ is −n·M′(0⁻). I re-derived it. |
| 4 | One frame's filtrations lie in one distributive lattice | CONFIRMED, now in Lean | The memo cites `IsFlat.exists_isDistributive` "via `splits_map_neg`", but the source never proves that a frame of a Gaussian model is flat. It is true: superadditivity of the inner product plus `splits_map_neg` gives additivity. Compiled: `GaussianModel.isFlat_frame`, `exists_distributive_frame` in `Flat.lean`, standard axioms. |
| 5 | "A distributive lattice with a modular dimension is a measure algebra" | CORRECTED | As worded it is false (no complements). Correct statement: a modular valuation on a distributive lattice extends uniquely to a finitely additive measure on the Boolean algebra it generates (Smiley–Horn–Tarski), and metric completeness gives countable additivity. `val_sup_add_val_inf` is an axiom of Sernau's lattices, so this applies. Conclusion unchanged: the frame is a probability space. |
| 6 | ∔ is the pointwise sum, so X_ξ = Σ ξₙYₙ | CONFIRMED | The step formula (x ∔ y)_c = ⨅_a x_a ⊔ y_{c−a} is the event {X + Y ≥ c} in a distributive lattice. |
| 7 | Sites with the same q are exchangeable | CONFIRMED | Sites are (q, l), l ∈ ℕ, so each class is infinite, which de Finetti needs. Cleaner justification than the memo's: the law of every X_ξ is invariant (pair values), X is linear in ξ, so by Cramér–Wold the joint law is invariant. |
| 8 | Rotation: (Yₙ) has the law of (c₀Y_{copy₀n} + c₁Y_{copy₁n}) | CONFIRMED | `rotate_ofCoeffs`, `rotateCoeffs_apply`; copies keep q; real c₀, c₁ ≥ 0 with c₀² + c₁² = 1 are allowed, so (1/√2, 1/√2) is. Same Cramér–Wold argument. |
| 9 | Lemma: Gaussian scale mixture, random variances V_q | CONFIRMED | de Finetti for separately exchangeable classes; directing measure of the rotated sequence is T_cΘ; mean is 0 (a tight law invariant under ×√2); law(Θ) = law(T^kΘ) and T^kΘ → N(0, var Θ) a.s. Finite variance from the exponential tails. |
| 10 | Chernoff ⇒ V_q ≤ log q a.s. | CONFIRMED | Exponent comparison −v/2 > −v + (log q)/2 ⇔ v > log q. Recomputed in 40-digit arithmetic: V = 1.01 log 2 on mass 0.01 violates from s ≈ 100; V = log 2 on full mass never violates. |
| 11 | G strictly increasing, dG/dσ = φ(1/σ) − φ(6/σ) | CONFIRMED | Re-derived. |
| 12 | G(12) = 0.88060 | CONFIRMED | Closed form 6Φ(−6/σ) − Φ(−1/σ) − σ(φ(6/σ) − φ(1/σ)), σ = √12: 0.8805952767. Monte Carlo 0.8801 (4·10⁶ samples). |
| 13 | Theorem: c(L) ≤ G(12) for every layer | CONFIRMED | ℓ_ξ = E G(R_ξ), R_ξ = Σ ξₙ²V_{qₙ} ≤ 12. |
| 14 | Equality ⇔ every frame is the exact independent Gaussian process | CONFIRMED | Single-site ξ with ξ² log q = 12 forces V_q = log q a.s. |
| 15 | Radial segment = V is 0 with probability 1 − s; Rademacher excluded | CONFIRMED | Rademacher var 12 gives 1.2321 on the bare pair field, as stated. The cited `atoms_eq_zero` is not a name in Sernau's tree at this commit; citation should be fixed or dropped. |
| 16 | Case A: all zero-profile pair values and all frame laws pinned on the top face | CONFIRMED | Follows from 14. |
| 17 | Case A: all one-frame matrices pinned, J = E max_I Σ(βᵢ + X_{ξᵢ}) | UNVERIFIED | Memo marks it inference. Needs J recovered from steps; not done. This also covers pairs of two non-zero profiles in one frame, so "all pair rows" in the verdict should read "all pairs with one zero profile". |
| 18 | Case B: ergodic split, extreme layers have deterministic V_q = w_p-weighted log, c = G(12·min w/max w) | UNVERIFIED (partly checked) | The ergodic-decomposition step is not proved. Given deterministic V: additivity V₆ = V₂ + V₃ is right (the bijection Z₆ ≅ Z₂ × Z₃ is a local permutation), and the numbers 0.7688, 0.5518, 0.1074 reproduce. |
| 19 | Whether the ceiling is reached; whether cross-frame values are pinned | Open, correctly stated | |
| 20 | Duality J* keeps c and is a layer | UNVERIFIED | Memo marks it unchecked. I did not check it. |
| 21 | "Release datum's exact `pair` field = c at its ceiling" | UNVERIFIED | Interpretive; depends on the agg-vs-adelicmodel comparison, outside this referee. |

Not Lean: items 5–14 remain a paper proof. The only machine-checked parts of the ceiling are item 4 (new) and the
bound 0 ≤ ℓ ≤ 5.

## 3. Entropy-growth memo, §2 (alternative argument)

| # | Claim | Status | Note |
|---|---|---|---|
| 1 | Shannon–Stam replaces the CLT in the Gaussian step | CORRECTED | "E D(TΘ) = E D(Θ) forces equality a.s." needs E D(Θ) < ∞, which fails when θ has no density or V = 0 has positive mass (the radial segment). Repair, complete: (a) use the pointwise form, D(TΘ) ≤ D(Θ) and equal in law ⇒ equal a.s. where finite; (b) smooth by an independent Gaussian, θ_ε = θ ∗ N(0, ε); T commutes with this, D(θ_ε) < ∞, so θ_ε is Gaussian a.s., and dividing characteristic functions gives θ Gaussian. So the "unwritten smoothing step" closes. It is a second proof of item 9, not a new result. |
| 2 | Stability (Eldan–Mikulincer) adds a rate | CONFIRMED but empty for layers | Every layer is exactly rotation-invariant, so every layer is already an exact scale mixture. Stability says nothing extra about layers. |
| 3 | sup c = G(12) ⇔ attained | CONFIRMED given compactness | From upper semicontinuity alone, as the memo notes. |
| 4 | Top face = maximum entropy rate under the Chernoff cap | CONFIRMED | |
| 5 | G(12) − c ≤ 1.22·E[½ log(log q / V)] | CORRECTED (wording) | Constant right: max dG/dσ on (0, √12] is 0.35011, times √12 is 1.2128. Since c is an infimum over ξ mixing several q, the right side must be sup over q; convexity of −log makes that enough. |
| 6 | Does not decide attainment | CONFIRMED | Attainment is a cross-frame question. |

§3–§5 of that memo (integer carries, Cowan, the rest) are outside item 4 and were not refereed.

## 4. Corrections to carry into memory and the Definition statement

1. Say "star-shaped towards the classical datum, c linear on each segment", not "truncated cone".
2. "Never a point" is unconditional only when the layer constant is allowed to be any c > 0.
3. The ceiling is a paper theorem. Its two soft spots are closed: frame flatness (compiled, `Flat.lean`) and
   the measure-algebra step (restated with the extension theorem).
4. In the top-face verdict, "all pair rows" means pairs with one zero profile. Other one-frame values are inference.
5. Drop or fix the `atoms_eq_zero` citation.
6. The entropy proof needs the smoothing repair above before it is cited as a proof.

## 5. One remark that is mine, not the memos' [paper]

T_s for s > 1 is a legitimate map of layers whenever s²·V_q ≤ log q a.s. (every field is stable; only Chernoff
constrains s). So the ceiling is attained if and only if some layer has deterministic V_q = w·log q with one
constant w > 0. This is a slightly weaker target than "exact Gaussian frames" for the open question.

## 6. Reproduce

Sernau tree at 6b1a33c, Lean 4.36.0, `lake exe cache get`, `lake build New.Model.Gaussian.Model.Rotation`,
then `lake env lean src/LayerSet/Convex.lean` and `lake env lean src/Referee/Flat.lean` (both exit 0).
