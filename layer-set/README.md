# The set of all layers (debate plan, step "space of layers")

## Referee corrections (26 Dec 2026)

Applied from the independent Fable referee report `research/layer-set/referee/referee-layer-set-ceiling.md`. The headline results stand and convexity was recompiled. The text below is unchanged.

- "Truncated cone with apex L₀" should read "star-shaped towards the classical datum, c linear on each segment". Nothing shows a ray continues past L, and by the top-face lemma it cannot in general: each ray stops where the mass of {V = 0} runs out, not at a common ceiling.
- "Never a point" / "non-uniqueness is unconditional" holds only when the layer constant may be any c > 0. In Sernau's literal type with the fixed e⁻⁵ it needs a layer with c > e⁻⁵ or a second layer, and neither is proved. `mix_injective` only says two different layers span a segment.
- The classical datum L₀ is not constructed in Lean; `NondegAt.mix_classical` is about bare log volumes with the hypothesis ℓ(f₀) = 0. That L₀ meets every field but non-degeneracy is confirmed on paper.
- The ceiling c ≤ 5 is superseded by 0.8806 for layers (top-face memo).
- Unverified: "Galois orbits add infinitely many more layers"; that the t → 0 limit is removable (the lemma exists; the trace was not checked); that the Banach mean can be replaced by compactness. "Strassen leaves the Definition" is a judgement about the rung, not a theorem.

26 Dec 2026. Paper first, then the convexity, radial and ceiling claims compiled in Lean (§10, PR on branch claude/project-thread-togqgu, folder layer-set/). Source read: Sernau `lsernau/abc-lean` @6b1a33c,
`src/New/Model/Gaussian/LogVolume/Basic.lean` (ConvexLogVolume, GaussianLogVolume, HasOrderGE, pairLogVolume),
`ProductFormula/Defs.lean` (LocalLogVolumeFamily, RankFamily), `ProductFormula/InvariantMean.lean`,
`Rank/DilationSlope.lean`, `Model/Basic.lean`, `Foundations/RankModule/LogVolume.lean`.
Marks: **[S]** read in source; **[L]** compiled in Lean (standard axioms, no sorry); **[P]** proved on paper here (short, checkable); **[I]** inference, not checked.

## 0. Verdict

Over a fixed number field K, the set of layers is a **convex set, and for a fixed layer constant c it is compact**
(metrizable, in the topology of values on labelled matrices). It is **a truncated cone whose apex is the classical
Schmidt model**: the apex is not a layer, but the segment from it to any layer consists of layers, and the layer
constant c is exactly the radial coordinate (it scales linearly along that segment). So "c is not data" (PRs 70, 73)
has a geometric meaning: abc reads a *ray* out of the apex, not a point.

What acts: the symmetries (rotations, local permutations) act **trivially**, since every layer is invariant by
definition; the non-trivial actions are the radial contraction to the apex, Gal(Q̄/K) independently at each prime
(on the local parts Δ_𝔭 only), and Aut(K). Nothing Frobenius-like acts on the set.

Soft choices: the t → 0 ultrafilter is removable (slopes converge, Sernau's own lemma); the Banach mean, Hahn–Banach
and Markov–Kakutani are an existence device, replaceable in principle by compactness of a countable product of
intervals **[I]**. What is genuinely essential is not a choice principle but **non-uniqueness**: the set is never a
point. The only canonical candidates are (a) the Galois average of the local parts and (b) the face of layers with the
largest c (c_max ≤ 5); whether (b) is a single global log volume J is the one new open question this produces.

Strassen: no model-side semiring with ⊗ on all pairs can be named at this rung (only ⊕ = block sums exist). Following
the debate's rule, Strassen leaves the Definition and is recorded as an existence device upstream (step 2's
tensor functional).

## 1. Which rung, and what "the set" means

The 15-field `AdelicModel` contains a rank module W, so the class of all models has no linear structure; convexity
only makes sense one rung down, at the datum the pruned Definition uses (PR 70 round-trips it to this by `rfl`):

> `LocalLogVolumeFamily K` = a `GaussianLogVolume K` J (a real function of matrices over K with labelled columns)
> plus, for each prime 𝔭, a `ConvexLogVolume` Δ_𝔭 over 𝒪_{Q̄}, with `hasOrderGE` and `sum_loss_mem_Icc` (Hadamard). **[S]**

A label is (profile x, shift β). "The layer" = the dependence on profiles; the profile-zero part is the Schmidt height
datum. So the set of all layers over K is

  𝓛(K) = { LocalLogVolumeFamily K },  𝓛_c(K) = those whose lower-tail bound holds with e⁻⁵ replaced by c (PR 73's
  `layerExp`).

Values on non-surjective matrices are constrained only by `fromBlocks_eq` **[S]**, so they form a free additive
"gauge" no proof reads; quotient them out and keep the values on surjective labelled matrices.

## 2. Convex  [L]

Every field is either a linear equality, a linear inequality, or pointwise convexity in the label coordinates:
`mul_mul_le`, `add_le` (inequalities between two or three values); `fromBlocks_eq`, `one`, `invariant`, `homogeneous`,
`hasOrderGE` (equalities); `pairLogVolume_zero_le` (Chernoff: a value ≤ a fixed number); `le_pairLogVolume_sub`
(nondegeneracy: a difference of two values ≥ c); `sum_loss_mem_Icc` (finite weighted sum of differences in [0, H(v)]);
`convexOn` (convex functions form a convex cone). All are preserved by (1−t)L + tL′. Hence 𝓛_c(K) is convex for each
c, and 𝓛(K) = ⋃_{c>0} 𝓛_c(K) is a nested union of convex sets, so convex.

This falsifies the first half of prediction N1 ("convex in no useful sense").

## 3. The apex: classical Schmidt model, and c as radial coordinate  [L for the abstract statements; P for L₀ meeting the hypothesis]

Let L₀ = (J₀, Δ₀) be the profile-blind classical datum: J₀(v; x, β) = max_I Σ_{i∈I} β_i over nonzero maximal minors,
Δ₀,𝔭 = max_I (Σ β_i − ord_𝔭 det v_I) for a chosen extension of ord_𝔭. It satisfies every field except nondegeneracy
(explicit-cone memo; Chernoff holds as max(β,0) ≤ e^{β+σ²/2}). For it every nondegeneracy functional
ℓ_{g,ξ}(L) = M_L(0) − M_L(−5) (M = pair value of the labels (x,1),(0,r)) equals max(1,0) − max(1,−5) = 0.

Write c(L) = inf_{g,ξ: var=12} ℓ_{g,ξ}(L), a concave function. Since each ℓ is linear and vanishes at L₀,

  c(L₀ + s(L − L₀)) = s · c(L)  for s ∈ [0,1].

So: (i) the segment from L₀ to any layer L lies in 𝓛(K) (except L₀ itself); (ii) along it c scales linearly; (iii) the
closure of 𝓛(K) contains the degenerate face {c = 0}, which contains L₀. 𝓛(K) is a convex cone with apex L₀,
truncated above (next point) and with its apex removed.

Ceiling: every layer has c ≤ 5. Proof: M is nondecreasing in r and, by `raise`, M(r) ≤ M(r′) + (r − r′) for r′ ≤ r, so
0 ≤ M(0) − M(−5) ≤ 5. (A true Gaussian of variance 12 gives 0.881; information-layer memo.) Hence c_max(K) =
sup c ∈ [e⁻⁵, 5] is finite, and rays leave the set before c exceeds 5.

Meaning for the Definition: PR 73 showed any c > 0 gives abc with exponent 1+ε and only the constant depending on c.
In this picture abc is constant along rays out of L₀: **the datum is a direction out of the classical Schmidt model**,
the "excess" E = L − L₀ ≥ 0 on mixed-profile matrices (Schmidt-datum memo, P1/P2), up to positive scaling.

Note this radial scaling is not the profile dilation T_s (x ↦ s·x, β fixed). T_s for s ≤ 1 keeps Chernoff, commutes with
the symmetries, and T_s → T₀ = profile-blind as s → 0, so it also contracts to the classical face; but it does not
scale c linearly.

## 4. Compact for fixed c  [P, with one step marked]

Closed: each field involves finitely many values (or is a convexity condition, closed under pointwise limits), and
nondegeneracy with a fixed c is a ≥ condition. (The union over c > 0 is not closed: §3.)

Each coordinate is bounded on 𝓛_c(K):
- J upper: `mul_mul_le` with θ = stacked identities gives J(v) ≤ Σ_rows J(row) (then `fromBlocks_eq`); a row with nonzero
  entries over K equals (1,…,1)·diag(u) with labels kept, so has the value of (1,…,1); and (1,…,1) is a bordered matrix,
  so by the lattice realization (`val_mapSup_box`, modularity) its value is ≤ Σ of pair values with a profile-zero
  column, each ≤ `laplace` by Chernoff. **[P; the submodularity step uses Sernau's realization of [v | 1], read, not re-proved]**
- J lower: J(v) ≥ max_I Σ_{i∈I} β_i (θ = inclusion of the columns I, l = v_I⁻¹, `one`).
- Δ_𝔭 upper: Δ_𝔭 ≤ J on 𝒪_K-matrices (Hadamard with P = {𝔭}); a unimodular row u over 𝒪_{Q̄} has Δ(row u) ≤ Δ(row 1…1).
- Δ_𝔭 lower: at profile zero, v·s = 1 with labels min β gives Δ ≥ ρ·min β; for nonzero profiles use convexity through
  the origin of the frame: Δ(ξ) ≥ 2Δ(0) − Δ(−ξ), and Δ(−ξ) is bounded above.

Countable determination: values are convex, hence continuous, in the frame coordinates (ξ, β); rotations act linearly
on frames (`exists_map_rotate_frame`); matrices over 𝒪_{Q̄} and local permutations are countable. So a layer is
determined by countably many values, and 𝓛_c(K) is a closed subset of a countable product of compact intervals:
**compact and metrizable**. By Krein–Milman/Choquet it has extreme points and every layer is a barycentre of them.

## 5. What acts, and what fixes a point

| Action | On 𝓛(K)? | Effect |
|---|---|---|
| Rotations, local permutations | trivial | built into `invariant`; they act on profiles, not on layers |
| Radial contraction to L₀ | yes, s ∈ (0,1] | c ↦ s·c; abc constant along it |
| Profile dilation T_s, s ≤ 1 | yes, into the Chernoff region | not c-linear; T₀ = profile-blind |
| Gal(Q̄/K)^{primes}: σ_𝔭 on Δ_𝔭 | yes, independently per 𝔭 [P] | moves the chosen extension of ord_𝔭; J untouched |
| Aut(K) | yes [P] | permutes primes, w_𝔭 and the house are invariant |
| Frobenius, Witt, carries | no | appear only as theorems at the fibres (PRs 70, 75) |

Galois: matrices over 𝒪_{Q̄} have entries in a finite extension, so each coordinate's orbit is finite and the Haar
average is a finite average; the Galois-averaged Δ_𝔭 is canonical given J (Schmidt-datum memo's "Galois average").

Non-uniqueness is unconditional: if one layer L exists, the whole open segment (L₀, L] consists of layers, and for any
c < c(L) the slice 𝓛_c(K) contains a non-trivial segment. The Galois orbits add infinitely many more at the Δ level.
So the set is never a point; this is the content of "exists only non-constructively" that survives.

Canonical candidates:
1. Galois averaging fixes the local parts given J. **[P]**
2. The top face F_max = {L : c(L) = c_max(K)}: compact, convex, non-empty (c is upper semicontinuous on a compact set),
   Galois- and Aut(K)-stable. It is the "most non-degenerate" layer set. **Open: is its J-projection a single point?**
   If yes, the global log volume J has a canonical choice and the only remaining freedom is the Galois-averaged Δ.
   If no, the Definition is honestly "a compact convex set plus the ray structure", and the explicit-point search
   should stay closed, as the debate's Skeptic proposed.

What is Zorn-minimal in Sernau's tree minimal *for*? Not anything in 𝓛(K): `CompactMinimal` is used upstream, in step 2
(minimal tensor functional F, = OpenAI's H, track 45). Inside 𝓛(K) the natural order J ≤ J′ has the classical J₀ as
infimum, and J₀ is not a layer.

## 6. Soft choices

| Device in the existence proof | Where | Essential? |
|---|---|---|
| Limit t → 0 of dilation slopes | J = mean of slopes | **No** [S]: for a fixed rank the slope is a difference quotient of a convex function and converges to its right derivative (Sernau uses exactly this in `tendsto_dilationSlope_smul_sub`). The smallScaleFilter is `curry ⊤ (𝓝[>]0)`, so functions that agree in the limit for each rank get the same mean; the mean is effectively over rank families, not over t. |
| Ultrafilter `lateStages` (profileRank) | rank N | No (earlier finding, `tendsto_stageSize`). |
| Generalised limit over rank families (Hahn–Banach + Markov–Kakutani) | Hadamard without error, rotation invariance | Not needed as a choice principle **[I]**: each finite set of Hadamard and invariance constraints is satisfiable (finite Farkas on the monoid of slacks, error 4/k; Cesàro averages of commuting rotations), and 𝓛_c(K) sits in a countable product of intervals (§4), so compactness gives a layer without an ultrafilter. What the mean is *for*: one layer satisfying all v at once; no single rank family is known to do that. |
| Zorn (`CompactMinimal`), non-tree seed | step 2, tensors in the plane | Upstream of the layer; not examined here. |

Bottom line: the non-constructivity of the layer is "a compact convex set with no distinguished point", not "needs
strong choice". Whether the seed upstream (the non-tree planar point) can be made explicit is a separate question,
already stopped by the debate.

## 7. Strassen

At this rung the only algebraic operation on labelled matrices is the block sum ⊕ (`fromBlocks_eq`, `add_le`). There is
no Kronecker law for J, no tensor product of two layers, and the model side has only independent copies X ⊕ X′
(rotations), i.e. ⊗ on independent pairs (track 43). So no semiring with ⊗ on all pairs can be named on the model
side. By the debate's rule: **Strassen leaves the Definition**; it is recorded as the existence device of step 2 (the
geodesic tensor functional, multiplicative under Kronecker products, from which the ranks and then J are built).

## 8. Against the dated predictions in the two-page draft

- N1 "convex in no useful sense; closed under positive rescaling and rotations; no two layers compared by a proved
  inequality": **convexity falsified** (§2); rescaling holds in the radial sense for s ≤ 1, not for s > 1 beyond the
  ceiling (§3); "closed under rotations" holds vacuously (they act trivially); every layer is compared with the apex
  (J ≥ J₀) and layers on one ray are ordered by c, but two general layers are not known to be comparable.
- N2 "profile-zero part gives the same height up to bounded error": J's profile-zero part is exactly classical
  (Schmidt-datum memo P2); Δ_𝔭's is bounded by Hadamard and pinned on integer scalars over Q, free up to the choice of
  extension (Galois) on 𝒪_{Q̄}-matrices. Holds.

## 9. Not done / next

- Lean: §4's coordinate bounds (they need the realization lemma) and the closedness of the set under pointwise limits
  (same pattern as `mix`, longer). Not done.
- Functoriality K → Q by restriction: J restricts; Δ_p as a convex combination of the Δ_𝔭, 𝔭 | p, costs a factor e_𝔭
  in Hadamard at ramified primes. Not closed.
- The open question of §5: is the J-part of the top face F_max a point?

## 10. Lean (compiled on Sernau's tree @6b1a33c, Lean 4.36.0, standard axioms only)

File `layer-set/Convex.lean` (to be placed at `src/LayerSet/Convex.lean` of Sernau's tree), checked with
`lake env lean`; `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for all four headline results.

- `LayerSet.mix t h0 h1 L L' : LocalLogVolumeFamily K`: a convex combination of two local log-volume families is one.
  Built in layers: `mixLV` (LogVolume), `Gaussian'.mixC` (ConvexLogVolume), `Gaussian'.mixG` (GaussianLogVolume, with the
  e⁻⁵ bound kept), then the family (Δ_𝔭 mixed, `hasOrderGE`, Hadamard `sum_loss_mem_Icc`). This is §2.
- `Gaussian'.nondeg_mix`, `nondeg_mix_of_classical`, `NondegAt.mix_classical`: ℓ_{g,ξ} is affine along segments, and if the
  end f₀ has ℓ = 0 then ℓ(f_t) = t·ℓ(g), so layer constant c gives t·c. This is §3's "c is radial", stated for any f₀ with
  ℓ = 0; that the classical Schmidt datum is such an f₀ is the computation max(1,0) − max(1,−5) = 0 (paper).
- `Gaussian'.nondeg_mem_Icc`: every ConvexLogVolume has 0 ≤ ℓ_{g,ξ} ≤ 5 (monotonicity in labels + `ConvexLogVolume.raise`).
  So c ∈ [e⁻⁵, 5] for every layer (§3 ceiling).
- `mix_injective`: two layers that differ at one value give a segment of pairwise distinct layers (§5, never a point).

## 11. The compactness replacement for the Banach mean (cheap pass)

Read `Lib/Analysis/RealVariable/FilterMean.lean`: the device is `Filter.exists_isGeneralizedLimit_nonneg_invariant`
(hypothesis: an additive monoid C of functions on rank families, each frequently ≥ b; commuting maps keeping l and C;
conclusion: a generalised limit μ, nonnegative on bounded members of C, invariant). The replacement argument:
(1) for finitely many c₁..c_m ∈ C, finite LP duality (Farkas) gives a finitely supported probability ν on families with
ν(c_j) ≥ −ε, because any rational convex combination Σ w_j c_j, scaled to an integer k, lies in C and is frequently
≥ b, so Σ w_j c_j ≥ b/k somewhere; (2) Cesàro averages over finitely many commuting rotations give approximate
invariance; (3) the layer laws are closed conditions on values (§4), relaxed by ε they are nested, and the coordinates
lie in a countable product of intervals, so a limit point satisfies all laws exactly.
Status: holds in outline, still **[I]**. One point needs care that the paper version glossed: homogeneity, the Chernoff
bound and rotation invariance hold for the slopes only as t → 0, so the finite candidates satisfy them up to an error
that must go to 0 uniformly on each finite constraint set. Sernau gives boundedness per matrix (`boundedAtFilter_dilationSlope`),
which is per coordinate and is enough for (3), but the uniformity of the t → 0 error over the finitely many constraints
is not written anywhere. Cost to close: a day of Lean (closedness of the set under pointwise limits + the finite
minimax). Nothing in abc depends on it.

## How to check

Clone `lsernau/abc-lean` at 6b1a33c, copy `Convex.lean` and `Axioms.lean` to `src/LayerSet/`, then
`lake exe cache get && lake build New.Model.Gaussian.ProductFormula.Defs` (a few minutes with the Mathlib cache) and
`lake env lean src/LayerSet/Convex.lean`. For the axiom report compile `Convex.lean` to an olean under
`.lake/build/lib/lean/LayerSet/` and run `lake env lean src/LayerSet/Axioms.lean` (output in `check-output.txt`).
