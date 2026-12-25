# The MUX pairing q, second pass — memo (Dec 25)

Question (from the "those three" list): decide q = ⟪𝓘(m), 𝓘(c₀, c₁)⟫ for m = MUX(c₀; c₁, c₂), three fair bits on E uniform mod 8. Known before: q ∈ [0.3101, 0.5] bit (Theorem A floor, Theorem B ceiling); q = ½ forces the flat carry triangle s = 1 (PR 58). Named next steps were the angle computation over two copies and a geometric argument with auxiliary variables. Units are bits unless Lean (nats, L = log 2). Previous memo: `research/mux-pairing/mux-pairing-memo.md`.

## Verdict

1. **q is still not decided; the interval stays [0.3101, 0.5].** Every inference rule below stops at exactly 0.31010 (Theorem A). And a table with **q = 0.329 < ⅓** (10 % of the way from the floor table to the MI table) passes every check we have, the four-point CAT(0) inequality included (4 M scaled samples). So no local rule on the 8 outcomes that we know of can rule out the bottom carry reading (which needs q ≤ ⅓).
2. **New, and the main finding: the floor reading fails a CAT(0) test that the flat reading passes.** I computed the largest set of forced lower bounds for all 8.6 million pairs of variables on the 8 outcomes at once (angles + superadditivity, to an exact fixpoint). This "floor table" keeps q = 0.3101 and passes triangle inequalities and superadditivity, but it **violates the four-point CAT(0) inequality** ⟪x − y, u − v⟫ ≤ |x − y||u − v| (largest violation 0.044 bit², 7 quadruples in 8 M samples). The mutual-information table (every pairing = I, q = ½) passes every check, the four-point one included. So the two readings are no longer symmetric: no CAT(0) cone realises the floor value on every pair simultaneously. This does not yet raise q, because the violated inequalities each involve two pairings that could rise instead of q.
3. **Lean (compiled, std axioms):** `MuxFlat.lean`. With the independent complement v = (c₀, c₁ if c₀ = 1 else c₂) of m: **q + t ≤ 2 log 2** by superadditivity alone, equality iff (𝓘m, 𝓘v) splits 𝓘(c₀,c₁); hence **q ≤ ½ log 2 without the coding lemma**, and **q = ½ log 2 ⟺ [that splitting] ∧ [t = log 2 + q]**.
4. **What would decide q:** not a local inequality. The four-point closure on the 8 outcomes can move q at most from 0.3101 to about 0.329 (the mixed table at λ = 0.1 passes; exhaustive confirmation would need a semidefinite-style solver, not run). What decides q is a global object: (a) the law of Sernau's model (the value of ⟪g•F(e₀), F(e₀+e₁)⟫ for the MUX permutation g), or (b) a rigidity theorem forcing the 3-flat spanned by 𝓘m, 𝓘v, 𝓘(c₀,c₁) (equivalently the splitting in `q_eq_half_iff`), or (c) a second entropy cone with q < ½, for which a table at q ≈ 0.33 is now a concrete target that passes all local tests.

## 1. Routes tried in this pass

| route | result | script |
|---|---|---|
| Profile hexagon: g(η) = ⟪𝓘m, F(η)⟫ on the 3-site coefficient plane is concave, 1-homogeneous and shifts by c along (1,1,1) (E splits 𝓘m). Values at the 6 directions: g(e₀)=0, g(e₁)=g(e₂)=r, g(−eᵢ)=q−1. Support-function consistency gives exactly **2r ≤ q ≤ ½** (and 2q ≤ 1 + r). | complete description of what the 3-site profile data force; reproduces the known band, nothing new numerically. The q ≤ ½ half is the Lean result of §2. | by hand |
| Four-point CAT(0) inequality as an inference rule for q, x = 𝓘m, v = β𝓘Y, y = γ𝓘Y′, u = δ𝓘U′ over all 8-outcome variables, scalings optimised; inputs Theorem A / Theorem B bounds | 0.31010 (optimum is the Theorem A configuration y = 𝓘(m,c₀,c₁)) | `bn.py`, `bn-out.txt` |
| same, inputs = global floor table | 0.31010 | `bn2.py`, `bn2-out.txt` |
| Two-copy angle closure (named next step): nested-angle Dijkstra + superadditivity over 1,481 and 3,732 variables on 64 outcomes (all subsets of the 8 per-copy bits, cross-copy XORs, an AND, a mixed MUX) | 2q ≥ 0.6202, i.e. q ≥ 0.31010; no gain | `two2.py`, `two2-out.txt` |
| Asymptotic binning paths A ⊂ (A, f(B)) ⊃ (f(B), g(A)) ⊂ (B, g(A)) ⊃ B with random-binning rates | every interior rate is worse than the join path | `bin1.py` |
| Global closure on all 4,140 × 4,140 pairs (Floyd–Warshall on angles with every current lower bound as an edge, alternated with superadditivity on all 4,235 independent splits) | exact fixpoint after one round (change 4·10⁻¹⁵); q = 0.31010; table checks: triangle 2·10⁻¹⁶, superadditivity 3·10⁻¹⁵, nested exact, independent 0, ≤ I everywhere | `globclose.py`, `globclose-out.txt` |
| Four-point check of the floor table | **fails** (max 0.0436) | `bn_sample.py`, `bn_find.py`, `bn_sample-out.txt` |
| Same checks on the MI table | triangle, superadditivity, Theorem A, four-point all pass (four-point margin −0.0003) | `mi_check.py`, `mi_check-out.txt`, `bn_sample-out.txt` |
| Mixed tables (1−λ)·floor + λ·MI | see §3 | `mix.py`, `mix-out.txt` |

Checked and withdrawn during the pass: an "exact identity t = log 2 + q" via 𝓘m = 𝓘(c₀,m) ∔ 𝓘⁻(c₀). It fails because 𝓘⁻(c₀) need not depend only on c₀ (Sernau's `oppositeInfo` docstring), so the regrouping lemma does not apply. t = log 2 + q stays open; by §2 it is half of the flat reading.

## 2. Lean (`definition/pairing/PairingBound/MuxFlat.lean`, copy in `lean/`)

| Lean | statement |
|---|---|
| `vsel` | v = (c₀, c₁ if c₀ = 1 else c₂) |
| `mux_vsel_split` | 𝓘(m) ∔ 𝓘(v) = 𝓘(E): m and v are independent and generate E |
| `pairing_sel_vsel` | ((c₀,c₁), v) is a {2,1,1} pair: its pairing is t (flip c₀) |
| `q_add_tee_le` | q + t ≤ 2 log 2 |
| `q_add_tee_eq_iff_splits` | equality ⟺ `Splits (𝓘 m) (𝓘 v) (𝓘 (c₀,c₁))` |
| `q_le_half_of_superadditive` | q ≤ ½ log 2, from t ≥ log 2 + q and the above, no coding lemma |
| `q_eq_half_iff` | q = ½ log 2 ⟺ splitting ∧ t = log 2 + q |
| `tee_of_q_eq_half` | flat ⇒ t = (3/2) log 2 |

Build: `lake build PairingBound CheckPairing` in `definition/` (18,348 jobs, Mathlib from `lake exe cache get`). Axioms of every new theorem: propext, Classical.choice, Quot.sound.

## 3. The two readings, now

- **Flat (q = ½, s = 1).** Equivalent to two equalities, the splitting of 𝓘(c₀,c₁) by the orthogonal pair (𝓘m, 𝓘v) and t = log 2 + q (Lean). Geometrically: 𝓘m, 𝓘v, 𝓘(c₀,c₁) span a Euclidean 3-flat with Gram matrix [[1,0,½],[0,2,3/2],[½,3/2,2]] (determinant 5/4 > 0) (in the flat, 𝓘(c₀,c₁) = 𝓘(W) + ½𝓘m + r′ with W = (c₀, c₀c₁), ‖r′‖² = ¼). The MI table realises this on all 8-outcome variables at once without breaking any local rule we have.
- **Floor (q = 0.3101).** The geodesic from 𝓘m to 𝓘(c₀,c₁) in the link passes through 𝓘(m, c₀, c₁) (the free gluing). Each local rule allows it, but the table that puts *every* pair at its floor is not CAT(0). The bottom carry reading needs q ≤ ⅓, i.e. within 0.023 of the floor.
- Mixed tables (1−λ)·floor + λ·MI (linear, so superadditivity and exact values are kept): λ = 0.05 (q = 0.3196) fails the four-point check (0.0073); **λ = 0.1 (q = 0.3291) passes** (margin −0.0004, triangle exact); λ = 0.2 (q = 0.3481) passes. A passing mixture is evidence, not proof (the four-point checks are sampled, 4 M quadruples with random scalings), that local CAT(0) rules cannot push q above 0.329, below the ⅓ that the bottom carry reading needs.

## 4. Next step

Local rules are exhausted at the level we can test. The remaining routes are global: compute Sernau's model on the MUX permutation (needs the model's law, which the source only gives by existence), or look for a rigidity statement that forces the 3-flat. A cheaper sharpening: make the "q ≈ 0.329 passes" claim exhaustive with a convex solver on the four-point constraints at fixed scalings.

## Files

`scripts/` (Python 3, numpy, scipy for `bn*.py`): every script reads `bn.py`'s partition setup; run from `scripts/` (do not name any script after a stdlib module; a `glob.py` here once shadowed `glob`). `globclose.py` ≈ 8 min, writes `Lglob.npy` (not kept, 137 MB); `bn_sample.py`, `mix.py`, `mi_check.py` need `H.npy`, `JH.npy`, `Lglob.npy` from `sp.py` / `globclose.py`. `lean/MuxFlat.lean` copy of the repo file.
