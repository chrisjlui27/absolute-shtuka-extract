# Step 10, gap 2: the rigidity lemma of the gadget bound, in plain math

Dec 29. Companion to `step10-cn-math.md` (gap 1, CN). Marks: [W] written and checked line by line against the
release proof, [S] sketched. Everything below is [W] **given** the metric facts of `step10-cn-math.md` §2.

## 0. Statement and where it is used

Release name: `distBound_156` (`LiouvilleFlats/DistBound2.lean`), used once, in `TargetLeLog.lean` (the gadget bound,
with `R = 2`).

**Setting.** A *geodesic valuation space* is a set `X` with a valuation metric `d` (class 𝒮 of `step10-cn-math.md`)
and an interpolation `m(p, q, r) ∈ X` for `r ∈ [0, 1]` with `d(p, m) = r·d(p, q)` and `d(m, q) = (1 − r)·d(p, q)`.
We use only these facts about it, all proved in `step10-cn-math.md` §2:

* (T1) **CN.** If `c = m(x, v, r)` then `d(c, z)² ≤ (1−r)d(x, z)² + r·d(v, z)² − r(1−r)d(x, v)²` for every `z`.
  Its "Stewart" form: if `d(x, c) = p`, `d(c, v) = q`, `d(x, v) = p + q`, then
  `(p+q)d(c, z)² ≤ q·d(x, z)² + p·d(v, z)² − pq(p+q)`.
* (T2) **Quadrilateral.** `d(a, c)² + d(b, e)² ≤ d(a, b)² + d(b, c)² + d(c, e)² + d(e, a)²`.
* (T3) **Busemann.** `d(m(p, q, r), m(p′, q′, r)) ≤ (1−r)d(p, p′) + r·d(q, q′)`, and
  `d(m(p, q, r), m(p, q, s)) = |r − s|·d(p, q)`.
* (T4) **Ultralimits.** For geodesic valuation spaces `X_n`, base points `o_n` and an ultrafilter 𝒰 on ℕ, the
  sequences at bounded distance from `(o_n)`, with `d = lim_𝒰 d_n` and coordinatewise `m`, form a geodesic valuation
  space. (Class 𝒮 is closed under pointwise limits by definition. The `m` axioms pass to the limit.)

**The configuration.** `Λ` is a finite set with `pos : Λ → ℝ²`, every `|pos(p)_i| ≤ R`, and four corners `c_{ij}`
(`i, j ∈ {0, 1}`) at `(±R, ±R)`. The two *long diagonals* are the pairs of opposite corners. A map `ι : Λ → X` is
*short* if `d(ιp, ιq) ≤ |pos p − pos q|` for every pair that is not a long diagonal.

**Lemma (rigidity).** Given `Λ, pos, R, κ > 0`, there is `γ > 0` such that for every geodesic valuation space `X`
and short `ι` with `d(ιc₁₁, ιc₀₀) + d(ιc₁₀, ιc₀₁) ≥ 4√2·R − γ`, there is `Φ : [−R, R]² → X` with

1. `d(Φa, Φa′) ≤ |a₀ − a′₀| + |a₁ − a′₁|` (ℓ¹-Lipschitz), and
2. `|d(Φa, ιp) − |a − pos p|| ≤ κ` for every `a` and every `p ∈ Λ`.

In words: if the square of corners is as long on the diagonals as a Euclidean square allows, the whole point set sits,
up to κ, inside a flat Euclidean square, and that square is filled by bilinear geodesic interpolation.

`Φ` is explicit: with `L = 2R` and `u(t) = (t + R)/(2R) ∈ [0, 1]`, `Φ(a) = S(u(a₀), u(a₁))` where
`S(x, y) = m(m(A, B, x), m(D, C, x), y)` for the corners `A = ιc₀₀, B = ιc₁₀, C = ιc₁₁, D = ιc₀₁`.

## 1. The square lemma [W] (`valueNonnegDistBound`)

**Lemma 1.** If the four sides of `ABCD` are `≤ L` and `d(A, C) + d(B, D) ≥ 2√2·L`, then all sides equal `L` and
`d(A, C)² = d(B, D)² = 2L²`.

*Proof.* By (T2), `AC² + BD² ≤ AB² + BC² + CD² + DA² ≤ 4L²`. Also `(AC + BD)² ≥ 8L²`. So
`(AC − BD)² = 2(AC² + BD²) − (AC + BD)² ≤ 0`, hence `AC = BD`, and `AC² ≥ 2L²` and `AC² ≤ 2L²`. Then the sum of the
squared sides is `≥ 4L²` with each `≤ L²`, so each equals `L²`. ∎

Call such `ABCD` a **square of side L**. Its symmetries (rotate, reflect) are again squares.

## 2. Three facts about a square [W]

**2a (diagonal points are far from the side corners; `powBoundInProof_744`, `mulBoundInProof_157`).** Let `M` be the
midpoint of `AC`. By (T1) with `z = D`, `d(M, D)² ≤ L²/2 + L²/2 − 2L²/4 = L²/2`. By the triangle inequality
`√2·L = d(B, D) ≤ d(B, M) + d(M, D)`, so `d(M, B)² ≥ L²/2`. For `w = m(A, C, t)` with `t ≤ 1/2`, the points `w, M, C`
lie in order on the geodesic `AC`, with `d(w, M) = (1/2 − t)√2L` and `d(M, C) = √2L/2`. Stewart (T1) at `M` gives
`d(w, B)² ≥ L²(t + (1 − 2t)(1 − t)) ≥ (1 − t)²L²`. So **`d(m(A, C, t), B) ≥ (1 − t)L` for `t ≤ 1/2`**.

**2b (points of a side are far from the far corner; `powBoundInProof_569`).** Let `u` lie on side `AB` with
`d(A, u) = rL`, `d(u, B) = (1 − r)L`. Then **`d(u, C)² ≥ L²((1 − r)² + 1)`**. *Proof.* Take `w_t = m(A, C, t)`,
`0 < t ≤ 1/2`. By 2a and the triangle inequality, `d(w_t, u) ≥ d(w_t, B) − d(u, B) ≥ (r − t)L`. Then
`d(w_t, u)² ≥ 2rL·d(w_t, u) − r²L² ≥ (r² − 2rt)L²` (this avoids the sign of `r − t`). (T1) at `w_t` with `z = u`:
`d(w_t, u)² ≤ (1 − t)r²L² + t·d(C, u)² − 2t(1 − t)L²`. Combining and dividing by `t`:
`d(u, C)²/L² ≥ (1 − r)² + 1 − 2t`. Let `t → 0`. ∎

**2c (opposite sides are at distance `L`; `lBound_6`, `lIdentity_16`).** Let `z ∈ AB` and `u ∈ DC` be at the same
fraction `r` from `A` and `D`. Then **`d(z, u) = L`**. *Upper:* (T3) on the geodesics `AB`, `DC`:
`d(z, u) ≤ (1 − r)d(A, D) + r·d(B, C) ≤ L`. *Lower:* 2b on the reflected squares gives `d(z, D)² ≥ L²(r² + 1)` and
`d(u, A)² ≥ L²(r² + 1)`. (T2) on the quadrilateral `A, z, u, D`:
`d(A, u)² + d(z, D)² ≤ d(A, z)² + d(z, u)² + d(u, D)² + d(D, A)²`, that is
`2L²(r² + 1) ≤ r²L² + d(z, u)² + r²L² + L²`, so `d(z, u) ≥ L`. ∎

So every *rung* `x ↦ m(m(A,B,x), m(D,C,x), ·)` is a geodesic of length exactly `L`.

## 3. The bilinear square is Euclidean [W]

Say `p ∈ X` has **corner bounds at `(ξ, η) ∈ [0,1]²`** if
`d(A,p)² ≤ L²(ξ² + η²)`, `d(B,p)² ≤ L²((1−ξ)² + η²)`, `d(C,p)² ≤ L²((1−ξ)² + (1−η)²)`, `d(D,p)² ≤ L²(ξ² + (1−η)²)`.
The four corners have corner bounds at their own coordinates (`(0,0), (1,0), (1,1), (0,1)`), using side `L` and
diagonal² `2L²`.

**3a (Lipschitz; `addBound_194`). Needs only sides `≤ L`.** `d(S(x,y), S(x′,y′)) ≤ |x − x′|L + |y − y′|L`. Go
through `S(x′, y)`. The first leg is (T3) along the rungs at height `y`, with the side lengths `≤ L`. The second is
(T3) along the rung at `x′`, which has length `≤ L` by the upper half of 2c.

**3b (upper bound; `powBoundInProof_768`, `powBoundInProof_913`).** *One-step lemma:* if `d(u, v) ≥ L`,
`d(u, p)² ≤ L²(s² + h)` and `d(v, p)² ≤ L²((1 − s)² + h)`, then `d(m(u,v,r), p)² ≤ L²((r − s)² + h)`. This is (T1)
plus `(1−r)s² + r(1−s)² − r(1−r) = (r − s)²`. Apply it on `AB` (with `h = η²`), on `DC` (with `h = (1−η)²`), and then on
the rung at `x`, which has length `L` by 2c. **If `p` has corner bounds at `(ξ, η)`, then
`d(S(x,y), p)² ≤ L²((x − ξ)² + (y − η)²)`.** In particular `S(x, y)` has corner bounds at `(x, y)`
(`powBoundTransEq`).

**3c (the midline has length `L`; `lBound_11`).** `S(0, 1/2)` has corner bounds at `(0, 1/2)`, so it is within `L/2` of
both `A` and `D`. Since `d(A, D) = L`, it is at distance exactly `L/2` from each. The same holds for `S(1, 1/2)` with
`B` and `C`. Now 2c, applied to the square `DABC` turned a quarter, gives `d(S(0,1/2), S(1,1/2)) ≥ L`. With 3a and the
triangle inequality: **`d(S(x,1/2), S(x′,1/2)) ≥ |x − x′|L`** (`powBoundInProof_537`).

**3d (from the midline to the column; `powBoundInProof_683`).** Let `p` have corner bounds at `(ξ, η)`, and suppose
`d(S(x, 1/2), p)² ≥ L²((x − ξ)² + (1/2 − η)²)`. Then `d(S(x, y), p)² ≥ L²((x − ξ)² + (y − η)²)`. *Proof.* The column at
`x` is a geodesic of length `L` (2c). Let `e` be the endpoint (`0` or `1`) on the far side of `1/2` from `y`, so that
`S(x, y), S(x, 1/2), S(x, e)` lie in that order with gaps `s·L` and `L/2`, where `s = |y − 1/2|`. Stewart (T1) at the
middle point gives `(s + 1/2)·d(S(x,1/2), p)² ≤ d(S(x,y), p)²/2 + s·d(S(x,e), p)² − s(s + 1/2)L²/2`. Insert the
hypothesis on the left and the bound 3b on `d(S(x,e), p)²` on the right. The identity
`(s + 1/2)(1/2 − η)² = (y − η)²/2 + s(e − η)² − s(s + 1/2)/2` (valid for both choices of `e`) gives the claim. ∎

**3e (lower bound; `powBoundInProof_899`).** `d(S(x,y), S(x′,y′))² ≥ L²((x − x′)² + (y − y′)²)`. Apply 3d to
`p = S(x, 1/2)` and the point `(x′, y′)`, with 3c as the hypothesis. That gives
`d(S(x′,y′), S(x,1/2))² ≥ L²((x′ − x)² + (y′ − 1/2)²)`, which is the hypothesis of 3d for `p = S(x′, y′)` at `(x, y)`.
Then 3d gives the claim.

**Proposition 3 (`powIdentity_135`).** If `p` has corner bounds at `(ξ, η)`, then
`d(S(x, y), p)² = L²((x − ξ)² + (y − η)²)` for all `(x, y) ∈ [0,1]²`. *Proof.* `≤` is 3b. For `≥`: 3b at
`(x, y) = (ξ, η)` gives `d(S(ξ, η), p) = 0`. Then the triangle inequality and 3e give the bound. ∎

So `p` *is* `S(ξ, η)` metrically, and `S` is an isometric copy of the Euclidean square of side `L`.

## 4. The exact case γ = 0 [W] (`ElimExpCondition.distIdentity_55`)

Take `ι` short with diagonal sum `≥ 4√2R`, and let `L = 2R`. The sides of the corner square are short pairs, so they
are `≤ 2R`. Lemma 1 makes `ABCD` a square of side `L`. Each `ιp` has corner bounds at `(u(pos p₀), u(pos p₁))`. For
the three corners that are not opposite `p`, this is shortness, rewritten with `|c_{ij} − a|² = L²(…)`. If `p` is the
corner opposite `c_{ij}`, it is the diagonal length `2L²`. Proposition 3 then gives
**`d(Φa, ιp) = |a − pos p|`** exactly.

## 5. From γ = 0 to γ > 0 by compactness [W] (`tendstoGtHyperfilter_2`, `distBound_156`)

Part 1 of the lemma is 3a with `L = 2R`, since `|u(t) − u(t′)|·2R = |t − t′|`. It holds for every short `ι`.

For part 2, suppose no `γ` works. Then for each `n` there are `X_n`, a short `ι_n` with diagonal sum
`≥ 4√2R − 1/(n+1)`, a point `a_n ∈ [−R, R]²` and a `p_n ∈ Λ` with `|d(Φ_n a_n, ι_n p_n) − |a_n − pos p_n|| > κ`. Fix a
non-principal ultrafilter 𝒰.

* `Λ` is finite, so `p_n = q` for 𝒰-most `n`. `[−R, R]²` is compact, so `a_n → b` along 𝒰.
* Take the ultralimit `X_∞` of (T4), with base points `ι_n c₀₀`. Every `ι_n p` is at distance `≤ |c₀₀ − pos p| + 4R`
  from the base point, using shortness and, for the opposite corner, two sides (`ElimExpCondition.bound`). So
  `ι_∞ p = (ι_n p)_n` is a point of `X_∞`. Inequalities pass to the limit, so `ι_∞` is short and its diagonal sum is
  `≥ 4√2R`.
* By §4, `d_∞(Φ_∞ b, ι_∞ q) = |b − pos q|`. `Φ` is built from `m` alone and `m` is coordinatewise, so
  `Φ_∞ b = (Φ_n b)_n`. Hence `d_n(Φ_n b, ι_n q) → |b − pos q|` along 𝒰.
* By part 1, `|d_n(Φ_n a_n, ι_n q) − d_n(Φ_n b, ι_n q)| ≤ |a_n − b|_{ℓ¹} → 0`, and `||a_n − pos q| − |b − pos q|| → 0`.

So for 𝒰-most `n` the defect is `< κ`, a contradiction. ∎

`γ` is ineffective: it comes from compactness alone. That is harmless, since the gadget bound uses one fixed `Λ`.

## 6. Status

* **Understood, [W] throughout**, given the metric facts (T1)–(T4). (T1) is CN, (T2) the quadrilateral inequality,
  and (T3) Busemann convexity. All three are [W] in `step10-cn-math.md` §2, modulo the [S] parts of that memo's §3
  (the three tensor inequalities). (T4) is the definition of class 𝒮 plus a two-line limit.
* Nothing here is new mathematics. It is the classical fact that a CAT(0)-type square with Euclidean diagonals spans a
  flat, proved with (T1) and (T2) instead of comparison triangles, plus a standard ultralimit.
* **Lean (Dec 31): ours, modulo (T1)–(T3).** `OwnAbc.Step10.GeoSpace` takes (T1)–(T3) as axioms. CN is stated only at
  interpolation points, `d(m(x,v,r), z)²`, and its general form is derived (`GeoSpace.cn`), so that it passes to
  ultralimits pointwise. `S10Geo` proves §1–§3 (`Sq.dist_S_eq`). `S10Rigid` proves (T4) (`ultra`: a `GeoSpace`'s
  ultralimit is a `GeoSpace`), §4 (`Short.dist_eq`) and §5 (`rigidity`). All have 0 release theorems.
  `S10Bridge.GeoSpace.ofIcc` shows that the release's `IccMaxData` satisfies the axioms, and `distBound_156_ours`
  re-derives the release statement. Its closure has 261 release theorems, against 319 for the release proof: CN, the
  quadrilateral inequality, Busemann convexity and the metric basics, and nothing else.

**Release proofs read for this memo** (to be added to the ledger): `src/P/Framework/TensorValuations/LiouvilleFlats/`:
`DistBound2.lean` (all), `Bound.lean` (all), `CondSuccCondition.lean` (all), `SideData.lean` (all), and the statements
of `distBound_4`, `distBound_5` (`LabelSpaceGeometry/TensorValuationSpec.lean`), `mulIdentity_52`, `addBound_94`
(`LiouvilleFlats/DistNonneg.lean`), and `IccMaxData` (`LabelledTensors/LabelledTensor.lean`).
