# Step 10, gap 1: the CN inequality for valuation metrics, in plain math

*Dec 29 2026. Thread "Make more of the abc proof our own". Written from a reading of the release's proof (files listed at
the end) and checked step by step by hand. Marks: **[W]** a complete argument from the named inputs, line by line;
**[S]** the construction and the reason it works, with the bookkeeping not yet written out.*

## 0. What CN says and where step 10 uses it

A *spectral point* `φ` on a finite leg set `V` is a function on tensors with legs `V` (over a field `K`). It is monotone
under restriction, subadditive under `+`, multiplicative under `⊗`, sends `0` to `0` and `1` to `1`. Its metric is

    d(u, v) = log₂ φ(⟨2⟩_{uv}),

where `⟨N⟩_{uv}` is the unit matrix of size `N` between legs `u` and `v`, with the other legs trivial. Multiplicativity
and monotonicity give `φ(⟨N⟩_{uv}) = N^{d(u,v)}` for every `N`. A *spectral metric* on a set `Y` is a limit of positive
multiples of pull-backs `s·d(f(y), f(y'))` along maps `f : Y → V`. The class `𝒮` of spectral metrics is closed under
pull-back, positive scaling and pointwise limits.

**CN (Bridson–Haefliger's CN inequality, the CAT(0) condition).** Let `D ∈ 𝒮`, and let `c` be an `r`-point between `x`
and `v`, that is `D(x, c) = r·D(x, v)` and `D(c, v) = (1 − r)·D(x, v)`. Then for every `z`

    D(c, z)² ≤ (1 − r)·D(x, z)² + r·D(v, z)² − r(1 − r)·D(x, v)².

This is the "Curvature" theorem of the Euclidean-geometry preprint: spectral spaces have non-positive curvature. Step 10
uses it in convexity in placements, four-point ⇒ flat, the homogenisation that makes the flat set `K` nonempty, and the
Liouville clause (see `human-proof-6-11/resists/step10-duality-flat.md`, §4.9 and §7).

## 1. The proof in one paragraph

Spectral metrics satisfy three inequalities that come from explicit tensors (§3). The first says that two geodesics with
the same ends cannot cross at an angle in small steps (§2.1). With midpoints this gives uniqueness of `r`-points and
Busemann convexity (§2.2, §2.3). Blowing up at a point of a geodesic, in the direction of a second point, gives a norm `N`
on the plane whose metric is again spectral (§2.4, §2.5). The second, quadratic, inequality forces every such norm to
satisfy the parallelogram law (§2.6): **spectral planes are Euclidean**. Read back along the geodesic, this says that
`s ↦ D(γ(s), z)²` is uniformly convex in small steps, and a maximum principle turns that into CN (§2.7).

## 2. From the three inequalities to CN

The three inputs, all for `D ∈ 𝒮` (proved in §3):

* **(I1) six-point inequality.** For points `a, c, b, b′, e, e′` there is a constant `K` such that for all integers
  `m ≥ v ≥ 0` some `l` satisfies
  `l·D(a,c) + m·D(b,e) ≤ K + max( l·(D(a,b) + D(b,b′) + D(b′,c)) + m·D(b′,e) + (v+1)·D(b,b′),
                                    l·(D(a,e) + D(e,e′) + D(e′,c)) + m·D(b,e′) − v·D(e,e′) )`.
* **(I2) midpoints.** `(Y, D)` embeds isometrically in some `(Z, D′) ∈ 𝒮` with points `m(x, y, r)`, `r ∈ [0, 1]`, which
  are `r`-points between `x` and `y`, with `D′(m(x,y,r), m(x,y,r′)) ≤ |r − r′|·D(x,y)` and
  `D′(m(x,y,r), m(x′,y′,r)) ≤ (1 − r)·D(x,x′) + r·D(y,y′)`.
* **(I3) quadratic eight-point inequality.** For `x, y ≥ 0` and points `a, b, c, e, p, p′, q, q′`,
  `2(x·D(a,c) + y·D(e,b)) ≤ x·(D(a,p) + D(c,p′) + D(a,q) + D(c,q′)) + y·(D(b,p) + D(e,p′) + D(e,q) + D(b,q′))
                            + x² + y² + (D(p,p′)² + D(q,q′)²)/2`.

The basic facts — `D` is a pseudometric and `D ≥ 0` — come from moving one leg of `⟨2⟩` (triangle inequality) and
symmetry of the unit matrix. **[W]**

### 2.1 Parallel steps [W]

*If `a, b, b′, c` and `a, e, e′, c` lie in order on geodesics from `a` to `c` (the three distances add up to
`D(a,c)`), and `D(b,b′) = D(e,e′) = δ`, then `2·D(b,e) ≤ D(b′,e) + D(b,e′)`.*

If `δ = 0` this is the triangle inequality. Otherwise, by symmetry, suppose `D(b′,e) ≤ D(b,e′)`, and put
`θ = (D(b,e′) − D(b′,e))/(2δ)`. Then `θ ∈ [0, 1]`, because the triangle inequality bounds `D(b,e′) − D(b′,e)` by `2δ`.
Take `v = ⌊θm⌋` in (I1). The geodesic hypotheses make both `l`-terms equal to `l·D(a,c)`, which cancels:

    m·D(b,e) ≤ K + max( m·D(b′,e) + (v+1)δ, m·D(b,e′) − vδ ).

Since `vδ = θmδ + O(δ) = m(D(b,e′) − D(b′,e))/2 + O(δ)`, both branches equal `m(D(b′,e) + D(b,e′))/2 + O(1)`.
Divide by `m` and let `m → ∞`. ∎

### 2.2 Uniqueness of `r`-points [W]

*If `c` and `c′` are both `r`-points between `x` and `y`, then `D(c, c′) = 0`.*

Put `ρ = (1 − r)·D(x,y)`. In the midpoint extension (I2), divide the segments from `y` to `c` and from `y` to `c′` into
`M` steps: `u_j = m(y, c, j/M)` and `u′_j = m(y, c′, j/M)`. Each step has length `ρ/M`. Moreover
`x, u_{j+1}, u_j, y` lie in order on a geodesic from `x` to `y` (the triangle inequality through `c`, with the exact
distances), and likewise for `c′`. So 2.1 applies to `b = u_{a+1}, b′ = u_a, e = u′_{b+1}, e′ = u′_b`. Write
`f(a, b) = D(u_a, u′_b)`. Claim:

    f(a, b)² ≤ (ρ/M)²·((a − b)² + a + b).

The proof is by induction on `a + b`. If `a = 0` or `b = 0`, use the triangle inequality through `y`:
`f ≤ (a + b)ρ/M`. Otherwise 2.1 gives `f(a+1, b+1) ≤ (f(a, b+1) + f(a+1, b))/2`. Then

    f(a+1,b+1)² ≤ (f(a,b+1)² + f(a+1,b)²)/2 ≤ (ρ/M)²·((a−b)² + 1 + a + b + 1).

At `a = b = M`, `u_M = c` and `u′_M = c′`, so `D(c,c′)² ≤ 2ρ²/M`. Let `M → ∞`. ∎

### 2.3 Busemann convexity [W]

*If `c` is an `r`-point of `(x, y)` and `c′` an `r`-point of `(x′, y′)`, then
`D(c, c′) ≤ (1 − r)·D(x,x′) + r·D(y,y′)`.* By 2.2, `c` and `c′` are at distance 0 from the points `m(x,y,r)` and
`m(x′,y′,r)` of the extension. Then use the last clause of (I2). ∎

Consequences: along a unit-speed geodesic `γ` (`D(γs, γt) = |s − t|`), the function `L(s) = D(γ(s), A)` is convex and
1-Lipschitz (2.3 with `x′ = y′ = A`). So it has a right derivative `β` at `0`.

### 2.4 The tangent cone at a point [W, given (I2)]

Fix `o ∈ Y`. Consider curves `z(ε)` with `D(o, z(ε)) = O(ε)` as `ε → 0⁺`. Along an ultrafilter at `0⁺`, the limit
`w(z, z′) = lim D(z(ε), z′(ε))/ε` exists, because it is bounded. `w` is spectral, being a limit of scaled pull-backs.
The cone is monotone and homogeneous: an eventual inequality or proportion between distances passes to `w`.

### 2.5 A spectral norm on the plane [S: each property read and checked; the second-layer `r`-point bookkeeping not written out]

Let `γ` be a unit-speed geodesic on `[−1, 2]`, `A` a point, and `L(s) = D(γ(s), A)`. Iterate (I2) three times, so that
`r`-points exist between points of the first two layers. In the cone at `γ(0)`, let `G(s, t)` be the curve
`ε ↦ (the εt-point between γ(εs) and A)`, for `s, t ≥ 0`. In the cone metric `w`:

* vertical segments are rays towards `A` at speed `L(0)`: `w((s,t), (s,t′)) = (t′ − t)·L(0)`;
* horizontal distances are at most `|s − s′|`, with equality on the axis `t = 0`;
* straight segments are geodesics, with `(1 − r)X + rY` an `r`-point (this uses uniqueness of `r`-points, 2.2, in the
  second layer);
* `w((1 + a, 0), (1, 1)) ≤ L(a)` for `a ∈ [−1, 2)`, because the cone distance is at most the slope of `L`.

Translation then gives a norm. Busemann convexity (2.3) along straight segments shows that `w(X + Z, Y + Z) ≤ w(X, Y)`
for `Z ≥ 0`. So `N(X − Y) = lim_{Z→∞} w(X + Z, Y + Z)` exists, and `N` is the infimum of `w(V + Z, Z)` over `Z`. This
`N` is positively homogeneous (linear `r`-points), `(u, v) ↦ N(u − v)` is spectral (a limit of pull-backs),
`N(1, 0) = 1`, `N(0, −1) = L(0)`, and `N(a, −1) ≤ L(a)`.

### 2.6 Spectral planes are Euclidean [W for (b) and (c), given (I3); (a) S]

*If `N` is a positively homogeneous function on `ℝ²` with `(u, v) ↦ N(u − v)` spectral, then
`N(u+v)² + N(u−v)² = 2N(u)² + 2N(v)²`.*

`N` is a seminorm: subadditive by the triangle inequality, symmetric by `D(u, 0) = D(0, u)`.

*(a) Flat directions.* For `s, δ` and `k ≥ 1` there is `z` with
`k·(N(z+δ) + N(z−δ) + 2N(s)) ≤ 2k·N(z+s) + 6N(δ)`. Take `g(j) = k²s + jδ`. The second differences of `N` along `g`
telescope: their sum over `j < k` is a difference of two first differences, each at most `N(δ)`. So some `j` has
`k·(second difference) ≤ 2N(δ)`. At `z = g(j+1)`, homogeneity and subadditivity give
`k(N(z) + N(s)) ≤ k·N(z + s) + 2N(δ)`, because `z` is `k²` times `s` up to `jδ`. Combine the two.

*(b) One inequality.* `2N(s)² + 2N(δ)² ≤ N(s+δ)² + N(s−δ)²`. Apply (I3) with `x = N(2s) = 2N(s)`, `y = 2N(δ)`, and with
`a = z + s, c = −(z + s), b = w + δ, e = −(w + δ), p = s + δ, p′ = −p, q = s − δ, q′ = −q`. Here `z` is from (a) for
`(s, δ)`, and `w` is from (a) for `(δ, s)`. Every distance becomes a value of `N`: `D(a,c) = 2N(z+s)`,
`D(a,p) = D(c,p′) = N(z−δ)`, `D(a,q) = D(c,q′) = N(z+δ)`, `D(p,p′) = 2N(s+δ)`, `D(q,q′) = 2N(s−δ)`, and the same with
`w`. (a) makes the left side at least the `N(z±δ)` terms of the right side, plus `4x·N(s) + 4y·N(δ)`, up to `O(1/k)`.
Cancelling leaves

    4x·N(s) + 4y·N(δ) ≤ x² + y² + 2N(s+δ)² + 2N(s−δ)² + O(1/k).

With `x = 2N(s)` and `y = 2N(δ)`, let `k → ∞`.

*(c) Equality.* Apply (b) to `(u+v, u−v)`, using `N(2u) = 2N(u)`. This gives the reverse inequality for `(u, v)`. ∎

### 2.7 CN by a maximum principle [W]

*Midpoint form.* With `γ, A, L` as in 2.5 and `N` from 2.5, 2.6 at `u = (0, −1), v = (1, 0)` gives

    2L(0)² + 2 = 2N(0,−1)² + 2N(1,0)² = N(1,−1)² + N(−1,−1)² ≤ L(1)² + L(−1)².

After rescaling, for every geodesic of speed `l` on `[−1, 2]`:
`2·D(γ0, z)² + 2l² ≤ D(γ1, z)² + D(γ(−1), z)²`.

*CN.* Let `x, v, z` be given, with `D(x, v) > 0`, and let `m_s` be the `s`-points of the extension (I2). Since
`D′(m_s, m_{s′}) = |s − s′|·D(x,v)` exactly (2.2), `s ↦ D(m_s, z)` is continuous. For `ε > 0`, the function

    f(s) = D(m_s, z)² − (1 − s)·D(x,z)² − s·D(v,z)² + s(1 − s)·(D(x,v)² − ε)

is continuous on `[0, 1]` and vanishes at `0` and `1`. If its maximum were at an interior `s`, take `σ > 0` small and
apply the midpoint form to the geodesic `t ↦ m_{s + tσ}`. That gives `f(s) ≤ (f(s+σ) + f(s−σ))/2 − σ²ε·D(x,v)²/2`,
which contradicts maximality. So `f ≤ 0`. At the given `r`, `D(c, z) = D(m_r, z)` by 2.2. Let `ε → 0`. ∎

The squared quadrilateral inequality `D(x,v)² + D(y,u)² ≤ D(x,y)² + D(v,y)² + D(v,u)² + D(x,u)²`, also used in step 10,
follows from the midpoint form at the midpoint of `x, v` (three applications at quarter points), the triangle
inequality through that midpoint, and `(α + β)² ≤ 2α² + 2β²`. **[W]**

## 3. The three tensor inequalities

All three are proved for `D = d_φ` of one spectral point and then pass to `𝒮` (they are closed conditions, stable
under pull-back and scaling). The tools are four properties of `φ`:

* (T1) **unit matrices**: `φ(⟨N⟩_{uv}) = N^{d(u,v)}`;
* (T2) **moving a leg**: if leg `a` of a tensor carries an index from a set of size `≤ 2^r`, then moving that index to
  leg `p` multiplies `φ` by at most `2^{r·d(a,p)}` (restrict `T ⊗ ⟨|X|⟩_{ap}`);
* (T3) **rank through two legs**: a sum `Σ_{i ∈ ι} α_i ⊗ β_i` with the `α`'s at `p` and the `β`'s at `q` costs at most
  `|ι|^{d(p,q)}` times the factors;
* (T4) **few summands**: `φ(Σ_{j ≤ J} T_j) ≤ (J + 1)·max_j φ(T_j)`.

### 3.1 (I3), the quadratic inequality [S: construction and count read; the polynomial identity not yet re-derived]

*Sets.* Let `P(m, l)` be the partitions of `m` into odd parts (at most `n` part sizes) with `l` parts. Their number
grows like `2^{Θ(√m)}`. Precisely: there is `κ > 0` with `|P(m, l)| ≤ 2^{κ√m}` for all `m, l`; for every `κ′ < κ` some
`m₀` has `|P(k²m₀, l)| ≥ 2^{κ′√m₀·k}` for suitable `n, l` and all `k`; and the pairs of total weight `≤ j` number
`≤ (j+1)⁴·2^{κ√(2j)}`.

*The identity tensor.* On `A = P(m, l)² × P(m′, l′)²`, where `m = (tx)²m₀` and `m′ = (ty)²m₀`, place the unit matrix
between legs `a` and `c` on the `P(m, l)²` part and between `e` and `b` on the `P(m′, l′)²` part. By (T1) its value is
at least `2^{2κ′√m₀·t·(x·D(a,c) + y·D(e,b))}`.

*The splitting.* A polynomial-matrix identity (built from the polynomials `H_r(b)` with
`δ_{ab}X^{2a+1} ≡ Σ_{r<n} (1 − X²)·H_r(a+1)·X^{2r+1}·H_r(b+1) mod X^n`, expanded through multiset permanents) writes the
unit matrix on `A` as a sum of `D + 1 = 4(m + m′) + 1` pieces `Ψ_j`. Grouped as `(a, e) | (c, b)`, `Ψ_j` has rank at
most `(j+1)⁵·2^{κ√(2j)}`. Grouped as `(a, b) | (c, e)` (the partial transpose), it has rank at most
`(D−j+1)⁵·2^{κ√(2(D−j))}`. This is the creative step. Its meaning is that the unit matrix on pairs of partitions is a
short sum of pieces whose ranks across the two cuts are complementary square roots.


*How the splitting works (our reading, Dec 29).* The release builds a polynomial matrix `M(X)` on two blocks, indexed by
`Bool × (odd part sizes)`. Call a block "false" or "true". It takes the multiset permanent of `M(X)`: the coefficient
that pairs a row multiplicity vector (a pair of partitions) with a column multiplicity vector. Three properties make it
work:
1. *At `X = 1`, `M` is the block swap.* So the permanent at `X = 1`, which is the sum of all the `X^j`-coefficients
   `Ψ_j`, is the unit matrix on pairs of partitions.
2. *The cross-block entries are graded by odd degrees.* Each has the form `Σ_r A_r·X^{2r+1}·B_r`, and the congruence
   `diag(X^{2a+1}) ≡ E·diag((1 − X²)X^{2r+1})·Eᵀ (mod Xⁿ)` with `E_{ar} = H_r(a+1)` (`powDvdRange_2`) puts the
   diagonal blocks in the same form. So the `X^j`-coefficient passes through multisets of odd parts of total weight
   `≤ j`, that is, through pairs of partitions of weight `≤ j`. There are `2^{O(√j)}` of these, so one cut has rank
   `2^{O(√j)}`.
3. *Reflection symmetry.* Entry `(c, c′)` has degree `≤ u(c) + w(c′)`. Reversing `X` (`X^deg·M(1/X)`) and relabelling
   by the involution `e` that flips the block on the even-indexed side give back `M`. So `Ψ_j` and `Ψ_{D−j}` are partial
   transposes of each other, and the other cut has rank `2^{O(√(D−j))}`.

What we have not done is derive these properties ourselves. We have not computed the permanent expansion
(`matrixEqSum_23`) or the degree and reflection bookkeeping, and we have not checked a small case by machine. The
principle is understood: **a unit matrix whose size grows like `2^{c√m}` splits into pieces with ranks
`2^{c√(2j)}` and `2^{c√(2(D−j))}` across two cuts, and ranks that add in quadrature give `ℓ²` geometry.**

*The count.* By (T4) some single `Ψ_j` carries the value, up to the factor `D + 1`. Route it in two ways. First, move
`a, e` to `q` and `c, b` to `q′` by (T2), and cross `q`–`q′` by (T3). Second, move `a, b` to `p` and `c, e` to `p′`, and
cross `p`–`p′`. Multiply the two bounds. The movement costs are
`2κ√m₀·t·(x(D(a,p) + D(c,p′) + D(a,q) + D(c,q′)) + y(…))`. The crossings cost
`κ(r₁·D(q,q′) + r₂·D(p,p′)) + O(log t)`, with `r₁ = √(2j)`, `r₂ = √(2(D−j))`, so
`r₁² + r₂² = 2D = 8(x² + y²)m₀t²`. Cauchy–Schwarz with a free weight `θ`,

    r₁·D(q,q′) + r₂·D(p,p′) ≤ (2√m₀·t/θ)·(x² + y² + θ²(D(p,p′)² + D(q,q′)²)/2),

turns the square roots into the squares of (I3). Divide by `2κ′√m₀·t`, let `t → ∞` and then `κ′ → κ`. Integer
`x, y` extend to real ones by scaling and closure. ∎ (modulo the identity)

### 3.2 (I1), the six-point inequality [S: tensors read, the multiset identity checked; exponents not yet written out]

Take `Y = {0, …, 2^m − 1}` and the symmetric powers `Sym^k Y`. Let `|Sym^{i+1} Y| = 2^l` with `2^{m−v} = i + 1`. Place
the unit matrix on `Sym^{i+1} Y` between `a` and `c`, and the unit matrix on `Y` between `b` and `e`. Its value is
`2^{l·D(a,c) + m·D(b,e)}` (T1). The multiset identity, for `A, C ∈ Sym^{i+1} Y` and `y, w ∈ Y`,

    [A = C]·[y = w] = [y + A = w + C]·#_C(…) − Σ_{t ∈ Sym^i Y} [A = w + t]·[C = y + t]·#_C(y)

(up to the multiplicity normalisation), splits it into two terms. The first factors through `Sym^{i+2} Y` at `b′`. Its
size is at most `2^{l + v + 1}` by the ratio `|Sym^{k+1}|/|Sym^k|`. The second factors through `Sym^i Y` at `e′`, of
size at most `2^{l − v}`. Routing each by (T2) and (T3) along `a → b → b′ → c` and `a → e → e′ → c`, and adding by (T4)
with the power trick, gives the two branches of the max. The `K` absorbs the moves from `a` to the auxiliary points.

### 3.3 (I2), midpoints [S: the leg construction read; the selection step is the duality lemma]

Add a leg `(x, y, k)` for each pair of legs and each `k ∈ {0, …, n}`. For `ω < n` let `σ_ω` send `(x, y, k)` to `y` if
`ω < k` and to `x` otherwise. The tensor power `T ↦ φ(⊗_ω σ_ω^*T)^{1/n}` is monotone, `⊗`-multiplicative and
normalised. Its distances average the pulled-back distances: the leg `(x, y, k)` is at distance `≤ (k/n)·d(x,y)` from
`x`, `≤ (1 − k/n)·d(x,y)` from `y`, and so on. The selection lemma `Cone.finInf` (the duality step of 10.6, already
**[W]**) turns it into a spectral point with distances at most these. Then let `n → ∞` and take a limit, by
compactness, to get exact `r`-points.

## 4. Status, and what is left

* §2 (metric geometry from (I1)–(I3) to CN and the quadrilateral inequality): **understood**. It is [W] except the
  bookkeeping of the planar cone (2.5) and the telescoping of 2.6(a), which are [S].
* §3.3 (midpoints): **[S]**, standard given the selection lemma.
* §3.2 (six-point): **[S]**. The identity is a two-term Pieri rule for multisets. What remains is the exponent
  arithmetic.
* §3.1 (quadratic): **[S]**. The count and the Cauchy–Schwarz step are written. **Not yet re-derived by us: the
  polynomial-matrix identity that splits the unit matrix on pairs of odd partitions into pieces of complementary
  square-root ranks** (`mvPolynomialGtBit`, `matrixEqSum_23`, `powDvdRange_2`, and the polynomials `H`). This is the one
  genuinely new idea in CN, and the next thing to understand.

**Release proofs read for this memo** (to be added to the ledger): in `src/Q/WittVectorsAndTensors/TensorValuationMetrics/`,
`CommConv.lean` (all), `CommIcc.lean` (all), `CommProdSum.lean` (`uniformPoints_8`, `powBoundInProof_300`), `Spec.lean`
(all), `ValuationSubringCondition.lean` (all), `Isomorphic.lean` (lines 85–276), `SymMul.lean` (lines 130–238),
`Base.lean` (lines 30–99), and the structure definitions in `SubIsClosedIInter.lean`.
