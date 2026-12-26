# Slice: step 5, the layer modulo p (entropy side)

Source: lsernau/abc-lean @6b1a33c, read only, nothing built. Paths relative to `src/`.
"(Lean)" = a statement in the code; "(doc)" = a comment or docstring only.

## Verdict on the disputed claim

Claim: "the layer is additive in the filtration but not commutative across the sum; its failure
to commute is the carry."

As worded it is false on one count and unsupported on the other.

* `∔` IS commutative, always: `coneAdd_comm`, Lib/CatZero/Basic.lean:252 (Lean). What fails is
  associativity (holds only under `Splits`, Lib/CatZero/Associativity.lean:136) and cancellation
  (EntropyCone.lean:107-110, doc; the Lean fact behind it is `info_add_comp_coneAdd_info`,
  Info.lean:155 plus orthogonality).
* The failure of cancellation is NOT the carry. It is already there for two independent bits with
  XOR, where no carry exists: `𝓘(E+D) ∔ 𝓘(D) = 𝓘(E) ∔ 𝓘(D)` with `𝓘(E+D) ⊥ 𝓘(E)`.
* The carry appears in a different place: as the failure of REFLEXIVITY of the order of families
  (`x ≤ x` false for the top binary digit on ℤ/4, Order.lean:47-51, doc only, no Lean theorem), and
  as an extra absorbing term `b(B)` / `p Y` in the pencil and arc laws
  (Saturation/PencilFibre.lean:84-101, Arc/KeepArc.lean:30). In every Lean statement the carry is
  ABSORBED (an equality `x(E + f D) ∔ y D = x E ∔ y D` holds, or a term `p Y` is added to an upper
  bound). No statement measures it.
* There is no cocycle law `δ(x+y) = δ(x) + δ(y) + carry` in this slice, and no statement that
  compares `𝓘(Z+Z′)` with `𝓘(Z) ∔ 𝓘(Z′)` with a correction term.

What the code does support: "the sum does not cancel, the order built on that failure is not
reflexive, and non-reflexivity is where carries show" (two steps removed from the claim, and the
second link is a docstring).

## 1. Additivity laws that hold (Lean)

| Law | Statement | Where |
| --- | --- | --- |
| additive in coefficients | `filtration (ofCoeffs (ξ + η)) = filtration (ofCoeffs ξ) ∔ filtration (ofCoeffs η)` | Model/Gaussian/Model/Basic.lean:81 (field); EntropyCone.lean:118 `point_add` |
| homogeneous | `filtration (c • x) = c • filtration x`, c ≥ 0 | Basic.lean:79 |
| equivariant | `filtration (g • x) = (filtration x).map (action g)` | Basic.lean:76; `smul_point` EntropyCone.lean:116 |
| rotation | `rotation a • x c = ι 0 • x (a₀ c) ∔ ι 1 • x (a₁ c)` | Rotation.lean:53 (`IsSelfSimilar`), rays: :60 |
| disjoint blocks | `F (I ∪ J) = F I ∔ F J` | Info.lean:44 |
| independent pair | `info X (pair Z Z') = info X Z ∔ info X Z'` | Info.lean:113 `info_pair`; `info_tuple` :198 |
| orthogonality | centered, on independent variables ⇒ `⟪x, y⟫ = 0` | EntropyCone.lean:141 (axiom), :195 |
| orthogonal direct sum | `⟪x ∔ y, x' ∔ y'⟫ = ⟪x, x'⟫ + ⟪y, y'⟫`; `(x∔y)∔(x'∔y') = (x∔x')∔(y∔y')`; `P_(Y,Y')(x ∔ y) = P_Y x ∔ P_Y' y` | EntropyCone.lean:263, :257, :285 |
| mass additive | `⟪x ∔ y, 1⟫ = ⟪x, 1⟫ + ⟪y, 1⟫` | Family/Basic.lean:292 |
| power | `‖𝓘[Fin k → Γ]‖² = k ‖𝓘[Γ]‖²` | Entropy.lean:72 (local `have`) |

## 2. What fails

* Commutativity: does not fail (Basic.lean:252).
* Associativity: only `⟪z,x⟫ + ⟪z,y⟫ ≤ ⟪z, x ∔ y⟫` in general; equality = `Splits x y z`, and then
  `x ∔ y ∔ z = x ∔ (y ∔ z)` (Associativity.lean:100, :136, :140). For centered points on
  independent variables it holds (EntropyCone.lean:233, :238).
* Cancellation: fails. Lean: `info X (E + κ ∘ Z) ∔ info X Z = info X E ∔ info X Z` (Info.lean:155).
  With the orthogonality axiom the two left summands are orthogonal and non-zero for bits (doc
  EntropyCone.lean:107-110: "Thus ∔ does not cancel, and the order of families is built on this
  failure").
* `𝓘(Z+Z′)` versus `𝓘(Z) ∔ 𝓘(Z′)`: never compared with a defect term. The only relation is
  absorption: `LeAlong f x y δ := ∀ E D uniform pair, dist (x (E + f∘D) ∔ y D) (x E ∔ y D) ≤ δ`
  (Order.lean:45). The δ there is an approximation error, not a carry.

## 3. Where the carry appears

* Order.lean:47-51 (doc on the `LE` instance): "For the top binary digit κ on ℤ/4 the family
  x = 𝓘(κ E) has ¬ x ≤ x: because of the carry, κ E and κ D do not determine κ (E + D)." No Lean
  theorem states it (grep for `ZMod 4`, `¬ … ≤` in Family/: nothing).
* Saturation/PencilFibre.lean:84-90 (doc of `pencilFibre`): weights `c(A − s B) ∔ b(B)` at s ∈ 𝔽_p;
  "The term b(B) absorbs the carry: after s = p − 1 comes s = 0, and c(A − p B) ∔ b(B) =
  c(A) ∔ b(B)." Lean: `leAlong_zsmul_restrict` (:97-101): `LeAlong (m • ·) f (f.restrict (p·))` for
  p | m. The local `have carry` (:146) is an equality of sheared sums.
* Arc/KeepArc.lean:30: "The term p Y pays for carries: elements of 𝔽_p act on Γ through integer
  representatives, additive only modulo p. ArcPart removes it by induction, as p^n kills ℤ/p^n."
  Main law `T s t Y ⊓ T s' t' Y ≤ T s' t Y ⊔ T (s+1) t' Y ⊔ p Y`.
* Saturation/Basic.lean:65: the background family `u` in `translates` "to absorb carries".

So the carry is expressed through the ORDER on families (shears `(E,D) ↦ (E + f D, D)`, which are
local permutations, hence through equivariance), not through non-associativity. The carry is the
fact that 𝔽_p acts on a p-group Γ only through integer representatives; it enters as a term to be
absorbed and is then removed (it vanishes when p kills Γ, and by induction on n otherwise).

## 4. Leibniz-type laws on the entropy side

None in the derivation sense. What exists:

* Chain rule only for independent variables: `info_pair` (identity between filtrations). For
  dependent variables only inequalities: `dist (𝓘 Z) (𝓘 Z')² ≤ ‖𝓘 Z‖² − ‖𝓘 Z'‖²` for Z' a function
  of Z (Info.lean:149), `dist_info_pair_le` (Entropy.lean:296). No conditional point with
  `𝓘(X,Y) = 𝓘(X) ∔ 𝓘(Y|X)`.
* `‖x ∔ y‖² = ‖x‖² + ‖y‖² + 2⟪x,y⟫` (Lib/CatZero/Basic.lean:233): a numerical identity, true in
  every CAT(0) cone.
* Conditional projection `condProj Z` = nearest-point projection (ConditionalProjection.lean);
  1-Lipschitz, Efron–Stein inequality. Not a derivation; no product on X to derive.
* Entropy is not introduced as the defect of x log x. `norm_info_sq` (Entropy.lean:290) is proved by
  Erdős's squeeze from the bit plus a count of tables.
* `SubtractInfo`: `θ 𝓘 ≤ y ⇒ y = z ∔ θ 𝓘` (a subtraction, not a derivation).
* Frobenius scaling `N(qc) = q² N(c)` in SelfSimilar is a homogeneity, used to turn a superadditive
  function into a linear one.

Downstream use (grep counts over abc-closure folders, comments excluded):
`info_pair`/`info_tuple`: New/Lift 11, SpectralMeasure 1, WittVanishing 0.
`LeAlong`: Saturation 47, SpectralMeasure 62, Lift 22, Arc 2, WittVanishing 0, Vojta 0.
`Splits`/`coneAdd_assoc`: SpectralMeasure 31, Lift 11, WittVanishing 8.
`norm_info_sq`/`norm_one_sq`: Lift 11 (Residue/OneDigit, FullNorm, DigitFiltration),
WittVanishing 1 (DigitHeight/ProjectionsAndTails:127), SpectralMeasure/Main:124, Arc/ArcPart.
So the filtration-level identities (independent sum, absorption) are used as identities inside
ModP and Lift, to build the digit filtrations and prove regrouping; WittVanishing and Vojta take
from this slice only numbers (norms = entropies) and `Splits` regroupings. (How WittVanishing
consumes the built filtrations is outside this slice.)

## 5. Citations of the unit

| Where | What | Exact value needed? |
| --- | --- | --- |
| Model/Basic.lean:87 | field `norm_sq_eq`: ‖F(bit)‖² = log 2 | definition |
| CenteredPoint/Main.lean:57 | passes `G.norm_sq_eq` to `IsSymmetryAction.entropyCone` (the only use of the field mod p) | passes it on |
| CenteredPoint/SelfSimilar.lean:274 | `norm_point_sq := bit` in the EntropyCone instance | passes it on |
| EntropyCone.lean:121 | axiom `norm_point_sq` | definition |
| Entropy.lean:71 | base case `bit` of `norm_one_sq` (the single citation of the axiom) | sets the constant; the proof (power, mono, Erdős lemma `mul_log_eq_mul_log_of_pow_le_pow`, :72-87) gives c·log N for any value c of the bit |
| Entropy.lean:66, :91, :271, :290 | `norm_one_sq`, `Uniform.norm_info_sq`, `norm_infoComp_sq`, `norm_info_sq` | equalities; internal uses :95, :149, :162, :170, :266, :293, :301 are exact (counting tables: log|tables| = N(log N − H)), but all linear in the constant |
| SelfSimilar.lean:440-454, Rotation.lean:55 | `IsSelfSimilar.norm_sq_eq`: ‖x c‖² = c²‖x 1‖² | a different statement with the same name (scaling law), not the unit |
| Model/OfLogVolume.lean:227 | where the model built from a log volume proves the field | outside slice |

Within the slice the unit is used once, and everything after is homogeneous of degree one in it:
replacing log 2 by c·log 2 rescales every norm² by c. Positivity (c ≠ 0) is what makes the
non-cancellation and the order non-trivial; the exact value is a normalisation here. (Whether later
steps need c = 1 exactly, e.g. "none is lost" in OneMoreDigit, is outside this slice; PR 73 says a
bare c > 0 suffices.)

## Note on the "Hilbert vs squared norm" tension

`‖·‖` is the distance to the apex of a CAT(0) cone, `⟪,⟫` is defined by the law of cosines and is
only superadditive in each argument (`⟪z,x⟫ + ⟪z,y⟫ ≤ ⟪z, x ∔ y⟫`). So `norm_sq_eq` being a
"squared-norm field" does not make the layer Hilbert; EntropyCone.lean:107 says outright "no
Hilbert space is an example".
