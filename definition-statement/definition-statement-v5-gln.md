# The object, restated on gln's edition of `AdelicModel`

Version 5, 30 December 2026. This is statement v4 (`definition-statement-v4.md`) moved from Sernau's tree
(`lsernau/abc-lean` @ 6b1a33c) to the anonymous repository `constantterm/gln` @ 9924a353b. It is item S2 of the
Dec 30 plan. **Source reading only: nothing in gln was built for this version.** Every gln field below is quoted from
`GaussianModel/AbcAndZeta/Model/Adelic/Defs.lean`, `…/Adelic/Degree/SubspaceHeight.lean`,
`…/Adelic/Lattices/Defs.lean`, `…/Gaussian/Model/Basic.lean`, `…/Foundations/Place/{Basic,IntegralStructure}.lean`
and `…/Gaussian/Degree/Basic.lean`, `…/Gaussian/ProductFormula/Defs.lean`. Sernau's fields are re-quoted from his
tree at 6b1a33c. Facts from v4 that are about Sernau's tree, or about our compilations on it, are kept and marked
"(Sernau)". Appendix C lists what changed from v4 and what has not been rechecked.

## 0. What is asserted

1. **Same object.** gln's `AdelicModel K` is Sernau's object, repackaged, with two bounds added as fields and three
   fields reworded (§2, Appendix A). Nothing in gln's edition is a new kind of data: no Frobenius, legs, derivation
   or tensor product appears among the fields.
2. **gln proves more about it than Sernau's tree does.** Proved in gln source, not by us:
   - every model has the variances of the Gaussian process it imitates, ‖F(g·ξ)‖² = Σₙ ξₙ² log qₙ (`norm_sq`);
   - every model whose dimensions multiply on independent copies has an *exactly* Gaussian law, dim F(x)_a =
     P(N(0, ‖F(x)‖²) ≥ a) (`isLaw_gaussian`, `dim_step`);
   - **compatible systems of good models exist over all number fields inside any field Ω of characteristic 0, and
     good models restrict along any field embedding** (`proposition_one`, `exists_restriction`, `extends_comp`).
     In particular good models exist over every number field. Fontaine–Mazur in gln consumes this
     (`FontaineMazurTheory.Model.exists_models`). The input is `ExactProducts.exists_model`, a model with
     multiplying dimensions and lengths plus a separate invariant price function.

   So two items that v4 listed as not claimed are now settled *in gln* for its good models: the law is computed
   (§4.3), and compatible systems exist and restrict (§4.4). That is weaker than "functorial": no functor or morphism
   of models is defined, only a compatibility predicate. We have not built these theorems.
3. **What gln derives from a model.** Three call sites of `AdelicModel.nonempty`: abc at a generic number field F
   (`WittVanishing/DigitHeight/OrdersOfMagnitude.lean:49`, the same place as Sernau's `Scales.lean:82`), RH at a
   Galois field L (`Zeta/CastelnuovoSeveri.lean:83`), and a third, also for a Galois L, in Fontaine–Mazur
   (`Reciprocity/FontaineMazur/Primes/CastelnuovoSeveri.lean:13`). gln's headline uses are stronger than Sernau's:
   abc over every number field in slope-two form, uniform in the field (`absLogHeight₁_le_slope_two`: h(x) ≤
   (2 + 1/(t+1))(log rad x + log root-discriminant F) + C(t,e)·(1 + log[F:ℚ])^(2^60), with C(t,e) = 2^((4096(t+1))^e),
   e ≥ 11), and RH for the Dedekind zeta
   function of every number field (`NumberField.riemannHypothesis`). Both import the existence module (import
   closures of 617 and 551 modules). The S1 build (§4.2) confirms at declaration level that each reaches the model
   through one existence site (abc: `DigitHeight.exists_heightScales`; RH: `ExplicitFormula.exists_castelnuovoSeveri`)
   and through neither `proposition_one` nor `IsGood`. gln's abc is in turn used by Serre uniformity.
4. **Not claimed.** We do not claim that this object is Alpöge's unreleased Definition or a shtuka, that its layer
   is a derivation or a Strassen spectral point, or that it is unique. The v4 shared finding stands: "model ⇒ abc /
   RH" is a dependency fact about these proofs, not evidence that the model is the right object. gln's edition does
   not change that, since abc and RH are unconditional there too.

## 1. Setting

Unchanged from v4 §1. K is a number field, w_𝔭 = log N𝔭/[K:ℚ], houses, mass and size of integral matrices (gln:
`rowNorm`, `hadamardSize`). Sites (q, l), profiles (`PartitionProfile`), local permutations and rotations generating
`Symmetry` (gln `Profile/Copies.lean:284`, same definition as Sernau). A rank module (`RankModule`) is a ring
`Premodule` of subspace families with `val` and rank–nullity, dim W = 1; filtrations, their norm and the sum ∔ as in
v4.

## 2. Definition (gln's fields)

An **adelic model over K** (`AdelicModel K extends GaussianModel K`) consists of the following data.

**The layer** (`GaussianModel K`, 7 fields, over any field).
- A rank module W over K (`M`).
- An action of the symmetries on the subspaces of all W^ι (`action : M.Action Symmetry`, which is
  `Symmetry →* M.Hom M`, as in Sernau).
- A filtration F(x) of W for every profile x (`filtration`).
- Equivariance for all symmetries, rotations included (`filtration_smul`); positive homogeneity
  (`filtration_nnreal_smul`); additivity in the coefficients, F(ξ + η) = F(ξ) ∔ F(η) (`filtration_ofCoeffs_add`).
- **Thin tails, pointwise** (`tail_le`): for every profile x and every r,
  |layerCake(F(x))(r)| ≤ exp(2¹⁷‖F(x)‖² + 2 − |r|), where layerCake(r) = dim F(x)_r for r > 0 and 1 − dim F(x)_r for
  r ≤ 0. So the "probabilities" P(X ≥ r) for r > 0 and P(X < r) for r ≤ 0 are exponentially small. (Sernau's field
  was a distance bound on truncation, constant +5, on `AdelicModel`. gln's is a statement on dimensions of single
  steps, constant +2, and sits on `GaussianModel`.)

**Generation and normalisation** (two instance fields of `AdelicModel`, stated as classes on `GaussianModel`).
- `IsGenerated`: in each W^ι the definable subspaces are dense. The definable family (`definableSubspaces`) is the
  smallest family containing ⊥ and every step F(x)_b and closed under A ↦ tA + B and A ↦ A ∩ t⁻¹B for matrices t over K.
- `IsVarianceNormalized`: ‖F(e)‖² = log 2, e the coefficient 1 at site (2, 0).

**Lattices at every prime** (`lattices : GlobalLattices action`). For each 𝔭 a `LocalLattices`:
- a place module P over **all** algebraic integers: subspace families with a log volume, complete for the distance
  dim(S+T) − dim(S∩T), a base lattice o, and **operators π^s for every real s** (`uniformizer`: an
  action of the additive group (ℝ, +), written `Multiplicative ℝ`, s ↦ π^s), with π^s S ≤ S for s ≥ 0 and *every*
  S in every W^ι (`uniformizer_le`), and log volume of (π^s o)^ι equal to −s|ι|. Sernau had π^s only for integers s
  (`twist : AddChar ℤ …`) and assumed π o ≤ o only for the base lattice (`twist_base_le`). Both places are complete.
  There is still no element π;
- an integral structure S ↦ lat(S, n) (`IntegralStructure`, a reduction of W along 𝒪_K → 𝒪_K̄): πⁿo^ι ≤ lat(S,n) ≤
  o^ι, log volume n(dim S − |ι|), compatible in n, and integral t with tS ≤ T maps lat(S,n) into lat(T,n);
- `isValuedBy 𝔭.ord`: for a ∈ 𝒪_K, a·o ≤ π^(ord_𝔭 a)·o. This is the only tie between π and 𝔭 and it is one-sided,
  as in Sernau (his form: 𝔭ᵉ kills o/πᵉo). gln derives Sernau's form from its own (`ideal_pow`,
  `ProfileLaw.lean:1098`); the converse is a reading (take e = ord_𝔭 a), not checked in Lean;
- an action of the symmetries on P fixing o and commuting with π^s, for which S ↦ lat(S, ·) is equivariant.

Additivity modulo π (`lattice_step_mem_uIcc`, identical text in both editions): with V(ξ, a) = lat(F(ξ)_a, 1),
V(ξ, a) ∩ V(η, b) ≤ V(ξ+η, a+b) ≤ V(ξ, a) + V(η, b).

**Height** (`degree : SubspaceHeight lattices definableSubspaces`). A real function η on subspaces of all W^ι, with
laws on the definable family 𝒟:
- `nonneg`: η(A) ≥ 0 on 𝒟. **New as a field.**
- `directSum`: η(A ⊕ B) = η(A) + η(B).
- `infKer_add_le` (Schmidt law): η(A ∩ ker p) + index_{s,n}(p, A) ≤ η(A) + size(p), for every integral matrix p,
  finite set of primes s and n ≥ 0. Same as Sernau's `η_infKer_add_le`.
- `top_le`: η(W^ι) ≤ |ι|·log 2. **New as a field.**
- `isClosedUnderMatrices`, `top_mem`: 𝒟 is closed under the operations above and contains W. Both are automatic for
  gln's 𝒟: the first by definition of `definableFrom`, the second because W = step(0, 0) (F(0) = 0 by
  `filtration_zero`, and the zero filtration's steps at a ≤ 0 are ⊤).

**Invariance** (`deg_action`): the derived degree of a subspace S ⊆ W is invariant under local permutations, where
deg(S) = min(0, boxDeg(S) + log 2) (`SubspaceHeight.deg`) and boxDeg is a limit of η-differences along presentations
of S. Sernau asked instead that η itself be invariant on all definable A ⊆ W^ι (`η_smul`). gln's field is on W
only and on the derived degree; the invariance of η on all W^ι is a property of *good* models (§4.3,
`IsGood.prices`). Sernau reads `η_smul` in one place, `boxDeg_action` (`Model/Adelic/Degree/SlopeInequality.lean:381`),
whose proof is exactly "η_smul ⇒ the derived degree is invariant"; so Sernau's field implies gln's, and the converse
is not available. gln's abc route reads invariance at `Lift/Adelic/FiltrationHeight.lean:95` through `A.deg_action`
(text-level reading).

*Picture, not example.* Unchanged from v4: W = K^N divided by N, lat = S ∩ 𝒪_𝔭^N + πⁿ, η = log Schmidt height; K^N
itself has no nonzero layer. With gln's new field bounds the picture must also satisfy η ≥ 0 and η(W^ι) ≤ |ι| log 2,
which restricts the additive normalisation h ↦ h + t|ι| that v4 noted was free (v4 Appendix A): a shift must keep
η ≥ 0 on all of 𝒟 and η(W^ι) ≤ |ι| log 2. **No explicit adelic model is known** in either edition.

### Counting fields

Sernau's 15 fields become 19 named fields in gln: 7 on `GaussianModel` (with thin tails moved in), 2 class
instances, `lattices`, `lattice_step_mem_uIcc`, 7 inside `SubspaceHeight`, and `deg_action`. Of these, 12 are
Sernau's with the same content (9 verbatim, 2 moved into classes, 1 bundled), 3 are reworded (thin tails,
η_smul → deg_action, the place module's real exponents), 2 are new bounds (`nonneg`, `top_le`) and 2 are automatic
bookkeeping for a general 𝒟 (`isClosedUnderMatrices`, `top_mem`). Appendix A has the
rows.

## 3. One rung down: the datum

gln's datum is a pair (J, Δ) with `IsLocalDegreeFamily J Δ` (`Gaussian/ProductFormula/Defs.lean:45`), a predicate
where Sernau had a structure `LocalLogVolumeFamily`. Field by field:

| gln | Sernau | Change |
|---|---|---|
| `IsLogVolume J`: `fromBlocks_eq`, `mul_mul_le`, `add_le` | same three rules | none |
| `one`, `invariant` (all symmetries), `convexOn` | same | none |
| `homogeneous` | same | none |
| `pairDegree_zero_le`: ≤ laplace a = exp(β + Var/2) | `pairLogVolume_zero_le` | renamed |
| `le_pairDegree_sub`: at variance **4**, e⁻⁷ ≤ M(0) − M(−7) | at variance 12, e⁻⁵ ≤ M(0) − M(−5) | **constants changed** |
| `isConvexDegree (Δ 𝔭)` | `Δ 𝔭 : ConvexLogVolume` | none |
| `hasOrderGE`: for every a ∈ 𝒪_K, `HasOrderGE (Δ 𝔭) a (ord_𝔭 a)` (an equality of two values, at the integer ord_𝔭 a) | for every e ∈ ℕ and a ∈ 𝔭ᵉ, `HasOrderGE … e` | equivalent if `HasOrderGE` is monotone in e; no such lemma found |
| `le`: Δ_𝔭 ≤ J on surjective matrices, each 𝔭 | lower half of `sum_loss_mem_Icc` | split out |
| `sum_defect_le`: Σ_{𝔭∈P} w_𝔭(J − Δ_𝔭) ≤ Σ_rows log mass | upper half of `sum_loss_mem_Icc` | split out |

The existence proof (`AdelicModel.nonempty`, `Adelic/Main.lean`) is: a datum exists
(`Gaussian.exists_isLocalDegreeFamily`), its model is **dilated** by the constant c that makes ‖F(e)‖² = log 2
(`exists_isVarianceNormalized`), lattices come from the Δ_𝔭, and the height from `exists_invariant_subspaceHeight`.
So the layer constant of v4 §3 is now e⁻⁷ at variance 4 in gln, and the normalisation is reached by rescaling the
model, not imposed on the datum. Our PR 73 result (any c > 0 suffices for abc) is about Sernau's constant and tree
and has not been redone for gln's.

## 4. Facts

1. **Existence** (gln). Non-constructive, through the datum, as in Sernau. Unchanged reading from v4 §4.1.
2. **What the proofs read** (Sernau). v4 §4.2 (abc reads all 15 of Sernau's fields, RH reads 14; thin tails needed
   by that abc proof's one read site; any c > 0 suffices after a patch) is about Sernau's tree and stays true there.
   For gln, the S1 build (`research/adelicmodel-field-table/memo.md` §6, `FieldUse.lean`, Dec 30) walked the full
   constant closures of abc (`Abc.absLogHeight₁_le_slope_two`, 107,334 constants), RH
   (`NumberField.riemannHypothesis`, 108,947) and Fontaine–Mazur (`FontaineMazurTheory.weightZeroImpliesFiniteImage`,
   145,811) for every field projection:
   - **every one of the 19 fields occurs in all three closures**, including the two new bounds (`nonneg` via
     `Presentation.neg_le_deg`, `top_le` via `deg_top`). So the new fields are not scaffolding for one result;
   - **gln's RH closure contains the thin tails** (`tail_le`, 3 users). Sernau's RH proof did not read his thin-tail
     field (v4 §4.2, PR 72). Whether this is a real difference of proofs or an existence-side occurrence is not
     settled (see the caveat below);
   - abc and RH reach the model through one `nonempty` site each; Fontaine–Mazur's closure contains those same two
     sites (not a third), plus `proposition_one`/`exists_system` via `exists_models` and `IsGood`/`Extends`. abc and RH
     contain neither;
   - caveat from the memo: "occurs in the closure" means read, not needed. Several occurrences sit on the existence
     side (`dilate`, `exists_isGenerated`, `AdelicModel.fibre`). Splitting existence side from consumption side is the
     memo's next step; necessity (plan item L3) is untested.
3. **Good models and the Gaussian law** (gln, `AutomorphicForms/EigenvalueOneQuarter/Model/ProfileLaw.lean` and
   `…/ExactProducts/`).
   - For *every* model, ‖F(g·ofCoeffs ξ)‖² = Σₙ ξₙ² log qₙ (`norm_sq`). The proof reads the special fibre at a prime
     over 2 and the normalisation. So the variances of the imitated Gaussian process are forced, not only the one
     at site (2, 0).
   - For every model and every local permutation g, the steps of all g·F(ξ) lie in one distributive sublattice
     (`frame_distributive`): frames are flat. (We compiled a frame-flatness lemma on Sernau's side, PR 89.)
   - A model is **good** (`IsGood`) if (i) dimensions multiply on independent copies, dim(g₀S ∩ g₁T) = dim S·dim T
     (`DimensionsMultiply`); (ii) lattice lengths multiply in the same sense at every 𝔭 (`LengthsMultiply`);
     (iii) additivity modulo πⁿ holds for all n, not just n = 1 (`Frames`); (iv) η is an invariant "price" on all
     definable subspaces of all W^ι (`prices`: additive, invariant under local permutations, and bounded by the
     cost of building one subspace from another).
   - For a good model the law of every F(x) is exactly N(0, ‖F(x)‖²) (`isLaw_gaussian`): rotation equivariance makes
     the law 2-stable, and a 2-stable law with finite variance is Gaussian. Hence dim F(g·ξ)_a =
     P(N(0, Σ ξₙ² log qₙ) ≥ a) (`dim_step`). This is the "no field says dim F(x)_b = P(X ≥ b)" of Sernau's
     docstring, now a theorem under (i).
   - Good models exist over every number field (via `proposition_one` or `exists_system`, §4.4). Their input is
     `ExactProducts.exists_model` (= `price_exists_invariant_height_model`): a model with (i)–(iii) and a separate
     invariant price function; `exists_system` turns the price into the model's own η with `exists_degree`. The
     route to `exists_model`: the images of the *Good* families (J, Δ) in coordinates form a compact set
     (`isCompact_coord_good`); `exists_rigid` (`ExactProducts/Selection/Main.lean:24`) takes a lower-extreme point
     for the coordinate −ν, that is, a family maximising a non-degeneracy reading ν that is `Rigid` (if it dominates
     a t-weighted combination of two tame families, both agree with it); such a family has exact product laws
     (`IsProduct`) and gives the model. *Interpretation, not checked:* this resembles the layer-set picture of v4
     §4.5, where "the top face {c = c_max}" was named as a canonical candidate. But gln's `Family` is not v4's set: it
     uses `IsThinDegree`, which has no lower-tail constant at all (so neither e⁻⁵ nor e⁻⁷ constrains it), has no
     `sum_defect_le` (`Good` adds a bordered-matrix defect bound instead), and carries non-degeneracy as the
     coordinate ν (ν > 0 is required in `IsProduct`). We have not checked whether the 0.8806 ceiling relates to ν.
   - Good models also give: η(step) ≤ log 2 (`IsGood.step_le`, the bound Sernau's docstring says his existence proof
     gives but no field keeps), η falls under coordinate selection (`select_le`), and boxDeg is invariant under local
     permutations in every W^ι (`boxDeg_eq`).
4. **Compatibility across K** (gln: `Extends`, `exists_system`, `proposition_one` in `ProfileLaw.lean`;
   `exists_restriction`, `extends_comp`, `exists_models` in `Reciprocity/FontaineMazur/Model/Tower/Restriction.lean`,
   namespace `FontaineMazurTheory.Model`).
   - `Extends σ A A'` for σ : K → K': dimensions of definable subspaces are preserved under σ; local lattice values
     at 𝔭 equal the ramification-weighted sum over the primes above 𝔭 (w_𝔭·val = Σ_{𝔓|𝔭} w_𝔓·val with exponents
     scaled by e(𝔓|𝔭)); heights η of definable subspaces are preserved.
   - `proposition_one Ω`: for any field Ω of characteristic 0 there is a choice of a good model over every number
     field K ⊆ Ω such that K ≤ K' implies `Extends (inclusion) (A K) (A K')`. Built with ultrafilters over the
     directed set of number fields (`exists_system`).
   - `exists_restriction`: a good model over F restricts along any σ : K → F to a good model over K that it extends;
     `extends_comp`: extensions compose.
   - Consumed: Fontaine–Mazur's `exists_models` combines the three to get, for every embedding of a number field into
     an algebraic Ω, a good model that eventually extends into a fixed tower of good models.
   - So compatible systems exist for field inclusions, with η preserved exactly and the local lattice data matching the
     product formula's weights. v4's "Sernau has one model per field and no map between them" remains true of
     Sernau's tree. In gln the map is a predicate (`Extends`), not a morphism of structures, and uniqueness is not
     claimed.
5. **Built, not assumed** (Sernau; gln not rechecked). v4 §4.3: the special fibre at each prime, the W(𝔽̄_p)-action,
   the Witt Taylor formula and the Witt-coordinate vanishing are constructed, not data. gln has the same folders
   (`ModuloPrime`, `Lift`, `WittVanishing`, `Adelic/Reduction.lean`), and `norm_sq` above uses the fibre
   (`A.fibre v`, `reductionAt`). The closure claims (which are in the abc closure, which in RH's) have not been redone
   for gln.
6. **Number fields only** (both). `AdelicModel` requires `NumberField K` in gln too; v4 §4.4 stands. gln's real
   exponents π^s make the place module a little closer to a non-discrete valuation, but the tie to 𝔭 is still through
   `𝔭.ord` on 𝒪_K.
7. **The set of layers** (Sernau). v4 §4.5 is about Sernau's datum type and our compilations. gln has a related but
   different set, `Family K` with a topology (`coord`), whose Good part is compact and whose extreme points are used
   (item 3). It is not the same set (item 3 lists the differences).

## 5. Readings not allowed, and why

| Reading | v4 status | v5 status (gln) |
|---|---|---|
| Alpöge's Definition | Unknown: unreleased. | Unchanged. gln's comment calls the object "Alpöge–Anonymous–Claude's cheekily-named Nov. 2026 'Number Theory of Everything'" (`Adelic/Defs.lean:10`). That is an attribution in a comment, not a release of the Definition. |
| A shtuka | No Frobenius, legs or modification are data. | Unchanged for `AdelicModel`. gln has a separate `ShtukaOf` (lattice families over a heighted place system, Frobenius dilating s ↦ pʲs) on its `World` side, not on `AdelicModel` (see §6). |
| Layer = derivation | No. | Unchanged. |
| Strassen point | A judgment: no ⊗ on all pairs. | Unchanged for the fields. Good models add exact products on *independent* pairs (`DimensionsMultiply`), still not ⊗ on all pairs. |
| Unique, canonical | Not unique when c is free. | Still not unique. gln makes one canonical-looking choice (a Rigid family maximising ν) and does not claim uniqueness. |
| Functorial in K | Neither proved nor used. | **Compatible systems proved and used in gln** for good models (§4.4): existence, restriction, composition of a compatibility predicate. No functor is defined. Not in Sernau's tree. |
| Law computed | "The law of F(x) is never computed." | **Exactly Gaussian for good models** (§4.3); variances forced for all models. |
| Sole input of the tree | Sernau: two call sites. | gln: three `nonempty` call sites in source (abc, RH, and one in Fontaine–Mazur's `Primes/CastelnuovoSeveri.lean`). The build finds Fontaine–Mazur's headline reaching the abc and RH sites, plus the strengthened existence (`exists_model` → good models) that only Fontaine–Mazur (and λ = 1/4) uses. |
| Sole input of Alpöge's release | Not this object. | Unchanged: the release has `ArithmeticGaussianGeometry`, not an adelic model. |

## 6. Where gln's `World` sits

gln has a second, separate base, `GaussianFoundations.World` (`GaussianModel/Foundations/Defs/TensorSubobjectAxioms.lean`),
used for its RH-via-codes and shtuka results. The field-by-field comparison is in
`research/catchup-dec29/world-vs-agg-sernau-v4.md` §1. Against the restated definition above:
- World corresponds to the rank-module and height parts only: rank with rank–nullity (`Ranked`), completeness
  (`Complete` = `CompleteSpace` on subgroups, like the rank module's completeness), density of bounded subgroups
  (`Degrees.dense`, the analogue of `IsGenerated`), Arakelov degrees with an exactness law
  (`Degrees.exact` ≈ `infKer_add_le`), permutation invariance (`Invariant` ≈ `deg_action` / `prices`).
- World has **no layer**: no profile filtrations, no rotations, no Gaussian law, no lattices at single primes
  (instead, `Divisors`: a ⊔-closed submodule of P → ℝ with a positive linear degree).
- World **has** what only good adelic models have: rank multiplicative on independent pieces (`Tensor.rk_tens` ≈
  `DimensionsMultiply`). It adds tensor slope rules (`deg_tens`, `slopes_tens`) that `AdelicModel` does not state.
- Neither definition module imports the other (`Adelic.Defs` has about 2,280 dependents, and
  `TensorSubobjectAxioms` is not among them). Aggregator modules (`Results.*`) import both. No map between a World and
  an adelic model is stated anywhere in gln that we found.

Reading (not checked): an adelic model is "World plus a Gaussian layer plus per-prime lattices, over a base field
K"; a good adelic model has World's tensor rule on independent pieces. Whether every good adelic model yields a World
is a concrete question for L3/L4.

## Appendix A. Dictionary, Sernau → gln

"Same" = same statement up to names. Example consumers in gln are from the text-level scan (S1 memo §5) and the theorems
quoted above, not from proof terms.

| # | Sernau (6b1a33c) | gln (9924a353b) | Change | Where gln uses it (examples; per the S1 build, all 19 occur in the abc, RH and FM closures) |
|---|---|---|---|---|
| 1 | `M` | `M` | same | everywhere |
| 2 | `action : Symmetry →* M.Hom M` | `action : M.Action Symmetry` (same type) | same | `meet`, `DimensionsMultiply` |
| 3 | `filtration` | `filtration` | same | everywhere |
| 4 | `filtration_smul` | `filtration_smul` (via `mapFiltration`) | same | `IsGood.frame`, `isLaw_gaussian` |
| 5 | `filtration_nnreal_smul` | same | same | `norm_sq`, `isLaw_gaussian` |
| 6 | `filtration_ofCoeffs_add` | same | same | `inner_add`, `norm_sq`, `frame_distributive` |
| 7 | `norm_sq_eq` (field) | `IsVarianceNormalized.norm_sq_eq` (class, instance field) | moved | `norm_sq` |
| 8 | `dense` (field of AdelicModel) | `IsGenerated.dense` (class, instance field) | moved | Fontaine–Mazur (7 files name `IsGenerated`) |
| 9 | `dist_truncate_sq_le` (distance, +5, on AdelicModel) | `tail_le` (pointwise layer cake, +2, on GaussianModel) | reworded | Fontaine–Mazur, λ = 1/4 |
| 10 | `lattices` (π^s, s ∈ ℤ; π o ≤ o; `pow_le_annihilator`) | `lattices` (π^s, s ∈ ℝ; π^s S ≤ S for all S; `isValuedBy 𝔭.ord`) | reworded (real exponents, stronger `uniformizer_le`); gln's tie implies Sernau's (`ideal_pow`) | `ideal_pow`, `LengthsMultiply`, Extends.b |
| 11 | `lattice_step_mem_uIcc` | same | same (gln's `Frames` extends it to all n for good models) | special fibre; `exists_model` produces it |
| 12 | `η : Definable → ℝ` | `degree.η : M.Sub ι → ℝ` (laws on 𝒟 only) | bundled | `deg`, `boxDeg`, Extends.c |
| 13 | `η_add` | `degree.directSum` | same | `deg_add_deg_sub_eq` |
| 14 | `η_infKer_add_le` | `degree.infKer_add_le` | same | `deg_le`, `hasSum_index` |
| 15 | `η_smul` (η invariant on all definable A) | `deg_action` (derived deg on W invariant) | **weaker as a field** (Sernau's `boxDeg_action` derives gln's from his); full form is `IsGood.prices` | `FiltrationHeight.lean:95` |
| 16 | — (docstring: "no field keeps these bounds") | `degree.nonneg` | **new** | `neg_le_deg` |
| 17 | — | `degree.top_le` | **new** | `deg_top` (name is generic; text count unreliable) |
| 18 | — | `degree.isClosedUnderMatrices` | bookkeeping (automatic for `definableFrom`) | `kernel_mem` |
| 19 | — | `degree.top_mem` | bookkeeping (automatic: W = step(0,0)) | `deg` on W |

## Appendix B. Predictions revisited

- v4's N4 ("a released Alpöge Definition will carry Frobenius or Witt structure as data"): gln's `AdelicModel` does
  not, so if the comment's attribution is right this leans against N4 for this object. gln's `ShtukaOf` does carry
  Frobenius, on the World side. Not decided.
- v4's N5 ("the J-part of the top face over ℚ is not a point"): gln does not claim uniqueness of its extreme point.
  Still open.
- Checked, 30 Dec 2026: gln's abc (`Vojta/Abc/SlopeTwo`, 617 modules) and RH (`Zeta/RiemannHypothesis/Main`, 551
  modules) import neither `ProfileLaw` (good models, `proposition_one`) nor `ExactProducts/Basic/Main`
  (`exists_model`), and the S1 build confirms at declaration level that neither closure contains `proposition_one`,
  `IsGood` or `Extends`. The strengthened existence and compatible systems serve Fontaine–Mazur (and λ = 1/4), not
  abc or RH.

## Appendix C. Provenance and what changed from v4

- Source: `constantterm/gln` @ 9924a353b, fresh depth-1 clone, read 30 Dec 2026. `lsernau/abc-lean` @ 6b1a33c,
  re-read for the Sernau column. No Lean was built; no `sorry` occurs in `GaussianModel/AbcAndZeta` or
  `AutomorphicForms/EigenvalueOneQuarter` (text search), and no `axiom` declaration occurs in the gln source.
- Import closures (text-level `import` and `public import` lines, Mathlib excluded; recounted by the referee):
  `Vojta/Abc/SlopeTwo` 617 modules, `Zeta/RiemannHypothesis/Main` 551, `ProfileLaw` 371; each contains
  `Model/Adelic/Main`.
- Declaration-level field reads (§4.2): S1 build of gln, `research/adelicmodel-field-table/memo.md` §6, folded in
  after the referee pass (30 Dec, coordinator relay). It changed §0.3, §4.2, the §5 call-site row and Appendix B.
- Cold referee (independent Claude session, source reading only, 30 Dec): 16 corrections, all applied in this
  version: the field count (12, not 13), `top_mem` automatic, the uniformizer's group and its stronger `uniformizer_le`,
  where good models are first built, file attributions, Sernau's `η_smul` read site, `Family` ≠ v4's layer set,
  `hasOrderGE` equivalence downgraded, "functorial" softened to compatible systems, the layer-set analogy marked as
  interpretation, the abc constant C(t,e), three §6 mappings, closure counts and minor rows.
- Changed from v4: §0 (gln's theorems, three call sites, stronger abc and RH), §2 (gln field wording, real exponents,
  new height bounds, `deg_action`), §3 (datum constants e⁻⁷ at variance 4; normalisation by dilation), §4.3–4.4
  (new), §5 (two rows flipped: functoriality, law), §6 (World), Appendix A (19 rows).
- Kept from v4 without recheck in gln: the "reads all 15 fields" proof-term facts, the patched-c result (PR 73), the
  layer-set compilations (PR 80), the ceiling 0.8806 (PR 85), the closure facts of v4 §4.3. These are about Sernau's
  tree.
- Not checked by anyone: gln's existence proofs, and whether gln's statements are faithful to the classical theorems
  they name.
