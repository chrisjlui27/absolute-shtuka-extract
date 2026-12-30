# Drop test of gln's two new SubspaceHeight fields, and the rest of PLAN-v2 short term (Dec 30, round 2)

Lui (Dec 30, 13:37): "Start short term tasks. Do the best next step." The best next step was the drop test,
which needed a new gln build. gln @9924a353b, working tree /tmp/gln-src/g, patch in `drop-test.diff`.

## 1. Drop test: η ≥ 0 and η(⊤) ≤ #ι·log 2

### What was changed
In `GaussianModel/AbcAndZeta/Model/Adelic/Degree/SubspaceHeight.lean` the two fields

    nonneg : ∀ A ∈ 𝒟 ι, 0 ≤ η A
    top_le : η (⊤ : Sub ι) ≤ #ι · log 2

were deleted and replaced by ONE field

    top_sub_le : ∀ A ∈ 𝒟 ι, η ⊤ − #ι · log 2 ≤ η A

This is strictly weaker: nonneg and top_le give it at once (η A ≥ 0 ≥ η ⊤ − #ι log 2), but it does not give
either of them back (η + c·#ι with c very negative satisfies top_sub_le and breaks nonneg).

### Why this is the right replacement
- `Presentation.deg P = η(kernel) + index − η(A)` compares two subspaces of the SAME M^κ. So deg, boxDeg,
  `SubspaceHeight.deg` and everything downstream are unchanged if η is replaced by η + c·#ι, for any real c.
  (directSum and infKer_add_le are also invariant under this shift.)
- nonneg and top_le are NOT shift-invariant separately; top_sub_le is. So the two new fields are
  "top_sub_le + a choice of normalisation c". The normalisation is invisible to deg.
- Every consumer site uses the two fields only through the combination −#ι log 2 ≤ boxDeg 1 ⊤ (or the
  same bound for one presentation of ⊤ or of a kernel at Unit). The sites (from the Dec 30 split):
  `neg_le_deg`, `FitsIn.deg_sub_le`, `neg_le_boxDeg`, `deg_top` (SubspaceHeight.lean),
  `sum_log_le_boxDeg_top` (Pencil/Capacity.lean), `ProfileModel.scalar_eq` (ProfileLaw.lean),
  `Tower.degGE_top` (FontaineMazur/Model/Limit/Degree.lean), `degAtLeast_top` (GrowingRank/DirectSumsOfCopies.lean).
- Proof changes: `neg_le_deg` → `top_sub_le_deg` (η⊤ − #κ log 2 − η A ≤ deg), `neg_le_boxDeg` →
  `top_sub_le_boxDeg`, plus a new `neg_card_le_boxDeg_top : −#ι log 2 ≤ boxDeg 1 ⊤`. The other sites are
  one-line rewrites. The two construction sites (`Degree/Existence.lean`, `ProfileLaw.exists_degree`) keep their
  old proofs and combine them.

### Result
`lake build` of the abc, RH and Fontaine–Mazur slices (plus DirectSumsOfCopies) with the patched structure:
**326 modules rebuilt, 0 errors** (log tail in `build-tail.txt`). Then `Axioms.lean` (`axioms-output.txt`)
confirms that the environment has `top_sub_le` and has no `nonneg` or `top_le`, and that

    Abc.absLogHeight₁_le_slope_two                  [propext, Classical.choice, Quot.sound]
    NumberField.riemannHypothesis                   [propext, Classical.choice, Quot.sound]
    FontaineMazurTheory.weightZeroImpliesFiniteImage [propext, Classical.choice, Quot.sound]

So gln's abc, RH and FM go through with the two new fields replaced by the one weaker field.
Only these three slices were rebuilt, not all of gln.

### What it means
- The new fields are not load-bearing as stated. Their content, for abc, RH and FM, is one shift-invariant
  lower bound: no definable subspace has height more than #ι·log 2 below the top. Equivalently
  boxDeg 1 ⊤ ≥ −#ι log 2, i.e. the top has degree ≥ 0 after the log 2 rounding in `deg`.
- That inequality is real content: it is not implied by directSum and infKer_add_le, which only bound η of
  kernels from ABOVE. In the existence proofs it comes from "every definable subspace is built from 0"
  (η(0) = 0, η increases along Built) and "⊤ is built from 0 at cost #ι log 2".
- For statement v5: replace "2 new fields: η ≥ 0, η(W^ι) ≤ |ι| log 2" by "1 new axiom (top-minimality up to
  #ι log 2), plus a normalisation of η that no theorem reads through deg". Where η is read directly
  (Extends preserves η, exists_degree returns η) the normalisation must be chosen once for the whole system.

## 2. Good model ⇒ World (source check, no Lean)
World (GaussianModel/Foundations/Defs/TensorSubobjectAxioms.lean) needs a site structure with a tensor of
subobjects `X.tens Y : Sub (ι × κ)` on disjoint sites (`Tensor.rk_tens`, `deg_tens`, `slopes_tens`) and
`exists_packing` with `Bdl Φ ∧ ht Φ = 0`. AdelicModel has rank, definable subspaces, lattices and η, but no
tensor operation on subspaces and no sites. Its closest relative is DimensionsMultiply
(dim(S ∩ T) = dim S · dim T for independent pairs), which is a product LAW, not a product OPERATION.
So the first missing datum is the tensor/site structure, before any axiom can be checked. The packing no-go
(PR 109) does not obstruct: AdelicModel's M has continuous rank. Verdict: a map needs new data; no
"forgetful" map exists at the source level.

## 3. Spec audit slice: IsLFunction and ShtukaTheory
- `IsLFunction` (Challenge.lean:23933): Euler factors from a monic Q ∈ ℤ[x] with Weil-number roots of weight
  ≤ i, equal to P v at good v; Satake match at good v; completed L with sign η = ±1 and
  Λ(s) = ηΛ(i+1−s); pole of order m at s = i/2 + 1 and no zeros for Re s > (i+1)/2. Standard and not vacuous on its
  face. η = ±1 is right because Q has integer coefficients and Hⁱ is self-dual up to twist.
- `AbelianMotives.Shtukas` (l. 37222) is EXISTENTIAL: ∃ NoisesExist, base B, sites S, W : HeightedPlaceSystem
  with W.In S, TheoremC, RepresentationHasShtuka, LangTheoremOverIntegers W, and positivity for every
  Positive.Motive. So the W-quantifier is not a vacuity risk. (`noisesExist` is proved in
  Motives/AbelianVarieties/Shtukas/Noise/Construction.lean:511 under [StateTheory].)
- `GalRep.shtuka s` is a CONSTRUCTION, not a predicate: Frobenius-conjugate marks of the unit box, weighted by
  log p / p over the window exp(log² n), Harder–Narasimhan'd and rescaled by s⁻¹.
- `LangTheoremOverIntegers` assumes `partMod (Z s) = partMod (Z 1)` for 1 ≤ s ≤ p (the Frobenius place's
  characteristic). That is invariance under s ↦ s on one period [1, p]. It has the same shape as Scholze's
  (Spec F_p)^Weil = (K_p × ℝ_{>0})/(F × p)^ℤ (Jugendtraum §VI; memo research/scholze-jugendtraum/memo.md):
  a positive real parameter whose period ×p is where Frobenius acts. No legs, no modification, no twistor-P¹.
- `Positive.Motive` is inhabited by the Tate-type example (O = ℤ₂, ρ = 2-adic cyclotomic, d = id gives
  ρ(Frob)·d(ρ(Frob)) = p² as required). So `IsPositive` (q ≥ 0, a Rosati-type positivity) is not vacuous.
- Still unchecked: whether gln's quaternion J on H¹ (PointsAreZeros) is the quaternion side of Scholze's
  twistor-P¹ = Severi–Brauer variety of ℍ.
