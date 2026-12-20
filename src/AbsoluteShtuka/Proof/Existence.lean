import AbsoluteShtuka.Proof.Geometry
import P.Framework.TensorValuations.CroftonNoGo

/-!
# §8 Why a geometry exists (statement level)

Readable proof, §8 "Why a geometry exists".

The abc proof assumes `Existence`, i.e. `Nonempty Geometry`. The release proves it (project 11, absent from this
extract by design). Its spine, in plain mathematics:

1. **Lower bound** `dyadicCycleLowerBound` (LB): cheap crossings plus cheap routing would let square networks
   simulate a low-rank `I/2 mod ℤ`, contradicting the parity rank lemma `N ≤ rank · (h + log N + 8)`. The hard
   step is `dualNumber_3` (the reading edition's `off_lines_criterion`, about 23k lines).
2. **LB ⇔ a flat exists.** Compiled against the release (`existence-equivalence/ExistenceEquivalence.lean`,
   `dyadicCycleLowerBound_tfae`): LB, the four-point condition `MaxCondition_2` and `FlatCondition_2`, for both
   the `memUniv` and `memConst` classes, are equivalent.
3. A **minimal flat** (Zorn + compactness), prime functionals `Δ_ℓ` (the tensor product formula; on scalars
   `Δ_ℓ(n) = v_ℓ(n)`), Gaussian rank system, then assembly into a geometry.

What is checked in this extract: no flat is the Crofton (line-averaged flattening-rank) functional
(`flat_val_lt_crofton`). Every flat is max-plus on the sum of two pair tensors, so at unit-spaced points it gives
at most `log N + 2 log 2`, while the Crofton value at collinear points is `2 log N`.

| readable name | release name |
|---|---|
| `Existence` | `ShtukaCore.Existence` = `Nonempty ArithmeticGaussianGeometry` |
| `flat_val_lt_crofton` | `ArithmeticProofFramework.Flat.val_pairTensor_add_lt_crofton` |
-/

namespace AbsoluteShtuka.Proof

/-- **Existence of a geometry**: the one assumption of the abc proof in this extract. -/
abbrev Existence : Prop := Nonempty Geometry

/-- No flat equals the Crofton functional (here at `N = 8`). -/
alias flat_val_lt_crofton := ArithmeticProofFramework.Flat.val_pairTensor_add_lt_crofton

end AbsoluteShtuka.Proof
