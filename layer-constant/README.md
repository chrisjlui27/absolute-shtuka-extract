# Does a bare layer constant c > 0 suffice for abc? (Dec 26)

**Verdict: yes, compiled.** The working Definition over ℚ, with homogeneity and the Chernoff
tail but **without** `LayerScale` (c ≥ e⁻⁵), gives abc in Lean. Axioms: `propext`,
`Classical.choice`, `Quot.sound`. Sernau's existence theorem is not in the closure. The constant
c changes only the abc constant: for ε = 1/(n+1),

    c' ≤ exp(2^2^(12·max(n, τ) + 89)) · rad(abc')^(1+ε),   τ = least with e⁻⁵ ≤ 2^τ · c.

So c enters only the explicit constant, as about log₂(e⁻⁵/c) extra slope-one steps. The exponent
1 + ε does not depend on c.

## What was done

1. **Patched Sernau's tree** (`sernau-layer-constant.patch`, 21 files of `lsernau/abc-lean` @
   6b1a33c). `GaussianLogVolume` gets a field `layerExp : ℕ`, and the layer bound becomes
   `e⁻⁵ ≤ 2^layerExp · (M 0 − M(−5))`. The exponent is then carried down the one chain that reads the numeral:

   | Sernau (τ = 0) | patched |
   |---|---|
   | `variance_le`: Q ≤ 2¹⁸‖F‖² | 2^(18+τ) |
   | `AdelicModel.dist_truncate_sq_le`: 2¹⁷ (new field `tailExp`) | 2^(17+τ) |
   | DigitUniformTuple U³ condition | uses 2^τ ≤ L (new `HeightScales` field) |
   | OneDigit cut 2²⁰; `HasStandardDigit` σ/2²⁷, prob 2⁻⁴⁶ | 2^(20+τ); σ/2^(27+τ), 2^−(46+2τ) |
   | JetDuality N = σ/2³⁰, ρ ≥ 2¹¹³·b·n | σ/2^(30+τ), ρ ≥ 2^(113+4τ)·b·n |
   | JetScales `errorRatio` ≥ 2¹¹³… | 2^(113+4τ)… |
   | OneDenominator k ≥ 2¹³(s+3)an | k ≥ 2^(13+τ)(s+3)an (needs 2^τ ≤ k) |
   | Range: k = Y²⁰ | needs 2^τ ≤ Y |
   | Slope one: Y = sizeBound ≥ bound ≥ 2^l (Witt depth m = 2^l) | needs l ≥ τ, i.e. t ≥ τ |
   | Rational abc: 2^2^(12n+89) | 2^2^(12·max(n,τ)+89) |

   With τ = 0, Sernau's own `Theorems.Abc` still compiles on the patched tree (19,443 jobs).
2. **Threaded copy** `definition/layerconstant/LayerConstant/` (from `ShtukaThreadedQ`). The class
   `HasDefinitionAt K` carries `layerExp` and a Schmidt datum with `GaussianLayerAt layerExp`. The
   vanishing range gets one more field, `2^τ ≤ Y`, and slope one takes `τ ≤ t`.
3. **Top theorems** (`LayerConstant/Working.lean`): `abc_explicit_of_workingDefinition`,
   `abc_of_workingDefinition`, `abc_of_gaussianLayerWith`. They need no `LayerScale`. τ is the
   least exponent with e⁻⁵ ≤ 2^τ c (Archimedean).

Check output: `check-output.txt` (axioms, and a closure that does not contain
`AdelicModel.nonempty`, `LocalLogVolumeFamily.nonempty` or their τ = 0 versions).

## What stays needed

Homogeneity and the Chernoff upper tail stay. The RH thread (PR 72) found that abc fails in its
fork without thin tails. That fits: the tail bound is what `dist_truncate` turns into the 2^(17+τ)
truncation, and only its *constant* may float. Rotation invariance is still a field.

## Build

    cd definition && lake exe cache get
    ../layer-constant/apply-patch.sh
    lake build CheckLayerConstant      # ~25 min on 4 cores from cache

`LayerConstant` and `CheckLayerConstant` are not default targets. While the patch is applied, the
other libraries (`ShtukaDefinition`, `WorkingDefinition`, …) do not build, because they construct
`LocalLogVolumeFamily`/`AdelicModel` without the new fields. To undo the patch, run
`git -C definition/.lake/packages/Arithmetic checkout -- src`.
