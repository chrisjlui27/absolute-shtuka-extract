# Does a bare layer constant c > 0 suffice for abc? (Dec 26)

## Referee corrections (26 Dec 2026)

Applied from the independent Fable referee report `research/referee-abc-working-definition/referee-report.md`. The theorem rebuilds and the patch is a true generalisation that weakens nothing silently.

- Framing. abc is an unconditional theorem of the same tree, and the c > 0 theorem (constant exp(2^2^(12·max(n, τ) + 89))) is, as a statement, weaker than Sernau's unconditional one. Its content is the dependency fact: the proof term does not pass through the existence theorems.
- "Chernoff tail stays needed" and "abc fails without thin tails" are corrected. The evidence (PR 72's fork) is that Sernau's abc proof stops compiling at one read site when the thin-tail field is deleted. That is a dependency of this proof, not a failure of abc.
- Whether c > 0 is a strictly weaker hypothesis than c ≥ e⁻⁵ is unverified: nothing here shows a datum with small c that has no rescaling to c ≥ e⁻⁵.

**Verdict: yes, compiled.** The working Definition over ℚ, with homogeneity and the Chernoff
tail but **without** `LayerScale` (c ≥ e⁻⁵), gives abc in Lean. Axioms: `propext`,
`Classical.choice`, `Quot.sound`. Sernau's existence theorem is not in the closure. The constant
c changes only the abc constant: for ε = 1/(n+1),

    c' ≤ exp(2^2^(12·max(n, τ) + 89)) · rad(abc')^(1+ε),   τ = least with e⁻⁵ ≤ 2^τ · c.

So c enters only the explicit constant, as about log₂(e⁻⁵/c) extra slope-one steps. The exponent
1 + ε does not depend on c.

## What was done

1. **Patched Sernau's tree** (`sernau-layer-constant.patch`, 23 files of `lsernau/abc-lean` @
   6b1a33c). `GaussianLogVolume` and `LocalLogVolumeFamily` get a type parameter `τ : ℕ` with
   default `0`, and the layer bound becomes `e⁻⁵ ≤ layerScale τ (M 0 − M(−5))`, where
   `layerScale τ x = 2^τ · x` is defined by recursion so that `layerScale 0 x` *is* `x`. So
   `LocalLogVolumeFamily K` (no `τ`) is Sernau's structure verbatim, and his existence theorem
   `LocalLogVolumeFamily.nonempty` is untouched; the relaxed families are `LocalLogVolumeFamily K τ`.
   `AdelicModel` gets a field `tailExp : ℕ := 0`. The exponent is then carried down the one chain that reads the numeral:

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

## Build (two workspaces, Dec 26 build-hygiene pass)

The test has its own Lake workspace, `layer-constant/workspace/`, with its own copy of Sernau's
tree, and only that copy is patched. `definition/` keeps the unpatched tree, so all its libraries
and this test build side by side with no patch to apply or undo:

    ./layer-constant/setup.sh                       # cache get + patch, once
    (cd layer-constant/workspace && lake build)     # LayerConstant, CheckLayerConstant (~25 min)
    (cd definition && lake build <libs>)            # unpatched, as before

Why not one workspace: with `τ` as a defaulted type parameter, `ShtukaDefinition`, the anchors and
the RH reports build on the patched tree too (checked: the τ = 0 structures are definitionally
Sernau's). What cannot is the threaded copies (`ShtukaThreaded`, `ShtukaThreadedQ` and everything
importing them: `WorkingDefinition`, `PrunedDefinition`, `ShtukaThreadedRH`, …). They take a model
from `Nonempty (AdelicModel F)`, whose `tailExp` is then unknown, and the patched `HeightScales`
needs `2^tailExp ≤ L`. Making `tailExp` a type parameter as well would thread `τ` through 92 files
of the tree. A second workspace costs one more build of the tree and nothing else.

Sernau's own `Theorems.Abc` still builds on the patched tree (19,443 jobs, Dec 26).
