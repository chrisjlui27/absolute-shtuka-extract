# Lead 5: the c > 0 patch and the older Definition libraries, built side by side (Dec 26)

**Result.** Both build, in two Lake workspaces, with no patch to apply or undo by hand.

- `definition/` keeps Sernau's tree unpatched. All its libraries build there as before.
- `layer-constant/workspace/` is a new workspace with its own copy of the tree. `setup.sh` patches only that copy.
  - `LayerConstant` and `CheckLayerConstant` build there. Axioms: propext, Classical.choice, Quot.sound.
  - Sernau's existence theorems are not in the closure.
  - Sernau's own `Theorems.Abc` still builds on the patched copy (19,443 jobs).

## The patch itself is now conservative for the layer

Before this pass, the patch added a field `layerExp` to `GaussianLogVolume`. That silently changed what `LocalLogVolumeFamily K` means. A family with `layerExp > 0` is not one of Sernau's. So the old theorem "data with a Gaussian layer are exactly Sernau's families" (`ShtukaDefinition.localLogVolumeFamilyEquiv`) became false, and its proof failed.

The fix makes `τ` a type parameter with default 0:

- The structures are now `GaussianLogVolume O (τ := 0)` and `LocalLogVolumeFamily K (τ := 0)`.
- The layer field reads `e⁻⁵ ≤ layerScale τ (M 0 − M(−5))`.
- `layerScale` is defined by recursion, so that `layerScale 0 x` is `x` by definition.

As a result, `LocalLogVolumeFamily K` is Sernau's structure verbatim, and his `LocalLogVolumeFamily.nonempty` is untouched. On the patched tree, `ShtukaDefinition` (the equivalence included), the anchors and the RH reports compile.

## What still can't share one tree

The threaded copies, `ShtukaThreaded` and `ShtukaThreadedQ`, can't. Nor can everything that imports them: WorkingDefinition, PrunedDefinition, ShtukaThreadedRH and ClauseReport.

- These copies build `HeightScales` from a model taken out of `Nonempty (AdelicModel F)`. That model's tail exponent is unknown.
- The patched chain needs `2^tailExp ≤ L`.
- Making `tailExp` a type parameter too would thread `τ` through about 92 files of the tree.

So the second workspace is the cheap fix: one more build of the tree.

Files: `layer-constant/` (README, setup.sh, sernau-layer-constant.patch with 23 files, check-output.txt, workspace/). PR 84.
