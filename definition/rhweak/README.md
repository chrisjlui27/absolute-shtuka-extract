# rhweak/: RH needs neither the layer scale nor thin tails (Dec 26)

A fork of Sernau's tree (`lsernau/abc-lean` @ `6b1a33c`) in which the Riemann hypothesis still
compiles from the working Definition, with **any layer constant `c > 0`** and **no thin-tail field**.

`fork.patch` (5 files of Sernau's tree):

| file | change |
|---|---|
| `New/Model/Gaussian/LogVolume/Basic.lean` | `GaussianLogVolume`: the numeral `exp (-5)` of the lower tail becomes a field `layerConstant > 0` |
| `New/Model/Gaussian/Model/OfLogVolume.lean` | `variance_le` now reads `c · Var ≤ 60 ‖F‖²` (any `c > 0`); `dist_truncate_sq_le` deleted; `norm_filtration_coin_pos` from the new bound |
| `New/Model/Gaussian/ProductFormula/MeanSlope.lean` | existence instance sets `layerConstant := exp (-5)` |
| `New/Model/Adelic/Defs.lean` | `AdelicModel` loses the thin-tail field `dist_truncate_sq_le` |
| `New/Model/Adelic/Main.lean` | the construction drops that line |

`src/ShtukaRHWeak/`: the working Definition structure (verbatim copy), its map to the fork's family
with **only `Homogeneous` and `ChernoffTail`**, Sernau's step 4 with the datum as hypothesis, and the
five threaded RH modules (copies of `../threadedrh`).

| Lean | statement |
|---|---|
| `ShtukaRHWeak.riemannHypothesis_of_workingDefinition` | working Definition over `ℚ(i)` + `Homogeneous` + `ChernoffTail` (any `c > 0`) ⇒ `RiemannHypothesis` |
| `ShtukaRHWeak.numberField_riemannHypothesis_of_workingDefinition` | the same over one Galois `L ∋ √-1` ⇒ ERH for every `K ↪ L` |
| `AdelicModel.nonempty` (fork) | the fork's model still exists (not vacuous) |

All `[propext, Classical.choice, Quot.sound]` (`check-output.txt`). abc does **not** build in the
fork: `WittVanishing/DigitHeight/ProjectionsAndTails.lean:129` reads `dist_truncate_sq_le`.

The Chernoff tail could not be dropped: `GaussianLogVolume.filtration` needs it for
`integrable_mul` (the filtrations must have finite second moment to be points of the cone), so it is
used by RH too, but only qualitatively (as an integrability condition).

Reproduce: `./setup.sh <dir>` (with the cache, ≈ 25 min on 4 cores; here, reusing the built tree,
5 min).
