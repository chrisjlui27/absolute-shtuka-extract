# Import closure of `OAI.NumberTheory.BSD.WeakBSD` (openai/math @ 25d68c07)

Computed from `import` lines over `lean/OAI` (script: `tools/closure.py`). External roots: Mathlib
(1,073 modules imported directly), Lean core and Std only. No other Lake package is in the closure.

| Piece (root module) | Modules | Lines |
|---|---:|---:|
| Statements (`BSD.Statement`, `EllipticRank.Statement`, `RankCircuits.Arithmetic`) | 3 | 157 |
| Synthetic square interface (`RankCircuits.Rectangle.Pages`) | 154 | 25,090 |
| Upper seam: station ⇒ rank ≤ order (`EllipticRank.Down.Finish`, `UpperOfArithmetic`) | 2,081 | 258,344 |
| Upper existence: station construction (`EllipticRank.Production`) | 3,474 | 462,688 |
| Upper, all (`EllipticRank.Main`) | 6,186 | 758,910 |
| Modularity / completed L-function (`RankCircuits.LT.Coda`) | 1,367 | 189,757 |
| Lower seam: stages ⇒ `LowerShort` (`BSD.RADCOM.Hub.Spine`) | 760 | 111,291 |
| Lower, all (`BSD.RADCOM.Join.Part24`, imports the upper half too) | 14,598 | 2,064,259 |
| Whole proof (`BSD.WeakBSD`) | 14,694 | 2,088,968 |
| **This extract** (union of the seams, the square, statements) | 2,779 | 358,597 |

Upper half including modularity: 7,461 modules / 932,604 lines. Modules used only by the lower
half: 7,137 / 1,131,655.

Other OpenAI libraries inside the closure, and what is imported from them:
- `ExtendedRiemannHypothesis` (59 modules): only its `Price.*` toolkit, from lower stage C02. The ERH
  theorem itself is not imported.
- `ShaFiniteness` (105): its `Flags.*`, `Adelic.*`, `Green.*` tools, from lower stages C02/C03.
  The finiteness theorem is not imported, matching the paper's "neither direction uses Ш".
- `HeckeWeil` (840), `Transcendence` (482, including `Modularity.GalEC`).

## Spine (proof term of `weakBSD`)

```
weakBSD E  ←  RADCOM.main = Join.MainStatement = BSD.of_bounds Upper Lower
  Upper = upper_of_arithmetic (LT.modularity.completion) arithmetic
    arithmetic = Down.finish (production Desk.luxury : PNT.Effective ∧ Desk.Arranges) activate
  Lower = lower_of_short Upper (Spine.lowerShort [26 stage theories])
  plus lSeries_eq: internal Euler product = Mathlib's E.LSeries on Re s > 3/2 (via the modularity atlas)
```

`PNT.Effective` is |θ(x) − x| ≤ C·√x·(1 + log x)², i.e. RH-strength, proved inside `production`.

## Lower spine, stage by stage (`Hub/Spine.lean`)

Tower → C04 simultaneous construction (book, separation, packets) → C06 tests/tapes → C07 phases
with a common quaternion rotation (Haar, trace = a_p) → C09 energy/volume room → inner ultralimit
W → V → C10/C11 variation and Gram families (rank 4r) → C08 persistence → C12 install/align over an
ultrafilter → C13 translations ("mix") → C15 points.
