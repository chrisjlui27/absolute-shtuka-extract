/-
The two seams of OpenAI's weak-BSD proof (github.com/openai/math @ 25d68c07), restated over the
unmodified OAI modules copied into this project. Neither the existence constructions
(`EllipticRank.production`, the `Join.*` stage proofs) nor modularity (`RankCircuits.LT.Coda`)
is in this project's environment.
-/
import OAI.NumberTheory.BSD.Assembly
import OAI.NumberTheory.BSD.RADCOM.Hub.Spine
import OAI.NumberTheory.BSD.RADCOM.ShortBridge
import OAI.NumberTheory.EllipticRank.Down.Finish
import OAI.NumberTheory.EllipticRank.UpperOfArithmetic

namespace BSDSquare

open OAI.NumberTheory
open OAI.NumberTheory.BSD.RADCOM

/-! ## Upper seam: points ⇒ vanishing (rank E(ℚ) ≤ ord_{s=1} L)

`Desk.Arranges` says: for a suitable price constant, every filing and concert is served by a
station (a synthetic square `Square.Trial`) carrying an album and a history. -/

/-- Rank ≤ order, elliptic RH and the radial log-derivative bound, from
an effective (RH-strength) prime number theorem, the station existence `Desk.Arranges`,
the activation contract, and the place axioms `PlaceAPI`. -/
theorem arithmetic_of_station [RankCircuits.PlaceAPI]
    (hp : RankCircuits.PNT.Effective) (setup : EllipticRank.Desk.Arranges)
    (activate : [RankCircuits.SQ.Passage] → [RankCircuits.VF.Producer] →
      EllipticRank.Down.Activate) :
    RankCircuits.Arithmetic :=
  EllipticRank.Down.finish hp setup activate

/-- The Upper statement used by the assembly, from the arithmetic branch and the
existence of a completed L-function (which the release gets from modularity). -/
theorem upper_of_station [RankCircuits.PlaceAPI]
    (hex : RankCircuits.CompletionExistence)
    (hp : RankCircuits.PNT.Effective) (setup : EllipticRank.Desk.Arranges)
    (activate : [RankCircuits.SQ.Passage] → [RankCircuits.VF.Producer] →
      EllipticRank.Down.Activate) :
    EllipticRank.Upper :=
  EllipticRank.upper_of_arithmetic hex (arithmetic_of_station hp setup activate)

/-! ## Lower seam: vanishing ⇒ points (ord_{s=1} L ≤ rank E(ℚ))

`Spine.lowerShort` assembles 26 stage theories (as instance arguments) into
`LowerShort`: order `a > 0` at `s = 1` gives `a` independent points on a short model. -/

theorem lowerShort_of_stages
    [Sheet.UPTheory] [EvalTheory]
    [Tower.Existence] [C04.Construction] [C06.Stage] [C07.Stage]
    [C09.Spine] [C10.Spine] [C11.Stage]
    [C12.Installer] [C12.Stage] [C13.Stage] [C15.Stage]
    [PermService] [RestrictionTheory]
    [Coh.CoordTheory] [Coh.Limit.Theory.{0}] [Coh.Limit.DiagTheory.{0}]
    [PhaseRF.PushThm] [BookData.Keep] [Coh.IsoSatService.{1}]
    [Split.Spine.{1}] [C08.OptimizerTheory] [C08.PadTheory]
    [C08.Persistence] [C08.PhasePriceTheory] :
    LowerShort :=
  Spine.lowerShort

/-! ## Assembly -/

/-- Rank = order for every elliptic curve over ℚ, in the release's internal form
(`MainStatement`: unique entire L, finite order `a`, and `Module.rank ℤ E(ℚ) = a`),
from the upper bound and the lower stages. -/
theorem main_of_seams (upper : EllipticRank.Upper)
    [Sheet.UPTheory] [EvalTheory]
    [Tower.Existence] [C04.Construction] [C06.Stage] [C07.Stage]
    [C09.Spine] [C10.Spine] [C11.Stage]
    [C12.Installer] [C12.Stage] [C13.Stage] [C15.Stage]
    [PermService] [RestrictionTheory]
    [Coh.CoordTheory] [Coh.Limit.Theory.{0}] [Coh.Limit.DiagTheory.{0}]
    [PhaseRF.PushThm] [BookData.Keep] [Coh.IsoSatService.{1}]
    [Split.Spine.{1}] [C08.OptimizerTheory] [C08.PadTheory]
    [C08.Persistence] [C08.PhasePriceTheory] :
    BSD.MainStatement :=
  BSD.of_bounds upper (lower_of_short upper lowerShort_of_stages)

end BSDSquare
