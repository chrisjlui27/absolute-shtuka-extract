/-
Readable names for the objects of OpenAI's BSD proof (github.com/openai/math @ 25d68c07).
Nothing here is new mathematics: every name is an alias of an unmodified release declaration,
with a docstring that says which picture in the papers it implements.
-/
import OAI.NumberTheory.RankCircuits.Rectangle.Pages
import OAI.NumberTheory.BSD.RADCOM.ST.Rotation
import OAI.NumberTheory.BSD.RADCOM.ST.QGroup

namespace BSDSquare

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.BSD.RADCOM

/-! ## The synthetic square (upper direction: points ⇒ vanishing)

The BSD paper imitates intersection theory on `Spec ℤ ×_{𝔽₁} Spec ℤ` without building it: one
keeps a single copy of `Spec ℤ` and the data a pushforward from the square would give.
In the Lean this is `Square.Plates` (data, 26 operations) plus `Square.Pages` (nine law classes).
Sizes are nonstandard reals `ℝˢ` (an ultrapower), the "internal sizes" of the Ш paper. -/

/-- Data of a synthetic square: spaces of sections `V x` indexed by a log-frequency `x`,
cold slots `X s`, hot slots `Y s p m` at a prime `p`, lenses `Lens s t p`, and the maps
between them (`Printing`). `plain` toggles the price data. -/
abbrev SquareData (plain : Bool) := Plates plain

/-- The nine law classes of a synthetic square:
* `SectionPage`: `dim V x` is proportional to `x`; the **radix law** `vx_radix`:
  `V x ⊕ V y → V (x + y)`, `(a, b) ↦ a + m·b` is bijective when `log m = x`
  ("multiplication by a prime shifts digits", the Ш paper's tapes);
* `ColdPage`: evaluation `ev s x : V x → X s` at a slot; joint evaluation at apart slots has
  rank `min(dim V x, Σ dim X sᵢ)` (sections separate points up to dimension);
  a Galois branch action `br` and radial filtrations `rad`;
* `HotPage`, `TrayPage`, `FlightPage`, `MaskPage`: local (at `p`) slots, lattice modes and
  their costs, double bars;
* `DigitPage`: projections `cut`, `arc` on the frequency circle modulo the shift by `log p`;
* `LensPage`: for slots `s, t` paired at `p`, the **joint image of the two evaluations equals
  the kernel of `lo − hi`** into a common quotient `Lens s t p` of dimension
  `≈ s.t · t.ν · log p` (`ey_joint`, `dim_Lens_mass`). This is the BSD paper's Example 1.4 /
  Def. 1.6: an intersection above `p` is a congruence between two evaluation maps, and its
  length is the dimension of the common quotient. -/
abbrev SquareLaws {plain : Bool} (z : Plates plain) : Prop := Pages z

/-- A synthetic square with its laws. -/
abbrev SyntheticSquare (plain : Bool) := Trial plain

/-- A normalized synthetic square (unit mass, small rebate fee, price bounds). -/
abbrev NormalizedSquare := Factory

/-- Sections at log-frequency `x`. -/
abbrev SyntheticSquare.sections {plain : Bool} (z : Trial plain) := z.V

/-- Evaluation of sections at a cold slot (restriction to a curve on the square). -/
abbrev SyntheticSquare.eval {plain : Bool} (z : Trial plain) := z.ev

/-- The common quotient of two hot slots paired above `p` (a Frobenius-graph intersection). -/
abbrev SyntheticSquare.lens {plain : Bool} (z : Trial plain) := z.Lens

/-! ## Phases (lower direction: vanishing ⇒ points)

The BSD paper's second half attaches to each frequency a unit-quaternion phase; a step
`s ↦ p·s` multiplies it by a unit quaternion of real part `a_p / (2√p)`. -/

/-- A phase group: a closed subgroup of the unit quaternions. -/
abbrev PhaseGroup := QGroup

/-- A space of evaluations at each prime of a cofinite set, each with a probability measure. -/
abbrev EvaluationBase := EvalBase

/-- Phases: a measurable rotation `h p : Ω p → G` at every prime. The crossing displacement of
a site `(p, ω)` is `(log p, h p ω) ∈ ℝ × G`. -/
abbrev Phases := Rotation

/-- Equidistribution of phases: the window measures of crossing displacements converge vaguely
to Haar measure on `ℝ × G` (`Rotation.Haar`; a Sato–Tate-type input). -/
abbrev Phases.Equidistributed {B : EvalBase} {G : QGroup} (R : Rotation B G) : Prop := R.Haar

end BSDSquare
