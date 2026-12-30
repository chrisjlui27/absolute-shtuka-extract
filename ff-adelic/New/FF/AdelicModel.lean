import New.FF.SeedReduction
import New.Model.Adelic.Defs

/-!
# The adelic model over `F_q(t)`: the statement

Sernau's `AdelicModel K` (`New.Model.Adelic.Defs`) is declared under `[NumberField K]`. Of its 15
fields, 12 never mention the ring of integers; `lattices`, `lattice_step_mem_uIcc` and
`η_infKer_add_le` do. This file states the same structure over `K = F_q(t)` by the dictionary of the
Dec 26 memo (`research/function-field-datum/ff-datum-memo.md`):

| number field `K` | `F_q(t)` |
|---|---|
| `𝓞 K` | `A = F_q[t]` |
| prime `𝔭 : HeightOneSpectrum (𝓞 K)` | monic irreducible `P : HeightOneSpectrum F_q[t]` (finite places) |
| weight `log N𝔭 / [K : ℚ]` | `log #(F_q[t]/P) = deg P · log q` |
| house of an integer | house `q ^ deg` (the place `∞`), `FFSeed.house` |
| `𝓞 (AlgebraicClosure K)` | integral closure of `F_q[t]` in `K̄` |

The Gaussian model, `dense`, the thin tails, `η`, `η_add`, `η_smul` are copied verbatim (they only
need `[Field K]`). The three arithmetic fields are copied with `𝓞 K` replaced by `F_q[t]`.
Existence (`FFAdelicModel.Nonempty`) is the target of plan item L1 and is NOT proved here; the
seed, its only step that reads `ℤ`, is reduced in `New.FF.SeedReduction`.
-/

open IsDedekindDomain ValuedModule RankModule PlaceModule Polynomial Tensor Discrete.PartitionProfile

noncomputable section

namespace FFAdelic

variable (Fq : Type) [Field Fq] [Fintype Fq]

/-- The function field `F_q(t)`. -/
abbrev K := RatFunc Fq

/-- The integral closure of `F_q[t]` in an algebraic closure of `F_q(t)`: the ring over which the
local lattices live (`𝓞 (AlgebraicClosure K)` in the number-field case). -/
abbrev Obar := integralClosure Fq[X] (AlgebraicClosure (K Fq))

variable {Fq}

/-- The weight of a finite place `P`: `log #(F_q[t] / P) = deg P · log q`. With this weight the
product formula is an equality: `∑_P w_P ord_P a = log ‖a‖` for `0 ≠ a ∈ F_q[t]`. -/
def weight (P : HeightOneSpectrum Fq[X]) : ℝ := Real.log (Nat.card (Fq[X] ⧸ P.asIdeal))

/-- Lattices at the finite place `P` of `F_q(t)`: Sernau's `LocalLattices`, with `𝓞 K` replaced
by `F_q[t]` and `𝓞 K̄` by its integral closure in `K̄`. -/
structure LocalLattices (G : GaussianModel (K Fq)) (P : HeightOneSpectrum Fq[X])
    extends place : PlaceModule (Obar Fq), place.IntegralStructure Fq[X] G.M where
  pow_le_annihilator (e : ℕ) :
    P.asIdeal ^ e ≤ (place.ballInterval e).annihilator.comap (algebraMap Fq[X] _)
  placeAction : Symmetry →* place.symmetries
  isEquivariant (g : Symmetry) :
    toIntegralStructure.IsEquivariant (G.action g) (place.rayAction (placeAction g))

/-- A choice of lattices at each finite place. -/
abbrev GlobalLattices (G : GaussianModel (K Fq)) := ∀ P, LocalLattices G P

/-- The global index `∑_{P ∈ s} w_P i_P` of an integral matrix `t` on `S`, modulo `P ^ n`. -/
def GlobalLattices.index {G : GaussianModel (K Fq)} (L : FFAdelic.GlobalLattices G)
    {ι κ : Type} [Fintype ι] [Fintype κ] (s : Finset (HeightOneSpectrum Fq[X])) (n : ℕ)
    (t : Matrix κ ι Fq[X]) (S : G.M.Sub ι) : ℝ :=
  ∑ P ∈ s, weight P * (L P).truncatedIndex t S n

/-- The solutions in `A` of equations with coefficients in `F_q[t]`. -/
abbrev infKer {G : GaussianModel (K Fq)} (A : G.Definable) {κ : Type} [Fintype κ]
    (p : Matrix κ A.ι Fq[X]) : G.Definable :=
  ⟨_, A.mem.infKer (p.mapAlgebraMap (K Fq))⟩

/-- The Hadamard size `∑_j log (|p_j| + 1)` of a matrix over `F_q[t]`, with the house
`q ^ deg` as norm (`FFSeed.house`). Over `F_q[t]` the sum and the `+ 1` are archimedean slack:
`max_j deg p_j` would do, by the ultrametric Hadamard inequality. -/
def hadamardSize {ρ κ : Type} [Fintype κ] [Fintype ρ] (p : Matrix ρ κ Fq[X]) : ℝ :=
  ∑ j, Real.log (mass (p j) + 1)

variable (Fq) in
/-- **The adelic model over `F_q(t)`.** Sernau's 15 fields; see the head of the file. -/
structure FFAdelicModel extends GaussianModel (K Fq) where
  dense ι [Fintype ι] : Dense {A : M.Sub ι | IsDefinableFrom toGaussianModel.steps A}
  dist_truncate_sq_le x (r : NNReal) : dist (filtration x) ((filtration x).truncate r) ^ 2 ≤
    Real.exp (2 ^ 17 * ‖filtration x‖ ^ 2 + 5 - r)
  lattices : FFAdelic.GlobalLattices toGaussianModel
  lattice_step_mem_uIcc : ∀ P ξ η a b,
    letI V ζ c := (lattices P).lattice ((filtration (.ofCoeffs ζ)).step c) 1
    V (ξ + η) (a + b) ∈ Set.uIcc (V ξ a) (V η b)
  η : toGaussianModel.Definable → ℝ
  η_add : ∀ A B, η (A.directSum B) = η A + η B
  η_infKer_add_le : ∀ (A : toGaussianModel.Definable) {κ} [Fintype κ] (p : Matrix κ A.ι Fq[X]) s n,
    η (infKer A p) + FFAdelic.GlobalLattices.index lattices s n p A.sub ≤ η A + hadamardSize p
  η_smul : ∀ (g : Discrete.LocalPerm) A, η (g • A) = η A

/-- The target of plan item L1 (not proved): an adelic model exists over `F_q(t)`. -/
def Existence (Fq : Type) [Field Fq] [Fintype Fq] : Prop := Nonempty (FFAdelicModel Fq)

end FFAdelic
