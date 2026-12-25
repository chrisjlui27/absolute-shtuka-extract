import AbsoluteShtuka.DefinitionCore
import AbsoluteShtuka.DefinitionCoreSubmodular
import P.Framework.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms

/-!
# The release's height datum has the common core

The release's `GaussianFunctionalAxioms Q J Δ`
(`P/Framework/GaussianModelRealization/PartitionPaths/PartitionPathsAndColumnAxioms.lean`) gives a
`DefinitionCore.HeightCore`, with the release's partition paths as profiles and the rational primes
as index: `heightCore`. Every field of the core is a field of the release's structure, read on
`FilteredColumnSystem.mk v x β`.

The fields of the release that are not used: `move`, `context` (profiles), `prime` and `star` (how
`Δ ℓ` sees `ℓ`, and Hadamard's bound in entropy form), `unit`, `scale`, and `pair` (the exact
Gaussian value of the two-column test).
-/

set_option linter.unusedSectionVars false

namespace AbsoluteShtuka.DefinitionCoreOfRelease

open ArithmeticProofFramework DefinitionCore

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop}

/-- A column functional of the release as a function of a matrix, profiles and shifts. -/
def toCore (f : ColumnFunctional N) : ColumnFunction (PartitionPath N) :=
  fun _ _ _ _ v x β => f ⟨v, x, β⟩

/-- The release's column rules give the common ones. -/
theorem columnRules {f : ColumnFunctional N} (h : ColumnFunctionalAxioms Q f) :
    ColumnRules Q (toCore f) where
  add v x β v' x' β' hv hv' := h.add ⟨v, x, β⟩ ⟨v', x', β'⟩ hv hv'
  diag x β hx := h.diag x β hx
  mono v x β v' x' β' p p' q hv hv' h1 h2 e r :=
    h.mono ⟨v, x, β⟩ ⟨v', x', β'⟩ p p' q hv hv' h1 h2 e r
  triangular v x β u v' x' β' hv hv' ht := h.triangular ⟨v, x, β⟩ u ⟨v', x', β'⟩ hv hv' ht
  raise v x β c hv := h.raise ⟨v, x, β⟩ c hv

/-- **The release's datum has the common core.** -/
theorem heightCore {J : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}
    (h : GaussianFunctionalAxioms Q J Δ) :
    HeightCore Q {ℓ : ℕ // ℓ.Prime} (toCore J) fun ℓ => toCore (Δ ℓ) where
  global := columnRules h.columnFunctionalAxioms
  atPrime ℓ := columnRules (h.primeDefectAxioms.columnFunctionalAxioms ℓ ℓ.2)
  le ℓ _ _ _ _ _ v x β hv := h.primeDefectAxioms.le ℓ ℓ.2 ⟨v, x, β⟩ hv
  convex v x hv := h.convex ⟨v, x, 0⟩ hv

/-- **P3 for the release** (Dec 25, from the common core): with the profiles fixed, the release's
global functional `J` is submodular in the shifts on admissible matrices. -/
theorem submodular_global {J : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}
    (h : GaussianFunctionalAxioms Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [DecidableEq κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionPath N) (β β' : κ → ℝ)
    (hv : Admissible Q v x) :
    J ⟨v, x, β ⊔ β'⟩ + J ⟨v, x, β ⊓ β'⟩ ≤ J ⟨v, x, β⟩ + J ⟨v, x, β'⟩ :=
  (heightCore h).submodular_global v x β β' hv

/-- P3 for the release's functional `Δ ℓ` at each prime `ℓ`. -/
theorem submodular_atPrime {J : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}
    (h : GaussianFunctionalAxioms Q J Δ) (ℓ : ℕ) (hℓ : ℓ.Prime) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionPath N)
    (β β' : κ → ℝ) (hv : Admissible Q v x) :
    Δ ℓ ⟨v, x, β ⊔ β'⟩ + Δ ℓ ⟨v, x, β ⊓ β'⟩ ≤ Δ ℓ ⟨v, x, β⟩ + Δ ℓ ⟨v, x, β'⟩ :=
  (heightCore h).submodular_atPrime ⟨ℓ, hℓ⟩ v x β β' hv

end AbsoluteShtuka.DefinitionCoreOfRelease
