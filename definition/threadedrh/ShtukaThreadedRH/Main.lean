import Lib.NumberField.Place.ValuationRing
import ShtukaThreadedRH.ErrorTerms

/-!
(Threaded copy of Sernau's `New.Zeta.RiemannHypothesis.Main`. The theorem is split in two: for `K`
embedded in one Galois `L ∋ √-1` with the Definition over `L` (`riemannHypothesis_of_embedding`),
and for every `K` from the Definition over every such `L` (`HasDefinitionGaloisI`).)

# The Riemann hypothesis for Dedekind zeta functions

This file draws the main consequence of the step *Castelnuovo–Severi for primes*: for
every number field `K` the nontrivial zeros of `ζ_K` have the real part `1 / 2`
(`NumberField.riemannHypothesis`). Embed `K` in a Galois number field `L ∋ √-1`, as
`exists_castelnuovoSeveri` requires. Let `e_σ(u)` be the error, divided by `e^(u / 2)`, in a
smoothed count near `eᵘ` of the powers of primes `p > Q` with Frobenius element `σ ∈ Gal(L/ℚ)`
(`primeError`). For some `Q` and `C` the inequality gives `e_σ(u) ≤ C u` for all `σ` and `u > 0`
(`hasOneSidedPrimeBound`, in `ErrorTerms`). The rest is `RiemannHypothesis.of_hasOneSidedPrimeBound`
in `Lib.LFunction.Artin.OneSidedBound`:

* Upper bounds suffice (Bombieri). The numbers `|e_σ(u)| ≤ 2 C u - e_σ(u)` have a mean of at most
  `2 C u` less the error for Riemann's `ζ`, which has no zero in `|s - 3 / 2| ≤ 1`. So by Landau's
  lemma the Laplace transform of each `e^(u / 2) e_σ(u)` converges for `re s > 1 / 2`.
* Average against the permutation character on the cosets of `Gal(L/K)`, whose L-function is
  `ζ_K`. The transform is `-ŵ f' / f` with `f = (s - 1) ζ_K`, up to a function holomorphic for
  `re s > 0` that absorbs the Euler factors at `p ≤ Q`. The Mellin transform `ŵ` of the smoothing
  has no zero with `0 < re s < 1`, so `ζ_K` has none with `1 / 2 < re s < 1`. It has none with
  `re s ≥ 1` either (Mertens, `entireZeta_ne_zero`). The functional equation reflects this.

`Theorems.Riemann`, `New.Period.SplitPrimes.FrobeniusDensity` and
`New.Zeta.Artin.Positivity` use the theorem.
-/

set_option linter.concreteInstances false

namespace ShtukaThreadedRH

/-- The candidate Definition over every Galois number field that contains a square root of `-1`:
the hypothesis under which Sernau's proof gives the Riemann hypothesis for every number field. -/
class HasDefinitionGaloisI : Prop where
  out : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Fact (IsSquare (-1 : L))],
    ShtukaThreadedQ.HasDefinitionAt L

end ShtukaThreadedRH

/-- **The extended Riemann hypothesis for `K`, from the Definition over one field `L`.** Let `K`
embed in a Galois number field `L ∋ √-1` over which the candidate Definition holds. Then every zero
of the completed zeta function of `K` has the real part `1 / 2`. -/
theorem NumberField.riemannHypothesis_of_embedding (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Fact (IsSquare (-1 : L))]
    [ShtukaThreadedQ.HasDefinitionAt L] (i : K →+* L) : RiemannHypothesis K := by
  obtain ⟨q, hq, Q, hQ, bound⟩ := ExplicitFormula.exists_hasLadderBound L
  exact .of_hasOneSidedPrimeBound i (bound.hasOneSidedPrimeBound hq hQ)

/-- **The extended Riemann hypothesis** (Sernau's statement), from the Definition over every Galois
number field containing `√-1`. -/
theorem NumberField.riemannHypothesis [h : ShtukaThreadedRH.HasDefinitionGaloisI]
    (K : Type) [Field K] [NumberField K] : RiemannHypothesis K := by
  obtain ⟨L, _, _, _, _, ⟨i⟩⟩ := exists_isGalois_isSquare K
  have := h.out L
  exact NumberField.riemannHypothesis_of_embedding K L i
