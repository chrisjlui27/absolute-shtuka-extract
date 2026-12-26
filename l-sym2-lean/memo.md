# The L(Sym² E, 1) input to the Frey triangle, in Lean

Thread "Prove the L(Sym2E,1) bound in Lean" (Dec 26). Follows `l-functions-motives/memo.md` §6.1
(PR 82), where `Converse.szpiro_of_degree` took the Petersson lower bound `‖f‖² ≥ κ·M^(1−δ)`
(equivalently `L(Sym² E, 1) ≫ M^(−δ)`, Goldfeld–Hoffstein–Lieman) as a hypothesis.

Scope chosen (Lui's card, Dec 26): prove the unconditional part, isolate GHL as one sharp
hypothesis, and record what a full GHL formalization would need. Formalizing GHL itself is not done.

## 1. What is now proved in Lean

Files: `src/AbsoluteShtuka/LFunctions/PeterssonLower.lean`, `StripUnfold.lean`.
Inputs from the release (project 10 orphan files, all proved there): Parseval on a strip
`icoIci`, the coset unfolding `‖f‖² = Σ_σ ∫_fd |f|σ⁻¹|²` (`ofComplexInProof_4 icoIci injOnOfComplex`),
the Möbius change of variables `injOnOfComplex`, and `a₀ = 0, a₁ = 1` (`baseChangeLFunction`).

| theorem | statement |
|---|---|
| `petersson_ge_const` | `‖f‖² ≥ e^(−4π)/(8π)` for every weight-2 cusp form on `Γ₀(M)` with integer q-coefficients, `a₀ = 0`, `a₁ = 1`. Unconditional. |
| `peterssonLowerBoundExp_zero` | the Petersson lower bound at exponent `θ = 0`, uniformly over all Frey-type data. |
| `szpiro_of_degree_exp` | `deg ≤ C·M^(2+δ)` and `‖f‖² ≥ κ·M^θ` ⇒ `H^(1/6) ≤ K·M^(2+δ−θ)·(1 + log H)`, `H = max(|c₄|³, c₆²)`. GHL is `θ = 1 − δ`. |
| `szpiro_of_abc_via_degree` | **no L-value input**: compiled abc ⇒ degree bound ⇒ `H^(1/6) ≤ K·M^(2+δ)·(1 + log H)`, i.e. Szpiro with exponent `12 + 6δ` through the modular parametrization (modularity a hypothesis, as everywhere in the release). |
| `gamma0_strip_eq_one_or_neg_one` | for `Y > 1/M`, an element of `Γ₀(M)` moving a point of the strip `{0 ≤ x < 1, y ≥ Y}` into the strip is `±1`. |
| `strip_le_two_petersson_of_lt` | **strip unfolding**: `∫_{0≤x<1, y≥Y} |f|² dx dy ≤ 2‖f‖²` for every `Y > 1/M`. |
| `coeffMass_le_two_petersson` | `Σₙ aₙ² e^(−4πnY)/(4πn) ≤ 2‖f‖²` for every `Y > 1/M`. |
| `peterssonLowerBound_of_mass` | `RankinSelbergMass δ ⇒ PeterssonLowerBound δ`. |
| `szpiro_of_degree_mass` | degree bound + `RankinSelbergMass δ` ⇒ `H^(1/6) ≤ K·M^(1+2δ)·(1 + log H)` (Szpiro exponent `6 + O(δ)`). |

## 2. Where GHL now sits

The only input of the Frey triangle not in either edition is now a statement about the
q-coefficients alone, with no integrals and no modular forms:

    RankinSelbergMass δ :   Σₙ aₙ² · e^(−8πn/M) / (4πn)  ≥  κ · M^(1−δ)

for the integer coefficients `aₙ` of every globally minimal `E` (they are `#E(F_p)`-counts and
their Hecke recursion). Classically, with `aₙ² = n·λₙ²` and Rankin–Selberg
`Σ λₙ² n^(−s) = ζ(s) L(Sym² E, s)/ζ(2s)` (up to bad Euler factors), the left side is
`≈ (M/8π)·L(Sym² E, 1)·(local factors)/ζ(2)` plus an error `O(M^(1/2+ε))`, so the hypothesis is
exactly `L(Sym² E, 1) ≫ M^(−δ)`. GHL give `≫ 1/log M` for non-CM `E`; for CM `E` the bound
`≫_δ M^(−δ)` follows from Siegel's theorem (ineffective).

The exponent ladder (Szpiro exponent obtained from the compiled degree bound):

| Petersson exponent θ | source | Szpiro exponent |
|---|---|---|
| 0 | `petersson_ge_const` (proved here) | 12 + 6δ |
| 1/2 − ε | Hecke relations `a_{p²} = a_p² − p` on squarefree `m ≤ √M` in the mass (not formalized; elementary) | 9 + O(δ) |
| 1 − δ | `RankinSelbergMass` = GHL (hypothesis) | 6 + O(δ) |

## 3. What a full GHL formalization would need

None of the following is in Mathlib (checked against the pinned Mathlib `d13f23b`):

1. **Rankin–Selberg unfolding on Γ₀(M)**: the non-holomorphic Eisenstein series `E(z,s)` for the cusp
   ∞ of Γ₀(M), its meromorphic continuation to `Re s > 1/2 − η` with a simple pole at `s = 1` of
   residue `3/(π[SL₂:Γ₀(M)])`, and the unfolding identity `⟨|f|² y², E(·,s)⟩ = (4π)^(−s)Γ(s+1) Σ |aₙ|²n^(−s−1)`.
   Mathlib has the holomorphic Eisenstein series for level `N` but not the real-analytic family
   or its continuation (that needs the Fourier expansion with K-Bessel functions and the
   functional equation `E(z,s) ↔ E(z,1−s)`, or the spectral theory of Γ₀(M)\ℍ).
2. **Sym² as an L-function**: `L(Sym² E, s)` entire with a functional equation (Shimura 1975 /
   Gelbart–Jacquet 1978). Either route is large: Shimura's uses a theta-series integral
   representation and half-integral-weight forms; Gelbart–Jacquet uses the adjoint lift to GL(3).
3. **Non-vanishing near s = 1 / no Siegel zero**: Hoffstein–Lockhart (with GHL's appendix) show
   `L(Sym² f, s)` has no Siegel zero, via the auxiliary positive Dirichlet series
   `ζ(s) L(Sym² f, s)² L(Sym² f ⊗ Sym² f, s)` (needs that product's analytic properties, i.e.
   Rankin–Selberg for GL(3)×GL(3)) plus a de la Vallée Poussin-type argument.
4. **The contour shift**: from the Dirichlet series to the smoothed sum in `RankinSelbergMass`
   (Mellin inversion of `e^(−x)` against `ζ(s)L(Sym²,s)/ζ(2s)`, convexity bound on the line
   `Re s = 1/2 + ε`). Mathlib has Mellin inversion and `ζ`; this step is moderate.
5. **Bad primes and level vs conductor**: local factors at `p | N`, and the passage from level `M`
   (any multiple of the conductor in the release's hypotheses) to the newform level. Small but fiddly.

Items 1–3 are each a multi-month formalization; item 2 alone exceeds the whole release's
modular-forms layer. A cheaper alternative that still gives a power saving is the Hecke-relation
bound (θ = 1/2 − ε, Szpiro exponent 9), which needs only the release's Hecke recursion
(`PrimeCardZModCondition`), Hasse's bound and a count of squarefree integers coprime to `Δ`.

## 4. Verdict

The Frey triangle `abc ⇔ deg φ ≪ N^(2+ε) ⇔ Szpiro` now closes in Lean modulo one coefficient
inequality, `RankinSelbergMass δ`, which is the smoothed Rankin–Selberg sum and nothing else. All
geometry (fundamental domains, unfolding, Parseval, the degree formula) is machine-checked. Without
any L-value the round trip already gives Szpiro with exponent 12 + 6δ. As before, this is a
consequence of abc, not a new route to it: the degree bound it consumes is equivalent to abc.

## 5. Build

`lake build AbsoluteShtuka.LFunctions.StripUnfold` (11,677 jobs, Lean 4.34.1, Mathlib `d13f23b`) succeeds;
`l-sym2-lean/Axioms.lean` prints only `propext, Classical.choice, Quot.sound` for all nine theorems
(`axioms-out.txt`). One caveat carried over from the Hecke route: the release's hypotheses let the
level `M` be any level carrying `E`'s coefficients, and bad primes need not divide `M` without the
unproved newform fact `CuspFormPrimeCondition`; this is why the θ = 1/2 step is not a pure formality.
