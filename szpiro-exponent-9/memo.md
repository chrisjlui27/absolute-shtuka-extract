# Szpiro at exponent 9 from the compiled abc (the Hecke rung)

Thread "Lower the Szpiro exponent from 12" (Dec 26), item 3 of the L-function list.
Builds on `l-sym2-lean/memo.md` (PR 91), where the Frey round trip compiled abc ⇒ degree bound ⇒
Szpiro reached exponent 12 + 6δ with the constant Petersson bound `‖f‖² ≥ e^(−4π)/(8π)`.

## 1. The newform fact was already proved

The PR 91 memo said the Hecke step needs the "unproved newform fact" `CuspFormPrimeCondition`
(if `a(pn) = e·a(n)` for all `n` then `p ∣ M`). It is **proved in the release**:

* `neZeroModularForm : PrimeRangeCondition_2 → CuspFormPrimeCondition`
  (`P/SzpiroConjecture/FixedLocusForms/NeZeroModularForm.lean`), the classical argument: if `p ∤ M`,
  the trace of `f|diag(p,1)` from `Γ₀(pM)` to `Γ₀(M)` equals `e·f`, so `f|diag(p,1)` is
  `Γ₀(M)`-invariant, which with `a₁ ≠ 0` is impossible;
* `matrixDetFinTwo_2 : PrimeRangeCondition_2` (same folder), the trace identity.

Neither file contains `sorry`; no statement of the release applied them, which is why
`modularDegree_le_conductor` (PR 82) and the PR 91 memo carried it as a hypothesis.
`cuspFormPrimeCondition := neZeroModularForm matrixDetFinTwo_2` now discharges it. A side effect:
`modularDegree_le_conductor'` is `modularDegree_le_conductor` with its `hNew` hypothesis discharged
(only Atkin–Lehner-form modularity remains).

Consequence used here: in the release's hypotheses (`IsGloballyMinimalCastRingHom`), every prime
`p ∤ M` is a good prime of `E` (if `p ∣ Δ`, the release's recursion `PrimeCardZModCondition` makes
`a` multiplicative in `p`, and the newform fact gives `p ∣ M`).

## 2. The rung (all compiled)

Files: `src/AbsoluteShtuka/LFunctions/HeckeCount.lean` (Mathlib only),
`src/AbsoluteShtuka/LFunctions/HeckeLower.lean`.

| theorem | statement |
|---|---|
| `cuspFormPrimeCondition` | the newform fact, from the release's own proofs |
| `not_dvd_disc_of_not_dvd_level` | `p ∤ M ⇒ p ∤ Δ` |
| `hecke_sq` | good `p`: `a_{p²} = a_p² − p` (from the release's recursion) |
| `three_quarters_le` | `a_p²/p + (a_p² − p)²/p² ≥ 3/4` (min of `x + (x−1)²`) |
| `pair_mass_ge` | for good `p` with `p² ≤ M`, the `n = p, p²` terms of the strip mass at `Y = 2/M` sum to `≥ 3e^(−8π)/(16π)` |
| `goodPrimes_mul_le_petersson` | `(3e^(−8π)/(16π))·#{p ≤ √M prime, p ∤ M} ≤ 2‖f‖²` (strip unfolding of PR 91) |
| `HeckeCount.goodPrimes_lower` | `η > 0 ⇒ ∃N, ∀ n ≥ N, ∀ 1 ≤ M ≤ 4n²: #{p ≤ n, p ∤ M} ≥ n^(1−η)` (Chebyshev `ψ(n) ≥ n log 2 − log(n+1)`, `ψ ≤ π·log`, `2^ω(M) ≤ M`) |
| `HeckeCount.rpow_le_goodPrimes` | uniform: `M^(1/2−ε) ≤ K·max(1, #{p ≤ √M, p ∤ M})` for all `M ≥ 1` |
| `peterssonLowerBoundExp_half` | **`‖f‖² ≥ κ_ε·M^(1/2−ε)` for every `ε > 0`, unconditionally** |
| `szpiro_of_abc_via_degree_hecke` | compiled abc ⇒ `max(|c₄|³, c₆²)^(1/6) ≤ K·M^(3/2+δ+ε)·(1 + log max(|c₄|³, c₆²))` |

So `max(|c₄|³, c₆²) ≤ K⁶·M^(9+6δ+6ε)·(1 + log H)⁶`: **Szpiro at exponent 9 + O(δ + ε)** through
the modular parametrization, from the compiled abc and modularity (a hypothesis, as everywhere in
the release). No L-value, no Rankin–Selberg, no Eisenstein series.

The argument uses only primes (not squarefree products), so it needs no multiplicativity across
different primes; the price is a `log` from `π(√M) ≍ √M/log M`, absorbed in `ε`.

## 3. The ladder now

| Petersson exponent θ | source | Szpiro exponent | status |
|---|---|---|---|
| 0 | `petersson_ge_const` (PR 91) | 12 + 6δ | compiled |
| 1/2 − ε | Hecke relation at good primes ≤ √M (this memo) | 9 + 6δ + 6ε | **compiled** |
| 1 − δ | `RankinSelbergMass δ` = GHL | 6 + O(δ) | hypothesis |

Can the Hecke idea go past 1/2? Not by itself: it only certifies one non-small coefficient among
`{a_p, a_{p²}}` per good prime, and the mass sums over `n ≤ M`, so with `n = p, p²` it sees at most
the `≈ √M` primes below `√M`. Products `n = ∏ p_i^{e_i}` (squarefree support, multiplicativity
across coprime indices, which follows from the release's recursion) give
`Σ_{n ≤ M} λ_n² ≥ Σ_{m ≤ √M squarefree, (m,M)=1} (3/4)^{ω(m)}`, still `≈ √M`. Reaching `M^(1−δ)`
needs the full mean value `Σ_{n≤M} λ_n² ≍ M·L(Sym² E, 1)`, i.e. GHL. So 9 is where this Hecke trick
stops; the next rung is the PR 91 hypothesis `RankinSelbergMass`.

## 4. What the bound is in terms of

The exponent is in the level `M` of the given form, which the release lets be any level carrying
`E`'s coefficients. With `modularDegree_le_conductor'` (free of `hNew`) the level can be pinned
to `N′ = ∏_{p | Δ} (p² if p | c₄ else p)` up to `2¹²·3³`; combining that with this file is a
one-line follow-up and not done here.

## 5. Build

`lake build AbsoluteShtuka.LFunctions.HeckeLower` (11,679 jobs, Lean 4.34.1, Mathlib `d13f23b`) succeeds;
`szpiro-exponent-9/Axioms.lean` prints only `propext, Classical.choice, Quot.sound` (see `axioms-out.txt`).
