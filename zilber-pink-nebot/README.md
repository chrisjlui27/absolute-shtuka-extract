# Lead 2: the Zilber–Pink non-emptiness step (Dec 26)

**Answer: the step is proved in the release, and it now compiles here standalone.** The census memo
(`existence-census/zilber-pink-row6`) left one thing unchecked: whether the filter `finrankEqProd` on Aut(ℂ),
along which Zilber–Pink's Galois-orbit argument runs, is non-trivial.

`finrankEqProd = 𝓟{σ fixes every algebraic number} ⊓ ⨅_z comap (σ ↦ σ z) (𝓝 z)`
(release project 15, `PureShimuraVarieties/GaloisActionOnPoints/FContractibleSpace.lean:39`).

Two different questions hide in "non-empty":

1. **Is it `NeBot`?** Yes, trivially: the identity is in every set of the filter. The release proves this in one
   line (`OpTendstoUniformlyOn.lean:289`). This alone would make the argument empty, since every "eventually"
   statement would be about σ = id only.
2. **Does it contain more than the identity?** Yes. The release proves (`Shift.lean`, `isOpenMemTarget`) that a
   complex number fixed eventually along the filter is algebraic. The proof is explicit: pick a transcendence
   basis T of ℂ over ℚ̄ containing z; for each n, extend the translation t ↦ t + 1/(n+1) on T to an automorphism
   of ℂ fixing ℚ̄ (`shift`, via `IsAlgClosure.equivOfEquiv`); then readjust on finitely many algebraic
   elements by choosing nearby conjugate roots (`polynomialIdentity_2`, root continuity), so the sequence tends
   to the identity at any finite set of points while moving z by exactly 1/(n+1).

This is the content the Galois-upgrade step (`algebraicNumbersEqAlgebraic`, `CenterInvariant3.lean`) needs.
Its other input, "embeddings of countable subfields of ℂ extend to automorphisms" (`SubfieldCountableCondition`),
is the theorem `cardinalInProof` (`AdelicGaloisAction/Cardinal.lean`, 45 lines, Mathlib only). Both are in the
ZilberPinkConjecture closure of the explorer graph; `isOpenMemTarget` feeds `subgroupZModAllData`.

## Compiled here (`ZPNeBot.lean`, Mathlib d13f23b, Lean v4.34.1, standard axioms only)

The release's `Shift.lean` is copied verbatim (only its import line replaced by the two definitions it uses,
also verbatim). Added:

| theorem | statement |
|---|---|
| `finrankEqProd_neBot` | the filter is `NeBot` (release's proof) |
| `eventually_fixed_isAlgebraic` | ∀ z, (∀ᶠ σ, σ z = z) → z algebraic over ℚ (release's `isOpenMemTarget`) |
| `finrankEqProd_ne_pure_refl` | the filter is not `pure id` (Liouville's number is moved) |
| `exists_nontrivial_near_id` | for every finite set s ⊂ ℂ and ε > 0, some σ ≠ id fixes ℚ̄ and moves every point of s by < ε |

`#print axioms`: `[propext, Classical.choice, Quot.sound]` for all four (`check-output.txt`; the warnings there
come from the verbatim release text).

Build: `lake env lean zilber-pink-nebot/ZPNeBot.lean` (about 10 s with the Mathlib cache).

## What it changes

Census row 6 is now fully read: the soft device (Aut(ℂ/ℚ̄) is dense near the identity on finite sets) is a
classical fact, proved in the release, with no non-constructive structure of the geometry's kind. The census
score stays **Partial** for the reasons already recorded (rows 2–5 and the canonical tower), not because of this
step.
