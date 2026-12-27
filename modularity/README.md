# OpenAI's modularity theorem, joined to the abc ⇒ modular degree chain

`modularity/OAI/` holds **unmodified** copies of the 1,462 modules of
github.com/openai/math @ 25d68c07 (`lean/OAI`, Apache-2.0, see `LICENSE-openai-math`) imported by

* `OAI.NumberTheory.RankCircuits.LT.Coda` — `theorem modularity : XL.Modularity`
  (1,367 modules; every elliptic `E/ℚ` has Euler data matching Mathlib's `localPolynomial` at
  every prime and a Fricke-eigen cusp form in `S₂(Γ₀(N))` with those coefficients, level `N`
  divisible exactly by the bad primes, exponent 1 exactly at multiplicative primes);
* `OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerProof` — `EC.LFunction_eq`
  (Mathlib's `E.LFunction`, an Euler product over `HeightOneSpectrum (𝓞 ℚ)`, as an Euler product
  over `ℚ_p`; 97 modules).

The closure was computed from the import graph (`python3 -I closure.py lean OAI....`); it uses
Mathlib only. No `sorry`, `axiom` or `native_decide` occurs in it. Both trees use Lean 4.34.1 and
Mathlib d13f23b, so no porting was needed. The root `lakefile.toml` library `OAIModularity`
(srcDir `modularity`, globs `OAI.+`) builds them; no special options were needed.

Our file: `src/AbsoluteShtuka/LFunctions/Unconditional.lean`. Build:

    lake build AbsoluteShtuka.LFunctions.Unconditional
    lake env lean modularity/Axioms.lean

The release also has a second, independent modularity proof
(`OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled`, Γ₁ newforms with
trivial character, closure of `Transcendence.Proofs.ZetaAndCurvePeriods` ≈ 4,300 modules). We use
the `RankCircuits` one: it is smaller and already gives the Fricke sign and the level data.

Build note: the joined file imports about 21,000 modules (Mathlib + our tree + OpenAI's). Linux's
default `vm.max_map_count` (65,530) is too small for that many mapped `.olean` files, and Lean then
fails with "failed to read file …olean". Raise it first: `sysctl -w vm.max_map_count=1048576`.
Fresh container: Mathlib cache (`lake exe cache get` inside `.lake/packages/mathlib`) and then about
75 min on 4 cores for the OpenAI closure plus the abc ⇒ degree chain (≈13,100 jobs).
