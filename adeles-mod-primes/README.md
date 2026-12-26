# Adeles modulo primes (𝔸/ℚ^× and the solenoid 𝔸/ℚ)

Iterative, parallel rounds proving finite-level statements about "measuring against the adeles quotiented by the rational primes" with the project's machinery. Memos: `/mnt/project-files/research/adeles-mod-primes/` (project files).

Build: `lake exe cache get` inside `.lake/packages/mathlib`, then `lake build` (Lean v4.36.0, Mathlib v4.36.0). No `sorry`; every main theorem depends only on `propext, Classical.choice, Quot.sound`.

## Round 1
| Module | Content |
|---|---|
| `OrbitFrobenius` | Σ_{d∣N}Λ(d)=log N (iterates = height); Σ_{p∣N}log p = log rad N (primitive orbits); `ZMod N ⧸ nilradical ≃+* ZMod (rad N)`; Frobenius on μ_N = ×p on ℤ/N; orbit form of abc is literally abc (`orbitABC_iff`). |
| `ProductFormula` | product formula for ℚ^× with p-adic norms; Weil height ≥ 0 and ℚ^×-invariant on ℚ^n; `height_abc`: h(a:b:c)=log c, rad invisible. |
| `CommutativeNoGo` | information layer as a function on the quotient forces c=0 (`no_go_copy`, ℤ/4 and ℤ/6 instances); twisted escape `escape_twisted` breaks full Theorem B. |
| `MeterHaar` | every-prime meter as Haar average over Ẑ (∫⌈c−a⌉, min(v_ℓ,k) index), global bounds with constant 2; LP/Farkas step. |
| `SemilocalTrace` | S-unit product formula and ℓ¹ log-embedding norm Σ_v|log|λ|_v| = 2 log max(a,c). |
