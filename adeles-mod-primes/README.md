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

## Round 2
| Module | Content |
|---|---|
| `AffineCarry` | carry 2-cocycle on ℤ/n, non-split, ×α scales the class; Kummer globally Σ_ℓ carries·log ℓ = log C(c,a); support carries sit between log c and #S·log c. |
| `P1Truncated` | ℙ¹ minus {0,1,∞}: exact first main theorem N_D + m_∞ = 3h; N⁽¹⁾ = log rad; abc ⇔ Vojta ⇔ S-unit ℓ¹ ⇔ defect (second-main-theorem) form; `height_eq_logHeight` bridge to Mathlib. |
| `SharedMeter` | one law shared across primes costs ≥ M·min log ℓ (shared meter infinite); CRT Haar product. |
| `AffineLayer` | full Theorem-B no-go for scalar layers on ℤ/8; Hilbert layers with the chain bound die on ℤ/3, ℤ/4 (Cauchy–Schwarz). |
| `LefschetzCount` | no S-unit triple without 2 ∈ S; |2^m − 3^k| = 1 core case. |

## Round 3
| Module | Content |
|---|---|
| `DeltaWronskian` | Buium δ_p: v_p drop by exactly 1, Fermat-quotient form, carry and twisted Leibniz rules; per-prime Wronskian v_p(W3_p) = v_p(abc) − 1 at every p ∣ abc (LTE); Σ log p·drop = log rad; glued Wronskian with Mason bound ⇔ c ≤ K·rad (abc restated); ε = 0 false. |
| `MasonTemplate` | function-field first main theorem + Mason–Stothers (Mathlib `Polynomial.abc`) in the P1Truncated API; `SecondMainTheoremData`; over ℤ every field holds except the derivation (Der ℤ = 0), `IntNondeg` the single missing hypothesis. |
| `ConeLayer` | two-step join lemma; ℤ/3 tripod cone layer; ℤ/4 no layer in a cone over a tree. |
| `CarrySupport` | carry position rules (no carry at positions ≤ max v_ℓ), small-partner rule, Lucas form; abc excess = Σ(v_ℓ c − 1) log ℓ ≤ carry depth. |
| `LawPerPrime` | two-prime gadget kills couplings separating cheap sets; product couplings suffice; leg-coupling counterexample; triangle mass bound for σ^tr_ℓ. |

## Round 4
| Module | Content |
|---|---|
| `EpsTemplate` | ε-relaxed template ⇔ abc(ε/(1−ε)); `PerPrimeSMTData` (Buium axioms force δ_p uniquely), every finite-place field instantiated over ℤ, only `ArchField` left and it ⇔ abc(ε) (`only_archimedean_missing`); leg-invariant truncating W vanishes at x=1; k[X] Wronskian is local at every prime and at ∞. |
| `DeltaInfinity` | δ_∞ x = x log|x|: Leibniz, unique continuous Leibniz map, limit of rescaled Buium δ_p as p→1, addition defect = entropy carry, W_∞ identities. |
| `CatCarrier` | rigidity arithmetic at ℤ/4; directions at D not graph-like (no 2-dim CAT(1) carrier); exact carrier identities for 10 of 14 partitions in tripod ∗ S². |
| `PrimeLevelCone` | tree no-go criterion and at every m ≥ 4 (prime too); no independent pairs at prime levels; pair law (angle form); 4-step chains not tree-like. |

## Round 5
| Module | Content |
|---|---|
| `SplitLayer` | arithmetic classification on ℤ/m (H = log d, I = log gcd), explicit flat layer v_d on p-adic digit coordinates, Gram PSD, ω(d)/rad support; forced angles for any metric-cone layer on arithmetic variables. |
| `CarryInfinity` | relaxed leg invariance: third-leg condition ⇔ drad(x+y) ∣ C; forced carry ≥ cofactor; exact-residue gluing fails for every ε < 1 (`exactGlue_fails`). |
| `FullCarrier` | chain cosines multiply; A-direction at D cannot fit the tripod ∗ S² link (3⁵ < 2⁸ core). |
| `CoherenceSheaf` | W3_p = ab(q_p(b) − q_p(a)) (Fermat quotients) off S; unit digits per leg; `exact_glue_iff`; function-field Wronskians rescale coherently; no coherent family over ℤ (`no_coherent_family`). |

## Round 6
| Module | Content |
|---|---|
| `ThinLink` | right angles and tight medians at ℤ/4; golden threshold cos(π/5) < x via 3²⁹ < 2⁴⁶; no carrier of the form {D} ∗ Σ. |
| `Link69` | angle-at-D formula (obtuse ⇔ L·I < H_P H_Q); prime-power instances at ℤ/6, ℤ/8, ℤ/9; Tits-building angle formula. |
| `Apartments` | digit-frame flat Gram on ℤ/p^a; Boolean positions; frames vs Aff orbit. |
