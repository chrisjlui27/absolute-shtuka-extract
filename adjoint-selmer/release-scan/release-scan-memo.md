# release-scan: released Lean and recent arXiv on adjoint Selmer, congruence modules, modular degree

Dec 26 2026. Pass `release-scan` of the adjoint-Selmer round. **Marks:** [L] compiled Lean, [S] read in released source (not built by us), [N] checked here (searches and greps count as checks), [K] literature, [R] our reading.

## 0. Answer in one screen

1. **No released Lean touches the adjoint Selmer group of an elliptic curve, a congruence module, or a modular degree as an object.** Alpöge's release (`alpoge-anon-claude` @ d4095ec, 100,752 .lean files) has 0 files mentioning Selmer, congruence number/module, modular degree, Petersson, Bloch–Kato, or Sym². Its "adjoint", "Deformation" and "Hecke" hits are matrix adjoints, place deformations, and Siegel/Shimura Hecke orbits in Zilber–Pink. [N, S] The only automorphic link to abc is still `icoIciOneBound` (abc ⇒ deg ≤ C·M^{2+δ}), which we compiled. [L]
2. **OpenAI's `openai/math` (@ 25d68c07) contains the nearest material, and it is residual only.** Its modularity proof (`Transcendence/Modularity/Def/Selmer*.lean`) formalises the **mod-p framed adjoint tangent space** of ρ̄ with Taylor–Wiles primes Q and proves `SelmerBound`: #Tangent ≤ p^{2|Q|+2+|S|} (p odd). It also has a dimension-only complete-intersection criterion (`CNL/CISpec.lean`). It has no Sel(Ad ρ ⊗ Q_ℓ/Z_ℓ), no congruence ideal η, no Wiles numerical criterion, and no modular degree. [S] Its Selmer groups for E (`ShaAV/Selmer`, BSD) are A[p^∞]-Selmer groups, never Sym²/Ad. [S] The BSD extract in our repo has no Selmer groups at all. [N]
3. **One concrete Lean lead.** OpenAI proves `EC.ModularityTheorem.assembled` (every E/ℚ has a weight-2 newform with trivial character and aₙ(f) = E.LFunction n) and `FrickeTheory.assembled` (f(−1/(Nz)) = −w·N·z²·f̄(z)). Both build on the same Lean 4.34.1 and Mathlib d13f23b as our repo. Together they look sufficient to discharge `hMod` in our `modularDegree_le_conductor`. That needs Γ₁ with trivial character ⇒ Γ₀, f̄ = f for rational coefficients, and w² = 1 from `w_times`. `hNew` (`CuspFormPrimeCondition`) would stay open. [S, R; not built]
4. **The chain abc ⇒ adjoint Selmer bound holds on paper with standard hypotheses, and only its first link is formalised** (§2). For a Frey curve E, a prime ℓ ≥ 5 with ℓ ∤ abc, and every p | N with ℓ ∤ v_p(Δ_min) (we call such ℓ "minimal"): #H¹_f(ℚ, Ad ρ_{E,ℓ} ⊗ ℚ_ℓ/ℤ_ℓ) ≤ ℓ^{ord_ℓ deg φ_E} ≤ C(δ)·N^{2+δ}. For non-minimal ℓ an extra factor ∏_{p: ℓ|v_pΔ} ℓ^{v_ℓ(p²−1)} enters. That factor is ≤ N² unconditionally and is not controlled by abc. [K, R]
5. **Literature, newest first.** Khare–Patrikis arXiv 2611.33361 (Nov 2026) give *explicit upper bounds* for adjoint Bloch–Kato Selmer groups with divisible coefficients, in terms of the congruence module and local Ω-torsion, with no freeness or minimality assumptions. That is the general replacement for link 4. Bingol 2611.41465 shows that a mod-p representation unramified at a bad prime forces p | deg φ (our level-lowering primes). Kim 2403.01500 (rev. Oct 2026) treats adjoint Selmer groups of *semistable* curves via Flach zeta elements. **We found no paper after Dec 7 2026 that connects Alpöge's (or OpenAI's) abc to modular degrees or Selmer groups.** [K, N]

## 1. Hit list

| corpus / file | declaration | what it is | Frey / abc link |
|---|---|---|---|
| release p10 `SzpiroConjecture/ModularParametrization/IcoIciOneBound.lean` | `icoIciOneBound` | QualitativeNaturalAbc ⇒ deg ≤ C(δ)·M^{2+δ} (orphan) | yes: the only abc–automorphic link [S, L via our `ModularDegree.lean`] |
| release p10 `SzpiroConjecture/NewformLevels/*` (55 files "Newform") | `hTypeInProof_2` etc. | level M between N′ and 2¹²3³N′ given hMod, hNew | yes [S, L] |
| release `statements/SerreUniformityQuestion.lean`, p07 `EllipticGaloisImages/SerreUniformityAndFreyMazur/RationalTheorems.lean` | `SerreUniformityRatAbove`, `freyMazurRatAbove` | E/ℚ non-CM: mod-p image surjective for p > 2^2^161; Frey–Mazur for p > 2^2^161 | irreducibility of ρ̄ only for astronomically large ℓ; Mazur's ℓ ≥ 5 for Frey curves is not formalised [S] |
| release p15 `IntegralShimuraModels/Hecke*`, `PadicFrobeniusMethod/FrobeniusDeformations` | — | Siegel Hecke orbits, Frobenius-lift deformations | no [S] |
| release, "adjoint" (99 files) | e.g. `ZilberPinkConjecture.adjointMatrix` | Lie-algebra ad matrix, operator adjoints | no [S] |
| OAI `Transcendence/Modularity/Def/SelmerSelect.lean` | `Selmer.Tangent`, `SelmerBound` | framed deformation tangent condition on (G_ℚ → M₂(𝔽_p)) × (S → M₂(𝔽_p)), cocycle for ad ρ̄; bound p^{bound p S |Q|} | residual adjoint Selmer; no Frey [S] |
| OAI `…/Def/SelmerScore.lean` | `F`, `dimF`, `IsFramed` | framed H¹_{S,Q}(G_ℚ, μ) for any 𝔽_p-rep μ, finiteness | same [S] |
| OAI `…/Def/SelmerAd.lean` | `Selmer.ad`, `ad0`, `Ready` | ad ρ̄, ad⁰ ρ̄ as reps of proj. image; TW configurations | same [S] |
| OAI `…/Def/SelmerBound.lean` | `SelmerBound.assemblyStep` | proves `SelmerBound` from `Reciprocity`, `Existence`, `Interpolate`, `Sieve` | same [S] |
| OAI `…/CNL/CISpec.lean`, `CI.lean`, `CIDifferential.lean` | `CICriterion`, `DifferentialBound` | complete-intersection domain criterion via Derivation ranks / Krull dim | no η, no numerical criterion [S] |
| OAI `…/GalEC/Statement.lean`, `Proofs/ZetaAndCurvePeriods.lean:974` | `EC.ModularityTheorem(.assembled)` | modularity of every E/ℚ (newform, ε = 1, aₙ = E.LFunction n) | could discharge our `hMod` (§0.3) [S] |
| OAI `MixedTate/Modular/Newform.lean:245`, `Proofs/ExponentialAndCurvePeriods.lean:293` | `FrickeTheory(.assembled)` | Fricke transform of a newform, w·w̄ = 1 | gives Atkin–Lehner form [S] |
| OAI `MixedTate/Rankin/{Petersson,Formula}.lean` | `petr`, `RankinSpec` | Petersson product; Rankin–Selberg for f × Eisenstein at L(f, m+2) | Beilinson regulators, not L(Sym²,1) [S] |
| OAI `NumberTheory/ShaAV/Selmer/*`, `Statement/Finiteness.lean` | `Sha`, descent | p^∞-Selmer of abelian varieties, Ш finite | E[p^∞] only [S] |
| OAI `AlgebraicGeometry/FunctionFieldBSD/SelmerComplexes/*` | — | Kato–Trihan style Selmer complexes, function-field BSD | A[p^∞], char p [S] |
| OAI `NumberTheory/ABC` (333 files) | — | OpenAI's abc (preprint Dec 11 2026) | no modular/Frey/Szpiro/Selmer terms (grep) [N] |
| our `bsd/` extract (2,785 files) | — | OpenAI weak BSD | 0 Selmer, 0 deformation, 0 modular degree [N] |
| Mathlib d13f23b | `RingTheory/DedekindDomain/SelmerGroup.lean`; `RepresentationTheory/Homological/ContCohomology/*`; `ModularForms/Petersson.lean` | K(S,n) Selmer group of a field; continuous group cohomology of TopRep; Petersson product | no Galois reps of E, no Tate module, no Hecke operators, no newforms, no deformation rings, no congruence modules [N] |

Counts are in `release-grep-out.txt` (script `release-grep.sh`).

## 2. The chain, with every hypothesis

E = E_{a,b,c}: y² = x(x−a)(x+b), with a, b coprime. E is semistable at every odd prime, N = 2^e · ∏_{p | abc, p odd} p, and v_p(Δ_min) = 2v_p(abc) for odd p. [K]

**L1. abc ⇒ deg bound.** `AbsoluteShtuka.LFunctions.modularDegree_le`: ∀δ>0 ∃C, for every globally minimal W and f ∈ S₂(Γ₀(M)) with W's coefficients, D ≤ C·M^{2+δ}. With `modularDegree_le_conductor (hNew) (hMod)` the level is pinned to M ≤ 2¹²3³N′. **[L]** We read D as the degree of X₀(M) → E (Manin-scaled, c ≥ 1); we did not check that D = deg φ of the X₀(N)-optimal curve. [R] Modularity enters as the hypothesis hMod (or as the input f).

**L2. deg φ ↔ congruence number** (Agashe–Ribet–Stein, Thm 2.1/3.6): deg φ | r_E always, and ord_ℓ r_E = ord_ℓ deg φ when ℓ² ∤ N. For a Frey curve this holds for every odd ℓ. [K] **Not formalised anywhere.**

**L3. r_E ↔ congruence ideal.** For ℓ ∤ 2N with ρ̄ irreducible, T_𝔪 is Gorenstein (Mazur multiplicity one), so the Hida/Wiles congruence ideal η_f^∅ at level N is ℓ^{ord_ℓ r_E}ℤ_ℓ (DDT Lemma 4.17). [K, R] **Not formalised.**

**L4. Selmer = congruence ideal** (Diamond–Flach–Guo 2512.02348, Thm 0.2 = 7.15, Cor 6.7). Let f be a newform of level N and weight k = 2, with λ ∉ T_f. That means ℓ ∤ 2N and ρ̄ absolutely irreducible on G_{ℚ(√ℓ*)}. By their Lemma 7.14 the latter follows from irreducibility of ρ̄ once ℓ ∤ 6N. For Σ ∌ ℓ such that ρ is minimally ramified outside Σ: length H¹_Σ(ℚ, ad⁰ ⊗ K/O) = v(η^Σ), with η^Σ = η^∅·∏_{p∈Σ} L_p^{nv}(A_f,1)^{-1}. They also show H¹_f ⊂ H¹_Σ (§8.1). [K]
- Local conditions (§7.1): unramified at p ≠ ℓ outside Σ, Fontaine–Laffaille at ℓ. Their sentence says "for every p ∈ Σ", which we read as a typo for p ∉ Σ. [R]
- **Ad vs Ad⁰:** for ℓ odd, Ad = Ad⁰ ⊕ 1, and H¹_f(ℚ, ℚ_ℓ/ℤ_ℓ) = 0 (ℚ has no unramified ℤ_ℓ-extension, and the cyclotomic ℤ_ℓ-extension is not crystalline at ℓ). So #Sel(Ad) = #Sel(Ad⁰). [K, R]
- Mazur: Sel(Ad⁰)^∨ ≅ Ω_{R/O} ⊗ O (tangent space of the deformation ring). [K] **Not formalised.** OpenAI's `Selmer.Tangent` is the mod-p shadow of this, not the ℓ^∞ group. [S]

**L5. Irreducibility.** ρ̄_{E,ℓ} is irreducible for ℓ ≥ 5: E has full rational 2-torsion and is semistable at odd primes, so Mazur's theorem applies (Serre 1987, §4.1). ρ̄ is odd, so irreducible implies absolutely irreducible. [K] With ρ̄ irreducible there is no ℓ-isogeny, so Sel(Ad) and ord_ℓ deg φ do not depend on the curve chosen in the isogeny class. [R] The release proves surjectivity only for ℓ > 2^2^161. [S]

**Result.**
- If ℓ ≥ 5, ℓ ∤ abc, and ℓ ∤ v_p(abc) for all p | N (then ρ is minimal and Σ = ∅): #H¹_f(ℚ, Ad ρ_{E,ℓ} ⊗ ℚ_ℓ/ℤ_ℓ) ≤ ℓ^{ord_ℓ deg φ_E}. The product over all such ℓ is ≤ deg φ_E ≤ C(δ)·N^{2+δ}.
- Otherwise take Σ = {p : ℓ | v_p(abc)}. Then ord_ℓ #H¹_f ≤ ord_ℓ deg φ_E + Σ_{p∈Σ} v_ℓ(L_p^{nv}(A_f,1)^{-1}). We expect each term to equal v_ℓ(p²−1), the Ribet level-raising factor; we did not compute it. This gives ∏_{ℓ≥5, ℓ∤N} #H¹_f ≤ C·N^{4+δ}, and the N² part is unconditional.

[K, R] The converse (Selmer bound ⇒ abc) fails as stated: the parts of deg φ at ℓ ∈ {2, 3} and at ℓ | N are not seen by these Selmer groups. [R]

**Which links are formalised:** only L1 (ours, from the release; modularity as a hypothesis). The remaining Lean pieces are all partial: OpenAI's modularity (§0.3), OpenAI's residual Taylor–Wiles tangent bounds, the release's Galois action on E[p] (`GaloisImages.arithmeticAction`), and Mathlib's continuous cohomology. [S, N]

**What a Lean statement of the final corollary needs.**
1. ρ_{E,ℓ} on T_ℓE. Mathlib has no Tate module; OAI has `TateModule` (93 files, not inspected).
2. Ad⁰ ⊗ ℚ_ℓ/ℤ_ℓ as a discrete G_ℚ-module, and H¹ (Mathlib ContCohomology, or the OAI `F` construction at finite level).
3. Decomposition and inertia groups at every p (the OAI modularity code has `loc`, `inertia`).
4. A Fontaine–Laffaille or finite-flat condition at ℓ. Neither library has it; OAI `PadicHodge` has filtered representations, not checked.
5. deg φ and r_E as integers (definable from Mathlib CuspForm / qExpansion).

The honest near-term statement keeps ARS and DFG as named Prop hypotheses, in the release's own style. Example shape: `theorem adjSelmer_le (hARS : …) (hDFG : …) (hMod) (hNew) : ∀ δ>0, ∃ C, ∀ Frey E, ∀ ℓ ≥ 5 minimal, card (Sel E ℓ) ≤ C·N^{2+δ}`. That statement is bookkeeping on top of L1. [R]

## 3. Other leads found

- **Khare–Patrikis 2611.33361:** length H¹_{D_S}(W_{E/O}) ≤ c_S + d_r. The terms are local Ω-torsion and the congruence module of the original level; no freeness or minimality is needed. Applying it to Frey curves at Steinberg primes would give link 4 for non-minimal ℓ with explicit local terms. [K]
- **Bingol 2611.41465 (Nov 30 2026):** if ρ̄ is unramified at a bad prime then R_{E,p} is obstructed and p | deg φ. For Frey curves this says every level-lowering prime ℓ (ℓ | v_p(abc), ℓ ∤ abc, ℓ ≥ 5) divides deg φ_E. Combined with L1, the product of such ℓ is ≤ C·N^{2+δ}. That is weak but formalisable-in-principle. It ties to the project's level-lowering note. [K, R]
- **Kim 2403.01500:** Stark/Kolyvagin systems from Flach zeta elements for semistable E; cyclicity of Sel(Ad). Frey curves qualify, so the group-structure question has a reference. [K]
- **Hamidi 2607.23244:** Shimura degree = D-new modular degree = D-new congruence number (ARS on Shimura curves). Pasten 2609.17390 (log Δ ≪ N log log N; ≪ N for semistable curves) runs through these Shimura degrees. [K]
- **OpenAI RH for Sym^m E** (preprint Dec 19 2026): per `lean/docs/386.md` only m = 1 is in Lean. Even GRH for Sym² changes L(Sym²E,1) only by (log log N)^{±1}, so it is idle for exponents. [S, K]
- **Eto 2612.39031** (Dec 23 2026) compares Alpöge's and OpenAI's tensor geometry; nothing on Selmer groups. [K]

## 4. Not checked

- We built nothing: no OpenAI or Mathlib build, and no axiom check of `ModularityTheorem.assembled`. Its source has no `sorry` (grep), and it feeds the comparator challenge `CurvePeriodApproximation`.
- The exact local factor L_p^{nv}(A_f,1) at Steinberg p, and DFG's local conditions in detail.
- Whether `CuspFormPrimeCondition` is true as stated.
- The precise meaning of the release's D.
- OAI `TateModule` and `PadicHodge` contents.
- Sutherland's GitHub repository list: the API is scoped to configured repos, and openai-bsd is not public under his account. openai/math was cloned directly.
- export.arxiv.org is blocked, so we used arxiv.org search/abs pages; we read the full text only for DFG and Khare–Patrikis.

## 5. Sources

- Release: https://github.com/AndrewVSutherland/alpoge-anon-claude (d4095ec). OpenAI: https://github.com/openai/math (25d68c07). Mathlib d13f23b.
- Ours: `/home/user/absolute-shtuka-extract/src/AbsoluteShtuka/LFunctions/ModularDegree.lean`, `bsd/`.
- arXiv: [2512.02348](https://arxiv.org/abs/2512.02348) DFG; [2611.33361](https://arxiv.org/abs/2611.33361) Khare–Patrikis; [2611.41465](https://arxiv.org/abs/2611.41465) Bingol; [2403.01500](https://arxiv.org/abs/2403.01500) Kim; [2607.23244](https://arxiv.org/abs/2607.23244) Hamidi; [2609.17390](https://arxiv.org/abs/2609.17390) Pasten; [2607.11769](https://arxiv.org/abs/2607.11769) A'Campo–Hevesi–Thorne–Whitmore; [2409.14933](https://arxiv.org/abs/2409.14933) Fong; [2612.39031](https://arxiv.org/abs/2612.39031) Eto.
- Agashe–Ribet–Stein, "The modular degree, congruence primes and multiplicity one" (2012); Darmon–Diamond–Taylor, "Fermat's Last Theorem" §4; Serre, Duke 1987.
- Files here: `release-grep.sh`, `release-grep-out.txt`, `axs.py`, `abs.py`, `arxiv-out.txt`.
