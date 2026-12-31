# Step 7 round 19: the partner-side constructions under `algebraMapEqIsUnit`

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R19Part/` in /home/user/absolute-shtuka-extract (not committed). Written
incrementally.*

## Status table

| piece | before (round 18) | now | Lean (`Part.lean`) | release → release leaves plugged in |
|---|---|---|---|---|
| shared block of the four | not measured | **554 of 884 outside core18; = `existsZModFix`/`existsSub` + `existsSubGtCls`** (§0) | `Measure.lean` | — |
| P1 `logBound_8` | never read (255 outside core) | §1; **ours** `logBound_8_of` | `ShiftFacts` | 573 → 572 |
| P2 `existsNullCondition_5` | never read (680) | §2; **ours** `existsNullCondition_5_of`, `existsChainIsChain_of`, `existsPreorderLift_of`, `subIdentity_55_of`, `zornMin` | `NormFacts`, `MinFacts`, `HomFacts` | 1,457 → 1,456 |
| P5 `ZModTailDistSigData.appBound` | never read (646) | §3; **ours** `appBound_of` (reuses round 18's `lowExtremal_of`, `lowGram_of`, `powBoundInProof_176_of`) | `FlagFacts` | 2,715 → 2,709 |
| P6 `SubDegLowFlagData.existsNullCondition_3` | never read (623) | §4; **ours** `existsNullCondition_3_of`, `existsWittVectorTruncate_of`, `smulEqLowGt_of`, `fdA` | `ComplFacts`, `TowerFacts`, `TowerModelFacts` | 1,365 → 1,363 |
| `algebraMapEqIsUnit` | 4,234 (round 18 layers) | every layer of rounds 18–19 ours | `algebraMapEqIsUnit_imp_all19` | 4,235 → 4,236; outside core18 1,083, outside core18 + `existsSub` + `existsSubGtCls` 581 |

Files: `own-abc/OwnAbc/S07R19Part/Part.lean` (round 18's sections (A)–(F) copied verbatim, then P1, P2, P5, P6,
release instances, `_imp`/`_imp_all`, audit, sizes; compiles in ~8 min, mostly the measurements),
`Measure.lean` / `measure-output.txt` (shared block), `Measure2.lean` / `measure2-output.txt` (direct citations),
`Measure3.lean` / `measure3-output.txt` (sub-leaves), `audit-output.txt`.


## 0. The shared block, measured first (`Measure.lean`, `measure-output.txt`)

core18 = `tendstoGtValuationBound` ∪ `existsSubmonoidEndSub` ∪ `matrixBound_54` (3,153), as in round 18.

| leaf | closure | outside core18 | outside core18 + `existsSub` + `existsSubGtCls` (3,655) | … + `powBoundInProof_565` (3,940) |
|---|---|---|---|---|
| `existsNullCondition_5` (P2) | 1,457 | 680 | 178 | 114 |
| `ZModTailDistSigData.appBound` (P5) | 2,715 | 646 | 145 | 39 |
| `SubDegLowFlagData.existsNullCondition_3` (P6) | 1,365 | 623 | 122 | 82 |
| `logBound_8` (P1) | 573 | 255 | 28 | 8 |
| union | | 884 | 382 | 237 |
| shared by ≥ 2 | | **554** | 52 | 5 |
| in all four | | 227 | 1 | 0 |

**Flag A (changes the picture).** The four "partner-side constructions" are not four blocks. Of their 884 outside
core18, **554 are shared**, and the shared block is the same two constructions round 18 found under the tail
signature: the fixed-opposite construction `existsZModFix` → `FiniteMassSubmoduleSystem.existsSub` →
`ultrafilterLeAtTop_2` (covers 488–503 of the 554, reached by P2, P5, P6) and the ultraproduct `existsSubGtCls`
(198, reached by P1 through the ultrapower and by one more). With those two in the core the four leaves own
178 / 145 / 122 / 28 (union 382, shared only 52); with the tail signature also in the core, 114 / 39 / 82 / 8.
So the "680 / 646 / 623 / 255" of round 18 are, to ~70 %, residue item 1 (the opposite construction) counted again.

Direct citations, measured outside core18 + `existsSub` + `existsSubGtCls` (`Measure2.lean`, `measure2-output.txt`):
- P2 `existsNullCondition_5` (178): `subIdentity_55` 53 (own 47), `eqvEqUniv` 48 (29), `existsChainIsChain` 25 (25),
  `topDistIdentity` 24, `NullCondition.topBoxCondition` 21, `fixFix` 16, `nullCondition_6` 11; `existsZModFix` only 2.
- P5 `appBound` (145): `powBoundInProof_176` 95 (round 18 made it ours), `matrixBound_34` 58, `valuationSubringEqMatrix`
  27, `topDistIdentity` 24, `outPrimeEq_2` 22 (own 22), …: no citation owns more than 22.
- P6 `existsNullCondition_3` (122) = `Top.existsNullCondition_3` (121, a wrapper).
- P1 `logBound_8` (28): `existsDiagAct` 16 (round 18 made it ours), `isCoprimeIdentity` 10, `limIdentity_5` 6.

## 1. P1 shift extension `logBound_8` (ours `logBound_8_of`, hypotheses `ShiftFacts`)

**Statement.** For ι : ℕ ↪ ℕ (used with ι = n ↦ n+2, `succSuccInjective` twice) every system S = (src, tgt, d) has an
extension T with `ArithmeticCondition_19 ι S T`: an extension E: S → T and maps j: src → T.src, j': tgt → T.tgt that are
rank-preserving and equivariant *up to the shift* (GL acts on the target through `valuationEqOne_7 p ι`, the
endomorphism g ↦ g conjugated by the shift), commute with d, and satisfy ⟨j x, E.i y⟩ = t whenever
⟨approx_n · x, y⟩ = t for all large n (same for the target).
1. [`tendstoIdentity`, through the definition of `approx`; field `approxConj`] There are group elements
   approx_n ∈ GL (finite permutation-like matrices moving e_k to e_{ι k} for k < n) with
   approx_n · g · approx_n⁻¹ = ι_*(g) for all large n.
2. [`existsDiagAct`; ours in round 18] T = the ultrapower of S along a free ultrafilter on ℕ, E the diagonal.
3. [`BiInfCongrLeRecTheory.isCoprimeIdentity`] Since conjugation by approx_n converges to ι_*, the map
   x ↦ lim_n approx_n · x is a rank-preserving map src → T.src, equivariant for g acting by ι_*(g); same for tgt.
4. [`UltrafilterExtSrcClsData.limIdentity_5`, `ZModSubAppLeComapData.zModEq`] It commutes with d (d commutes with the
   action and with ultralimits).
5. [`limIdentity_6/4`, `LieFinrankCondition.tendstoGtLim`, `valuationPrimes.const`] The diagonal image of y is the
   constant ultralimit, and pairings of ultralimits are limits of pairings; so eventual values pass to the limit.
Classical: the shift (Hilbert-hotel) endomorphism realized as a limit of inner automorphisms in an ultrapower
(Łoś; the standard way to make an injective endomorphism an automorphism "at infinity"). Pure bookkeeping above the
ultrapower. Lean: `logBound_8_of` 0 cited (strict), 0 beyond vocabulary.

## 2. P2 normalization `existsNullCondition_5` (ours `existsNullCondition_5_of`, hypotheses `NormFacts`)

**Statement.** Every compatible family 𝒢 on O has, after an extension d: O → O₁, a preimage family 𝒢₀ on a system O₀
with a rank-preserving j: O₀ → O₁ (j(𝒢₀ i) ≡ d(𝒢 i)), and O₀ carries a **complement datum**
(`SublatticeMemMemIsComplData`: every GL-fixed u of O₀ has, in some rank-preserving image φ, an opposite u′ splitting
every φ(x)).
1. [`existsChainIsChain`] **Rank-minimal extension.** Among extensions d keeping each pair (f₀ⁱ, h₀ⁱ) opposite, choose
   one whose rank function r_d(t, A) = rank(Σ_k t_{·k} d(A_k)) (all finite matrix configurations of subspaces) is
   minimal, and stays minimal: any further extension c keeping the pairs opposite has r_{d∘c} = r_d. (Zorn on rank
   functions; a chain has a lower bound, the ultraproduct of the chain's extensions along a cofinal ultrafilter,
   `existsPreorderLift` ← `tendstoGt_37`.)
2. [`nullCondition_6`, `NullCondition.topBoxCondition`] Transport 𝒢 along d; compatibility is kept.
3. [`eqvEqUniv`] Restrict to the subsystem O₀ generated by all steps of the f, h of the transported family: j: O₀ → O₁
   rank-preserving, 𝒢₀ with j(𝒢₀ i) ≡ 𝒢₁ i; O₀ is generated (in the metric closure sense `genClosure`) by
   preimages of steps, and every element of O₀ lands in the closure generated by the family's steps.
4. Let u ∈ O₀.F be fixed. Then j(u) is fixed [`SubAppZModLeComapData.zModEq`]; [`existsZModFix`, the opposite
   construction] gives c: O₁ → O₂ and a fixed opposite V′ of c(j u) splitting every c-image. Each step of j(u) is a fixed
   subspace in the generated closure, hence split by (f₀ⁱ, h₀ⁱ) [`fixFix`: a fixed generated subspace is split by the
   (f₀, h₀) of every model compatible with the family; a density argument]; so c keeps the pairs opposite
   [`topDistIdentity`], and by minimality r_{d∘c} = r_d.
5. [`subIdentity_55`] **A lax map that preserves the ranks of all configurations of a generating family is a
   homomorphism.** Applied to c∘j on O₀ (the generating family = preimages of the d-images, which contain ⊤): there is
   a rank-preserving homomorphism φ: O₀ → O₂ with φ = c∘j. Then φ(u) = c(j u) has the opposite V′ splitting all φ(x):
   the complement datum.
Classical: 1 is a "generic/existentially closed extension" argument (minimize a rank invariant by Zorn, as in
constructing existentially closed models or a minimal-rank specialization); 5 is the lattice fact that a map preserving
dimensions of all finite sums of images of generators is an embedding (rank determines the lattice operations: a
modular-lattice "rank-preserving ⇒ embedding"). Lean: `existsNullCondition_5_of` 0 / 0.

## 3. P5 the shifted flag `appBound` (ours `appBound_of`, hypotheses `FlagFacts` ⊇ round 18's `LowFacts`)

**Statement.** Let Φ be an exact signature with |b′|² ≤ S²/2 (the tail signature's output), c an extension in which b
acquires a fixed opposite b̄ (`existsZModFix`). Then Q_v = c(H_v) ⊞ b̄ is a **flag** (`SubDegLowFlagData`: equivariant,
scale-invariant, mean 0, ⟨Q_{e₀}, Q_{e₁}⟩ = 0, flat: Q(e₀+e₁) ⊞ Q(e₁) = Q(e₀) ⊞ Q(e₁)), pairs ≤ 0 with every eventually
shift-fixed vector, has (p²+1)|Q₀|² ≤ |star Q|², d(Q₀, ((p+1)/2)c(f₁))² = S²/2, and every model G that Φ is balanced
against transports to G′ with Q balanced against G′.
1. [round 18 `powBoundInProof_176_of`] |b′|² ≥ S²/2, so **|b′|² = S²/2**: the equality case.
2. [round 18 `lowGram_of`, `matrixNonpos_4`] t = ⟨Q₀, Q₁⟩ satisfies S²/2 ≤ |b′|² + t and t ≤ 0, so **t = 0**.
3. [round 18 `lowExtremal_of`] with |b′|² = S²/2: **(p²+1)|Q₀|² ≤ |star Q|²**.
4. [`outPrimeEq_2`] **Equality in the Gram bound forces flatness**: p+1 mutually orthogonal vectors of equal radius²
   n with (p²+1)n ≤ |star|² satisfy z_a ⊞ z_b = z_a ⊞ z_s for distinct a, b, s ∈ P¹(F_p); with a = ∞, b = 1, s = 0 this is
   the flag axiom (the star bound of `matrixLePow_8` is an equality only when the p+1 vectors are "coplanar-flat").
5. Equivariance, scale invariance, mean 0 [`valuationSubringIdentity_12`, the signature's `smulTopEq`,
   `valuationSubringEqZero_3`]; pairing ≤ 0 with eventually fixed vectors [`matrixNonpos_3`].
6. Distance identity: d(Q₀, ((p+1)/2)c(f₁))² = |Q₀|² + ((p+1)/2)²|f₁|² − (p+1)⟨Q₀, c f₁⟩ with ⟨Q₀, c f₁⟩ from
   [`valuationSubringEqMatrix`, `matrixIdentity_355`, `matrixIdentity_201`] and |Q₀|² = |H₀|² − |b|² = … = S²/2 by
   the identities of round 18 (`powIdentity_130`, `powEqAevalIdentity`, `redIdentity_5`) and |b′|² = S²/2.
7. Compatibility: (G.f₁, G.h₁) splits b [`zModMatrix_5`], so stays opposite after c [`topDistIdentity`]; transport
   G (shifted by one coordinate) along c [`nullCondition_6`]; balance of H₀ and H(e₁) passes to Q [`valuationSubringEqMatrix`,
   `zModEqZero_5`].
Classical: the equality case of a Gram/frame inequality (a tight frame of p+1 orthogonal vectors) and Hilbert-space
bookkeeping. Lean: `appBound_of` 0 / 0 (the `simp`s that pulled in release simp lemmas were replaced by fields
`coordE`, `shiftE`, `shiftCoord`, and `rw` of definitions by `show`).

## 4. P6 completion `existsNullCondition_3` (ours `existsNullCondition_3_of`, `smulEqLowGt_of`,
`existsWittVectorTruncate_of`, `fdA`)

**Statement.** A flag Q on O that pairs ≤ 0 with eventually shift-fixed vectors (`AtTopHQCondition`) extends, after an
extension d, to a point–hyperplane model P with P.F v = d(Q v); every model balanced against Q e₀, Q e₁ transports to
one compatible with P.
Plain math (all at the level of the **flag sums** S(B) = ⊞ of Q over a basis of a finite-dimensional B ⊆ F_p^(∞),
`Top.supportLeUniv`; independent of the basis by flatness; |S(B)|² = s·dim B, ⟨S(B), S(B′)⟩ ≥ s·dim(B ∩ B′) with
equality for nested B ⊆ B′, s = |Q e|²):
1. [`Top.existsWittVectorTruncate`; ours `existsWittVectorTruncate_of`] **Tower datum.** For each n, S(A_n) (A_n =
   span(e₀,…,e_{n−1})) is fixed by the stabilizer of A_n [`Top.toLinearMapIdentity_3`, `Top.toLinearMapEqB`], so
   [`existsZModFix`] in an extension c_n it acquires a fixed opposite V′_n. Take the ultraproduct Ω of these systems
   along a free ultrafilter [`FiniteMassSubmoduleSystem.subGt`]; every g eventually lies in the stabilizer of A_n
   [`Top.gMembership_12`], so the actions glue [`Top.filterEqIdealInclusion`]; the composite d = lim c_n is equivariant
   and commutes with ⊞ V′_n [`srcEqLim`, `limsupCongrMonoEq`, `coneIdentity`].
2. **Hyperplanes.** H(φ) = lim_n c_n(S(A_n ∩ ker φ)) ⊞ V′_n, i.e. "S(ker φ) − S(everything)": the complement of a
   line in the total flag, the analogue of 1 − (projection on a line).
3. [`Top.TowerConstantsImpl.smulEqLowGt`; ours `smulEqLowGt_of`] The pair (d∘Q, H) satisfies the model axioms:
   equivariance [`hyperfilterLowSignIdentityEq`], scale invariance, mean, d(Q u) opposite H(φ) if φ(u) ≠ 0
   [`topInProof`], orthogonalities [`matrixIdentity_283`], H(φ) ⊞ H(ψ) = lim over ker φ ∩ ker ψ and ⟨H φ, H ψ⟩ = 0
   [`matrixEqLinearMap_3`], additivity of d on orthogonal points [`matrixIdentityTransLeEq`]. Each is the finite-level
   identity for A_n (`Top.atTopLow_2`, `Top.matrixIdentity_283`, `Top.matrixEqLinearMap_3` in `MatrixEqLinearMap.lean`:
   dimension counts plus the equality case of the CAT(0) "w-identity") passed to the ultralimit.
4. [`Top.TowerConstantsImpl.comapBound`, `Top.eqOrNeFix`, `matrixIdentity_36`] A model G balanced against Q e₀, Q e₁ is
   balanced against every Q e_i, so (G.f₀, G.h₀) splits every S(A_n), stays opposite under d and splits every H;
   transport G along d [`nullCondition_6`]: compatible with P.
Classical: building a point–hyperplane (projective) structure from a point family by "hyperplane = total minus line"
in a Hilbert space with an orthogonal frame, made exact by an ultralimit over the finite coordinate spaces. Lean:
`existsNullCondition_3_of`, `smulEqLowGt_of`, `existsWittVectorTruncate_of` each 0 / 0; `fdA` uses Mathlib only.

## 5. Measurements with release leaves plugged in (`Part.lean`, `audit-output.txt`)

Every round-19 ours-theorem: **0 release theorems cited under the strict check** (`#r19_direct2`) and **0 beyond its
statement's vocabulary** (`#r19_rows`): `logBound_8_of`, `existsNullCondition_5_of`, `existsChainIsChain_of`,
`existsPreorderLift_of`, `subIdentity_55_of`, `zornMin`, `appBound_of`, `existsNullCondition_3_of`,
`existsWittVectorTruncate_of`, `smulEqLowGt_of`, `fdA`, `filt_ext`. Axioms: propext, Classical.choice, Quot.sound
(also for `algebraMapEqIsUnit_imp_all19`).

| piece | release closure | ours, release leaves (`_imp`) | ours incl. deeper layers (`_imp_all`) | outside core18 / + `existsSub` + `existsSubGtCls` (release → ours) |
|---|---|---|---|---|
| P1 `logBound_8` | 573 | 572 | 572 (with round 18's `existsDiagAct_of`) | 255 → 254 / 28 → 27 |
| P2 `existsNullCondition_5` | 1,457 | 1,456 | 1,456 | 680 → 679 / 178 → 177 |
| P5 `appBound` | 2,715 | 2,709 | — | 646 → 640 / 145 → 139 |
| P6 `existsNullCondition_3` | 1,365 | 1,363 | 1,363 | 623 → 621 / 122 → 120 |
| `algebraMapEqIsUnit` | 4,235 | 4,234 (`_imp19`: rounds-19 layers, release tail) | 4,236 (`_imp_all19`: every layer of rounds 18–19) | 1,083 → 1,083 / 580 → 581 |

As in round 18, writing the layers ourselves moves the closures by 1–6 each: the release's own assembly theorems
were thin. The weight is in the leaves, which are now named and small (next table). (At the top, `_imp19` — round-19 layers with the release
tail signature — is 4,234; `_imp_all19` is 4,236, the same as round 18's `algebraMapEqIsUnit_imp_all`, so the +2 over the
release comes from round 18's tail-signature layers, not from round 19's.)

**Leaves still imported under the new layers** (outside core18 + `existsSub` + `existsSubGtCls`; own = outside the
other leaves; `measure-output` in `audit-output.txt`, sub-leaves in `measure3-output.txt`):

| construction | leaf | outside | own | what it is (smallest sub-lemma) |
|---|---|---|---|---|
| P6 | `Top.TowerConstantsImpl.{matrixEqLinearMap_3, comapBound, hyperfilterLowSignIdentityEq, topInProof}` + `Top.toLinearMapIdentity_3` | 70–79 each, **69 shared** | 2–11 | the **flag-sum calculus** S(B): `Top.atTopLow_2` (63: line and complementary hyperplane-sum are opposite), `BotStepLinesCases.isomorphicImpl` (34: S(B) independent of the basis), `TopComapBoundLowIdentityCastSuccLe.distIdentity_6` (20) |
| P2 | `FiniteMassSubmoduleSystem.toRingHomEqAlgebraMap` | 45 | 40 | ← `subRange` (44 own): extend a rank-preserving assignment on generators to a homomorphism |
| P2 | `eqvEqUniv` | 48 | 32 | `existsGen_2` (29: the subsystem generated by a GL-stable family), `exists_liftImpl` (13) |
| P2 | `tendstoGt_37` | 23 | 20 | ultraproduct of extensions; rank functions converge |
| P2 | `fixFix` 16 (13), `NullCondition.topBoxCondition` 21 (11), `topDistIdentity` 24 (0) | | | density / transport bookkeeping |
| P5 | `PerfectRingInfiniteTheory.matrixBound_34` | 58 | 23 | (round 18's `LowFacts.starShift`) removing b from the star |
| P5 | `PerfectRingInfiniteTheory.outPrimeEq_2` | 22 | 22 | ← `univNonpos` (16 own): the equality case of the star Gram bound |
| P5 | `valuationSubringEqMatrix` 27 (0), `matrixNonpos_3` 13 (9) | | | balance passes to the shifted values |
| P1 | `isCoprimeIdentity` 10 (7), `limIdentity_5` 6 (3) | | | conjugation limits in the ultrapower |
| | union of these leaves | **313** | shared 102 | |

## 6. Corrections to rounds 3 and 18

1. Round 18 ranked the four as separate items of 680 / 646 / 623 / 255 outside the core. They share 554, and that
   shared block is residue item 1 (the opposite construction `existsZModFix` → `existsSub`, ~500) plus the ultraproduct
   (198). Net of those two, the four constructions are 178 / 145 / 122 / 28 (union 382); net also of the tail
   signature, 114 / 39 / 82 / 8.
2. Round 3 described P1 as "re-index along n ↦ n+2 (two fresh coordinates)". The shift is realized as a limit of
   inner automorphisms (`approx`) in an ultrapower; P1 depends on `existsDiagAct`, so on the ultraproduct.
3. Round 3 described P6 as "complete Q to a point–hyperplane model (`existsWittVectorTruncate`)". The completion is a
   second ultraproduct (over the coordinate spaces A_n), and each A_n needs the opposite construction once: P6 calls
   `existsZModFix` infinitely often (once per n). The hyperplanes are "total flag minus line".
4. Round 3 described P2 as "enlarge to a system where all steps of the f₀, h₀ are complemented". It is: rank-minimal
   extension (Zorn) + restriction to the generated subsystem + "rank-preserving on generators ⇒ homomorphism"; the
   complement comes from `existsZModFix` *in an extension*, pulled back by minimality.
5. P5's flatness is the equality case of the Gram bound (`outPrimeEq_2`), not part of `appBound`'s own text.

## 7. Flags

**Flag A** (§0): the four are one block, mostly the opposite construction and the ultraproduct.
**Flag B**: the opposite construction `existsZModFix` is called by P2 (once), P5's input (P4, once), P6 (**once per
coordinate space A_n**, then an ultraproduct over n), and by the lower bound and Gram bound of round 18. Whoever makes
`existsSub` ours removes ~500 from every one of these at once; nothing on the partner side needs a different form of it
(all uses go through `existsZModFix`'s statement).
**Flag C**: P6's own weight (the 69-theorem shared block) is the **flag-sum calculus** of `Top.supportLeUniv`:
S(B) = ⊞ of the flag over a basis of B, well defined by flatness (`BotStepLinesCases`), with |S(B)|² = s·dim B and
⟨S(B), S(B′)⟩ ≥ s·dim(B ∩ B′). It is the Hilbert-space shadow of "orthogonal projections onto coordinate subspaces";
not yet read, and the largest piece of the partner side that is neither the opposite construction nor the ultraproduct.

## 8. Ranked residue (smallest sub-lemmas; why)

1. Opposite construction `existsSub` / `ultrafilterLeAtTop_2` (other thread). Under the partner side it is 554 of 884.
2. **Flag-sum calculus** (P6, ~69–79): `Top.atTopLow_2` (63), `Top.BotStepLinesCases.isomorphicImpl` (34: basis
   independence of the flag sum, by exchange along flatness), `TopComapBoundLowIdentityCastSuccLe.distIdentity_6` (20:
   an extension with an opposite keeps box sums with the fixed vector). Classical in kind (orthogonal decomposition in
   a CAT(0) cone along a flat frame). Next: `atTopLow_2_of`, `isomorphicImpl_of`.
3. **Homomorphism extension** `subRange` (P2, 44 own): a rank-preserving map on a generating family of `Unit`-subspaces
   extends to all matrix configurations. Classical (rank determines the modular lattice operations). Next: read it.
4. Generated subsystem `existsGen_2` (29) and `exists_liftImpl` (13) (P2): bookkeeping of "the subsystem generated by
   the steps of a family, with a lift of the family".
5. P5's equality case `univNonpos` (16 own) and `matrixBound_34` (23 own, shared with round 18's lower bound).
6. Small: `tendstoGt_37` (20 own), `fixFix` (13), `topBoxCondition` (11), `isCoprimeIdentity` (7).
No partner-side piece needs a new source: Zorn on rank invariants, ultraproducts, the opposite construction, the
equality case of a frame/Gram inequality, and the flag-sum (orthogonal-frame) calculus.

