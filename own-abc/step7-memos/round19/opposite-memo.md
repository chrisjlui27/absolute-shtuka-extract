# Step 7 round 19: the opposite construction `FiniteMassSubmoduleSystem.existsSub`, the ultraproduct, the erasure

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R19Opp/` in /home/user/absolute-shtuka-extract (not committed).
`Opp.lean` compiles (no sorry, autoImplicit false; imports: release modules and `OwnAbc.Audit` only). Axioms of every
drop-in: propext, Classical.choice, Quot.sound. Audit and measurements: `S07R19Opp/audit-output.txt`.
`Measure.lean` (release-only citation tables) also compiles.*

## Status table

Closures: repository theorems, projections excluded. "Core" = `tendstoGtValuationBound` ∪ `existsSubmonoidEndSub` ∪
`matrixBound_54` (3,153), as in round 18. "Drop-in" = our layers with the release leaves plugged in, statement checked
against the release statement by `type_of%`.

| piece | before (round 18) | now | Lean (`Opp.lean`) | size release → drop-in (outside core) |
|---|---|---|---|---|
| opposite construction `FiniteMassSubmoduleSystem.existsSub` | not read (1,161) | §2; **ours** `existsSub_of` | (1) | 1,161 → 1,140 (501 → 482) |
| ultralimit of discretized splittings `ultrafilterLeAtTop_2` | not read (1,136) | §3; **ours** `ultrafilterLeAtTop_2_of` | (2) | 1,136 → 1,118 |
| its limit layer (`lamGtTopGt`, `topGtClsGt`, `appGtGt_2`, `powGt_52`, `topGt_4`, `matrixIdentity_124`, lattice ultralimit facts, `distBound_241`, `tendstoGeDist_3`) | not read | §4; **ours**, 14 theorems | (3) | (inside the above) |
| consumers `existsZModFix`, `existsExistsSubTriv` | release | **ours** `existsZModFix_of`, `existsExistsSubTriv_of` | (1) | `existsZModFix` 1,163 → 1,140 |
| ultraproduct existence `subGt` / `existsLimUniv` | not read (234) | §5; **ours** `existsLimUniv_of`, `subGt_of` | (4) | 234 → 232 (146 → 144) |
| `existsSubGtCls` (residue 3) | not read (486; 198 outside) | §5; **ours** `existsSubGtCls_of` | (4) | 486 → 483 (198 → 195) |
| erasure `eraseBound_2` (residue 4) | not read (1,392; 6 outside) | §6; **ours** `eraseBound_2_of` (+ `sumOne_of`, `sumErase_of`) | (5) | 1,392 → 1,391 (6 → 5) |
| Gram bound `powBoundInProof_325`, `matrixLePow_8` | not read | §6; **ours** `powBoundInProof_325_of`, `matrixLePow_8_of` | (5) | 1,958 → 1,935 (509 → 487) / 1,963 → 1,939 |
| tail signature `powBoundInProof_565` | 3,940 (787 outside) | all the above substituted | — | **3,940 → 3,915 (787 → 762)** |
| partner existence `algebraMapEqIsUnit` | 4,235 (1,082 outside) | all the above substituted | — | **4,235 → 4,211 (1,082 → 1,058)** |

Strict check (`#r19_direct2`, equation lemmas / projections / instances skipped): **0 release theorems cited** by every
ours-theorem except `ultrafilterLeAtTop_2_of`, which lists `SubAntiAntitoneCastSuccLeSuccData.submoduleSystemBound`:
not a citation but the proof argument `c_{j+1} ≤ c_j` that the *statement of the leaf* `subEqApp` carries inside
`CompleteMeasuredSubmoduleSystem.lift` on the graded system (the release proof has it for the same reason).
Beyond vocabulary (`#r19_rows`): 0 for every layer except `powGt_52_of`/`topGt_4_of` (20: the well-formedness lemmas of
the lax map `C.valueNonnegPolynomialLe`, which these statements do not name but the parents do; the parents are 0),
`existsLimUniv_of`/`subGt_of` (65: the rank-lattice instance of the finite-mass system `⟨N, fin⟩` that the proof
constructs; the statement vocabulary is 4), `existsSubGtCls_of` (14: the ultraproduct lemmas repackaged, reached
through `ClsFacts`).

Effect measured by walking the *release* closures of `powBoundInProof_565` and `algebraMapEqIsUnit` with the release
constants replaced by our drop-ins (`#o19 … with a => a'`, types checked by `isDefEq`): `existsSub`, `existsSubGtCls`,
`subGt`, `eraseBound_2`, `powBoundInProof_325`, `matrixLePow_8`, `existsZModFix`.

## 0. Flags (change the picture)

**Flag 1. Owning the opposite construction removes only its glue (~20): its ~480 outside the core are leaves.**
With all of (1)–(5) ours, `existsSub` goes 1,161 → 1,140 and `powBoundInProof_565` 3,940 → 3,915 (outside the core
787 → 762); `algebraMapEqIsUnit` 4,235 → 4,211 (1,082 → 1,058). The release theorems we replace (`ultrafilterLeAtTop(_2)`,
`lamGtTopGt`, `topGtClsGt`, `appGtGt_2`, `powGt_52`, `topGt_4`, `matrixIdentity_124`, `limIdentityConstIdentity`,
`clsInProof_6`, `distEqZeroTendstoNhdsUniqueEq`, `topInProof`, `rootFilterEventuallyLeConst`, `distIdentity_15`,
`distBound_241`, `tendstoGeDist_3`, `existsSub`, `existsLimUniv`, `subGt`, `existsZModFix`, `existsExistsSubTriv`,
`existsSubGtCls`, `eraseBound_2`, `powBoundInProof_325`, `matrixLePow_8`) are thin glue over 34 leaves that overlap
almost completely: `existsSub_imp_all` minus the union of its leaves is **0**, and no leaf owns more than 45 outside the
others except the ultraproduct existence `surjectiveEqRel` (132).

**Flag 2. The ~500 is two blocks, not one, and one of them is residue item 3.** Of `existsSub`'s outside-the-core part (501 release; 482 with our layers):
- (g1) **the associated graded** of a chain (`SubAntiAntitoneCastSuccLeSuccData`: the graded system `grImpl`, its lax
  map, the split filtration `univTopIdentity`, and nine facts about them): **209** outside the core; of these **108 are
  the definitions themselves** (well-formedness proofs of `grImpl`, `valueNonnegPolynomialLe`, `univTopIdentity`);
- (g2) **the ultraproduct** (existence `surjectiveEqRel` + ultralimit facts): **268** outside the core; its existence
  part (`surjectiveEqRel`, 182; 141 outside) is the bulk of `existsSubGtCls` (residue item 3, 198 outside); the
  ultralimit facts add 139 (overlap 12).
- overlap 7; union 470; the remaining ~12 (of 482) are vocabulary.

**Flag 2′. Residue item 3 is inside item 1.** `existsSub` and `existsSubGtCls` outside the core: 501 and 198, union
**502**: all but one of `existsSubGtCls`'s 198 lie inside the opposite construction. Owning the ultraproduct existence
once (§5.3) serves both items.

**Flag 3. `eraseBound_2` is core, and the Gram bound's weight is the opposite construction.** `eraseBound_2`'s 170
"own" (vs its siblings) are only 6 outside the core (its leaves `powEqMatrix_6`, `sumBound_5`, `rangeConditionOnePointEq`
are the Frobenius-limit core). `powBoundInProof_325` has 509 outside the core = `existsSub`'s 501 + 8.

**Flag 4 (measurement; corrects round 18's all-ours figures).** A plug built as `{ fooFacts_release with f := ours }`
keeps `fooFacts_release` in the closure, and through it the release lemma that `f` was meant to replace (the closure
walk is not projection-aware). This round's `ultraFacts_ours`, `oppFacts_ours` and the `*_imp_all` theorems list every
field explicitly (with the `with` form, `existsSub_imp_all` measured 1,159 instead of 1,140). Round 18's
`asmFacts_ours`/`partnerFacts_ours` use the `with` form, so its "all our layers" sizes (3,941; 4,236) are upper bounds
that still contain the release `matrixLeMul_5`, `existsDiagAct`, `existsLimSig`, `powBoundInProof_176`; they should be
re-measured with explicit fields (or with the projection-aware `#b18 … bundle` walk).

## 1. Setting

M a finite-mass submodule system over a ring R (`FiniteMassSubmoduleSystem`): for each finite ι a complete modular
lattice of "subspaces" `M.Sub ι` with a rank `rank` (normalized dimension), total mass `M.mass = rank ⊤`. M.F the
CAT(0) cone of L²-filtrations of `M.Sub Unit` (decreasing ℝ-indexed families `x.step t`, rank measure `x.rankMeasure`),
with box sum ⊞, scaling, pairing ⟨·,·⟩ = `conePairing`, radius |·|. A **lax map** d: M → N (`LaxHom`) is a
rank-preserving, ⊤-preserving, map/comap-compatible map of subspace lattices; it induces a 1-Lipschitz map of cones
`d.mapFiltration` (`lipschitzWithInProof_2`).
**Opposite** (`L2Filtration.IsOpposite x x'`): x ⊞ x' = 0. A pair (n, n') **splits** a subspace S
(`PairingsCancelAt n n' S`): ⟨[S], n⟩ + ⟨[S], n'⟩ = 0, equivalently S = (S ∩ n_a) + (S ∩ n'_{-a}) at every non-atom a
(`IsOpposite.sEqStep_2`). It splits a filtration z (`PairingsCancelOnSteps`) if it splits all steps of z.
`TopComapBoundLowIdentityCastSuccLe d V V'` ("d realizes an opposite of V"): (i) d V and V' are opposite; (ii) (dV, V')
splits every image d x; (iii) ⟨d x, d V⟩ = ⟨x, V⟩; (iv) d is the **asymptotic map in direction V**:
dist(d x, d y) = lim_{r→∞} dist(rV ⊞ x, rV ⊞ y) = inf_t dist(x ⊞ tV, y ⊞ tV).

## 2. The opposite construction `existsSub` (ours `existsSub_of`)

**Statement.** For a filtration V of M and a group G acting on M (`ClosedAppSubAppData`) fixing V, there are a
finite-mass N, a lax map d: M → N, a G-action b on N and V' ∈ N.F with: d realizes an opposite V' of V (i–iv above);
d is G-equivariant and V' is G-fixed; d keeps every opposite pair (n, n') that splits V; and (dV, V') splits every
d-image of every power `subInProof_49 ι`.

**Proof** [`existsSub_of`]. 1. [`ultrafilterLeAtTop_2`, §3] gives chains C_i made of ⊤, ⊥ and steps of V, a free
ultrafilter 𝒰, N = ∏_𝒰 gr_{C_i} M, and everything except "keeps opposites".
2. Keeping opposites: if (n, n') splits V then it splits every C_i-member (⊤, ⊥ always [`IsOpposite.supClosedInclusion`],
steps of V by hypothesis), so gr_{C_i} n, gr_{C_i} n' are opposite [`stepCondition_8`]; opposite for every i ⇒
opposite in the ultraproduct [`matrixIdentity_124_of`, §4].
Consumers: `existsExistsSubTriv_of` (G trivial); `existsZModFix_of` (a GL-fixed vector of a mass-1 system with action
acquires a fixed opposite; mass is kept by lax maps, `LaxHom.eNNRealLeMetric`).

## 3. The ultralimit of discretized splittings `ultrafilterLeAtTop_2` (ours `ultrafilterLeAtTop_2_of`)

1. [`stepStrictBound`] For ε > 0: a chain ⊤ = c_0 ≥ … ≥ c_n = ⊥ (`SubAntiAntitoneCastSuccLeSuccData`) whose members are
   ⊤, ⊥ or steps of V, and weights v_j, with dist(gr_C V, split(v)) < ε. Here gr_C M (`grImpl`) is the associated
   graded ⊕_j c_j/c_{j+1} (as the finite-mass system (∏_j c_j)/(∏_j c_{j+1}), `sNeMass`), gr_C: M → gr_C M its lax
   map (`valueNonnegPolynomialLe`, x ↦ `stepCondition_4 x`), and split(v) (`univTopIdentity`) the filtration putting
   the j-th graded piece in degree v_j. (Proof: approximate V by a finite-step W [`rangeStrictBound_2`], take C = the
   steps of W [`stepIdentity_70`]: gr_C W = split(v) exactly [`stepConditionIdentity_4`]; gr_C is 1-Lipschitz.)
2. ε_i = 1/(i+1); N = ultraproduct of the gr_{C_i} M [`subGt`, §5]; d = ultraproduct of the gr_{C_i}.
3. G fixes V, hence fixes every member of C_i, hence acts on gr_{C_i} M [`subEqApp`], hence on N [`appEqIdealInclusion`],
   and d is equivariant [`idealInclusionSubmoduleSystem`].
4. V' = ultralimit of split(−v_i) (tight because split(v_i) is, §4).
5. [`lamGtTopGt_of`, §4] d realizes V' as an opposite of V; [`topGtClsGt_of`] (dV, V') splits all powers of images.
6. V' is fixed: the action commutes with ultralimits [`srcEqLim`] and split filtrations of the graded are fixed by the
   graded action [`injectiveSubAppEq`].

## 4. The limit layer (ours, 14 theorems)

1. [`oppTail_of`] Opposites have reflected rank measures [`IsOpposite.castGtNeSec`], hence equal tails
   dist(x, x≤A) [`distEqMax`]. [`tightOpp_of`] Opposites of a tight sequence are tight. [`tightNear_of`] Tightness
   passes to sequences at ultra-distance → 0 [`FilterDistCondition.rootFilter`].
2. [`limEq_of`] Sequences at ultra-distance → 0 have the same ultralimit [`tendstoGtDist`].
   [`limOpp_of`] ultralimits of opposites are opposite (ultralimits commute with ⊞ [`limIdentity`], depend only on
   eventual values [`limsupCongrMonoEq`], lim of 0 is 0 [`constIdentity_4`]). [`limCancel_of`] splitting of a class
   passes to ultralimits (pairings converge [`tendstoGtLim`, `clsIdentity_3`]). [`matrixIdentity_124_of`] the same for
   images under ultraproducts of lax maps.
3. [`powGt_52_of`, `topGt_4_of`] split(v_i) and split(−v_i) are tight (close to the tight gr_{C_i} V; opposites).
   [`appGtGt_2_of`] d V = lim split(v_i). [`topGtClsGt_of`] splitting of all powers [`stepIdentityLeTotalGt_2`,
   `subIdentityPowGt`, `posCardGt`].
4. [`lamGtTopGt_of`] (i) d V = lim split(v_i), V' = lim split(−v_i) opposite (split(v) ⟂ split(−v),
   `matrixFiniteRangeGt`); (ii) every image is split (split(±v) split every graded image, `stepIdentityLeTotalGt`);
   (iii) ⟨d x, d V⟩ = lim ⟨gr x, gr V⟩ = ⟨x, V⟩ (`matrixIdentity_371`: the members of C are comparable with all steps
   of V); (iv) the asymptotic identity: ≤ by [`distBound_241_of`]: adding t·dV, half of a split pair, is an isometry
   on what it splits [`IsOpposite.distBound`], and d is 1-Lipschitz; ≥ by [`distGe`]: each gr_{C_i} is no shorter than
   inf_t dist(x ⊞ tV, y ⊞ tV), then pass to the limit; the infimum is the limit r → ∞ [`tendstoGeDist_3_of`,
   `antitoneGeDist`].

**Classical content.** This is the *transverse space at infinity* of a CAT(0) space in a direction ξ = [V]:
d(x, y) := inf_t d(x + tV, y + tV) is the metric on strong asymptote classes of rays towards ξ (Kleiner–Leeb, *Rigidity
of quasi-isometries for symmetric spaces and Euclidean buildings*, Publ. IHÉS 86 (1997): the cross section of
the parallel set P(ξ, ξ̂) ≅ X_ξ × ℝ; Leeb 2000 for the building at infinity). In linear-algebra terms it is the
**degeneration to the associated graded** along the one-parameter subgroup of V (the Rees construction;
lim_{t→0} λ(t)·x in Hilbert–Mumford/Kempf), where the opposite of V is the reversed grading and a group fixing V acts
through its Levi quotient. Existence of an opposite in a building (Tits, *Buildings of spherical type*, LNM 386 (1974);
Abramenko–Brown, *Buildings* (2008), for the spherical and Euclidean cases: every point at infinity has an opposite
and lies in an apartment) is the finite-dimensional, discrete-weight version; here the weights are real and the system
infinite-dimensional, hence discretize + ultraproduct (Heinrich, *Ultraproducts in Banach space theory*, 1980;
Ben Yaacov–Berenstein–Henson–Usvyatsov 2008 for metric ultraproducts; van den Dries–Wilkie / Kleiner–Leeb for
asymptotic cones). Nothing new is needed.

## 5. The ultraproduct (ours `existsLimUniv_of`, `subGt_of`, `existsSubGtCls_of`)

1. [`existsLimUniv_of`] Given systems M_i of eventually bounded mass and an ultrafilter 𝒰: the product system with the
   pseudo-metric "ultralimit of relative ranks" is complete and has a metric quotient N with surjective quotient map φ
   [`UltrafilterLeNhdsLimTheory.surjectiveEqRel`]; its mass is finite (≤ C: ranks of ⊤ converge, bounded by C); the
   rank of the class of (S_i) is the ultralimit of rank(S_i) [`subEqZeroAbsNonposIffGt`]. This is the
   `UltrafilterSubmoduleSystemProduct` structure.
2. [`subGt_of`] the case of uniformly bounded mass.
3. [`existsSubGtCls_of`] residue item 3 is a repackaging: the ultraproduct of mass-1 systems with the class map,
   lattice operations, map/comap, ⊤, ranks and ultralimits of tight sequences [nine ultraproduct lemmas], as a
   `LieFinrankCondition`.
Where it stops: `surjectiveEqRel` (182; 141 outside the core) = form the product with the ultralimit pseudo-metric
[`pre`, `preInProof_4`: completeness] and take its **metric (Kolmogorov) quotient** as a submodule system
[`MeasuredSubmoduleSystem.surjectiveEqRel`, 128 own: the quotient of a submodule system by a congruence,
`SubmoduleSystem.surjectiveIff`]. Classical (Łoś; metric ultraproducts as the quotient of the bounded product by the
null relation); pure bookkeeping in kind, but sizeable because the quotient of a *submodule system* (all powers ι at
once, map/comap/direct sums) has to be built by hand.

## 6. Erasing a split point and the Gram bound (ours `eraseBound_2_of`, `powBoundInProof_325_of`, `matrixLePow_8_of`)

**`eraseBound_2`.** N a finite set of points, z_v filtrations, (n, n') opposite splitting all z_v, z_a = n, and
(|N|−1)c = 1. Then |ξ(z)| ≤ Σ_{v≠a} |z_v ⊞ c n| (ξ = Frobenius-limit star).
1. u_v := 0 at a, z_v ⊞ c n elsewhere; all split by (n, n').
2. z_v = u_v ⊞ α_v n ⊞ β_v n' with (α_a, β_a) = (1, 0), (α_v, β_v) = (0, c) [x ⊞ cn ⊞ cn' = x for split x,
   `IdealIndRenameBindData.equivEqZero`].
3. [`powEqMatrix_6`] |ξ(u ⊞ αn ⊞ βn')|² = |ξ(u)|² + 2(Σα − Σβ)Σ⟨u_v, n⟩ + (Σα − Σβ)²|n|², and Σα − Σβ = 1 − (|N|−1)c = 0
   [`sumOne_of`, `sumErase_of`: Finset arithmetic, ours]; so |ξ(z)| = |ξ(u)|.
4. [`sumBound_5`] triangle inequality |ξ(u)| ≤ Σ|u_v|, and u_a = 0.
**`powBoundInProof_325`** (round 18 §6.4, now ours): give z_a an opposite after an extension d
[`existsExistsSubTriv` → ours], erase z_a (q = |N|−1, c = 1/q), |d z_v ⊞ d z_a/q|² = m + m/q² + 2t/q
[`powEqMatrix`, `matrixIdentity_2`, lax maps keep radii and the pairing with z_a], ξ does not shrink under d
[`smulContLe`]; so |ξ(z)|² ≤ q²(m + m/q² + 2t/q) = (q²+1)m + 2qt. **`matrixLePow_8`** = the case N = P¹(F_p), q = p.
Classical: the triangle inequality plus a parallelogram computation; all of its weight outside the core is the opposite
construction (flag 3).

## 7. Corrections to round 18

1. The "~500 outside the core" of `existsSub` is not the proof `ultrafilterLeAtTop_2` (1,136 "all own" meant: not
   shared with its siblings) but its 34 leaves: owning every proof layer moves 19 of 501.
2. Residue items 1 and 3 overlap: 197 of `existsSubGtCls`'s 198 outside the core are inside item 1
   (141 of them are `surjectiveEqRel`).
3. Residue item 4 (`eraseBound_2`, "170 own") is 6 outside the core: core material.
4. Baseline sizes with this round's tool: `powBoundInProof_565` 787 outside the core (round 18: 788),
   `algebraMapEqIsUnit` 1,082 (1,083); the difference of 1 comes from the closure tool (round 18's `#r18_out` vs this round's cached walk; not investigated).
5. Round 18's all-ours sizes (3,941; 4,236) are upper bounds (flag 4).

## 8. Ranked residue (smallest sub-lemmas; why)

1. **Ultraproduct existence** `UltrafilterLeNhdsLimTheory.surjectiveEqRel` (182; 141 outside the core): serves residue
   items 1 and 3. Below it: `MeasuredSubmoduleSystem.surjectiveEqRel` (128 own) = metric quotient of a submodule system
   by a congruence (`SubmoduleSystem.surjectiveIff`); `preInProof_4` (completeness of the ultraproduct pseudo-metric).
   Classical bookkeeping (Łoś / metric ultraproducts). Next: write `surjectiveEqRel_of` with the quotient as the leaf.
2. **The associated graded of a chain** (209 outside the core, 108 of it the definitions `grImpl`,
   `valueNonnegPolynomialLe`, `univTopIdentity`). Smallest pieces: `AppSubTheory.isComplInProof_3` (186 own: a
   complement compatible with every member of the chain induces a complement of the graded — standard for filtered
   modules, e.g. Bourbaki, Algèbre commutative III), `stepConditionIdentity_4` (213 own: the graded of a finite-step filtration along its own steps is the split
   filtration), private `distGe_3` (195 own: the graded map is no shorter than the transverse distance). Classical
   linear algebra of filtered objects; the weight is the definitions (flag 2). Lever: our own graded system (same
   steps, our field proofs) — a definitions refactor like round 17's jet filtration, not a new leaf.
3. Ultralimit facts (`tendstoGtDist`, `tendstoGtLim`, `limIdentity`, `appGt`, `subIdentityPowGt`; ~130 outside the core
   in all, overlapping): Łoś for closed conditions on tight sequences; already reused by round 18 §5.
4. The partner-side constructions (other agent this round).

No step of the opposite construction, the ultraproduct or the Gram bound needs a new source.
