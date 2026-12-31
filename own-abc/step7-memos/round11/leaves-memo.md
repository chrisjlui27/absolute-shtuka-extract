# Step 7 round 11: the leaves of `subLeGen_r10_of` (Choquet/grid `DegBound`, apartment identities, …)

*Dec 30 2026. Lean: `own-abc/OwnAbc/S07R11Leaves/Leaves.lean` in /home/user/absolute-shtuka-extract (not committed).
Written incrementally; status at the top is the latest.*

**Status (final for this round; (a), (b) done, (c) partly done; all measured).** `Leaves.lean` compiles
(`lake env lean`, 0 errors, ~5 min with measurements; output saved as `audit-output.txt` next to it), no sorry, no new
axiom (propext / Classical.choice / Quot.sound); every new ours-theorem has 0 release theorems beyond its statement's
vocabulary and 0 cited directly.

**What changed the picture:** both round-10 leaves (a) `DegBound` (58 / 34 own) and (b) the apartment identities
(42–43) are now ours *down to leaves that lie entirely inside the vocabulary* (own part 0): the Choquet/Birkhoff/greedy
combinatorics is Mathlib-level and was proved outright; the only non-combinatorial inputs are continuity of the rank
along chains (`SupInfDir`, `InfSupDir`, `RankMono`, `RankAnti`) and the defining quadrant property and uniqueness of
the joint rank measure — all already reached by the vocabulary of ⊞ and of the joint measure. Nothing non-classical.
In (c), the functional-calculus leaves (`DistMaxL`, `DiscDist`) are one formula (`DistComp`: distance to a monotone
reparametrisation), and `ChartSat` needs no inverse matrices at all (release went through `det Sym^e g ≠ 0`).

| measured (closures w/o projections) | before (round 10) | now (round 11) |
|---|---|---|
| **`subLeGen`** closure / beyond the 479 vocabulary | 705 / 226 (release 824 / 345) | **596 / 117** (`subLeGen_r11_deep`) |
| r10 composite minus r11 composite (outside 479) | — | 109 removed, 0 added |
| `subLeGen_r11_of` (all leaves as hypotheses) | `subLeGen_r10_of` 0 beyond | closure 492 = vocabulary, 0 beyond |
| `DegBound` outside 479 (`degBoundInProof_2` beyond its own vocabulary) | 58 (49) | 9 (0), all ⊞-vocabulary; own 0 |
| `SuperFin` (`measureIntegrableBound`) outside 479 | 75 (release 79) | 29 (`superFin_r11`) |
| `MomConv` / `MomConvSq` outside 479 | 42 / 43 | 9 / 9 (`momConv_r11`), own 0 |
| `JointConv` (`evalIffEqMeasure`) outside 479 | 41 | 9 (`jointConv_r11`) |
| `ConvComm` (`convolution_comm`) outside 479 | 11 | 0 (`convComm_of`, definitional) |
| `DistMaxL` / `DiscDist` / `DistComp` outside 479 | 24 / 16 / 7 | 10 / 3 / 1 |
| `PairStep` / `JetStepInt` outside 479 | 30 / 30 | 17 / 17 (= `StepForm`) |
| `ChartSat` (`famGtComapSubmodule_2`) outside 479 | 26 | 2 (`chartSat_r11`) |

## (a) `DegBound` = `L2Filtration.degBoundInProof_2` (round 10: 58 closure / 34 own)

Plain math (L a `CompleteRankLattice`; x, y finite-range L² filtrations; deg : L → ℝ supermodular, deg ⊥ = 0):

1. [`chain_of_fin`, ours from the structure fields; release `strictMonoEqUniv` ← `strictMonoEqStep`] A finite-range
   filtration has jump points β₀ < … < βₙ with x_{β₀} = ⊤ and every non-⊥ value x_a equal to x_{βᵢ} for some βᵢ ≥ a
   (βᵢ = sup{b : x_b ≥ x_a}, attained by left continuity `x.left`; `lastAt_spec`, `top_of_fin`).
2. [`grid`, `grid_le`, `grid_union`, `grid_top`] For D ⊆ grid {0..n}×{0..m}: F(D) = ⨆_{(i,j)∈D} x_{βᵢ} ⊓ y_{γⱼ};
   F(D ∪ E) = F D ⊔ F E, F(grid) = ⊤.
3. **Birkhoff** [`twoChain_inf`, Mathlib only, any modular lattice with ⊥ and two antitone chains over linear orders;
   release `LatticeInfCommTheory.supIdentity_12` = `supIdentity_5`]: (⨆_s rect) ⊓ (⨆_t rect) = ⨆_{s×t} rect(p ∨ q).
   Proof: induction on |s|+|t|; meeting with x_a moves s to first coordinates ≥ a (`sup_inf_left_le`: modular law
   against the lowest rectangle below a); then the two least-first-coordinate rectangles are comparable and the smaller
   is removed (`inf_le_of_erase`, modular law). Hence F(D ∩ E) = F D ⊓ F E on up-sets [`grid_inter`; release
   `framePreIdentity_10`]. Modularity of L from the rank [`rk_modular`, class fields; release `isModularLatticeInProof`].
4. Level sets [`step_x`, `step_y`, `step_conv`; release `stepEqFramePre_4/2/3`]: x_a, y_b, (x ⊞ y)_c are F of the level
   sets of β∘π₁, γ∘π₂, β∘π₁ + γ∘π₂. For ⊞ this needs the step formula at finite range
   [`conv_step_fin`; release `stepIdentity_44`]: (x ⊞ y)_c = ⨆ᵢ x_{βᵢ} ⊓ y_{c−βᵢ}, i.e. the ⨅_{c'<c} regularisation
   in the definition of ⊞ can be dropped. Only non-bookkeeping input: **finite joins commute with directed meets**
   [`SupInfDir` = `CompleteRankLattice.supLeSupLeftSupLeSupRightEq`, continuity of the rank along chains], used through
   `iInf_sup_le`, `iInf_finsetSup_le`, and left continuity of y.
5. [`intDeg_choq`; release `degIdentity_13`] integratedDegree deg z = ∫ (g{f ≥ a} − [a ≤ 0] g(grid)) da = the Choquet
   integral of f for the capacity g = deg ∘ F (integrability: g agrees with an additive set function along the chain of
   level sets of any f, `levelAdd_exists`; split ℝ = (0,∞) ⊔ (−∞,0]).
6. **Choquet superadditivity** [`choquet_super`, Mathlib only; release `univFilterBound`; Choquet 1953, Schmeidler 1986,
   Denneberg Prop. 6.3]: for g supermodular on up-sets with g ∅ = 0 and monotone f, f' with f + f' strictly monotone,
   ∫ choq g f + ∫ choq g f' ≤ ∫ choq g (f + f'). Proof: the greedy vector m along the level sets of f + f' (marginals
   g(P ∪ {a}) − g(P), adding points of least value) is in the core: g D ≤ Σ_D m on every up-set D [`greedy_core`;
   release `sumBound_119`; Shapley 1971, Edmonds 1970], with equality on the level sets of f + f' [`LevelAdd`]. So
   ∫choq g u ≤ Σ mᵢ uᵢ for every monotone u (pointwise in a, then ∫ ker s = s, `ker_integral`), with equality at f + f'.
7. [`degBound_of`] 1–6 give `DegBound` from `SupInfDir` alone.

**Lean names (section `R11Leaves` of `Leaves.lean`).** Mathlib only: `rect`, `rect_anti`, `rect_inf`, `sup_inf_left_le`,
`inf_le_of_erase`, `TwoChainLe`, `twoChainLe_step`, `twoChainLe_all`, `twoChain_inf`; `LevelAdd`, `LevelAdd.total`,
`LevelAdd.cons`, `levelAdd_exists`, `greedy_core`, `ker`, `ker_eq`, `ker_integrable`, `ker_integral`, `choq`,
`choq_add_eq`, `choq_add_integrable`, `choq_add_integral`, `LevelAdd.choq_eq`, `choq_integrable`, `choquet_super`.
Grid (class/structure fields + `SupInfDir`): `rk_modular`, `Chain`, `lastAt`, `lastAt_spec`, `top_of_fin`,
`chain_of_fin`, `grid`, `grid_le`, `grid_union`, `grid_inter`, `grid_top`, `step_x`, `step_y`, `SupInfDir`,
`iInf_sup_le`, `iInf_finsetSup_le`, `conv_step_fin`, `step_conv`, `intDeg_choq`, `degBound_of`.

**Measured.** `degBound_of`: closure 35 = its vocabulary, 0 beyond. Plugged (`degBound_r11` = `degBound_of
supInfDir_imported`): 35 closure, 9 outside the 479 (the ⊞/integrated-degree vocabulary, shared with other leaves;
own 0). Release `degBoundInProof_2`: 84 closure, 49 beyond its vocabulary. The sole leaf `SupInfDir` (release
`CompleteRankLattice.supLeSupLeftSupLeSupRightEq`): closure 13, outside 479: 2, own outside the other leaves of
`subLeGen_r11_deep`: **0** (it is already in the vocabulary of ⊞: the definition of ⊞ needs it to be an L² filtration).

Classical sources: Birkhoff, *Lattice Theory* (two chains in a modular lattice generate a distributive sublattice);
Choquet, *Theory of capacities* (1953); Schmeidler, *Integral representation without additivity* (1986); Denneberg,
*Non-additive measure and integral* (1994), Prop. 6.3; Shapley, *Cores of convex games* (1971); Edmonds, *Submodular
functions, matroids and certain polyhedra* (1970).

## (b) The apartment identities `MomConv` / `MomConvSq` (round 10: 42 / 43 outside, shared)

Plain math (J(x,y) = joint rank measure: J(Ici a × Ici b) = rk(x_a ⊓ y_b)):

1. [`momQuad_of`; release `measureEqAdd_2`] ∫(α p₁² + β p₂² + γ p₁p₂) dJ(x,y) = α|x|² + β|y|² + γ⟨x,y⟩ (marginal
   second moments `MomFst`/`MomSnd`, square integrability `JointL2`).
2. [`momConv_of`, `momConvSq_of`; release `addIdentity_498/579`] With **`JointConv`**: J(x, x ⊞ y) = (p₁, p₁+p₂)_*J(x,y):
   ⟨x, x ⊞ y⟩ = ∫p₁(p₁+p₂) dJ(x,y) = |x|² + ⟨x,y⟩ and |x ⊞ y|² = ∫p₂² dJ(x, x⊞y) = ∫(p₁+p₂)² dJ(x,y). Inside the common
   apartment ⊞ is vector addition.
3. [`jointConv_of`; release `evalIffEqMeasure`] Both sides are finite measures on ℝ²; compare on quadrants (`QuadUnique`,
   release `L2Filtration.measureIdentity`). The preimage of Ici a × Ici c under (p₁, p₁+p₂) is
   ⋂_{c'<c} {p₁ ≥ a, p₁+p₂ > c'}; by [`conv_step_diag`; release `stepEqIio_4`] (x ⊞ y)_c = ⨅_{c'<c} H(c') with the
   half-plane element H(c') = ⨆_{q∈ℚ², q₁+q₂>c'} x_{q₁} ⊓ y_{q₂} (`diagSup`; rational approximation `rat_below`);
   then monotone limits on both sides (measure continuity; rank continuity `RankAnti`).
4. [`quadDiag_of`; release `realEqStep_5`] J{p₁ ≥ a, p₁+p₂ > c} = rk(x_a ⊓ H(c)): {p₁ ≥ a} and {p₁+p₂ > c} are countable
   unions of quadrants; finite unions by inclusion–exclusion against modularity of rk, the meets of quadrant elements
   being computed by **Birkhoff** again (`corner_inf_sup` = `twoChain_inf` with one singleton; `real_finUnion`, release
   `realEqSup`); countable unions by monotone limits (`real_ctblUnion`, `RankMono`); the intersection of two countable
   unions by inclusion–exclusion (`real_ctblInter`); x_a = ⨆_n x_a ⊓ y_{−n} (`InfSupDir`).
5. [`convComm_of`; release `convolution_comm`, 11 outside] x ⊞ y = y ⊞ x by reindexing a ↦ c − a (definitional,
   `step_inj` = structure eta).

Leaves (all release theorems, all inside the vocabulary, own outside the other leaves 0): `JointFinite`
(`instIsFiniteMeasureProdRealJointRankMeasure`), `JointQuad` (`jointRankMeasure_Ici_prod_Ici`), `QuadUnique`
(`L2Filtration.measureIdentity`), `RankMono`/`RankAnti` (`CompleteRankLattice.tendstoGtAtTop_7/_6`), `InfSupDir`
(`infLeInfLeftRelBoundEq`), `MomFst`/`MomSnd` (`measureIdentity_33/_35`), `JointL2` (`memLpGtMeasure`, `_2`).
Measured: `momConv_of`/`momConvSq_of`/`jointConv_of` closure 66 = vocabulary, `quadDiag_of` 46 = vocabulary (0 beyond);
plugged `momConv_r11` 93 closure, 9 outside the 479 (release `addIdentity_498`: 129 / 42); one layer only
(`momConv_r11a`, release `evalIffEqMeasure` kept): 41 outside — i.e. the whole apartment block was `evalIffEqMeasure`.

Classical reading: the joint rank measure of two filtrations is their common apartment (Bruhat–Tits: any two
filtrations are split by a common basis); ⊞ is addition of weights in that apartment. The proof here is the
measure-theoretic form: quadrant values + π-λ uniqueness, inclusion–exclusion through Birkhoff distributivity.

## (c) Functional calculus, the L² step integral, the GL₂ chart (partly done)

### (c1) `DistMaxL`, `DiscDist` from one formula `DistComp` (round 10: 24 / 16 outside)

Plain math (x an L² filtration, rank measure μ_x; φ monotone with |φ(a) − a| bounded, `PrimesPminLogPminData`;
comp φ x the reparametrised filtration, (comp φ x)_a = ⨆_{φ(b) ≥ a} x_b):

1. [`distComp_of`; release `distEqIntegral` ← `dist_sq_eq_integral_sq_sub`, `measureIdentity_10/_12`]
   **dist(x, comp φ x)² = ∫ (a − φ a)² dμ_x.** Proof: x = comp id x (`comp_id`, structure fields); the distance is the
   ∫(p₁ − p₂)² of the joint measure (`DistJoint`); joint measures of reparametrisations are push-forwards
   (`JointComp`), and J(x, x) is the diagonal (`JointDiag`). Classical: the quantile coupling / monotone rearrangement —
   two reparametrisations of one filtration are co-monotone, so their joint law is the push-forward of one law.
2. [`trunc_comp`, `clampData`; release `maxGt_4` ...] truncation at ±A is comp of the clamp max(−A, min(A, ·));
   [`disc_comp`, `floorData`, `floor_gap`] discretisation with mesh δ and offset θ is comp of
   a ↦ θ + δ⌊(a − θ)/δ⌋, which moves every point by at most δ.
3. [`distMaxL_of`] gives `DistMaxL`: dist(x, x_A)² = ∫ (a − clamp a)² dμ_x = ∫ max(|a| − A, 0)² dμ_x (`clamp_sq`).
   [`discDist_of`, with `RankUniv` (μ_x(ℝ) = rk ⊤), `RankFinite`; `le_of_sq_integral`] gives `DiscDist`:
   dist(x, disc x)² ≤ δ² rk ⊤.

Leaves: `DistJoint` (0 outside), `JointComp` (1 outside, own 1: release `measureIdentity_10`), `JointDiag`,
`RankUniv`, `RankFinite` (0 outside). Measured: `distComp_r11` 1 outside (release 7), `distMaxL_r11` 10 (24; the 9
remaining are the definitional well-definedness lemmas of `truncate`, reached because `DistMaxL` is stated with it),
`discDist_r11` 3 (16). The layered versions `*_r11a` keep the release `DistComp`: 16 / 9.

### (c2) `PairStep`, `JetStepInt` (round 10: 30 / 30 outside)

1. [`cone_eq_mom_of`] conePairing x y = (|x|² + |y|² − d(x,y)²)/2 = mixedMoment x y (from `MomDist`, `MomZero`,
   polarisation; release `stepIdentity_3` went through `integrableEqStep` and matrix identities).
2. [`pairStep_of`] On each jet lattice M.Sub(Fin q), the pairing with a constant-subspace filtration is the
   step integral: `PairStep` from `StepForm` (layer-cake formula ⟨x, S⟩ = ∫ rk(x_a ⊓ S) …).
3. [`jetStepInt_of`] the diagonal jet a ↦ ⊓ᵢ z_{a−i} is an L² filtration (`JetFilt`, 0 outside: it is
   `subInProof_25 z q`), so its integrability is the first half of `StepForm` for it.

Measured: `pairStep_r11` 254 / 17 outside (was 30), `jetStepInt_r11` 191 / 17 (was 30). The 17 are `StepForm`
(17 outside, own 1) — the layer-cake identity is now the whole residue here.

### (c3) `ChartSat` = `ComapEqTruncTheory.famGtComapSubmodule_2` (round 10: 26 outside)

Plain math: 𝔟 a saturated graded family of subspaces of K[X]_e (e ≥ 0), g ∈ GL₂(K), g^*𝔟 its pull-back
(𝔟_e comap Sym^e g). Saturation: comap of 𝔟_{e+1} along multiplication by a nonzero linear form αX + β is 𝔟_e.
1. [`SymInter`; release `ValCastSuccValSuccTheory.addIdentity_104`] Sym^{e+1}g · (αX+β) = (α'X+β') · Sym^e g with
   (α', β') = (α, β)g.
2. [`chartSat_of`] Hence comap of (g^*𝔟)_{e+1} along αX+β = comap of 𝔟_{e+1} along (α'X+β') then Sym^e g
   (`ComapComp`: comaps compose) = (g^*𝔟)_e by saturation of 𝔟, since (α', β') ≠ 0 as g is invertible
   (vecMul with an invertible matrix is injective). **No inverse of Sym^e g and no det Sym^e g ≠ 0 are needed**;
   the release route (`comapSubmoduleEqMatrix` 30 ← `matrixNeZero_2` 16, `matrixIdentity_708` 17;
   `IsSaturated.algebraMapInProof_7` 37) built the inverse matrix. Classical: GL₂ acts on Sym^• K² as an algebra
   automorphism of K[X,Y]; saturation is a property of the ideal-like family, so it is GL₂-invariant.

Measured: `chartSat_r11` closure 10, 2 outside (release 43 / 26). `SymInter` 8 closure, 2 outside, own 0;
`ComapComp` 2, 0 outside.

### Where it stops (ranked residue of `subLeGen_r11_deep`, 117 beyond the 479 vocabulary)

Leaves still release (outside 479 / own outside the vocabulary and the other leaves), from `audit-output.txt`:
`PullJetLe` 35 / 13 · `ChartRkPieces` 18 / 2 · `DegForm` 18 / 3 · `StepForm` 17 / 1 · `OneStepPair` 15 / 6 ·
`Scale` 13 / 9 · `KerSplit` 7 / 2 · `StdMulInto` 6 / 2 · `StdTrunc` 5 / 2 · `SatDiv` 4 / 4 · `TruncPi` 3 / 2 ·
`StdMono` 3 / 0 · `MulRank` 3 / 0 · `PullSplit`, `MeetLe`, `GenLattice`, `SupInfDir`, `ToZeroDet` 2 each · `LenSum`,
`ShiftPi`, `JetMono`, `JointComp` 1 each. Plus the ⊞/`truncate`/`discretize` well-definedness lemmas (kept as
hypotheses `ConvComm`, `DistMaxL`, `DiscDist` of `subLeGen_r11_of`, because dropping them from the statement makes
`iioGt`, `stepGt_6/17` count as beyond vocabulary — a measurement artefact, not mathematics).

Next targets, in order of payoff: (i) `PullJetLe` (35; its release proof cites `chartImpl` → `famGtComapSubmodule_2`
again, `comapSubmoduleEqMatrix`, `matrixNeZero_4`, `pullBound`, `truncEqCoeff`, `matrixLeS`): replacing `chartImpl` by
`chartSat_of` and the inverse-matrix lemma by `Sym(gγ) = Sym γ · Sym g` (`matrixIdentity_16`) + `Sym 1 = 1`
(`matrixEqOne_3`) should remove most of it — the same "no inverses needed" observation as (c3); (ii) `ChartRkPieces`
(same GL₂ block: `subInfBotEq`, `comapSubmoduleEqBot_2`, `matrixNeZero_2`, `comapSubmoduleEqA_2`); (iii) the layer-cake
pair `DegForm` / `StepForm` (one Fubini/Tonelli argument on the rank measure); (iv) `OneStepPair`, `Scale` (grinding).
Not attempted this round: (i)–(iv).

Files: `own-abc/OwnAbc/S07R11Leaves/Leaves.lean`, `own-abc/OwnAbc/S07R11Leaves/audit-output.txt` (not committed).
