# Step 7 round 13: `subLeGen` down to its statement vocabulary (0 beyond)

*Dec 30 2026. Lean: `own-abc/OwnAbc/S07R13Final/Final.lean` (5380 lines) + `audit-output.txt` in
/home/user/absolute-shtuka-extract (not committed). Written incrementally; the status block at the top is the latest.*

**Status (final for this round).** (a), (b), (c) done. `Final.lean` compiles with `lake env lean` (0 errors, no `sorry`,
no new axiom; full compile incl. audit 2 m 06 s). `#print axioms` on `subLeGen_r13_of`, `subLeGen_r13ab_deep`,
`subLeGen_r13_deep` (and `jointComp_of`, `supInfDir_of`, `convWD_of`, `cn13_of`, `denseFin13_of`): only `propext`,
`Classical.choice`, `Quot.sound`.

**Composite `subLeGen_r13_deep` (release leaves plugged in): closure 479, beyond the 479 vocabulary 0**
(`#r13_list`: `outside 0: []`). Round 12: 493 / 14; round 11: 596 / 117; release `subLeGen`: 824 / 345.
After (a), (b) only (round-12 tail): `subLeGen_r13ab_deep` 479 / 0 as well. The hypothesis-only chain
`subLeGen_r13_of`: closure 479 = its statement's vocabulary, 0 beyond, 0 release theorems cited directly.

| piece | round 12 | round 13 | Lean |
|---|---|---|---|
| `JointComp` (`measureIdentity_10`) | 1 outside (a leaf) | **0**: proved from `JointFinite`, `QuadUnique`, `JointQuad`, `RankMono`, `InfSupDir` | `jointComp_of`, `jointComp_r13` |
| the 13 definition artefacts of ⊞ / truncate / discretize | 13 (in statements of `DistMaxL`, `DiscDist`, `ConvComm`) | **0**: our definitions, chain restated | `conv13`, `ConvWD`, `convWD_of`, `trunc13`, `disc13`, `subLeGen_r13_of` |
| `SupInfDir` (`supLeSupLeftSupLeSupRightEq`) | 2 (shared with the 13) | **0**: from `RankAnti` | `supInfDir_of` |
| tail layers citing in-vocabulary release lemmas | 10 theorems, 2–8 cited each | **0 cited** (hypothesis-only) | `truncPi13_of` … `pullSplit13_of` |
| composite | 493 / 14 | **479 / 0** | `subLeGen_r13_deep` |

Measured leaf sizes (closure / beyond own vocabulary): `jointComp_imported` 73 / 13 → `jointComp_r13` 66 / 6 (against
the 479: 1 → 0); `supInfDir_imported` 13 → `supInfDir_r13` 12 (against the 479: 2 → 0); `convWD_r13` 16, 0 outside the 479.

## (a) `JointComp` = `L2Filtration.measureIdentity_10`

Notation: J(x, y) the joint rank measure on ℝ² (finite; quadrant values J([a,∞) × [b,∞)) = rk(x_a ⊓ y_b));
for a monotone φ with linear growth (`PrimesPminLogPminData φ`), comp φ x is the reparametrised filtration with
steps (comp φ x)_a = ⨆_{φ(s) ≥ a} x_s.

Claim: J(comp φ x, comp ψ y) = (φ × ψ)_* J(x, y).

1. [`QuadUnique`, in the vocabulary] Both sides are finite measures on ℝ² (the push-forward of a finite measure is
   finite), so it suffices to compare them on the quadrants Q(a, b) = [a,∞) × [b,∞).
2. [`map_measureReal_apply`] (φ × ψ)_* J(x, y)(Q(a, b)) = J(x, y)(U × V) with U = {s : φ(s) ≥ a},
   V = {t : ψ(t) ≥ b}. Since φ, ψ are monotone, U and V are **upper sets** of ℝ.
3. [`UIdx`, `uPt`, `upper_cover`, `mem_upper_iff`; Mathlib only] Every upper set U ⊆ ℝ is a countable union of rays:
   U = ⋃_{u ∈ I(U)} [u, ∞), where I(U) = (U ∩ ℚ) ∪ {min U if it exists}. (If s ∈ U is not the least element of U, some
   u ∈ U lies below s and a rational between u and s is in U.) The index set is countable (the least element is unique).
4. Hence U × V = ⋃_{(u, v) ∈ I(U) × I(V)} Q(u, v), a countable union of quadrants, and by round 11's
   `real_ctblUnion` (inclusion–exclusion + monotone limits, from `JointFinite`, `JointQuad`, `RankMono`)
   J(x, y)(U × V) = rk ⨆_{(u, v)} (x_u ⊓ y_v).
5. [`iSup_inf_iSup_of`, from `InfSupDir`] The families u ↦ x_u, v ↦ y_v are directed (x, y antitone), so
   ⨆_{(u,v)} x_u ⊓ y_v = (⨆_u x_u) ⊓ (⨆_v y_v).
6. [`upper_sup`] ⨆_{u ∈ I(U)} x_u = ⨆_{s ∈ U} x_s = (comp φ x)_a (by 3 and antitonicity), likewise for y. So both
   measures agree on Q(a, b): rk((comp φ x)_a ⊓ (comp ψ y)_b). ∎

Lean: `jointComp_of (jf : JointFinite L) (qu : QuadUnique L) (jq : JointQuad L) (rm : RankMono L) (isd : InfSupDir L) :
JointComp L` — the five hypotheses are round-11 leaves, each 0 outside the vocabulary.
Classical source: a finite Borel measure on ℝ² is determined by its two-dimensional distribution function
(π–λ / Dynkin uniqueness; Billingsley, *Probability and Measure*, Thm 3.3 and §12 "measures in ℝᵏ"); the
distribution function of a monotone image is the composed one (P(φ(X) ≥ a) = P(X ∈ φ⁻¹[a, ∞)) with φ⁻¹[a, ∞) an
interval — the quantile-transform identity, Billingsley §14).

## (b) Our ⊞, truncation, discretisation; the chain restated

**Why this was needed.** The 13 names are the well-definedness proofs (`IsL2Filtration` of the step function) inside the
release definitions `convolution` (`iioGt` → `LimTendstoAtTopAntiData.add`, `directedGtStep`, `stepEqIio_3`,
`stepGt_8/10`, `supLeSupLeftSupLeSupRightEq`, `relLeENNReal`), `truncate` (`stepGt_6`) and `discretize` (`stepGt_17`).
Any statement that mentions these operations has them in its closure.

Plain math and Lean:

1. **Truncation and discretisation are reparametrisations** (round 11: `trunc_comp`, `disc_comp`). Our definitions
   `trunc13 A x := comp clamp_A x`, `disc13 δ θ x := comp (θ + δ⌊(· − θ)/δ⌋) x`; their well-definedness is `comp`'s
   (`cellGt`, inside the vocabulary) plus our `clampData`, `floorData` (Mathlib only). Agreement with the release
   operations: `trunc13_eq`, `disc13_eq` (these two cite the release definitions and are not used by the chain).
   `DistMaxL13`, `DiscDist13` are the round-9/11 statements for them; `distMaxL13_of`, `discDist13_of` from `DistComp`.
2. **Density** [`denseFin13_of`]: truncate first, then discretise: d(x, disc(trunc_n x)) ≤ d(x, trunc_n x) + δ√rk.
   Finite range [`discTrunc_fin_of`]: disc ∘ trunc = comp (floor ∘ clamp) (`comp_comp_step`: comp φ (comp ψ x) has steps
   ⨆_{φ(ψ c) ≥ a} x_c), and a reparametrisation by a finite-range function has finitely many steps (`finRange_of`: the
   step at a depends only on {t ∈ range χ : t ≥ a}).
3. **The jet-limit layer without a truncation operator**: round 8's `TruncData` named `truncate` in its statement; it is
   replaced by `TruncSeq M` ("every datum is a limit of data with steps in [−n, n]"), and `famQLim13_of`,
   `subLeGen_deep13_of`, `subLeGen_core13_of` are rounds 8/9's proofs verbatim with it. `truncSeq_of` supplies it from
   `trunc13` (`truncLow13_of`: steps ⊤ below −R, ⊥ above R, structure fields only).
4. **Our ⊞** [`ConvWD`, `conv13`, `convWD_of`]. Same step function c ↦ Z(c) = ⨅_{c' < c} ⨆_a x_a ⊓ y_{c'−a}; the
   well-definedness is a class `ConvWD L` and our proof `convWD_of (isd : InfSupDir L) (sid : SupInfDir L)`:
   - antitone and left-continuous: Z is a regularised infimum (between any c' < c there is a b);
   - sandwich (`reg_ge`, `reg_le`): x_{c/2} ⊓ y_{c/2} ≤ Z(c) ≤ x_{c'/2} ⊔ y_{c'/2} for every c' < c (split a ≥ c'/2 or not);
   - Z → ⊤ at −∞: x_b = ⨆_e x_b ⊓ y_e (`InfSupDir`, y directed) and each x_b ⊓ y_e ≤ Z(2 min(b, e));
     Z → ⊥ at +∞: x_b = ⨅_e x_b ⊔ y_e (`SupInfDir`) and Z(2 max(b,e) + 1) ≤ x_b ⊔ y_e;
   - integrability: 0 ≤ a·rk Z(a) ≤ a·rk x_{a/4} + a·rk y_{a/4} on a > 0 and
     0 ≤ |a|(rk⊤ − rk Z(a)) ≤ |a|(rk⊤ − rk x_{a/2}) + |a|(rk⊤ − rk y_{a/2}) on a < 0 (modularity: rk(u ⊓ v) ≥ rk u + rk v − rk⊤),
     dominated by rescalings of x's and y's own integrands (`intOn_scale`: Lebesgue measure is scale-invariant).
   `conv13_eq : conv13 x y = convolution x y := rfl` (agreement; not used by the chain).
5. **`SupInfDir` from `RankAnti`** [`supInfDir_of`] (replaces `supLeSupLeftSupLeSupRightEq`, which round 12 could not
   move): b ⊔ ⨅ aᵢ ≤ ⨅ (b ⊔ aᵢ) always; for equality compare ranks. Index the directed family by finsets s ↦ inf_s a
   (antitone), then rk(b ⊔ inf_s a) = rk b + rk(inf_s a) − rk(b ⊓ inf_s a), and the three rank sequences converge by
   `RankAnti` to rk(⨅ (b ⊔ aᵢ)), rk(⨅ aᵢ), rk(b ⊓ ⨅ aᵢ) (directedness identifies the finset infima with the plain ones).
   So both sides have the same rank, and the rank is strictly monotone (class field `strict`). Classical: continuity
   of a modular rank function along chains ⇒ upper continuity of the lattice (von Neumann, *Continuous geometry*, I.§1).
6. **The CN chain for `conv13`**: `MomConv13`, `MomConvSq13`, `ConvComm13`, `SuperFin13`, `DegBound13`, `JointConv13`
   and the theorems `tPoint13_*`, `cn13_of`, `superFin13_of`, `conv13_step_fin`, `step_conv13`, `degBound13_of`,
   `momConv13_of`, `momConvSq13_of`, `conv13_step_diag`, `convComm13_of`, `jointConv13_of` are rounds 10/11's proofs
   with `convolution` replaced by `conv13` (they only ever used the step formula, by `change`); they compiled unchanged.
7. `subLeGen_r13_of`: round 12's `subLeGen_r12_of` with these; its hypotheses lose `DistMaxL`, `DiscDist`, `ConvComm`,
   `SupInfDir`, `JointComp` and gain `JointDiag`, `RankUniv`, `RankFinite` (all 0 outside the vocabulary).

**Honest measurement** (asked for in the brief): yes, the count drops, from 14 to 0. The well-definedness proofs of our
definitions (`convWD_of`, `clampData`, `floorData`) are ours and cite 0 release theorems; `comp`'s own proof (`cellGt`)
is inside the 479. Nothing was hidden behind a hypothesis: `ConvWD` is discharged in the composite by `convWD_of` from
`InfSupDir` (release leaf, 0 outside) and `supInfDir_of rankAnti_imported`.

## (c) The round-12 tail replacements as hypothesis-only layers

Our membership/lattice API, each from definitions + Mathlib (0 cited): `sub_ext_of` (`aEqB`), `mem_comap_of`
(`submoduleSystemIffArithmeticAction`), `mem_map_of` (`specIffTop`), `mem_bot_of` (`subIff_3`), `mem_inf_of` (`iffIff`),
`gc_of` (`galoisConnectionSub_2`; gives `monoIdentity`, `monotoneSetoid`, `l_iSup`), `rank_bot_of` (the class field
`val_bot`), `mem_iInf_of` (`iffIInfLeOfFinite`), `mem_pi_of` (`submoduleSystemIff`), `mem_comap_sel_of`
(`comapSubmoduleIff_2`), `mem_piSub_of` (`iffEquivIdentity`); `map_map_of` (round 12) for `hIdentity`.
New hypothesis leaves (Prop + `_imported`), each 0 outside the vocabulary:
`RankNull` (`rank_eq_rank_map_add_rank_inf_ker`), `PolyMulComp` (`eIdentity_2`), `SatMulLe`
(`eqZeroOrPosSubsingletonLe` ∘ `IsSaturated.mul`), `SelRank` (`comapSubmoduleSel`), `PiSum` (`submoduleSystemEqSum`),
`CofVal` (`cofiniteEq`), `GLBLim` (`isGLBInProof`), `CofMeet` (`tendstoGtCofinite`), `FinDegMeet`
(`HasFiniteDegree.degreeOfLeN`); `comapSubmoduleEqSub` is replaced by the existing chain leaf `ProjFormula`.

| round 12 (cited, strict count) | round 13 (0 cited) | hypotheses |
|---|---|---|
| `truncPi_of` (3) | `truncPi13_of` | none |
| `shiftPi_of` (4) | `shiftPi13_of` | none |
| `mulRank_of` (5) | `mulRank13_of` | `RankNull` |
| `jetMono_of` (2) | `jetMono13_of` | none |
| `stdMono_of` (5), `stdMulInto_of` (6) | `stdMono13_of`, `stdMulInto13_of` | `PolyMulComp`, `SatMulLe` |
| `stdTrunc_of` (2) | `stdTrunc13_of` | none |
| `kerSplit_of` (7) | `kerSplit13_of` | `RankNull`, `ProjFormula` |
| `genLattice_of` (4) | `genLattice13_of` | `CofVal`, `GLBLim`, `CofMeet`, `FinDegMeet` |
| `pullSplit_of` (8) | `pullSplit13_of` | `SelRank`, `PiSum` |

**Correction to round 12's audit.** `#r12_direct` skipped every name containing `_eq_` (meant for equation lemmas),
which also hid genuine lemmas: `mulRank_of` and `kerSplit_of` cite `rank_eq_rank_map_add_rank_inf_ker` (5 and 7 cited,
not 4 and 6). `Final.lean` adds `#r13_direct2`, which skips only `.eq_<n>`/`.eq_def`, projections, instances and internal
names. Under it, all 80 round-13 declarations and the whole chain `subLeGen_r13_of` (which walks into every round-8–12
lemma it uses) cite 0 release theorems. (One fix was needed during the audit: `rw [piSubspace]` cites the generated
equation lemma `piSubspace.eq_1`, which counted as 1 outside; replaced by unification.)

## Final composite and what is left

`subLeGen_r13_deep` = `compat_r13` = `subLeGen_r13_of` + (c) layers + 42 release leaves: **479 / 0**.
**Nothing beyond the vocabulary is left to move.** What remains imported are 42 leaves *inside* the vocabulary
(`#r13_beyond`: each "outside vocabulary 0"):
- Frobenius pull: `PullFin`, `PullFib`, `PullBnd`, `PullLen`, `PullRank`;
- jets: `JetFilt`, `RankMapLe`, `SupVal`, `HilbSlope`, `MapLeIff`, `EqOfLeRank`, `TruncNullity`, `ProjFormula`,
  `ComapMono`, `RankZero`, `PiRank`;
- L² cone and joint measure: `SqIntL`, `MomDist`, `MomZero`, `MomDil`, `DistJoint`, `JointDiag`, `RankUniv`,
  `RankFinite`, `JointFinite`, `JointQuad`, `QuadUnique`, `MomFst`, `MomSnd`, `JointL2`;
- continuity of the rank: `InfSupDir`, `RankMono`, `RankAnti`;
- new in (c): `RankNull`, `PolyMulComp`, `SatMulLe`, `SelRank`, `PiSum`, `CofVal`, `GLBLim`, `CofMeet`, `FinDegMeet`.
"Inside the vocabulary" means the release proves them on the way to *defining* the objects in `subLeGen`'s statement
(e.g. the joint rank measure is defined by choice from `exists_jointRankMeasure`, so `JointQuad`, `JointFinite` are its
defining property; the metric on L² filtrations is defined so that `MomDist`/`DistJoint` hold). They can be reproved
for leaf-count, not for the beyond-vocabulary count, which is already 0. Cheapest next ones: `SelRank`, `RankMapLe`
and probably `TruncNullity` from `RankNull` (bookkeeping), `PolyMulComp` from Mathlib's coefficient formula for
products (bookkeeping), `PiSum` from the release `rel` additivity (definition-level). The deepest are the joint-measure
construction (`JointQuad`/`QuadUnique`: existence of a 2-D Lebesgue–Stieltjes measure from a rank distribution
function) and `DistJoint`/`MomDist` (the L² metric as a second moment).

Files: `own-abc/OwnAbc/S07R13Final/Final.lean` (lines 1–4271 = round 12 renamed, minus its audit sections; then
(a), (b), (c), composites, audit, sizes) and `audit-output.txt` (full compile output).
