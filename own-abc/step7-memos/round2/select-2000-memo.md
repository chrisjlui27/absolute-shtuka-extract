# Step 7, round 2: pieces 3 (choice of q and p) and 5 (base estimates at 2000)

*Dec 29 2026. Lean: `own-abc/OwnAbc/S07R2Select/` (ChoiceP, AtomP, Liouville, CleanQ, Base, Derive; Measure, Measure2 audits only). Lean 4.34.1, no sorry, axioms
propext / Classical.choice / Quot.sound only. Sizes are "release theorems beyond the statement's vocabulary"
(`#audit_proof`), as in round 1. Raw audit runs: `choice-run1.txt`, `atom-run1.txt`, `liou-run1.txt`,
`base-run1.txt`; combined in `audit-output.txt`.*

*(Written incrementally; a previous agent wrote the Lean files and was cut off before compiling AtomP/Base and
before writing this memo. Every row below marked "compiled" was compiled in this session or its saved run.)*

## Status table

All rows compiled in this session or its saved runs; "ours" = 0 release theorems beyond the statement's vocabulary.

| piece | before (round 1) | now | Lean | what is left (beyond vocab.) |
|---|---|---|---|---|
| 3c formula induction `HasFDerivAtFderivCondition.eval` | imported, 1,610 | **ours** `Choice.eval_of` | ChoiceP.lean | `JoinInputs`: (C1)/(I1) `atomExpExpNonpos` 473, (D6) `summableGtLog_3` 15, sublattice closure |
| 3c choice of p `zModMembership_8` | imported, 1,993 | **ours** `Choice.choiceP_of` | ChoiceP.lean | `JoinInputs` + (I2) + (I3) |
| 3d (I2) atom closeness `levelInProof_8` | inside 1,993 (1,986) | **ours** `Atom.atomClose_of` | AtomP.lean | (G) Gaussian step lemma `stepLevelLam` 895; (L) level condition of `g_x·rep` 1,630 (level-condition calculus = bundle `leRflHyPrimes`) |
| 3d (I3) uniform frame `levelInProof_3` | inside 1,993 (1,618) | **ours** `Atom.frame_of` | AtomP.lean | (E) equidistribution `oneLePowPos` **180**; `cardBound_13` 8 |
| 3b Liouville 7.4.1 `logLeLevel` | imported, 1,493 | **ours** `logLeLevel_of` | Liouville.lean | (L1) `finSummableHSClosed` 511, (L2) `hnPolynomialLog` 444, (L3) `degLogAct` 113, cone P1 22 / P2 74 / P3 19 / `oneBound_3` 18 |
| 3a clean prime q, exponent m `valuationConditionDvdFinrankBound` | inside 2,445 (1,809) | **ours** `CleanQ.cleanPrime_of` | CleanQ.lean | (Col) column-operation lemma `levelLog` 1,787; (Tr) `transfer` ∈ `leRflHyPrimes`; (W) 1+1+8 |
| 3a rest of `existsDepFinrankBound` | 2,445 | measured, not ours | — | `depInProof_89` 1,632, `fieldIdentity_11` 2,398, `fieldIdentity_15` 2,270, `logLeLogFinrank` 1,980, `levelLevelCondition` 1,744, `fieldIdentityDep/Gt` ~1,800, `relativeInequalityAtGtInl` 201 |
| 3 `maxConditionCardCondition`, 9 non-elementary parts | 1,476 | measured | — | 8 parts trivial (1–5 each); **`hzErrPartsDep` 1,455** (window data); not read by our choice of p |
| 5 LogDeg 90 `eNNRealToRealNonneg` | 924 | **ours** `Base.logDeg_of` + `logDeg_numerics_90` | Base.lean | `logLeDeg` 905, `subBound_10` 89 |
| 5 goodReduction `hpSumLeSum` | 883 | **ours** `Base.goodReduction_of` | Base.lean | `logLeDeg` 905, `evalLeRange` 91, `powEqEval` 24, `distIdentity_31` 148 |
| 5 row 160 `oneLeLog_4` | 491 | **ours** `Base.rowBound_of`, `towerLeLog_of`, `row_numerics_160` | Base.lean | one tower step `towerBoundInProof_12` 479, base `towerEqLog` 407, `rangeEqAdd` 35 |
| 5 star 200 `mulLeMulOfNonnegRightMulNonneg` (core `infinitePlaceLeLogHeight` 914) | 983 | **ours** core `Base.star_of`, `star_numerics_200` | Base.lean | per-level `coeffLeCard` 671, `rangeEqPow` 97, identities; the 10-line field wrapper not redone |
| 5 box 96 `degLog_3` | 465 | **ours** `Base.box_of` | Base.lean | box lemma `stepBoundInProof_10` **116** + Theorem 6.B `degBoundInProof` 383 (step 6) |
| 5 E4 `lowGam` | 233 | `Derive.lowGam_of` (231, via the release datum `CharZeroInjectiveCondition.triv`) | Derive.lean | the trivial-support datum |
| 5 `dataShare` 370, `finInProof_7` 834, `stepBoundInProof_10` 116 | imported | not done (first two: bookkeeping like `lowGam`; the third is the box-lemma leaf above) | — | — |

## 3. The choice of q and p — plain math

### 3c. Lattice metric, join step, formula induction, choice of p (human proof §7.2–7.3)

1. **7.2.1** (`rd_sup`, `rd_inf`, `rd_triangle`, `rd_sup2`, `rd_inf2`, `abs_val_sub_le`; `#audit_ours`: only the
   two axioms of `RealValuedLattice`, i.e. strict monotonicity and modularity of `val`). `rd(X,Y) = val(X⊔Y) −
   val(X⊓Y)` is a pseudometric; `⊔`, `⊓` are 1-Lipschitz in each argument; `|val X − val Y| ≤ rd(X,Y)`.
2. **7.2.2 join step** (`joinStep`). If `T` is `(ρ,c)`-good and `T'` is `(ρ',c')`-good, `c + c' ≤ Q⁹`, then `T⊔T'`,
   `T⊓T'` are `(ρ+ρ'+Q⁻⁶⁰, c+c'+1)`-good. Height: (C2). Bad primes: (C1) gives `Σ_P log P · δ_P ≤ (c+c')D₀`; Markov
   at threshold `Q⁻⁶⁰` gives `≤ 2(c+c')D₀Q⁶⁰ ≤ μ` new bad primes (`joinCount`, from the K-package fields); at the
   remaining primes (I1) + 7.2.1.
3. **7.2.3 formula induction** (`evalAux`, `eval_of`): induction over the formula tree; size `w` ⇒
   `(w(ρ+Q⁻⁶⁰), w(c+1))`-good. Same statement as release `HasFDerivAtFderivCondition.eval`, with `JoinInputs` in place
   of the package `hs`.
4. **7.3.1 choice of p** (`choiceP_of`): exceptional primes: `≤ Σ 4·size·μ ≤ 4Qμ` (some formula bad), `≤ 2QJ ≤ 2μ`
   (dividing `M`, `|M| ≤ e^{QJ}`), 1 (`= q`), 0 (no frame, by (I3)). `(4Q+3)μ ≤ Q⁶⁰μ < #window` (`logBound` field), so
   pigeonhole gives `p`; there each formula's rank moves by `≤ size·(5/Q⁴ + Q⁻⁶⁰) ≤ size·6/Q⁴`.
   Prime calculus (Markov, union, pigeonhole, divisor count `2^ω(N) ≤ N`) is round 1's `PrimeSets`, copied; 0 in full.

### 3d. The two inputs of the choice of p, one layer down (AtomP.lean)

5. **(I2) atom closeness** (`atomClose_of`). The atom `T_x = g_x · rep_{s,t}.step(level)` is `(1/Q³², 3)`-good at the
   exact level, and `(1/Q³² + 4/Q⁴, 3) ⊆ (5/Q⁴, 3)`-good at the real level `β·l₅`: the rounding error is
   `|level − β l₅| ≤ 2λ/Q⁴` (field `hLevelBound`), and the Gaussian step lemma charges `2δ/λ` (`atom_numerics`).
   Inputs: (G) the Gaussian step lemma (release `stepLevelLam`, `N = c = 1`: anti-concentration of the residue
   Gaussian), (L) the level condition of `g_x · rep_{s,t}` at the atom frame.
6. **(I3) uniform frame** (`frame_of`). From (E) the equidistribution theorem `SubmoduleExpCondition_6` and
   `Σ_α 2 exp(n log P_max − z_α) ≤ |σ|·2e^{n r − r₁₅} ≤ Q¹⁵·2e^{…} ≤ Q⁶⁰ e^{…} ≤ π` (field `arithmeticOrder`).
   **Correction to round 1:** (I3)'s 1,618 was bundle inflation; what is used is +180 (`oneLePowPos`) + 8.

### 3b. The Liouville estimate at q (Liouville.lean; human proof §7.4, addendum-2 (L2)–(L4))

7. Assume (upper) `deg_p U ≤ J⟨Û,x̄⟩ + u` for `U = S+K, S∩K`; (lower) `deg_Λ U + J⟨Û,x̄⟩ − e_L ≤ deg_p U` for all `U`;
   (move) `log q · d(g·p, p) ≤ e_g`. Then `Δ_q(S,K) ≤ J c rel(S,K) − deg_{gΛ}S − deg_Λ K + 4 + 2u + 2e_L + e_g +
   J(d(gx,x) + 2d(x,x'))`. Steps: (L1) at `p`; (upper) twice; (lower) at `K`; (L2)+(move), (L3) twice, (lower) at
   `g⁻¹S`; the pairing lemma (L4), ours from cone facts P1–P3 (shift out first moments, which cancel by modularity;
   first pair by P2 with `(S+K)∩x_c ⊆ K`; second pair telescoped through `x'`, `x` with P1, `|T̂| ≤ 1`, P2 at `c=0`).
   **Correction to the human proof:** §7.4 marks (L4) [S], not re-derived; here L4 is ours given P1–P3.

### 3a. The choice of q (`existsDepFinrankBound`, human proof Lemma 7.3.2 [S]) — plain math, read from the release

Release: `LevelPackages/ExistsDepFinrankBound.lean`, `ValuationConditionDvdFinrankBound.lean`. The lemma is an
assembly; its parts (sizes in the measurement table below):

8. **Base data R** (`depInProof_89`). Two disjointly supported frames (`disjointCondition`, twice), glued into one frame
   `Z = Z_inl ⊔ Z_inr` on the carrier `DepCarrierDepCarrier` (columns `(β, i)`, `i ≤ Q¹³+1`), and three
   representative filtrations `y₀`, `y_p`, `Θ(ω)` from the K-package field `levelInProof_7` ("a representative of the
   given weights exists at level 100"). Pure construction + the field.
9. **The clean prime q and the exponent m** (`valuationConditionDvdFinrankBound`). Exceptional window primes:
   (a) for each of the `≤ Q¹⁵` column pairs `x = (β, i)`, the column operation `v ↦ v + P^m·v'` (add `P^m` times column
   `i` to column `i+1`) is a distance-controlled renaming of `y_p` (`SubgroupEquivDistCondition`, error `π/Q²⁰`, cost
   `m·l₅₉`) outside `μ` primes — K-package field `levelLog` applied to the private column datum `depInProof_109`;
   (b) for each of the `≤ Q` weight vectors `ω`, the scalar column image of `Q²⁴·y₀` against `Θ(ω)` is `≤ η` outside
   `rootAck₂` primes — the `transfer` component of `leRflHyPrimes`;
   (c) `≤ 2QJ` primes divide `M` (`filterPrimes_4`, = round 1's `PrimeSets.divisors`).
   Union bound (`biUnionMemBiUnion`, `primesCondition` = round 1's `andFin`, `and2`) and pigeonhole (`cardModCast` =
   `pigeon`) give a window prime `q` outside all three sets: `Q¹⁵μ + Q¹⁵·rootAck₂ + 2QJ ≤ … < #window` (`xLtLevel`).
   Then `m := ⌊(l₂ − r₁₅)/log q⌋`, so `l₂ − r₁₅ − log q < m log q ≤ l₂ − r₁₅` with `l₂ = J/Q¹³`: `q^m ≈ e^{J/Q¹³}`.
10. **The package at q** (`existsDepFinrankBound` body): the `DepPrimesMatrixDepData` record is filled from (9) and
   six lemmas about the q-adic point `R.depInProof_68 q m ω = m·(y₀ ⊞ Θ ω)` at q: `relativeInequalityAtGtInl` (the
   renaming `g` that moves the q-adic base point, and its off-frame control), `levelLevelCondition`, `fieldIdentity_11`,
   `fieldIdentityDep`, `fieldIdentityGt`, `fieldIdentity_15`, and `logLeLogFinrank`:
   `log q · d(g·p, p) ≤ l₁₀·J`. **This last one is exactly the (move) hypothesis of the Liouville estimate 7.4.1**
   (`e_g = l₁₀ J`), proved from the level condition of `y₀ ⊞ Θ ω` (smul, valEMembership, distLevel) and `m log q ≤ l₂`.
   The column-step gap `depInProof_35(β, i+1) − depInProof_35(β, i) ≥ m log q + r₁₅` (`depEqAdd`) is what makes the
   column operation of (9a) admissible.

So the choice of q is: a union bound over `Q¹⁵ + Q + 1` exceptional families (the same prime calculus as for p), plus
the q-adic point's level estimates. Where understanding stops: the K-package fields `levelLog`, `levelInProof_7`
(existence of representatives at level 100) and `transfer` (scalar column image ≤ η off a small set) are read, not
re-derived; they are the lift family's output (round-1 piece 1) and the Gaussian-geometry "local exceptional-set"
calculus (bundles below).

## 5. The base estimates behind the bound at 2000 — plain math and measured leaves (Base.lean, Derive.lean)

Measured in `base-run1.txt` (release sizes; "beyond" = beyond the statement's vocabulary).

| estimate | release (before) | ours | leaves now (beyond vocab.) | moved? |
|---|---|---|---|---|
| LogDeg 90 | `eNNRealToRealNonneg` 924 | `logDeg_of` (0) | `logLeDeg` **905** (with `logBound_9`), `subBound_10` 89, `d.nonpos` | derivation is 19 theorems; the weight is `logLeDeg` |
| goodReduction (E6) | `hpSumLeSum` 883 | `goodReduction_of` (0) | `logLeDeg` 905, `evalLeRange` 91, `powEqEval` 24, `distIdentity_31` 148, `evalNonnegInProof` | same: `logLeDeg` |
| row 160 | `oneLeLog_4` 491 | `rowBound_of`, `towerLeLog_of` (induction), `row_numerics_160` | one-step tower `towerBoundInProof_12` 479 (via `fromColsLeLog_2` 471), base `towerEqLog` 407, `rangeEqAdd` 35 | induction + numerics ours; one tower step is the leaf |
| star 200 | `mulLeMulOfNonnegRightMulNonneg` 983 → core `infinitePlaceLeLogHeight` 914 | `star_of` (0 + `lamBinEntropy.eq_1`), `star_numerics_200` | per-level `coeffLeCard` 671, identities `rangeEqPow`, `iocIdentity_2/_3`, `rangeEqAdd` | telescoping ours; one level is the leaf |
| box 96 | `degLog_3` 465 | `box_of` (0; run 1 had an elaboration error in the hypothesis statement, fixed in run 2) | box lemma `stepBoundInProof_10` **116**, Theorem 6.B `degBoundInProof` 383 (step 6) | yes: 465 → 116 + step-6's 6.B |
| clsInProof (E4) | `lowGam` 233 | `lowGam_of` (Derive.lean, 231 — see below) | none beyond LogSupp/star (already hypotheses of the release statement) | bookkeeping only |
| clsInProof_3 (E5) | `dataShare` 370 | — | — | not done (bookkeeping, same pattern as lowGam) |
| stepBoundInProof_2 (E8) | `finInProof_7` 834 | — | — | not done |

Numerics, all `#audit_ours` 0 except definitional equation lemmas (`lamBinEntropy.eq_1`, `powLeAdd.eq_1`):
`row_numerics_160` (`2R·4λ(4R+1) ≤ 160R² log 2R`), `star_numerics_200` (`2R·5λ(4R+1) ≤ 200R² log 2R`),
`logDeg_numerics_90` (Hadamard cost `2R(e−1) log 2H + 3λ(e+4R) ≤ (6 + 3·28) m² log(2Hm)`), `lamBinEntropy_mono`.

Plain math (numbered as in the Lean):

11. **LogDeg** (`logDeg_of`). From `logLeDeg` at `C₀ = 90`: `Σ_v −D(z_v) + Σ_{P∈s} δ_P log P − 90 R² log(2HR) ≤
    deg(sections e)` with `δ_P` = local image defect of the Sylvester-type matrix at `P`. Take `s = ∅` for the degree
    clause; take `deg(sections e) ≤ 0` for the prime-error clause; the reduction clause is `subBound_10`
    (rank jump at `P` ≤ image defect). Monotone in `C`.
12. **goodReduction** (`goodReduction_of`). `err(P) := evalInProof_2 E P ≤ Σ_{j<2R} δ_P(level j+1)` (`evalLeRange`);
    sum `log P · err(P)` over `s`, swap sums, apply 11 at each of the `2R` levels: `≤ 2R (Σ_v D(z_v) + C R² log 2HR)`.
    The two local identities at a good prime (radius² and distance of reductions) are `powEqEval`, `distIdentity_31`.
13. **Row 160** (`towerLeLog_of`, `rowBound_of`). Tower of `2R+1` row levels `U_i = z.step(i − R)`, row `r_i = x^{i−R}`:
    one more level costs `rank(U_{i+1}) log|x| + 4λ(2i+3)` (input), base `rank(U_0) log|r_0|`; induction gives
    `≤ rank(⊤)·(−R) log|x| + (R + m(z)) log|x| + 2R·4λ(4R+1)`; `rank ⊤ = 1` and `row_numerics_160`.
14. **Star 200** (`star_of`). For each level `j < 2R` add the per-level inequality `coeffLeCard` (cost `2λ(2j+1)`) and
    `hV` (cost `3λ(4R+1)`): total `5λ(4R+1)` per level. Telescoping `Σ_j (degSupp(sections j+1) − degSupp(sections j))`
    with `sections 0 = ⊥` (`degSupp ⊥ = 0`); rank sums by `rangeEqPow` (`= |y|² − R²`) and `rangeEqAdd` (`= R + m(y)`);
    the `ℓ`-adic level sums are `logPadicValInt` (S2) and the height sum is `−suppLog` (S3). Then `star_numerics_200`.
15. **Box 96** (`box_of`). The box lemma for `χ = deg`, weights `log ℓ` (`c = 1`), join cost `e = 4` (Theorem 6.B):
    loss `24 R log(2R/δ)·4 = 96 R log(2R/δ)`.
16. **E4 at 8C₁ + C₂** (`lowGam_of`): see Derive.lean header (LogSupp at `e = 2R`, star with empty prime sets,
    `log 2H, log 2R ≤ log 2HR`).

### Update (compiled): CleanQ.lean and Base.lean run 2

* `CleanQ.cleanPrime_of` — **compiled, 0 beyond vocabulary** (`cleanq-run1.txt`). Release statement of
  `valuationConditionDvdFinrankBound` (**1,809**). Leaves: (Col) the column-operation lemma
  `BaseAlgebraMapCondition.levelLog` **1,787** (applied to the private column datum `depInProof_109`, taken as the
  hypothesis `hdat` of `cleanPrime_imported`); (Tr) the `transfer` component of `leRflHyPrimes` (bundle, 1,611 as a
  whole); (W) `depEqAdd` 1, `oneLePow_4` 1, `cardBound_13` 8. `cleanPrime_imported` (release discharges (Col) via
  `levelLog`, (Tr), (W)): 1,792.
  **Plain math of (Col), `levelLog`** (read, not yet ours): from the K-package field `levelInProof_9` (a family `f(u)` of
  level-100 representatives for the sheared frames `Z_{α,γ,u}`, `u ∈ [0, e^J]`) and a renaming lemma (`hZAddBound`:
  the shear `v_α ↦ v_α + u·v_γ` of the frame is realized by some `g` up to `2|u| e^{z_γ − z_α} ≤ π/Q²⁰`, because
  the column gap is `≥ m log q + r₁₅`), the level-condition calculus (`distLevel`, `smul`, `valEMembership`,
  `levelConditionGeMul`) and the frame lemma `levelInProof_3` (I3) give `dist(g·(m·y), m·y) ≤ m·l₅₉`.
* `Base.star_of` — **compiled, 0 beyond vocabulary** except the definitional equation `lamBinEntropy.eq_1`
  (`base-run2.txt`). Release `infinitePlaceLeLogHeight` **914**; `star_imported` 911. Leaves: per-level `coeffLeCard`
  **671**, `rangeEqPow` 97, plus the release identities `iocIdentity_2/_3`, `rangeEqAdd`, `subEqZero_9`.
* `Base.box_of` — **compiled, 0** (run 1's elaboration error in `BoxLemmaForDeg` fixed: binder types, `Real.log (ℓ : ℕ)`).
  `box_imported` 464 = box lemma `stepBoundInProof_10` 116 ∪ Theorem 6.B `degBoundInProof` 383.
* `logDeg_of` 0, `goodReduction_of` 0, `towerLeLog_of` 0, `rowBound_of` 0 (+`lamBinEntropy.eq_1`) — all compiled.

* `Derive.lowGam_of` — compiled; `gam_at` 0, but `lowGam_of` **231** beyond vocabulary (release `lowGam` 233). All
  arithmetic in our proof is ours; the 231 enter, as far as we can tell, through the release *definition*
  `CharZeroInjectiveCondition.triv A` (the trivial prime support, whose structure fields carry release proofs) — the
  same `gam_at` with an arbitrary `ν` is 0. So E4's derivation is bookkeeping plus one release datum; to reach 0 one
  would take `ν` with empty support as a hypothesis. (Inference, not checked name by name.)

## Measurement of the pieces below the round-1 leaves (`measure-run1.txt`, Measure.lean; full / beyond vocabulary)

**Choice of q** (`existsDepFinrankBound` 3,423 / 2,445):
| part | size | what |
|---|---|---|
| `valuationConditionDvdFinrankBound` | 2,785 / 1,809 | clean prime + exponent — **now ours** (`cleanPrime_of`); leaf `levelLog` 1,787 |
| `depInProof_89` | 2,460 / 1,632 | base data R (frames + representatives from field `levelInProof_7`) |
| `relativeInequalityAtGtInl` | 221 / 201 | the moving renaming `g` at q |
| `levelLevelCondition` | 2,643 / 1,744 | level condition of the q-adic point |
| `fieldIdentity_11` | 3,376 / 2,398 | package field (largest single part) |
| `fieldIdentityDep` / `fieldIdentityGt` | 1,797 / 1,810 | package fields |
| `fieldIdentity_15` | 3,248 / 2,270 | package field (clean frame at ω) |
| `logLeLogFinrank` | 2,956 / 1,980 | the (move) input of Liouville: `log q·d(g·p, p) ≤ l₁₀J` |
| `oneLePow_4`, `depEqAdd`, `depBound_10`, `cardBound_13` | 1, 1, 9, 8 | carrier bookkeeping |

**The level-condition calculus** (`LevelHZ.lean`), shared by (L) of the atoms, `logLeLogFinrank` and `levelLog`:
`LevelCondition.mono` 1,620, `.smul` 1,613, `.valEMembership` 1,612, `.distLevel` 1,628, `.succBoxMem` 1,937,
`levelConditionIff_2` 1,614. These are one-line lemmas; the ~1,610 is the bundle `leRflHyPrimes` (1,611, 33 parts)
projected for one field each (`submoduleConditionLocMeasure` is only 179, `lawLocSubMass` 750). Measure2.lean splits
`leRflHyPrimes` (see below).

**Assembly** `filterVarArithmetic` 3,596 / 2,617 = `filterVarArithmetic_2` 2,564 + glue. Its parts: q
(`existsDepFinrankBound`, 2,445), the q-adic lift V (`idealBoundLevel`, **2,380**), the relative-inequality data L
(`submoduleEqAevalDistinct`, **2,506**, which applies `IterateClass.logLeLevel` 2,468 — the Liouville estimate
specialised to the lift; the core 7.4.1 `logLeLevel` is 1,493 and is now ours), p (`zModMembership_8`, now ours),
bookkeeping `depEqMul` 9, `aevalDistinctEqSmall` 9.

**`maxConditionCardCondition`** (2,303 / 1,476), the 16-part exceptional-prime bundle: the 7 elementary parts were
ours in round 1. Of the other 9, **eight are trivial** (`absLeZpowLeZpowRight`, `zeroLtOneTransLe_2`,
`maxCondition_10`, `absPowMulComm_2`, `outZeroLtOne`, `zpowNatCastAbsCast`, `cardCondition_34`: 1 each;
`castNonneg_3`: 5). **All the weight is one part, `hzErrPartsDep` (`ScaleCardCondition`, 1,455)**: existence of the
prime-window data `RootAckPrimesLogSizesData` with prescribed sizes (the window of Lemma 7.1.1 together with its
residue geometries). The choice of p (`zModMembership_8`) and the formula induction read only the elementary fields
(8, 9, 11–14), so in our `choiceP_of` the bundle is gone entirely. `hzErrPartsDep` is read through `lawLocSubMass` /
`submoduleCondition_9` in the level-condition calculus.

## Corrections to round 1 (and to the human proof)

1. **"The 9 non-elementary parts of `maxConditionCardCondition`" carry the weight** — eight of them are 1–5 theorems;
   the whole 1,455 is `hzErrPartsDep` (construction of the prime-window data). The choice of p does not need it.
2. **(I3) frame lemma 1,618 was bundle inflation**: what it uses is equidistribution `oneLePowPos` (180) + numerics.
3. **(I2) is not "the exact Gaussian law" alone**: it is the Gaussian step lemma `stepLevelLam` (895) *and* the level
   condition of the moved representative (1,630, the level-condition calculus). The second is the larger.
4. **`logLeLevel` has two layers.** The 1,493 core (Lemma 7.4.1) is now ours; the use inside the choice of q goes through
   `IterateClass.logLeLevel` (2,468) → `submoduleEqAevalDistinct` (2,506), which supply (upper)/(lower) from the lift.
   Its (move) hypothesis is the separate package lemma `logLeLogFinrank` (1,980) of the choice of q.
5. **Human proof §7.4 marks (L4) [S] "not re-derived"**: (L4) is ours (`logLeLevel_of`, steps 5) from the three cone
   facts P1–P3 and `|T̂| ≤ 1`.
6. **Lemma 7.3.2 (choice of q) [S]**: the clean-prime/exponent core is now [W] and ours; the count is
   `Q¹⁵μ + Q·rootAck₂ + 2QJ ≤ (2Q¹⁵ + 2)μ ≤ Q⁶⁰μ < #window` (human proof says "2Q¹⁵μ").
7. **Piece 5 is less movable than its sizes suggest**: for LogDeg/goodReduction the derivation is ~20 theorems over
   `logLeDeg` (905); the row bound's induction is ~10 over the one-step tower inequality (479). What became ours is the
   bookkeeping and the numerics; the base inequalities remain.
8. `box`: 465 → 116 (box lemma) + 383 (Theorem 6.B, step 6's own territory).

## What still resists (ranked by size; smallest sub-lemma first in each)

1. **The level-condition calculus** (≈1,610 each for `mono`/`smul`/`valEMembership`/`distLevel`): one-line lemmas whose
   weight is the 33-part residue-geometry bundle `leRflHyPrimes` (1,611). Shared leaf of (I2)(L), `logLeLogFinrank`,
   `levelLog`, `levelLevelCondition`. Next: split `leRflHyPrimes` by part (Measure2.lean, below) and make the
   calculus ours with the few used parts as hypotheses — likely the cheapest large win.
2. **The q-adic package fields** `fieldIdentity_11` (2,398), `fieldIdentity_15` (2,270), `fieldIdentityDep/Gt`
   (~1,800), `logLeLogFinrank` (1,980): their own proofs are short (dozens of lines) over the level-condition calculus
   and the frame lemma; they stop at (1).
3. **The column-operation lemma `levelLog`** (1,787): K-package field `levelInProof_9` + the frame shear renaming
   `hZAddBound` + (1). Plain math above; Lean next after (1).
4. **The q-adic lift and its relative-inequality data** `idealBoundLevel` (2,380), `submoduleEqAevalDistinct`
   (2,506): (upper)/(lower) of 7.4.1 from the lift family; this is round-1 piece 1 territory (lift family), [P].
5. **Base data `depInProof_89`** (1,632): field `levelInProof_7` (representatives exist) + `disjointCondition`.
6. **Gaussian step lemma `stepLevelLam`** (895): anti-concentration of the residue Gaussian; classical in spirit
   (rank law of a Gaussian lattice), not re-derived.
7. **Theorem 6.B corollaries** (C1)/(I1) `atomExpExpNonpos` (473), (L1) `finSummableHSClosed` (511), (L2)
   `hnPolynomialLog` (444): step-6 facts (twisted submodularity, Lipschitz in the base point).
8. **Piece 5 base inequalities**: `logLeDeg` (905; a Hadamard/Siegel-type determinant bound on section spaces —
   classical idea, release-specific bookkeeping), one-step tower `towerBoundInProof_12` (479), per-level star
   `coeffLeCard` (671), box lemma `stepBoundInProof_10` (116).
9. **Window data `hzErrPartsDep`** (1,455): prime counting in the window (Rosser–Schoenfeld, classical) plus the
   construction of the residue geometries.

## Measurement 2: the 33 parts of `leRflHyPrimes` (`measure2-run1.txt`, Measure2.lean) — where the ~1,610 comes from

Two parts carry it: `leRfl_26` (`SubmoduleExpCondition_9`, shear of a frame keeps it uniform) **1,545** and
`leRflCast` (`SubmoduleMatrixCondition_23`, integer-matrix image of a frame) **1,545**. Next: `hcardErr` 598,
`hZNonnegLiftSpec` 460, `smulLeOfEq_2` 315, six parts at 170–200 (`hyPrimes`, `hyHyPrimes`, `mCondition`,
`submoduleCondition_40`, `submoduleMCondition`, `submoduleMCondition_2`), `oneLePowPos` 180; the other 19 parts are
1–49 each.

**Mechanism (read from the source).** `leRfl_26` and `leRflCast` are 6-line proofs that destructure
`maxConditionCardCondition` for its *elementary* fields only (`mono`, `and2`, `divisors` — ours since round 1) plus one
field of `submoduleConditionLocMeasure` (179 in total). But `obtain ⟨…⟩ := maxConditionCardCondition` puts the whole
bundle constant into the proof term, so the closure includes `hzErrPartsDep` (1,455, the window-data construction)
although no proof step uses it. So: **most of the ~1,610 of the level-condition calculus, and of the q-package lemmas
that sit on it, is the window construction counted through a bundle, not mathematics used there.** The honest leaf
of the level-condition calculus is ≈ `submoduleConditionLocMeasure` (179) + the small parts above. (Inference from
the proofs of `leRfl_26`/`leRflCast` and the 1,455 + elementary ≈ 1,545 arithmetic; not yet confirmed by a Lean
rewrite.)

**Next step (cheapest large win):** write `leRfl_26`, `leRflCast` and the `LevelHZ` calculus (`mono`, `smul`,
`valEMembership`, `distLevel`) as ours with the round-1 `PrimeSets` lemmas in place of the bundle and the used
`submoduleConditionLocMeasure` fields as hypotheses. Expected: each drops from ~1,610 to ≲ 200, which in turn shrinks
(I2)(L), `levelLog`, `logLeLogFinrank`, `levelLevelCondition` and the `fieldIdentity_*` lemmas of the choice of q.

## Files

Lean (all compile with `lake env lean`; no sorry; axioms propext, Classical.choice, Quot.sound):
`own-abc/OwnAbc/S07R2Select/ChoiceP.lean` (lattice metric, join step, formula induction, choice of p),
`AtomP.lean` (I2, I3), `Liouville.lean` (7.4.1), `CleanQ.lean` (clean prime q, exponent m), `Base.lean` (LogDeg,
goodReduction, row 160, star 200, box 96, numerics), `Derive.lean` (E4 `lowGam`), `Measure.lean`, `Measure2.lean`
(audits only). Raw runs: `choice-run1.txt`, `liou-run1.txt` (previous agent, files unchanged since), `atom-run1.txt`,
`base-run1.txt` (release sizes; own box rows superseded), `base-run2.txt`, `cleanq-run1.txt`, `derive-run1.txt`,
`measure-run1.txt`, `measure2-run1.txt`; summary `audit-output.txt`.
