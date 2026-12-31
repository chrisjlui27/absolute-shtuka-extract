# Step 7 round 24: definitions refactors — our own jet filtration, our own graded system

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R24Defs/` in /home/user/absolute-shtuka-extract (not committed). Written
incrementally; the status line is the latest.*

**Status (final).** (a) done: `S07R24Defs/Jet.lean` compiles (4 min, 0 errors, 0 sorry, axioms propext/choice/Quot.sound). (b) the metric quotient `surjectiveEqRel` done over the lattice quotient as hypothesis: `S07R24Defs/Graded.lean` compiles (7 min, 0 errors). The own graded system (`grImpl`) was **not** built: it stops at the module-level subquotient, see (b). Audit: `S07R24Defs/audit-output.txt`.

## Status table

| piece | before | now | Lean | size (closure / beyond vocabulary) |
|---|---|---|---|---|
| jet filtration `SaturatedFiltration.supportMemIdeal` | release definition; its well-formedness `stepGt_21` (220 / 136) cites `constIdentity` and `iSupMonoSubmoduleSystemLe_2` | **ours** `jetF`, agrees by `rfl` (`jetF_eq`) | `jetF`, `jetAnti`, `jetLeft`, `jetLow`, `jetHigh` | inputs: `LowInt` (release `IsL2Filtration.lowInt`, in every consumer's vocabulary) and `JetRank` (already a leaf of every consumer) |
| `QLim`, `JetGram`, `JetNorm`, `FiltLim`, `FiltLayer`, `JetGeneric`, `ConstGram` | stated on the release filtration | restated on `jetF` (`…J`), every layer re-elaborated (`…J_of`) | 15 layers | 0 release theorems cited (strict) |
| `addBound_8` | 615 / 171 (r17 Cone) | 597 / 153 merged → **554 / 110** own jet filtration | `addBound_8_m24`, `addBound_8_j24` | refactor removes **43** |
| `SaturatedFiltration.subLeDist` | 446 / 163 | 438 / 155 → **382 / 99** | `subLeDist_m24`, `_j24` | removes **56** |
| `phi_subLeDist_5` / `_7` | 861 / 382 | 851 / 372 → **812 / 333** | `phi_subLeDist_5_m24`, `_j24` (`_7` same) | removes **39** |
| `phi_subLeDist_14` | 599 / 112 | 591 / 104 → **538 / 51** | `phi_subLeDist_14_m24`, `_j24` | removes **53** |
| metric quotient `surjectiveEqRel` | release, 153 beyond vocabulary | **ours** `surjEqRelJ` over `LatQuotJ` (lattice quotient by a congruence): closure 1, beyond 0; plugged `surjEqRel_imp` = 117 (= the lattice quotient `SubmoduleSystem.surjectiveIff` alone) | `relSupJ`…`relComapLeJ`, `congrJ`, `relSqueezeJ`, `quotRelJ`, `completeImageJ`, `surjEqRelJ` | 0 cited (strict) |
| `existsSub` (round-19 substitutions) | 1,140 (482 outside the 3,153 core) | **1,131 (474)** | `#r24o` in `Graded.lean` | removes **9** |
| `powBoundInProof_565` | 3,915 (762) | **3,907 (754)** | same | removes **8** |
| `algebraMapEqIsUnit` | 4,211 (1,058) | **4,206 (1,053)** | same | removes **5** |
| graded system `grImpl` (subquotient system) | release | **not built**; cut ceiling: 65 / 51 / 51 | — | stops at module-level subquotient |


## (b) The opposite construction: metric quotient and graded system

### Metric quotient (done)

Plain math. M a complete measured submodule system, rel(A,B) the relative mass. rel = 0 is a congruence (`congrJ`):
reflexive on ≤, transitive by the triangle inequality, stable under ⊓C, ⊔C, map t, comap t because each of those
operations is 1-Lipschitz for rel. All of this pseudo-metric bookkeeping is proved from the four axioms of a measured
system only (`relSupJ`: rel(A⊔B,B)=rel(A,B) from `rel_map` at t = 1; monotonicity in each argument; triangle;
Lipschitz for ⊓, ⊔, map, comap via `Submodule.le_comap_map`/`map_comap_le`). Given a lattice quotient φ : M → N with
φA ≤ φB ⇔ rel(A,B) = 0 (`LatQuotJ`, hypothesis), pick a section σ; rel_N(X,Y) := rel(σX,σY) is well defined
(squeeze `relSqueezeJ`), satisfies the four axioms (`quotRelJ`), is strict, and φ is an isometry. Completeness passes to
N (`completeImageJ`, own proof): a monotone sequence Xₙ in N lifts to the **monotone** sequence A'ₙ = ⨆_{k≤n} σXₖ
(φ is a lattice map, so φA'ₙ = Xₙ), M's completeness gives a limit B, and φB is the limit in N (antitone: ⨅). The
release instead goes through its Cauchy-sequence characterisation (`cauchySeqTendstoConstNhds`, `existsLimSig`).
Structures are built field by field.

Measured: `surjEqRelJ` has closure 1 (vocabulary only); the plug `surjEqRel_imp` has exactly the 117 of the release
lattice quotient. The consumers drop by only 9 / 8 / 5, because the release metric layer is thin: blocking the whole of
`surjectiveEqRel` removes 102 / 96 / 92, and blocking only the lattice quotient (`SubmoduleSystem.surjectiveIff`,
`ElimCompMapPullTheory.surjectiveIff`) already removes 93 / 88 / 87. **The weight is the lattice quotient**, which the
release realises as a submodule system (a free-module construction `elimInr_67` with the elimination lemma
`iffHformComapSubmodule`); a quotient lattice alone is not a `SubmoduleSystem` (Sub ι must be submodules of ι → W).

### Graded system (stops here)

`grImpl C` is the subquotient finite-mass system `CompleteMeasuredSubmoduleSystem.sNeMass` of the pair
(c(castSucc i), c(succ i)), built on `SubmoduleSystem.sNeMass A B` (submodules of ι → A/B, membership via
`submoduleInProof_129` in M.D(ι × κ)). Blocking all its well-formedness theorems (`submoduleSystemGtRel_3/4`,
`comapGtSubmodule`, `submoduleSystemIff_2`, `stepCondition_4`, `valueNonnegPolynomialLe`, `univTopIdentity`, …)
removes 65 / 51 / 51 — the ceiling of any refactor. The bulk is the module-level compatibility of the subquotient with
matrix actions (Kronecker t ⊗ 1, `CompLeftFromRowsTheory`), which an own construction has to redo; the measured layer
(`submoduleSystemGtRel_3/4`) is short but its proofs use that module layer. Also: `grImpl` is a definition inside the
release proofs of the consumers, so an own `grImplJ` can only be plugged if the consumer proofs are themselves
re-elaborated (definitions cannot be swapped in a closure walk the way theorems can). Not done this round.

## Open targets in STEP7.md

* Round-17 residue item 2 "own jet filtration refactor (flag 2)": **closed** by (a) (`jetF`, `rfl`-agreement, all
  layers restated; −43 / −56 / −39 / −53).
* Round-17 residue item 3 "merge the two round-17 files": **closed** (`Jet.lean` = Cone + Eval's own leaves; `_m24`).
* Round-19 items 1–2 / round-20 item 4 "definition refactors (jet filtration, graded system), surjectiveEqRel":
  jet filtration **closed**; `surjectiveEqRel` **closed down to the lattice quotient** (metric layer ours, −9/−8/−5);
  graded system **open** (ceiling 65/51/51).

## Corrections

* The brief's figure "128 own" for `surjectiveEqRel`: measured here its closure is 153–154 beyond vocabulary, of
  which 117 are the lattice quotient. The part that bookkeeping can replace is ~36 names, of which only 9 / 8 / 5
  are not shared with other paths of the consumers.
* Name check: `isComplInProof_3`, `stepConditionIdentity_4` are not in namespace
  `SubAntiAntitoneCastSuccLeSuccData` (unknown constant); not used in the final measurements.

## Ranked residue

1. Lattice quotient by a congruence as a submodule system (93 / 88 / 87): largest single block in the opposite chain.
2. Own graded subquotient system (≤ 65 / 51 / 51): needs the module-level subquotient and re-elaborated consumers.
3. `SymInv` outright (Sym^e functoriality; would remove the `ValInjValAddNatTheory` chain, ~16, from `addBound_8`,
   `phi_5/7`).
