# Step 7, part B: the digit-model pinch and the step-function calculus under it (Dec 27 2026)

Lean: `own-abc/OwnAbc/S07Pinch/` in /home/user/absolute-shtuka-extract (branch claude/project-thread-wp3h5f). Files:
`Assembly.lean`, `RuleBudget.lean`, `Glue.lean`, `Upper.lean`, `Lower.lean`, `Interpolation.lean` (Π and the local
inverse), `Sizes.lean` (union counts only). Each was compiled with `lake env lean <file>`; none has `sorry` or `axiom`.
The ours-theorems use `propext, Classical.choice, Quot.sound` only. Audit output: `S07Pinch/audit-output.txt`.

**How to read the counts (new, see Correction 1).** `#audit_ours` ("raw") counts every release theorem in the closure.
That includes theorems that only come in through the statement's vocabulary: release definitions and instances carry
proofs, e.g. the `RealValuedLattice` instance on subspaces, or `PrimeDepDepthDepData`'s fields. Our assembly
`pinch_of_inputs` does nothing but pass its hypotheses along, and its raw count is still **1,043**. So I added
`#audit_proof` (defined in each file, ours). It counts the release theorems that the **proof** adds on top of the
closure of the statement's constants, not counting projections of Prop-structure fields (`h.adm`). A theorem is ours
when its proof adds **0**. Both numbers are reported throughout.

## (a) Status of every input

### a1. The 24 inputs of the pinch (`primeConditionDepCoeff := @signIdentityScale …`)

"raw" = `#audit_ours` count; "+proof" = theorems the proof adds beyond the statement's vocabulary.

| # | release name | plain math | status | raw / +proof | where |
|---|---|---|---|---|---|
| 1 | `prodIdentityStep_2` (`PrimeNeZeroCondition_81`) | Witt cells `Y` exist on the digit model (`blocks`) | imported, statement-level (proof is 1 line) | 960 / 1 | pinches §5 |
| 2 | `primeCondition_11` (`PrimeCondition_35`) | lift data `LiftSubLiftInfDepData` (rescaled lift with `1+η` length control) | imported, **not understood** | 336 / 268 | §d item 3 |
| 3 | `measurableSetSubring_7` (`PrimeCellCondition`) | lifts of measurable cells are digit-local | imported, not understood | 271 / 91 | §d 3 |
| 4 | `traceFilterUpwards` (`PrimeConditionLiftConditionCondition`) | node 21a: pick one `D ≥ s+c+1`, absorb `c/p^D ≤ 1` in the `−3` margin | imported, idea understood (gap3), bookkeeping not | 344 / 142 | gap3 §7 |
| 5 | `depLiftIdentity` (`PrimeDepCondition_33`) | node 21b: Artin–Hasse lift gives `Z` and the duality (D) | imported, not understood (W3 classical, truncation not) | 551 / 454 | pinches §6 W3 |
| 6 | `depMvPolynomial_4` (`AddSubmonoidPderivCondition`) | shift rule `wt(u) = wt(t) + wt(a)` | imported, understood | 44 / 4 | pinches §1 |
| 7 | `depCoeff_3` (`PrimeDepCondition_32`) | (Res) degree-graded coordinates `ρ.π(a)` with `short` | imported, **understood on paper now** (§b9) | 224 / 182 | §b9 |
| 8 | `subRel_2` (`PrimeSubCondition`) | (Len) lift is near-isometric on `rel`, error `η` | imported, understood | 88 / 1 | pinches §2 |
| 9 | `arithmeticInProof_251` (`DistBoundCondition`) | size package `80b ≤ Δ`, `2bΔ = eN`, … | imported arithmetic | 1 / 1 | — |
| 10 | `toNNRealHVdef` (`RealDepCondition`) | Gaussian strip mass `≤ (2/5)w/σ` | imported, understood (Gaussian) | 1 / 1 | — |
| 11 | `scaleDep_2` | box mass (Gaussian) | imported, understood (reading A) | 10 / 3 | — |
| 12 | `scaleDep` | (SL) sandwich `G_{≥(1+e)N} ≤ L(I_P) ≤ G_{≥(1−e)N}` | imported, understood | 142 / 18 | pinches §2 |
| 13 | `shiftLen` | (CL) atom lift, error `(18b/5+3/4)/σ` | imported, statement understood, constant not re-derived | 176 / 46 | §d 4 |
| 14 | `lenSignIdentity` | (Wd) formula lift, error `w·5b/σ` | imported, understood (induction on formulas) | 124 / 9 | — |
| 15 | `scaleLen` | kernel tail `e^{−(a−1)²/4}` (Gaussian) | imported, understood (reading A) | 191 / 56 | — |
| 16 | `boxBlock` | (Box) `rank G_H − rank(G_H ∩ ker) ≥ m₀ − (3/2)b/σ` | imported, understood | 153 / 30 | pinches §3 |
| 17 | `scaleSignIdentity` | (Kill) killing lemma | imported, **understood on paper now** (§b8) | 122 / 3 | §b8 |
| 18 | `depLinearMap_2` | Π, interpolation | **ours** (`interpolation`) + 1 leaf | 29 / 21 → ours 5 / 0 | §b3 |
| 19 | `hdistLog` | upper pinch for any package | **ours** (`upperPinch`) + 8 box leaves | 122 / 13 → ours 107 / 0 | §b7 |
| 20 | `scaleLen_2` | lower pinch for any package | **ours** (`lowerPinch`) + 7 leaves | 131 / 21 → ours 108 / 0 | §b5 |
| 21 | `depUniv_5` | local inverse at a Witt point | **ours** (`localInverse`) + 2 leaves | 71 / 61 → ours 3 / 0 | §b4 |
| 22 | `depConstantTuple` | congruence transfer `y ≡ y' mod p^dep` | imported, understood | 64 / 53 | pinches §6 W2 |
| 23 | `depSqrtLog` (`DepCardCondition_4`) | size arithmetic `2 ≤ F·m₀`, `320b³naE² ≤ F` | imported arithmetic | 2 / 1 | — |
| 24 | `hzeroDepDepHcont` | the glue | **ours** (`glue`) + 10 leaves | 3,502 / 2,276 → ours 922 / 0 | §b6 |
| — | `signIdentityScale` itself | the assembly | **ours** (`pinch_of_inputs`) | ours 1,043 / 0 | §b1 |

Whole pinch: `primeConditionDepCoeff` raw 4,286 (+proof 3,660). Our `Check.pinch_imported` (our assembly applied to the
24 release inputs) is 4,284.

### a2. Leaves of the five theorems made ours (each an explicit hypothesis)

| leaf (release name) | plain math | used by | raw / +proof | understood |
|---|---|---|---|---|
| **`CardSubMembershipCondition.existsAtTop`** | approximate `W_{m+1}(F̄_p)`-action on the digit cells, error `c/p^D` for all large `D` (nodes 1–20) | glue | **3,211 / 2,190** | no: the step-function calculus (§d 1) |
| `G…depIdentity_7`, `valAlgebraMap` | the digit model's `t`/`c` atoms are the Witt-cell atoms | glue | 944 / 24, 943 / 23 | yes (unfolding the model) |
| `G…zModZMOD`, `evalIdentity_5`, `wittVectorIdentity_5`, `G…depIdentity_15` | `y` and `y mod p^n` share their first `dep` Witt coordinates, so they have the same evaluations and vanishing spaces | glue | 1, 3, 2, 53 / 51 | yes (W2) |
| `RealValuedLattice.relNonneg/relBound_2/relBound_14/relBound_3` | `rel ≥ 0`, triangle, meet, monotone | glue, lower | 3, 7, 8, 5 | yes |
| `subIdentity_6`, `strictMono_rank`, `subCardEq`, `Sub.galoisConnectionSub`, `sBoundSubLe` | rank–nullity, monotonicity of rank, `val = rank`, image ⊣ preimage, box inclusion | lower | 113/10, 53/42, 82/1, 36/1, 110/7 | yes (linear algebra) |
| `sBound_3`, `unionEqAdd`, `univEqOne_2`, `inlIdentitySumEqSingleEq`, `Sub.mulIdentity_15/monotoneLLe/botIdentity/addBound_11` | box idempotents form a partition of unity; image calculus | upper | small (+12 together) | yes |
| `instFiniteSubtype…SubmoduleDep_5` | `R_{<N}` is finite-dimensional | Π | 13 / 7 | yes |
| `depMembership_16` | Witt translation does not raise weight (Witt addition polynomials are isobaric) | local inverse | 53 / 44 | yes |
| `trdegIdentity_2` + `depEqAlgHom` | `τ_y ∘ τ_{−y} = id` (Witt translation is a group action) | local inverse | 11 / 9 | yes |

**Union counts** (`Sizes.lean`, `#audit_union`):
- all 24 inputs: 4,037;
- after this pass (the 19 remaining inputs plus all the leaves above): **4,013**;
- the Witt action `existsAtTop` alone: **3,211**;
- the same set without the Witt action: **1,810**;
- the 19 remaining inputs alone: 1,782.

So the pinch is the Witt action plus the 19 package inputs, and **2,203 theorems (4,013 − 1,810) are reached only
through the Witt action**. Making the five pieces ours removed only 24 theorems from the union. Their release proofs
were not where the weight is. What they did was isolate the weight: everything above the Witt action and the package
facts is now ours.

### a3. `ruleBudget_of_goodPrimes` (= `cardLeSelfPow`)

**Ours, with no imported leaf.** `OwnAbc.S07Pinch.ruleBudget_of_pinch`: the two step-7 inputs, the pinch and the
good-prime rule, are hypotheses. Raw 103 (vocabulary), +proof **0** (15 field projections). Release `cardLeSelfPow`:
raw 112, +proof 10. `example : AbcStatementRelativeInequalityAt_3 := ruleBudget_of_goodPrimes_ours` checks that our
statement is the release's statement.

## (b) Plain math newly written, with Lean names

**b1. Assembly** (`pinch_of_inputs`). For every package, first the package facts: (SL) `sandwich sizes`, then (CL), (Wd),
(Box) and (Kill). Next the two pinches: upper (Sh, Len, SL, CL, Wd, Π) and lower (Res, Box, Kill and the rest). Then the
package exists at every large prime (lift data + cells). Finally the glue.

**b2. Rule budget** (`ruleBudget_of_pinch`). Correction 2: this is not the vanishing with `K = 8k⁴`.
1. *Shrink* (`shrinkRule`, `shrinkSystem`): `θ ↦ (1−e)θ − e`, `γ ↦ (1−e)γ + e`, `g ↦ (1−e)g`, `P ↦ P` shrunk.
   The shrunk `K` is the shrink of `K` (`K_shrink`). The atom count is unchanged (`count_map`). Well-formedness survives
   (`shrinkSystem_wf`, using `2e ≤ θ ≤ k ⇒ 0 ≤ (1−e)θ − e ≤ k`). Admissible data stay admissible (`adm_shrink`).
2. The good-prime rule at scale `m = (k+1)F²` on the shrunk system gives `q`, then `p, σ` with `m ≤ σ`, `σ³ ≤ p` and
   the rules sum for `rel` with slack `1/m`.
3. The pinch at `(p, σ, y')` gives `len = F·rel(shrink ·, shrink ·)` with all five `PrimesSubNormFinrankData` fields.
4. `rulesSum_transfer`. Multiply the shrunk inequality by `F`. Use `(1−e)(A−γ−2e) ≤ (1−e)(A−γ) − e`, which holds
   because `e ≤ 1/2`, and `F/m = 1/((k+1)F) ≤ (1−e)/k`, which holds because `F ≥ 4` (`logSqrtLog = 4·…`). Then divide by `1−e`.
5. Sizes: `k < p`; `k ≤ (1−e)·s.N·σ`, from `(k+1)F ≤ s.N·σ` (which uses `F·s.N ≥ 1`) and `(1−e)(k+1)F ≥ 3(k+1)`;
   and `N³ ≤ σ³ ≤ p`.

**b3. Π** (`interpolation`, leaf: `R_{<N}` finite-dimensional). As in pinches §2, Lemma Π. One fact was added and
proved by us: `constCoeff_translate`. The constant term of `τ_y F = F(y +_W X)` is `F(y)`, because
`WittVector.map constantCoeff (C(y) + X) = y + 0`. From it, `mem_vanish_zero_of_eval` follows: `F(y) = 0` implies `F`
vanishes to order `> 0` at `y`, since every nonzero monomial has positive weight.

**b4. Local inverse** (`localInverse`). As in pinches §3. Ours: `mul_mem_ge`, `mul_mem_gt` and `pow_mem_ge` (weights
add, because `support(QR) ⊆ support Q + support R`); `mem_ge_zero`; the bound `wt ≥ p^{−n}` on nonzero monomials; the
truncation of the cofactor; and "translation keeps `≤ x`", which follows from "keeps `< x+ε` for every `ε`".

**b5. Lower pinch** (`lowerPinch`, `rank_loss_le_rel`). Steps 1–8 as in pinches §3, Lemma L. Rank–nullity gives
`rank B − rank(B ∩ f⁻¹C) ≤ rel(fB, C)`. The weight of a digit vector `t` is `Σ_β t_β/p^j`. In the middle box,
`b(2Δ+3) ≤ 2eN < (1−e)N`.

**b6. Glue** (`glue`). As in pinches §2–3, "glue", which was [W]. Now compiled, with the leaves explicit. There is one
point the earlier memos did not state: the lengths of the digit model are relative ranks of Witt-cell formulas **at the
residues `y mod p^n`**, not at `y`. The bridge needs the four truncation leaves for that (a2 row 3).

**b7. Upper pinch** (`upperPinch`). As in pinches §2, Lemma U. The image calculus is written out: an operator that
moves box `s` only into box `s'` maps `G_s` into `G_{s'}`. Its proof is that the box idempotents form a partition of
unity, so `g·π_t = G_{s'}·g·π_t`.

**b8. (Kill) `scaleSignIdentity`, understood on paper** (not in Lean). For `x ∈ U` (low box, `f(U) ⊆ K(C)`) and any
dual vector `λ`, form the *symbol* `g_x = Σ_a λ(ρ.π(a) x) X^a`. The coordinates satisfy `ρ.π(a)·ϱ(X_β) = ρ.π(a − e_β)`
in weight `≤ h` (`linear`). Hence `g_{ϱ(φ)x} ≡ φ·g_x` modulo weight `≥ N`. In particular `g_{f x} ≡ E_z·g_x`.
1. Pair with (D). `π_N(E_z g_x)` vanishes on the `K`-part (induction on `K`: on a `t`-atom by the duality
   `π_N(E_v·R^T_{≤θ}) = ann V_T(v̂, θ)`, on a `c`-atom by `π_N(R_{≥γ}) = ann R_{<γ}`). It also vanishes on the vanishing
   part at `ẑ` of order `2eN`, because `g_x` has weight `≤ 2eN` (low box).
2. By (H), these two parts span `R_{<(1−e)N}`. So `E_z g_x ∈ ker π_N = R_{≥(1−e)N}`.
3. `E_z` has constant term 1, so it is invertible modulo high weight, and `g_x ∈ R_{≥(1−e)N}`. Hence
   `λ(ρ.π(a)x) = 0` for every `a` of weight `< (1−e)N`.

Every step is linear algebra given (D) and `ρ.linear`. **Understood.**

**b9. (Res) `depCoeff_3`, understood on paper** (not in Lean). The operator model has commuting shifts `ν_β`
(`ν_β π_t = π_{t+e_β} ν_β`) and `ϱ(X_β) = ν_β + Σ_s r_β(s)`, where each `r_β(s)` raises deeper digits of the same
coordinate. The coordinates are defined by `ρ.π(a) =` the `a`-coefficient of an ordered product `∏_β F_β`, sorted by
digit depth. Here `F_β` is the truncated "divided difference" along `ν_β`: a geometric-series inverse of
`1 − (ν_β − ϱ(X_β))`, truncated at `T = p^j·h`.
- `degree` and `linear` (`depIdentity_89`): the correction terms `(ν_β − ϱ(X_β))^{T+1}` have weight `> h` in
  coordinate `l`, so they do not reach the coefficients of weight `≤ h`.
- `short` (`sLeDep_2`): induct over the finite box set `F`, ordered by `Σ_β t_β` (minimum first). If all `π(t)`,
  `t ∈ F`, kill `U`, then on the minimal box `a` the operator `∏_β ν_β^{p^j h}` acts as `∏ν^{a}·π(a)`, which kills
  `U`. So `U ∩ G_a ⊆ ker`. The rest goes to the induction hypothesis, and the ranks add over the disjoint boxes.

Understood, except the exact sorted-product bookkeeping (`prodGt_6`, `commuteProdGt`), which I did not re-check line
by line.

## (c) Corrections

1. **The ledger's "pinch closure 4,287" mostly measures vocabulary, not proof.** Our `pinch_of_inputs` passes its
   hypotheses along and has raw count 1,043. `hzeroDepDepHcont` has raw 3,502, of which its proof adds 2,276, and
   essentially all of those are the Witt action `existsAtTop`. `prodIdentityStep_2` has raw 960 and its proof adds 1.
   Recommend reporting "+proof" counts (`#audit_proof`) next to raw counts in the ledger.
2. **`cardLeSelfPow` is not the vanishing with `K = 8k⁴, C = 32k⁴+1+1/θ*`.** It is the shrink-and-transfer step:
   pinch + good-prime rule ⇒ `CardCondition_10`. Its only constants are `F ≥ 4` and `e ≤ 1/4` (b2). The `8k⁴`
   recursion is `completionIdentityIntermediate`, on the `coprimeBudget_of_ruleBudget`/`letILarge` side (pinches §4),
   so not in this part. The task brief and the step-7 table should say so.
3. **The weight of the pinch is one lemma.** `CardSubMembershipCondition.existsAtTop` has raw 3,211, and 2,203
   theorems are reached only through it. Everything that remains is (i) this Witt action and (ii) 19 package-fact
   inputs (union 1,782). The largest of those are `depLiftIdentity` (+454), `primeCondition_11` (+268),
   `depCoeff_3` (+182) and `traceFilterUpwards` (+142).
4. pinches §1 calls `V_T(ŷ,θ)` "vanishing to T-order > θ". In Lean, the vanishing space uses the weight `asIdealEqP`
   (`ω·p^{j+1}/p^{dep}`), while the spaces `R^T_{≤θ}` in (D) use `finsuppWeight` (`ω/p^j`). The two scales differ by
   the factor `p^{dep−1}` per coordinate. The memos use one word "weight" for both. Harmless for the logic, but the
   statements of Π and (D) mix the two scales.

## (d) What remains not understood, ranked

1. **The step-function calculus inside the Witt action** (`existsAtTop`, raw 3,211). Sizes of its nodes (raw / +proof):
   - `mvPolynomialIdentity_81` (node 9a): 1,323 / 641;
   - `polynomialIdentity_27` (fixed point): 1,548 / 638;
   - `stepBoundInProof_2`: 1,489 / 532;
   - `subfieldTor`: 1,621 / 644;
   - `polynomialInProof_29` (Tor): 1,856 / 1,029;
   - `submoduleTor`: 2,469 / 1,592;
   - `isCMConditionSubmodule_2`: 2,614 / 1,730;
   - `gamGt_2`: 2,669 / 1,785;
   - `submoduleSubfield_15`: 2,936 / 2,043;
   - `neZeroPowNeZero`: 2,945 / 2,100;
   - `existsAtTop_2`: 2,986 / 2,375.

   (These overlap heavily.) Where understanding stops:
   - **(a) Frobenius limit of an integer-step datum = torus translate** (`mvPolynomialIdentity_81`). Understood:
     the strategy. Truncate the grading to `|H| ≤ R` (`lab G b R`). For the split truncated configuration, show
     `u·b_l ⊆ (limit)_l` with error at most the mass outside `[−R,R]` (`relLeSub`, `powMemLab`). Pass to the limit
     (`aLeStep`: closeness in `dist` plus `ε_n → 0` gives inclusion). Then upgrade inclusion to equality by degree:
     `deg(limit) = deg a + deg b + deg c` and `deg a + deg c = 0` (`xEqY_5`).
     *Stops at:* `powMemLab`, the explicit section of the saturated filtration at `(t,1)` for the truncated
     configuration, which needs `t ≠ 0, 1` and the `AntiCondition` `low` (b stable under the unipotent
     `stabInProof_2(−1,−1,n)`); and `subfieldOnePointEq`, which identifies Langer's limit with the saturated
     filtration's fiber in the split case. A human proof needs: (a1) the fiber formula for a split three-point
     configuration, a computation with the opposite filtrations; (a2) the degree additivity of the Frobenius limit
     (Langer, track 37); (a3) a continuity lemma for limits in the `L²` metric.
   - **(b) Stability of step comparisons** under ⊞, the action and the triangle inequality (`stepBoundInProof_16`,
     `CondSuccCondition`). Understood: `stepBoundInProof_16` is exact additivity of shifts over the three points
     (`α+β+γ`), and the triangle is composition of shifts. Not re-read: the `.add`/`.map`/`.proj` transport lemmas of
     `TorCondition` (TorEraseNe, FrangeAct), which need measurability of countably-valued functions. Smallest
     sub-lemma: "if `f(N)` moves `y` by ≤ `c` and `g(N)` moves `y` by ≤ `c'` then `(f+g)(N)` moves `y` by ≤ `max`, and
     `(fg)(N)` by ≤ `c+c'`".
   - **(c) Functional calculus `f ↦ f(N)`** (`instMulIdentityCard`, CellStab). Understood as a definition (the
     grading's spectral projections, `f(N) = Σ_H f(H)·G_H` for countably-valued `f`). Not re-read: that it is an
     algebra map preserving the filtration up to the step of `f`. Sub-lemma: "for `f` constant on `[k/p^D,(k+1)/p^D)`
     intervals, `f(N)` shifts `y` by at most its jump set".
   - Node 15 (`submoduleSubfield_15`, 2,043 added): climbing digit levels; not re-read (as in pinches §7.2).
2. **Package construction inputs** (union inside the 1,782):
   - `depLiftIdentity` (+454): Artin–Hasse lift `Z`, (D). Classical character property understood; the truncation is not.
   - `primeCondition_11` (+268) and `measurableSetSubring_7` (+91): lift data. Not understood. Sub-lemma: the
     rescaling lift `S ↦ lift S` with `rank S ≤ rank lift S ≤ (1+η) rank S`.
   - `traceFilterUpwards` (+142): choice of `D`; idea understood.
3. **(CL) `shiftLen`** (+46): the constant `18b/5 + 3/4`, not re-derived.
4. **(Res) bookkeeping** in `depCoeff_3` (+182): plain math b9; the sorted product commutation not re-checked.
5. **(Kill) and Π, Box, Wd, Len, SL, shift, sizes**: understood (b3, b8, pinches §2–3), still imported because their
   Lean is release Lean. Kill is the cheapest next Lean target: +3 beyond vocabulary, plain math complete.

## Memory/provenance
Nothing here came from user memory. Sources: the release extract (files cited), pinches memo, gap3 memo, and our
compiled Lean.
