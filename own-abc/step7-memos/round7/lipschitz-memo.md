# Step 7 round 7: the Lipschitz calculus of the parabolic weight

*Dec 30 2026. Lean: `own-abc/OwnAbc/S07R7Lip/` in /home/user/absolute-shtuka-extract (not committed).
Status: COMPLETE for this round (Lip.lean compiles, 0 errors, 19 min; audit in `audit-output.txt`).*

Scope: `submonoidEnd.subLeDist_5` (= `OfLeAddMulLipschitzWithTheory.subLeDist_5`, Φ is |z|-Lipschitz in ξ),
`OfLeAddMulLipschitzWithTheory.subLeDist_14` (finite-level mixed bound), `submonoidEnd.isAdmissibleEqRange` (density),
the mixed bound `submonoidEnd.subLeDist_7`, and the Lipschitz-extension theorem
`BiSupAddNonemptyIoiTheory.existsSubmonoidEndGenCondition` whose `choose` defines the parabolic weight.
If time: Frobenius scaling `matrixIdentity_709`, `onePointEqValuationBound_2` by uniqueness.

## 0. First reading

* The parabolic weight on the lattice: `submonoidEnd_2.isIntegralToSubring s z := (genLeMul s z).choose`
  (OnePointDrop.lean), `genLeMul` = `existsSubmonoidEndGenCondition` (GenCondition.lean). Its proof is
  **McShane's extension** `subBound_37` (c(x) = inf_i v_i + ρ(x, g_i)) for the pseudo-metric
  ρ(x,y) = |z|·√(rankDistance x y) (triangle inequality `addBound_372` ← `relBound_4`), applied to the generators
  gen_f(𝔟) with values 𝔟.submonoidEndSupportMonomial f s z; compatibility `subLeGen` (finite-level Lipschitz of the
  saturated-family weight, `SaturatedFamily.subLeMatrix`, after lifting both generators to a common level
  `exists_liftImpl`).
* On L²-filtrations: Φ_s(z, ξ) = `L2Filtration.integratedDegree (submonoidEnd_2.isIntegralToSubring s z) ξ`.

## 0b. First measurements (Dec 30; `S07R7Lip/Measure.lean`, `Measure2.lean`; closures w/o projections)

| node | closure | outside the other half (cell evaluation ∪ saturated families) | own (outside its other direct citations) |
|---|---|---|---|
| `OfLeAddMulLipschitzWithTheory.subLeDist_5` | 1,152 | 357 | cites `isClosedLeClosureSubsetLe_2` 887 (41), `continuousInProof_16` 1,089 (11), `tendstoGtAtTop_13` 1,094 (9), `subLeDist_14` 958 (4) |
| `OfLeAddMulLipschitzWithTheory.subLeDist_14` | 958 | 198 | `SaturatedFiltration.subLeDist_7` 750 (15), private `subIdentity_13` 882 (72), private `distIdentity_122` 756 (38) |
| `submonoidEnd.isAdmissibleEqRange` | 886 | 148 | `MonotoneOnToRealTheory.distBound_134` 885 |
| `submonoidEnd.subLeDist_7` | 1,154 | 359 | `continuousInProof_8` (= `subLeDist_5`) 1,153, `subLeDist_14`, closure lemma |
| `BiSupAddNonemptyIoiTheory.existsSubmonoidEndGenCondition` | 827 | 95 | **`subLeGen` 824 (665 own)**; McShane `subBound_37` 1, `addBound_372` 11 |
| `SaturatedFiltration.subLeDist_7` (level 0) | 750 | 115 | q-limit `tendstoGtAtTop_33` 665 (68), private `distLeMul_61` 503 (81), quadrilateral `matrixLeDist_3` 18 |
| `OfLeAddMulLipschitzWithTheory.integrableStep_2` | 1,077 | 282 | sandwich `matrixLeSubmonoidEnd_3` 1,045 (110) ← `piFiniteIccLe` (144 own), `submonoidEndLeMatrix_4` 944 (23) ← `matrixBound_46` (61 own) |
| `matrixIdentity_709` | 869 | 132 | `submonoidEnd.matrixIdentity_252` 865 (865 own; ← `valuationBoundEqMul` 369 own) |
| `onePointEqValuationBound_2` | 1,557 | — | `submoduleIdentity_2` 1,537, fibre theory `powEqImage` 1,101 |

**Overlap with finite-level HN (other agent).** The Lipschitz calculus lies *inside* the HN trio: `subLeDist_5`,
`subLeDist_14`, `isAdmissibleEqRange`, `existsSubmonoidEndGenCondition`, `SaturatedFiltration.subLeDist_7`,
`distBound_134` have 0 theorems outside ∪(`tendstoBound_9`, `powBoundInProof_308`, `matrixBound_183`)
(`subLeDist_7` 2, `matrixIdentity_709` 28). Conversely the HN trio has only 25 / 241 / 234 outside
∪(`subLeDist_5`, `subLeDist_14`, `isAdmissibleEqRange`): **`tendstoBound_9` is almost entirely the Lipschitz calculus**.
So the Lipschitz calculus is the common foundation under both rows 1 and 2 of round 6's residue; replacing a
Lipschitz leaf shrinks the core only where HN's proofs are rewired to the same `_of` layers.

## 1. Plain math (numbered; Lean names in brackets)

Notation: L = `submonoidEnd_2 Λ M`, the lattice of perfected subsheaves (families x(s) of fibre subspaces,
s ∈ P¹(K), approximable by Frobenius pullbacks of finite-degree saturated subsheaves), with modular valuation
val = rank and **valuation metric** rd(x,y) = val(x⊔y) − val(x⊓y) (`RealValuedLattice.rankDistance`).
Generators gen_f(𝔟) (`submonoidEnd_2.gen`): the pullback F^{f*}𝔟. The cone 𝒞 = `submonoidEnd Λ M` = L²-filtrations
of L (one-step filtration 1_x = `L2Filtration.ofLatticeElement x`, d(1_x,1_y)² = rd(x,y)). Finite-level elements
c_f = `c.submonoidEnd_3 Λ f` for a saturated filtration c (a finite chain of saturated subsheaves of the trivial
bundle on P¹). Q_f = p^f.

**1.1 The definition (Lipschitz extension).** For s ∈ P¹(K) and z ∈ M.F the parabolic weight on L,
Φ_s(z,·) = `submonoidEnd_2.isIntegralToSubring s z`, is `(genLeMul s z).choose`, where
`existsSubmonoidEndGenCondition` proves: there is c : L → ℝ with
  (i) c(gen_f 𝔟) = Φ^{sat}_{𝔟}(down_f s, p^f z)/p^f  (`submonoidEndSupportMonomial`: the level-0 saturated-family weight
      at the moved point, rescaled), and (ii) c(x) − c(y) ≤ |z|·√rd(x,y).
Proof = **McShane's extension** [`subBound_37`; ours `mcshane_of`]: c(x) = inf_i (v_i + ρ(x, g_i)) for the pseudo-metric
ρ = |z|·√rd (triangle inequality: Birkhoff's valuation-metric triangle [`relBound_4`; ours `rank_tri_of`, from
modularity + monotonicity of val only] and √(a+b) ≤ √a + √b [`addBound_372`; ours `sqrt_tri_of`]), given the
compatibility on generators [`subLeGen`; ours `genCompat_of`]:
  1.1a lift both generators to the common level max(f,g) without changing the lattice element or the weight
       [`BiSupAddNonemptyIoiTheory.exists_liftImpl`: 𝔟 ↦ 𝔟.pull, F^{(f+1)*} = F^{f*}∘F*];
  1.1b at one level F, rd(gen 𝔞, gen 𝔟) = rank 𝔞 + rank 𝔟 − 2 rank(𝔞∧𝔟) [`genIdentity_7`, `genIdentity_2`,
       `addIdentity_27`; ours `rank_eq_of`], so the claim is the level-0 bound for p^F z divided by p^F
       [ours `sameLevel_of`]: **the saturated-family weight is |z|·√(rank distance)-Lipschitz**
       [`SaturatedFamily.subLeMatrix`, 661, 76 outside the other half].
Classical source: McShane (1934) / Kirszbraun–Valentine for the extension; it is the elementary inf-convolution
(one-sided Lipschitz version, no symmetry needed). The definition is therefore "the largest |z|√rd-Lipschitz
function with the prescribed values on generators" — the choice made by `choose` is McShane's (any other choice
satisfies the same `GenCondition_4`, and the uniqueness follows from density of generators + (ii)).

**1.2 The level-0 bounds (jets).** For a saturated filtration c, a matrix g with det g ≠ 0 and q ∈ ℕ, the q-jet
module S_q(c) = `c.supportMemIdeal g hg q` ∈ L²(M^q) and the diagonal shifted filtration
Z_q(z) = `subInProof_25 z q` = (z, z[1], …, z[q−1]). Then
  Φ^{sat}_c(g, z') − Φ^{sat}_c(g, z) = lim_q (⟨Z_q z', S_q c⟩ − ⟨Z_q z, S_q c⟩)/q  [`tendstoGtAtTop_33`],
  d(Z_q z, Z_q z') = √q·d(z,z') [`distIdentity_40`], |S_q c|² = q⟨c,c⟩_∞, ⟨S_q c, S_q c'⟩ ≥ q⟨c,c'⟩_∞
  [`powEqMul_10`, `mulLeMatrix_7`], hence d(S_q c, S_q c') ≤ √q·m(c,c') with m = `matrixStep` [ours `jetDist_of`].
The **level-0 mixed bound** [`SaturatedFiltration.subLeDist_7`; ours `satMixed_of`] is the q → ∞ limit of the
**CAT(0) quadrilateral inequality** ⟨x,y⟩ − ⟨x',y⟩ − ⟨x,y'⟩ + ⟨x',y'⟩ ≤ d(x,x')·d(y,y') [`RadialMetricAction.matrixLeDist_3`;
classical: Reshetnyak's quadrilateral inequality / Berg–Nikolaev quasilinearization, ⟨xy⃗, uv⃗⟩ ≤ |xy||uv| in a
CAT(0) space, here in the Euclidean cone] applied to (Z_q z, Z_q z'; S_q c, S_q c'): the q-terms scale as
√q·√q = q and the limit divides by q.

**1.3 Finite level = rescaled level 0.** Φ_s(z, c_f) = Φ^{sat}_c(toZeroMatrix(down_f s), p^f z)/p^f
[`SaturatedFiltration.constSubmonoidEndEq`] and ⟨c_f, c'_f⟩ = ⟨c, c'⟩_∞ (the asymptotic fibre pairing)
[`SaturatedFiltration.matrixIdentity_123`], hence m(c,c') = d(c_f, c'_f) [ours `matrixStep_of`]. Dividing the level-0
bound for (p^f z, p^f z') by p^f gives the **finite-level mixed bound** [`subLeDist_14`; ours `subLeDist_14_of`], and the
one-sided bound Φ(z,c_f) − Φ(z',c_f) ≤ d(z,z')|c_f| [`subLeDist_17`; ours `finLeftLip_of`].

**1.4 Density.** Finite-level elements are eventually dense [`distBound_134`; ours `evDense_of`]: (a) L²-filtrations
with finitely many steps, each of finite degree, are dense [`existsIsAlgebraicEval` ← `L2Filtration.denseMembership`:
finite-degree elements of L are closed under ⊔ by submodularity of the degree `addBound_63`, and generators approximate];
(b) a finite chain of finite-degree perfected subsheaves is approximated, at every large level f, by a chain of
saturated subsheaves at level f [`distLeAdd_34` ← `monotoneOnEqConst`]. Then pairs [`isAdmissibleEqRange`; ours
`isAdmissibleEqRange_of`, `densePairs_of`].

**1.5 Φ is |z|-Lipschitz in ξ** [`subLeDist_5`; ours `subLeDist_5_of`]. Φ(z,·) on 𝒞 is the integrated lattice weight
∫ (Φ_s(z, ξ_a) − [a≤0]Φ_s(z,⊤)) da. (a) For truncated data z_A (steps in [−A, A]) Φ(z_A,·) is continuous with a crude
constant A·√rank [`continuousInProof_16`]; (b) so the closed inequality Φ(z_A,ξ) − Φ(z_A,η) ≤ |z_A|·d(ξ,η) passes from
finite-level pairs (1.3 at z' = 0, Φ(0,·) = 0 [`valueEqZero_29`]) to all pairs by density 1.4 [ours `closure_le_of`];
(c) A → ∞: Φ(z_A, ξ) → Φ(z, ξ) [`tendstoGtAtTop_13`; ours `truncLim_of`] by **dominated convergence**: z ⊓ 0 ≤ z_A ≤ z ⊔ 0
[`iccMembership_6`] and the integrand is monotone in z [`subBound_11`; ours `dominate_of`], so it is dominated by the
integrands at z ⊓ 0 and z ⊔ 0, which are integrable [`integrableStep_2`; ours `integrable_of`] because the integrand is
**sandwiched**: ⟨1_x, coeff z⟩ ≤ Φ_s(z,x) ≤ ⟨1_{x(s)}, z⟩ (generic-fibre vs special-fibre pairing)
[`matrixLeSubmonoidEnd_3`, `submonoidEndLeMatrix_4`; ours `lowerSandwich_of`, `upperSandwich_of`, by density of
generators in L (`latClosure_of`) from the finite-level superadditivity `piFiniteIccLe` and upper bound `matrixBound_46`]
and measurable (difference of antitone functions, ours `measurable_of`); pointwise convergence uses continuity of Φ_s(·,x)
in z [`continuousGtSubmonoidEnd`; ours `latContZ_of` ← `latLeftLip_of` ← 1.3's one-sided bound by lattice density].
**1.6 Mixed bound** [`submonoidEnd.subLeDist_7`; ours `subLeDist_7_of`]: 1.5 gives continuity, 1.3 + 1.4 the inequality
on a dense set of pairs.
**1.7 Frobenius scaling** [`matrixIdentity_709`; ours `matrixIdentity_709_of`]: induction on f from one pullback
[`matrixIdentity_252`: V = F* keeps ⟨,⟩, deg V ξ = p·deg ξ, Φ_s(p z, Vξ) = p·Φ_{up s}(z, ξ)], with up_{f+1} = up_f∘up_1,
Q_{f+1} = p·Q_f (ours, Mathlib only).
**1.8 Φ for truncated data is continuous** [`continuousInProof_16`; ours `truncCont_of`]: for z with steps in [−R, R],
const(−R) ≤ z ≤ const(R), and Φ_s(const c, x) = c·val x [`natAbsEqAdd_2` shift rule], so by monotonicity in z
|Φ_s(z,x) − Φ_s(z,y)| ≤ R(val x − val y) for y ≤ x [ours `latConstLip_of`], hence Φ_s(z,·) is R·rd-Lipschitz on L
[`subLeMul_3`; ours `subLeMul_of`, through x ⊓ y], and an integrated degree of a C·rd-Lipschitz function is
C·√(total rank)-Lipschitz on L² [`L2Filtration.subLeDist_25`, generic].
**1.9 Scaling at integer steps by uniqueness** [`onePointEqValuationBound_2`; ours `onePointEqValuationBound_2_of`,
`unique_of`, `cand_of`]: the degree condition has at most one solution (stability `stab_of` with zero data distance),
so ξ(p^{-e}y) = p^{-e}·Sat_e(y) as soon as the candidate solves the condition (ξ(·) solves it by `submoduleInProof_52`).
The candidate solves it by Frobenius descent (`starPosSpec`) from p^e·V^e(p^{-e}c_e) = c_0 and finite-level HN at level 0
for the moved data. *Not plugged with release leaves*: the three remaining inputs are (a) the F_p-points of P¹ are fixed
by down_e (N.image down_e = N; Fermat a^p = a in ZMod p — Mathlib `ZMod.pow_card`, not found as a release lemma),
(b) the rounding of integer-step data is the identity (`IsIntegerStepWithin.zIdentity`), (c) V^e c_e = c_0 for any
saturated filtration (`valuationBoundIdentity_25` + `matrixTendstoNhdsUniqueEq` + `Frobenius.sIdentity_9`, as in
round 6's `ident_imported`), plus `Data.eRealSubmonoidEnd` (other agent's piece). The release route instead goes
through the fibre theory (`submoduleIdentity_2` 1,537 + `powEqImage` 1,101).

**1.10 The finite-level sandwich from level 0** [`piFiniteIccLe`, `matrixBound_46`; ours `finSuper_of`, `finUpper_of`]:
both are the level-0 statements [`SaturatedFiltration.addBound_8` superadditivity against the generic-fibre limit,
`SaturatedFiltration.matrixBound_3` upper bound by the special fibre] for p^f z at down_f s, divided by p^f, using
homogeneity of the pairing [`matrixIdentity_4`], of ⊞₂ [`boxIdentity`] and of the coefficient map [`matrixLintegralCongrEq`],
the identification of the moved special fibre with the fibre of c_f [`negOneSmulNegNeZeroEq` + `matrixTendstoNhdsUniqueEq`]
and the generic-fibre limit [release-private `tendstoGtMatrix_22`, reproduced as ours `cofLim_imported` from
`submonoidEnd.tendstoGtMatrix` + `Frobenius.sIdentity_7`].

## 2. Status table (closures w/o projections; "outside" = outside cell evaluation ∪ saturated families, 1,113)

| piece | release size (outside) | now (ours plugged with release leaves) | Lean (ours) | note |
|---|---|---|---|---|
| `existsSubmonoidEndGenCondition` (def of Φ) | 827 (95) | 824 / 819 deep | `existsGen_of`, `genCompat_of`, `sameLevel_of`, `mcshane_of`, `rank_tri_of`, `sqrt_tri_of` | content = `SaturatedFamily.subLeMatrix` (level 0) + lifting |
| `subLeDist_14` | 958 (198) | 957 / 956 | `subLeDist_14_of`, `satMixed_of`, `jetDist_of`, `matrixStep_of` | leaf: quadrilateral `matrixLeDist_3`, q-limit `tendstoGtAtTop_33` |
| `isAdmissibleEqRange` | 886 (148) | 885 / 884 | `isAdmissibleEqRange_of`, `densePairs_of`, `evDense_of` | leaves `existsIsAlgebraicEval`, `distLeAdd_34` |
| `subLeDist_5` | 1,152 (357) | 1,149 / 1,146 / 1,143 / 1,134 | `subLeDist_5_of`, `closure_le_of`, `truncLim_of`, `truncCont_of`, `integrable_of`, sandwiches | |
| `submonoidEnd.subLeDist_7` | 1,154 (359) | 1,152 / … / 1,133 deepest / **1,132 deepest2 (338)** | `subLeDist_7_of` + all of the above + `finSuper_of`, `finUpper_of` | release minus ours: 24 |
| `continuousInProof_16` | 1,089 (294) | 1,081 | `truncCont_of`, `latConstLip_of`, `subLeMul_of` | |
| `integrableStep_2` | 1,077 (282) | 1,071 / 1,070 | `integrable_of`, `measurable_of`, `lower/upperSandwich_of` | |
| `tendstoGtAtTop_13` | 1,094 | 1,084 | `truncLim_of`, `dominate_of` | |
| `piFiniteIccLe` | 1,014 (229) | 1,013 | `finSuper_of` | content = `addBound_8` (806, 139 outside) |
| `matrixBound_46` | 917 (161) | 917 | `finUpper_of` | content = `matrixBound_3` (690, 97 outside) |
| `matrixIdentity_709` | 869 (132) | 865 | `matrixIdentity_709_of` | leaf `matrixIdentity_252` (865) |
| `onePointEqValuationBound_2` | 1,557 | `_of` proved; inputs ∪ = 1,498 | `onePointEqValuationBound_2_of`, `unique_of`, `stab_of`, `cand_of` | candidate not plugged (1.9 a–c) |

All ours: 0 beyond vocabulary (54/54 `#r7_proof` lines empty; the `.eq_1` unfolding lemmas of the first run removed by
`unfold`), 0 direct release citations except `genLeMul` (the definition's own theorem, in vocabulary) for the lattice-level
lemmas; axioms propext, Classical.choice, Quot.sound only.

**Why the sizes barely move.** Every Φ statement mentions `isIntegralToSubring = (genLeMul s z).choose`, so the full 828 of
`existsSubmonoidEndGenCondition` (348 beyond its own statement vocabulary: `subLeMatrix` 313, `exists_liftImpl` 323) sits in
the vocabulary of every statement here. The rewiring therefore cannot go below ~828 + the level-0 leaves; the measured
saving (22–24 on `subLeDist_7`) is the release glue only. To move the floor, Φ must be redefined by the explicit McShane
formula (inf over generators), whose well-definedness needs no `subLeGen`; compatibility then becomes a *theorem* about
the definition (needed only for property (i)).

## 3. Corrections to round 6

* Round 6 called the 828 "the Lipschitz-extension theorem". Its proof is a two-theorem McShane step (`subBound_37` 1 own,
  `addBound_372` 11); the content is the compatibility `subLeGen` (665 own) = level-0 `SaturatedFamily.subLeMatrix` + lifting.
* Round 6 read `subLeDist_5` as "truncation + density". Measured, the bulk is integrability at finite level: the
  sandwich `piFiniteIccLe` / `matrixBound_46`, which are themselves just rescaled level-0 facts (1.10).
* Overlap: the Lipschitz calculus is *inside* the HN trio (0 outside it); `tendstoBound_9` is 25 beyond it. The HN agent's
  rows 1 and 2 share this foundation.

## 4. Ranked residue (what still resists)

1. **The vocabulary floor 828** (`choose`-definition of Φ). Fix: explicit McShane definition; then the 348 beyond-vocabulary
   theorems (`subLeMatrix`, `exists_liftImpl`) leave every Φ statement except property (i).
2. **Level-0 saturated-family facts**: `addBound_8` (139 outside), `matrixBound_3` (97), `SaturatedFiltration.subLeDist` (108),
   `tendstoGtAtTop_33` (q-limit), `constSubmonoidEndEq` (131), `SaturatedFamily.subLeMatrix` (76). These are the real content
   (finite-dimensional Harder–Narasimhan / jet asymptotics at level 0).
3. **Density**: `existsIsAlgebraicEval` (121 outside), `distLeAdd_34` (120).
4. **Frobenius one step** `matrixIdentity_252` (← `valuationBoundEqMul`, 369 own).
5. **Uniqueness route for `onePointEqValuationBound_2`**: inputs 1.9 (a) Fermat on F_p-points (Mathlib `ZMod.pow_card`),
   (b) integer-step rounding, (c) V^e c_e = c_0, plus `Data.eRealSubmonoidEnd` (other agent).

## 5. Files

`own-abc/OwnAbc/S07R7Lip/`: `Measure.lean`, `Measure2.lean` (release-only measurements; outputs `measure-output.txt`,
`measure2-output.txt`), `Lip.lean` (1,508 lines: macros, ours layers 0–3, uniqueness, imported versions, audit; output
`audit-output.txt`). All compile with `lake env lean`. Not committed.
